(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_free_without_wipe(stuffer) in the image: for the struct       *)
(* s2n_stuffer at stuffer (as in s2n_stuffer_init_spec.ml; data, size,       *)
(* allocated and g are the data pointer, the size, the allocated size and    *)
(* the byte of the growable flag of its blob, as in                          *)
(* s2n_free_without_wipe_spec.ml, and fl the byte of its flags), if stuffer  *)
(* is NULL the error S2N_ERR_NULL is reported and the result is -1.          *)
(* Otherwise it checks the stuffer with s2n_blob_validate (which cannot fail *)
(* here); then, if the stuffer is alloced (bit 0 of fl), its blob is         *)
(* released by s2n_free_without_wipe (see s2n_free_without_wipe_spec.ml),    *)
(* which frees the memory of a growable blob without zeroing it, and if that *)
(* fails (a blob that is not growable and not empty) the result is -1, with  *)
(* the error S2N_ERR_FREE_STATIC_BLOB. Otherwise the 40 bytes of the stuffer *)
(* become 0 and the result is 0. Unlike s2n_stuffer_free, the function does  *)
(* not zero the data of the stuffer.                                         *)
(*                                                                           *)
(* It uses 32 bytes of stack for its frame and, below it, 16 bytes for       *)
(* s2n_blob_validate or the stack of s2n_free_without_wipe (sk + 48 bytes).  *)
(* The allocator is as in s2n_free_without_wipe_spec.ml: the state after the *)
(* call is h' (free h data if a block is freed, otherwise h), the freed      *)
(* block must be a live block of h, and the live blocks of h' keep their     *)
(* contents cont. The stuffer, the thread-local block and the stack are      *)
(* outside the owned regions; the frame includes the owned regions (and the  *)
(* range of the stuffer only if it is not NULL).                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_without_wipe_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_stuffer_free_without_wipe"; "S2N_ERR_NULL";
   "S2N_ERR_FREE_STATIC_BLOB"];;

let S2N_STUFFER_FREE_WITHOUT_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer data size allocated g fl h cont h' pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     h' = (if ~(stuffer = word 0) /\ bit 0 fl /\ bit 0 g /\ ~(data = word 0)
           then free h data else h) /\
     (~(stuffer = word 0) /\ bit 0 fl /\ bit 0 g /\ ~(data = word 0)
      ==> ?n. MEM (data,n) (live h)) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 80)),sk + 80]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 80)),sk + 80))
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el] /\
     (~(stuffer = word 0)
      ==> ALL (nonoverlapping (stuffer,40)) regions /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_free),8;
            word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
            ea,el; tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 80)),sk + 80])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_free_without_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\
               read (memory :> bytes64 stuffer) s = data /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = size /\
               read (memory :> bytes32(word_add stuffer (word 12))) s =
               allocated /\
               read (memory :> bytes8(word_add stuffer (word 16))) s = g /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h'))
          (\s. read PC s = returnaddress /\
               heap_repr h' s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h') /\
               (if stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if bit 0 fl /\ ~bit 0 g /\
                        ~(data = word 0 /\ size = word 0 /\
                          allocated = word 0) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_FREE_STATIC_BLOB
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(stuffer,40)) s = 0 /\
                  (bit 0 fl /\ bit 0 g /\ ~(data = word 0)
                   ==> live h' = FILTER (\(q,n). ~(q = data)) (live h))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if stuffer = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 80)),sk + 80)]
            else MAYCHANGE [memory :> bytes(stuffer,40);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 80)),sk + 80)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_STUFFER_FREE_WITHOUT_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_STUFFER_FREE_WITHOUT_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
