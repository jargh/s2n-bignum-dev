(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_free(stuffer) in the image: for the struct s2n_stuffer at     *)
(* stuffer (as in s2n_stuffer_init_spec.ml; data, size, allocated and g are  *)
(* the data pointer, the size, the allocated size and the byte of the        *)
(* growable flag of its blob, as in s2n_free_spec.ml, and fl the byte of its *)
(* flags), if stuffer is NULL the error S2N_ERR_NULL is reported and the     *)
(* result is -1. Otherwise it checks the stuffer with s2n_blob_validate      *)
(* (which cannot fail here); then, if the stuffer is alloced (bit 0 of fl),  *)
(* its blob is zeroed and released by s2n_free (see s2n_free_spec.ml), and   *)
(* the 40 bytes of the stuffer become 0; the result is 0. (The code returns  *)
(* -1 without zeroing the stuffer if s2n_free fails, which it does not for   *)
(* the blobs that the statement covers.)                                     *)
(*                                                                           *)
(* The statement covers the alloced stuffers that s2n-tls's allocation       *)
(* functions make: with a NULL data pointer the size and the allocated size  *)
(* are 0, and otherwise the blob is growable, its memory is the live block   *)
(* (data,allocated) of the allocator and the size is at most the allocated   *)
(* size. It uses 32 bytes of stack for its frame and, below it, 16 bytes for *)
(* s2n_blob_validate or the stack of s2n_free (sk + 80 bytes).               *)
(*                                                                           *)
(* The allocator is as in s2n_free_spec.ml: the state after the call is h'   *)
(* (free h data if a block is freed, otherwise h), and the live blocks of h' *)
(* keep their contents cont. The stuffer, the thread-local block and the     *)
(* stack are outside the owned regions; the frame includes the owned regions *)
(* (and the range of the stuffer only if it is not NULL).                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_stuffer_free"; "S2N_ERR_NULL"];;

let S2N_STUFFER_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer data size allocated g fl h cont h' pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk
   tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     h' = (if ~(stuffer = word 0) /\ bit 0 fl /\ ~(data = word 0)
           then free h data else h) /\
     (~(stuffer = word 0) /\ bit 0 fl
      ==> (data = word 0 ==> size = word 0 /\ allocated = word 0) /\
          (~(data = word 0)
           ==> bit 0 g /\ MEM (data,val allocated) (live h) /\
               val size <= val allocated)) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 112)),sk + 112]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el] /\
     (~(stuffer = word 0)
      ==> ALL (nonoverlapping (stuffer,40)) regions /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_free),8;
            word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
            ea,el; tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 112)),sk + 112])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_free) /\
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
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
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
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(stuffer,40)) s = 0 /\
                  (bit 0 fl /\ ~(data = word 0)
                   ==> live h' = FILTER (\(q,n). ~(q = data)) (live h))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if stuffer = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 112)),sk + 112)]
            else MAYCHANGE [memory :> bytes(stuffer,40);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 112)),sk + 112)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_STUFFER_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
