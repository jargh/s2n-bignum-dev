(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_free_without_wipe(b) in the image: for the struct s2n_blob at b (as   *)
(* in s2n_blob_init_spec.ml; data, size and allocated are its data pointer,  *)
(* size and allocated size, and g the byte whose bit 0 is its growable       *)
(* flag), it checks b with s2n_blob_validate (which reports S2N_ERR_NULL for *)
(* a NULL b; the result is then -1) and that s2n-tls is initialized (the     *)
(* byte data_initialized, which the precondition takes to be 1). Then:       *)
(*                                                                           *)
(*  - a growable blob with a non-NULL data pointer: the 24 bytes of b become *)
(*    0 and its memory is freed by the deallocation callback, called through *)
(*    the function pointer data_s2n_mem_free_cb, which the precondition      *)
(*    takes to be s2n_mem_free_no_mlock_impl (free through the PLT, which    *)
(*    returns 0, so the error path for a failed callback is not reached);    *)
(*    the result is 0;                                                       *)
(*  - a growable blob with a NULL data pointer, or a blob that is not        *)
(*    growable with data, size and allocated all 0: the 24 bytes of b become *)
(*    0 and the result is 0;                                                 *)
(*  - any other blob that is not growable: the error                         *)
(*    S2N_ERR_FREE_STATIC_BLOB is reported and the result is -1.             *)
(*                                                                           *)
(* It uses 32 bytes of stack for its frame, 16 more for s2n_blob_validate,   *)
(* and those of s2n_mem_free_no_mlock_impl and free below its frame.         *)
(*                                                                           *)
(* The allocator is as in s2n_mem_free_no_mlock_impl_spec.ml. The state h'   *)
(* after the call is free h data when a block is freed and h otherwise; the  *)
(* freed block must be a live block of h, the live blocks of h' are then     *)
(* those of h except the one at data, and the live blocks of h' keep their   *)
(* contents cont. The blob, the thread-local block and the stack are outside *)
(* the owned regions.                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mem_free_no_mlock_impl_spec.ml";;

let S2N_FREE_WITHOUT_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!b data size allocated g h cont h' pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     h' = (if ~(b = word 0) /\ bit 0 g /\ ~(data = word 0)
           then free h data else h) /\
     (~(b = word 0) /\ bit 0 g /\ ~(data = word 0)
      ==> ?n. MEM (data,n) (live h)) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 48)),sk + 48]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 48)),sk + 48))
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
     (~(b = word 0)
      ==> ALL (nonoverlapping (b,24)) regions /\
          ALL (nonoverlapping (b,24))
           [word pc,libs2n_size; word(pc + got_free),8;
            word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
            ea,el; tlsb,libs2n_tls_size;
            word_sub stackpointer (word(sk + 48)),sk + 48])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free_without_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\
               read (memory :> bytes64 b) s = data /\
               read (memory :> bytes32(word_add b (word 8))) s = size /\
               read (memory :> bytes32(word_add b (word 12))) s = allocated /\
               read (memory :> bytes8(word_add b (word 16))) s = g /\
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
               (if b = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if bit 0 g \/
                        data = word 0 /\ size = word 0 /\ allocated = word 0
                then
                  read X0 s = word 0 /\
                  read (memory :> bytes(b,24)) s = 0 /\
                  (bit 0 g /\ ~(data = word 0)
                   ==> live h' = FILTER (\(q,n). ~(q = data)) (live h))
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_FREE_STATIC_BLOB))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(b,24);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 48)),
                                      sk + 48)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_FREE_WITHOUT_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_FREE_WITHOUT_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
