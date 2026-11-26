(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_mem_malloc_no_mlock_impl(ptr, requested, allocated) in the image, the *)
(* allocation callback of s2n-tls when memory is not locked (the callbacks   *)
(* are function pointers in the writable data; the loader sets them to the   *)
(* versions that lock memory, and s2n-tls installs these ones when it does   *)
(* not lock it): for a 32-bit unsigned requested, it calls malloc through    *)
(* the PLT with requested zero-extended, stores the result p at ptr and, if  *)
(* p is not NULL, stores requested at allocated (32 bits) and returns 0; if  *)
(* p is NULL, the error S2N_ERR_ALLOC is reported and the result is -1. It   *)
(* uses 48 bytes of stack for its frame, below which malloc may use sk more. *)
(*                                                                           *)
(* The allocator is abstract, as in utils/alloc_contract.ml: any allocator   *)
(* that satisfies allocator_model (owned regions, state h with               *)
(* heap_repr h s, live blocks live h, results and next states alloc h n and  *)
(* free h p) and whose malloc, at the address fm read from the GOT, meets    *)
(* malloc_contract. With alloc h (val requested) = (p,h'), the allocator is  *)
(* in state h' after the call, whose live blocks are those of h, with (p,    *)
(* val requested) in front if p is not NULL, and the live blocks of h keep   *)
(* their contents cont. Everything the function writes (ptr, allocated, the  *)
(* thread-local block for the error report and the stack) is outside the     *)
(* owned regions, and the frame includes the owned regions, which malloc     *)
(* may change outside the live blocks.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let S2N_MEM_MALLOC_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ptr requested allocated h cont p h' pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free fm sk
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     alloc h (val requested) = (p,h') /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + got_malloc),8;
       word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
       tlsb,libs2n_tls_size; word_sub stackpointer (word(sk + 48)),sk + 48;
       ptr,8; allocated,4]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 48)),sk + 48))
      [word pc,libs2n_size; word(pc + got_malloc),8;
       word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
       tlsb,libs2n_tls_size; ptr,8; allocated,4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + got_malloc),8;
       word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; ptr,8;
       allocated,4] /\
     ALL (nonoverlapping (ptr,8))
      [word pc,libs2n_size; word(pc + got_malloc),8;
       word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; allocated,4] /\
     ALL (nonoverlapping (allocated,4))
      [word pc,libs2n_size; word(pc + got_malloc),8;
       word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ptr /\ read W1 s = requested /\
               read X2 s = allocated /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\b. read (memory :> bytes b) s = cont b) (live h))
          (\s. read PC s = returnaddress /\
               read (memory :> bytes64 ptr) s = p /\
               heap_repr h' s /\
               ALL (\b. read (memory :> bytes b) s = cont b) (live h) /\
               (if p = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALLOC /\
                  live h' = live h
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32 allocated) s = requested /\
                  live h' = CONS (p,val requested) (live h)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(ptr,8); memory :> bytes(allocated,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 48)),
                                      sk + 48)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_MEM_MALLOC_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_MEM_MALLOC_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
