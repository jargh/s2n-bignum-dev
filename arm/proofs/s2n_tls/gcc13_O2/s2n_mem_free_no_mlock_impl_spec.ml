(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_mem_free_no_mlock_impl(ptr, size) in the image, the deallocation      *)
(* callback of s2n-tls when memory is not locked (see                        *)
(* s2n_mem_malloc_no_mlock_impl_spec.ml): it calls free(ptr) through the PLT *)
(* and returns 0. The size is not used. It uses 16 bytes of stack for its    *)
(* frame, below which free may use sk more.                                  *)
(*                                                                           *)
(* The allocator is abstract, as in utils/alloc_contract.ml, and its free,   *)
(* at the address ff read from the GOT, meets free_contract. For ptr NULL or *)
(* the address of a live block of the state h, the allocator is in state     *)
(* free h ptr after the call, whose live blocks are those of h except the    *)
(* one at ptr (by allocator_model), and these keep their contents cont. The  *)
(* stack is outside the owned regions, and the frame includes the owned      *)
(* regions, which free may change outside the live blocks.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;

let S2N_MEM_FREE_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!ptr h cont pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk
   ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     (ptr = word 0 \/ ?n. MEM (ptr,n) (live h)) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + got_free),8; ea,el;
       word_sub stackpointer (word(sk + 16)),sk + 16]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 16)),sk + 16))
      [word pc,libs2n_size; word(pc + got_free),8; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_mem_free_no_mlock_impl) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = ptr /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\b. read (memory :> bytes b) s = cont b)
                   (live(free h ptr)))
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               heap_repr (free h ptr) s /\
               live(free h ptr) = FILTER (\(q,n). ~(q = ptr)) (live h) /\
               ALL (\b. read (memory :> bytes b) s = cont b)
                   (live(free h ptr)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 16)),
                                      sk + 16)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_MEM_FREE_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_MEM_FREE_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
