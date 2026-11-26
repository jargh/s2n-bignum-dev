(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_free(b) in the image: for the struct s2n_blob at b (as in             *)
(* s2n_free_without_wipe_spec.ml, with data, size, allocated and the byte g  *)
(* of its growable flag), it zeroes the blob's memory with s2n_blob_zero,    *)
(* then frees it with s2n_free_without_wipe, and returns the result of       *)
(* s2n_blob_zero, or -1 if s2n_free_without_wipe fails.                      *)
(*                                                                           *)
(* The statement assumes that b is not NULL (its callers check this), and    *)
(* covers the blobs that s2n-tls's allocation functions make: with a NULL    *)
(* data pointer, the size and the allocated size are 0 (a blob that owns no  *)
(* memory), and otherwise the blob is growable, its memory is the live block *)
(* (data,allocated) of the allocator and the size is at most the allocated   *)
(* size. The result is then 0, the 24 bytes of b become 0 and, if data is    *)
(* not NULL, the allocated bytes are zeroed (by memset through the PLT) and  *)
(* the block is freed. It uses 32 bytes of stack for its frame and, below    *)
(* it, the stack of s2n_blob_zero and of s2n_free_without_wipe (48 bytes,    *)
(* and below those the window of free).                                      *)
(*                                                                           *)
(* The allocator is as in s2n_free_without_wipe_spec.ml: the state after the *)
(* call is h' (free h data if a block is freed, otherwise h), and the live   *)
(* blocks of h' keep their contents cont.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_zero_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_without_wipe_spec.ml";;

let S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!b data size allocated g h cont h' pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk
   tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ~(b = word 0) /\
     h' = (if data = word 0 then h else free h data) /\
     (data = word 0 ==> size = word 0 /\ allocated = word 0) /\
     (~(data = word 0)
      ==> bit 0 g /\ MEM (data,val allocated) (live h) /\
          val size <= val allocated) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 80)),sk + 80]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 80)),sk + 80))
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
     ALL (nonoverlapping (b,24)) regions /\
     ALL (nonoverlapping (b,24))
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 80)),sk + 80]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\
               read (memory :> bytes64 b) s = data /\
               read (memory :> bytes32(word_add b (word 8))) s = size /\
               read (memory :> bytes32(word_add b (word 12))) s = allocated /\
               read (memory :> bytes8(word_add b (word 16))) s = g /\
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
               read X0 s = word 0 /\
               read (memory :> bytes(b,24)) s = 0 /\
               (~(data = word 0)
                ==> live h' = FILTER (\(q,n). ~(q = data)) (live h)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(b,24);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 80)),
                                      sk + 80)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
