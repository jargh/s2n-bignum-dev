(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_array_free(array) in the image: for a NULL array the error            *)
(* S2N_ERR_NULL is reported and the result is -1. Otherwise the memory blob  *)
(* of the struct s2n_array at array (its 24 bytes v at s2n_array__mem,       *)
(* offset 0) is released with s2n_free (its block zeroed and freed, if it    *)
(* has one, and the blob's 24 bytes zeroed), and then the struct itself      *)
(* with s2n_free_object(&array, 32) (its 32 bytes zeroed and its block       *)
(* freed); the result is 0 (-1 if one of them fails, which the statement     *)
(* excludes).                                                                *)
(*                                                                           *)
(* The statement covers the arrays that s2n-tls's allocation functions make: *)
(* the struct is the live block (array,32) of the allocator, its blob is one *)
(* that s2n_free releases without failing (s2n_blob_freeable of              *)
(* s2n_kem_free_spec.ml: empty, or a growable blob whose memory is a live    *)
(* block, with the size at most the allocated size), whose block is not the  *)
(* struct's, and s2n-tls is initialized (the byte at data_initialized is 1). *)
(* The allocator ends in the state h' (both blocks freed), and its live      *)
(* blocks (those of h but the two) keep their contents cont. The function    *)
(* uses 32 bytes of stack for its frame and, below it, the stack of s2n_free *)
(* (sk + 80 bytes) or of s2n_free_object (sk + 112 bytes), which must not    *)
(* contain the address 0 (s2n_free_object's callees test the address of      *)
(* their blob). Since the blob lies in a live block, its release by s2n_free *)
(* is verified again in the proof (as in                                     *)
(* s2n_psk_parameters_wipe_secrets_proof.ml).                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_object_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_zero_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mem_free_no_mlock_impl_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_enlarge_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_array_free"; "s2n_free"; "s2n_free_object"; "s2n_array_size";
   "s2n_array__mem"; "got_free"; "got_memset"; "data_s2n_mem_free_cb";
   "data_initialized"; "libs2n_data"; "libs2n_data_size"; "S2N_ERR_NULL"];;

let () = assert (layout "s2n_array_size" = 32 &&
                 layout "s2n_array__mem" = 0);;

let S2N_ARRAY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!array v h cont h' pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     h' = (if array = word 0 then h
           else if s2n_blobv_data v = word 0 then free h array
           else free (free h (s2n_blobv_data v)) array) /\
     (~(array = word 0)
      ==> MEM (array,s2n_array_size) (live h) /\
          s2n_blob_freeable (live h) v /\ ~(s2n_blobv_data v = array)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 144)),sk + 144]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 144)),sk + 144))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_array_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = array /\
               (~(array = word 0)
                ==> read (memory :> bytes(word_add array (word s2n_array__mem),
                                          24)) s = v) /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (if array = word 0 then live h
                    else FILTER (\(q,n). ~(q = array) /\
                                         ~(q = s2n_blobv_data v))
                                (live h)))
          (\s. read PC s = returnaddress /\
               heap_repr h' s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (if array = word 0 then live h
                    else FILTER (\(q,n). ~(q = array) /\
                                         ~(q = s2n_blobv_data v))
                                (live h)) /\
               (if array = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  live h' =
                  FILTER (\(q,n). ~(q = array) /\ ~(q = s2n_blobv_data v))
                         (live h)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 144)),
                                      sk + 144)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_ARRAY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_ARRAY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
