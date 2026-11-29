(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_hashes_free(hashes) in the image, for the pointer p to a    *)
(* struct s2n_handshake_hashes at hp: if hp is NULL the error S2N_ERR_NULL   *)
(* is reported and the result is -1. If p is NULL, s2n_free_object(hp, 496)  *)
(* does nothing and the result is 0. Otherwise s2n_hash_free (see            *)
(* s2n_hash_free_spec.ml) frees the eight hash states of the block at p, in  *)
(* the order MD5, SHA-1, SHA-224, SHA-256, SHA-384, SHA-512, MD5_SHA1 and    *)
(* the workspace, with their AWS-LC contexts, and s2n_free_object(hp, 496)   *)
(* (see s2n_free_object_spec.ml) releases the block and sets the pointer at  *)
(* hp to NULL, with the result 0. The contexts other than the eight of the   *)
(* hashes keep their relations.                                              *)
(*                                                                           *)
(* The statement covers the handshake hashes that s2n_handshake_hashes_new   *)
(* makes, even if one of its calls failed after the block was set up: the    *)
(* eight states have their implementation and a context                      *)
(* (s2n_handshake_hashes_live_gcc13_O2 of s2n_handshake_hashes_new_spec.ml), *)
(* so that no s2n_hash_free fails (the code returns -1 at once if one does). *)
(* The block is the live block (p,496) of the allocator, which is as in      *)
(* s2n_free_object_spec.ml: the state after the call is h' (free h p if the  *)
(* block is released, otherwise h), and the live blocks of h' keep their     *)
(* contents cont. The statement assumes that s2n-tls is initialized (the     *)
(* byte at data_initialized is 1; otherwise s2n_free_object would report     *)
(* S2N_ERR_NOT_INITIALIZED after the states were freed). The pointer at hp,  *)
(* AWS-LC's region (ka,kl), the thread-local block and the stack are outside *)
(* the owned regions. The function uses 32 bytes of stack for its frame and, *)
(* below it, the stack of s2n_hash_free (sk + 64 bytes) or that of           *)
(* s2n_free_object (sk + 112).                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_object_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_hashes_free"; "s2n_hash_free"; "s2n_evp_hash_free";
   "s2n_free_object"; "data_s2n_evp_hash"; "s2n_hash__free";
   "got_EVP_MD_CTX_free"; "got_free"; "got_memset";
   "data_s2n_mem_free_cb"; "data_initialized";
   "s2n_mem_free_no_mlock_impl"; "s2n_handshake_hashes_size";
   "S2N_ERR_NULL"];;

let S2N_HANDSHAKE_HASHES_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!hp p ctx h cont h' m pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk
   tga msf fcf ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     h' = (if ~(hp = word 0) /\ ~(p = word 0) then free h p else h) /\
     (~(hp = word 0) /\ ~(p = word 0)
      ==> MEM (p,s2n_handshake_hashes_size) (live h)) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + got_free),8;
       word(pc + got_memset),8; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word(pc + data_s2n_mem_free_cb),8; word(pc + data_initialized),1;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 144)),sk + 144]
      regions /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 144)),sk + 144))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(hp = word 0)
      ==> ALL (nonoverlapping (hp,8)) regions /\
          ALL (nonoverlapping (hp,8))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; tlsb,libs2n_tls_size; ka,kl;
            word_sub stackpointer (word(sk + 144)),sk + 144] /\
          (~(p = word 0)
           ==> ALL (nonoverlapping (p,s2n_handshake_hashes_size))
                [word(pc + libs2n_data),libs2n_data_size] /\
               val p + s2n_handshake_hashes_size <= 2 EXP 64))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_hashes_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = hp /\
               (~(hp = word 0)
                ==> read (memory :> bytes64 hp) s = p /\
                    (~(p = word 0)
                     ==> s2n_handshake_hashes_live_gcc13_O2 pc mdr m p ctx
                           s)) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h'))
          (\s. read PC s = returnaddress /\
               heap_repr h' s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h') /\
               (if hp = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else if p = word 0 then
                  read X0 s = word 0 /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 hp) s = word 0 /\
                  live h' = FILTER (\(q,n). ~(q = p)) (live h) /\
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                         (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m'))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if hp = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 144)),sk + 144)]
            else if p = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word(sk + 144)),sk + 144)]
            else MAYCHANGE [memory :> bytes(hp,8);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 144)),sk + 144)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_HANDSHAKE_HASHES_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_HASHES_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
