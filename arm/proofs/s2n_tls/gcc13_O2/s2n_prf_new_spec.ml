(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_prf_new(conn) in the image, for a connection conn whose pointer v0 to *)
(* the PRF working space is at s2n_connection__prf_space (offset 1608): if   *)
(* v0 is not NULL the error S2N_ERR_SAFETY is reported and the result is     *)
(* -1. Otherwise a blob in the frame gets a block of 560 bytes (the size of  *)
(* struct s2n_prf_working_space, whose HMAC state p_hash is at 0 and the two *)
(* 64-byte digests at 432 and 496) from s2n_realloc, which s2n_blob_zero     *)
(* zeroes; if the allocation fails the error is S2N_ERR_ALLOC (from          *)
(* s2n_realloc) and the result -1. Otherwise the block p becomes the         *)
(* connection's PRF working space, the blob in the frame is cleared (so that *)
(* the final s2n_free of the blob frees nothing), s2n_hmac_new sets up the   *)
(* HMAC state with four new AWS-LC digest contexts (see                      *)
(* s2n_hmac_new_spec.ml; if it fails the result is -1 with S2N_ERR_NULL, and *)
(* the block stays in the connection), and s2n_hmac_init(p_hash,             *)
(* S2N_HMAC_NONE, NULL, 0) gives it the algorithm 0 and the empty key (see   *)
(* s2n_hmac_init_spec.ml; it cannot fail for that algorithm): the result is  *)
(* 0, the state is the HMAC of the empty key under the algorithm 0 with no   *)
(* message (s2n_hmac_state_gcc13_O2 of s2n_hmac_new_spec.ml), with four new  *)
(* contexts, its xor_pad zero and the two digests zero; the other contexts   *)
(* keep their relations and the other objects of AWS-LC are unchanged.       *)
(*                                                                           *)
(* A NULL conn is reported as S2N_ERR_NULL (result -1). The allocator is     *)
(* abstract, as in s2n_handshake_hashes_new_spec.ml (whose preconditions     *)
(* about the allocation callbacks and the byte initialized this statement    *)
(* has): with alloc h 560 = (p,h1), the allocator is in state h after the    *)
(* error reports and h1 after the allocation, whose live blocks are those of *)
(* h, and in front of them (p,560) if p is not NULL; the live blocks of h    *)
(* keep their contents cont. The connection's pointer field, the             *)
(* thread-local block, the stack and AWS-LC's region (ka,kl) are apart from  *)
(* the owned regions (the last a modelling assumption). The AWS-LC           *)
(* functions of the hash states have the contracts of crypto_contracts.ml as *)
(* hypotheses. The function uses 80 bytes of stack for its frame and, below  *)
(* it, the stack of s2n_hmac_init (sk + 208 bytes, the most of its callees), *)
(* with sk bytes for the allocator and AWS-LC.                               *)
(*                                                                           *)
(* The layout of struct s2n_prf_working_space, which offsets.ml does not     *)
(* have, is installed here (from gen_offsets.py with the structure added).   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_realloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_zero_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_init_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of struct s2n_prf_working_space.                               *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_prf_working_space_size",560;
  "s2n_prf_working_space__p_hash",0;
  "s2n_prf_working_space__digest0",432;
  "s2n_prf_working_space__digest1",496];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_prf_new"; "s2n_connection_size"; "s2n_connection__prf_space";
   "s2n_hmac_state_size"; "got_malloc"; "got_free"; "got_memset";
   "got_memmove"; "got_EVP_MD_CTX_new"; "got_EVP_DigestInit_ex";
   "got_EVP_MD_CTX_md"; "got_EVP_DigestUpdate"; "got_EVP_MD_CTX_size";
   "got_EVP_DigestFinal_ex"; "got_EVP_DigestFinalXOF";
   "got_EVP_MD_CTX_copy_ex"; "data_s2n_mem_malloc_cb";
   "data_s2n_mem_free_cb"; "data_initialized"; "data_s2n_evp_hash";
   "data_s2n_evp_mds"; "libs2n_data"; "libs2n_data_size"; "S2N_ERR_NULL";
   "S2N_ERR_SAFETY"; "S2N_ERR_ALLOC"];;

let () = assert
 (layout "s2n_connection_size" = 4280 &&
  layout "s2n_connection__prf_space" = 1608 &&
  layout "s2n_hmac_state_size" = 432);;

let S2N_PRF_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn v0 h cont p h1 mds (H:num->byte list->byte list) HL m pc
   returnaddress stackpointer regions align (heap_repr:H->armstate->bool)
   live alloc free fm ff sk tga msf mmf nwf dif mdf duf szf fnf xff cpf ka
   kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     alloc h s2n_prf_working_space_size = (p,h1) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 288)),sk + 288]
      regions /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 288)),sk + 288))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (word_add conn
                                (word s2n_connection__prf_space),8))
              regions /\
          ALL (nonoverlapping (word_add conn
                                (word s2n_connection__prf_space),8))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 288)),sk + 288;
            tlsb,libs2n_tls_size; ea,el; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_prf_new) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__prf_space))) s = v0) /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  heap_repr h s
                else if ~(v0 = word 0) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  heap_repr h s
                else if p = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALLOC /\
                  heap_repr h1 s /\ live h1 = live h /\
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__prf_space))) s = word 0
                else
                  read (memory :> bytes64(word_add conn
                         (word s2n_connection__prf_space))) s = p /\
                  heap_repr h1 s /\
                  live h1 = CONS (p,s2n_prf_working_space_size) (live h) /\
                  ((read X0 s = word 0 /\
                    ?ictx ikctx octx okctx m'.
                      read (memory :> bytes(ka,kl)) s = m' /\
                      s2n_hmac_state_gcc13_O2 pc mds mdr H m' p ictx ikctx
                        octx okctx 0 [] [] s /\
                      read (memory :> bytes(word_add p (word 240),128)) s =
                      0 /\
                      read (memory :> bytes(word_add p
                        (word s2n_prf_working_space__digest0),128)) s = 0 /\
                      (!a bs. ~mdr m ictx a bs) /\
                      (!a bs. ~mdr m ikctx a bs) /\
                      (!a bs. ~mdr m octx a bs) /\
                      (!a bs. ~mdr m okctx a bs) /\
                      s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx]
                        m') \/
                   (read X0 s = word 0xffffffff /\
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_NULL))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add conn
                                       (word s2n_connection__prf_space),8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(word_sub stackpointer (word(sk + 288)),
                                      sk + 288)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_PRF_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PRF_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
