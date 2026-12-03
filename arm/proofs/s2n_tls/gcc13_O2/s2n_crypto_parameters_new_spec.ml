(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_crypto_parameters_new(new_params) in the image, for the pointer v0 at *)
(* new_params: if new_params is NULL the error S2N_ERR_NULL is reported, and *)
(* if v0 is not NULL the error S2N_ERR_SAFETY; the result is then -1.        *)
(* Otherwise a blob in the frame gets a block of 952 bytes (the size of      *)
(* struct s2n_crypto_parameters; see s2n_crypto_parameters_wipe_spec.ml)     *)
(* from s2n_alloc, which s2n_blob_zero zeroes; if the allocation fails the   *)
(* error is S2N_ERR_ALLOC and the result -1. Otherwise the block p becomes a *)
(* local pointer (the blob in the frame is cleared, so that the final        *)
(* s2n_free of the blob frees nothing), and s2n_hmac_new sets up the two     *)
(* HMAC states (with the statement S2N_TLS13_KEYS_HMAC_NEW_GCC13_O2 of       *)
(* s2n_tls13_keys_init_spec.ml, which says what the hash states of a zeroed  *)
(* HMAC state hold on every outcome), s2n_session_key_alloc the two session  *)
(* keys (see s2n_session_key_alloc_spec.ml) and s2n_crypto_parameters_wipe   *)
(* resets the struct (see its spec file; with the cipher suite NULL it calls *)
(* no destroy_key, and it cannot fail): the result is 0 and p becomes the    *)
(* pointer at new_params, with the cipher suite s2n_null_cipher_suite, two   *)
(* keys whose cipher and AEAD contexts are new (the AEAD context in a new    *)
(* block of OPENSSL_malloc of 584 bytes; the statement does not fix its      *)
(* value), the two HMAC states the HMACs of the empty key under the          *)
(* algorithm 0 with no message, with eight new digest contexts, their        *)
(* xor_pads zero and the implicit IVs and sequence numbers zero.             *)
(*                                                                           *)
(* If one of the calls fails (AWS-LC returns no context, or OPENSSL_malloc   *)
(* fails) the result is -1 and s2n_crypto_parameters_free is called on the   *)
(* local pointer: it frees what was set up when the HMAC states are          *)
(* complete, and otherwise stops at the first hash state with no             *)
(* implementation (the statement S2N_TLS13_KEYS_HMAC_FREE_GCC13_O2 of        *)
(* s2n_tls13_keys_free_spec.ml), so that the block of the struct stays       *)
(* allocated (the allocator ends in the state h1 of the allocation, with the *)
(* block, or in free h1 p, without it); the pointer at new_params stays      *)
(* NULL, the relations of the existing digest contexts are kept and the AEAD *)
(* and cipher objects of AWS-LC away from the address 0 are as before (the   *)
(* contexts of a key that was set up are freed again). On both outcomes the  *)
(* relations are those at contexts other than NULL (the frames of            *)
(* EVP_MD_CTX_new keep only those).                                          *)
(*                                                                           *)
(* The allocator is abstract, as in s2n_alloc_spec.ml: with alloc h 952 =    *)
(* (p,h1), the allocator is in state h after the error reports, and h1 after *)
(* the allocation, whose live blocks are those of h, and in front of them    *)
(* (p,952) if p is not NULL; the live blocks of h keep their contents cont.  *)
(* The objects of AWS-LC are described both by the digest decoders (mdr, ko) *)
(* and by the AEAD decoders (aeadv, blkv, cipv, ko'), tied together as in    *)
(* s2n_tls13_key_schedule_set_key_spec.ml; the contracts of the AWS-LC       *)
(* functions that the callees call are hypotheses. The pointer at            *)
(* new_params, the thread-local block, the stack and AWS-LC's region (ka,kl) *)
(* are apart from the owned regions (the last a modelling assumption), and   *)
(* the stack is apart from the address 0. The function uses 64 bytes of      *)
(* stack for its frame and, below it, the stack of its callees (sk + 1168    *)
(* bytes for s2n_crypto_parameters_wipe, the most of them).                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_zero_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_session_key_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_crypto_parameters_new"; "s2n_alloc"; "s2n_blob_zero"; "s2n_free";
   "s2n_hmac_new"; "s2n_session_key_alloc"; "s2n_crypto_parameters_wipe";
   "s2n_crypto_parameters_free"; "s2n_crypto_parameters_size"; "got_malloc";
   "got_free"; "got_memset"; "got_memmove"; "got_memcpy";
   "got_EVP_MD_CTX_new"; "got_EVP_MD_CTX_free"; "got_EVP_DigestInit_ex";
   "got_EVP_MD_CTX_md"; "got_EVP_DigestUpdate"; "got_EVP_MD_CTX_size";
   "got_EVP_DigestFinal_ex"; "got_EVP_DigestFinalXOF";
   "got_EVP_MD_CTX_copy_ex"; "got_EVP_CIPHER_CTX_new"; "got_OPENSSL_malloc";
   "got_EVP_AEAD_CTX_zero"; "got_EVP_CIPHER_CTX_free";
   "got_EVP_AEAD_CTX_free"; "got_s2n_null_cipher_suite";
   "data_s2n_null_cipher_suite"; "data_s2n_mem_malloc_cb";
   "data_s2n_mem_free_cb"; "data_initialized"; "data_s2n_evp_hash";
   "data_s2n_evp_mds"; "libs2n_data"; "libs2n_data_size"; "S2N_ERR_NULL";
   "S2N_ERR_SAFETY"; "S2N_ERR_ALLOC"];;

let S2N_CRYPTO_PARAMETERS_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!new_params v0 h cont p h1 mds (H:num->byte list->byte list) HL m pc
   returnaddress stackpointer regions align (heap_repr:H->armstate->bool)
   live alloc free fm ff sk tga msf mmf mcf nwf fcf dif mdf duf szf fnf xff
   cpf cnf mlf zf cff aff ka kl (mdr:num->int64->num->byte list->bool)
   (ko:num->K) (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko':num->L)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     memcpy_contract mcf ea el ev /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     evp_cipher_ctx_new_contract cnf ea el ev sk ka kl aeadv blkv cipv ko' /\
     openssl_malloc_contract mlf ea el ev sk ka kl aeadv blkv cipv ko' /\
     evp_aead_ctx_zero_contract zf ea el ev sk ka kl aeadv blkv cipv ko' /\
     evp_cipher_ctx_free_contract cff ea el ev sk ka kl aeadv blkv cipv ko' /\
     evp_aead_ctx_free_contract aff ea el ev sk ka kl aeadv blkv cipv ko' /\
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ko' m1 = ko' m2 ==> mdr m1 = mdr m2) /\
     alloc h s2n_crypto_parameters_size = (p,h1) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 1232)),sk + 1232]
      regions /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1232)),sk + 1232))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(new_params = word 0)
      ==> ALL (nonoverlapping (new_params,8)) regions /\
          ALL (nonoverlapping (new_params,8))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 1232)),sk + 1232;
            tlsb,libs2n_tls_size; ea,el; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_crypto_parameters_new) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = new_params /\
               (~(new_params = word 0)
                ==> read (memory :> bytes64 new_params) s = v0) /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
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
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_new))) s =
               cnf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_malloc))) s =
               mlf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_zero))) s =
               zf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_free))) s =
               aff /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher_suite)))
                    s = word(pc + data_s2n_null_cipher_suite) /\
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
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (if new_params = word 0 then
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
                  read (memory :> bytes64 new_params) s = word 0
                else
                  live h1 = CONS (p,s2n_crypto_parameters_size) (live h) /\
                  ((read X0 s = word 0 /\
                    read (memory :> bytes64 new_params) s = p /\
                    heap_repr h1 s /\
                    read (memory :> bytes64 p) s =
                    word(pc + data_s2n_null_cipher_suite) /\
                    read (memory :> bytes(word_add p (word 280),128)) s =
                    0 /\
                    read (memory :> bytes(word_add p (word 712),128)) s =
                    0 /\
                    read (memory :> bytes(word_add p (word 904),48)) s =
                    0 /\
                    ?cc1 ac1 cc2 ac2 ictx1 ikctx1 octx1 okctx1 ictx2 ikctx2
                     octx2 okctx2 m'.
                      read (memory :> bytes64(word_add p (word 8))) s =
                      cc1 /\
                      read (memory :> bytes64(word_add p (word 16))) s =
                      ac1 /\
                      read (memory :> bytes64(word_add p (word 24))) s =
                      cc2 /\
                      read (memory :> bytes64(word_add p (word 32))) s =
                      ac2 /\
                      read (memory :> bytes(ka,kl)) s = m' /\
                      s2n_hmac_state_gcc13_O2 pc mds mdr H m'
                        (word_add p (word 40)) ictx1 ikctx1 octx1 okctx1
                        0 [] [] s /\
                      s2n_hmac_state_gcc13_O2 pc mds mdr H m'
                        (word_add p (word 472)) ictx2 ikctx2 octx2 okctx2
                        0 [] [] s /\
                      ALL (\c. !a bs. ~mdr m c a bs)
                          [ictx1; ikctx1; octx1; okctx1;
                           ictx2; ikctx2; octx2; okctx2] /\
                      PAIRWISE (\x y. ~(x = y))
                       [ictx1; ikctx1; octx1; okctx1;
                        ictx2; ikctx2; octx2; okctx2] /\
                      (!q a bs. ~(q = word 0) /\ mdr m q a bs
                                ==> mdr m' q a bs) /\
                      ~(cc1 = word 0) /\ ~(ac1 = word 0) /\
                      ~(cc2 = word 0) /\ ~(ac2 = word 0) /\
                      ~(cc1 = cc2) /\ ~(ac1 = ac2) /\
                      cipv m cc1 = NONE /\ ~(cipv m' cc1 = NONE) /\
                      cipv m cc2 = NONE /\ ~(cipv m' cc2 = NONE) /\
                      blkv m ac1 = NONE /\ blkv m' ac1 = SOME 584 /\
                      blkv m ac2 = NONE /\ blkv m' ac2 = SOME 584 /\
                      ~(aeadv m' ac1 = NONE) /\
                      ~(aeadv m' ac2 = NONE) /\
                      (!x. ~(x = ac1) /\ ~(x = ac2)
                           ==> aeadv m' x = aeadv m x /\
                               blkv m' x = blkv m x) /\
                      (!x. ~(x = cc1) /\ ~(x = cc2)
                           ==> cipv m' x = cipv m x)) \/
                   (read X0 s = word 0xffffffff /\
                    read (memory :> bytes64 new_params) s = word 0 /\
                    (heap_repr h1 s \/ heap_repr (free h1 p) s) /\
                    ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                         (!q a bs. ~(q = word 0) /\ mdr m q a bs
                                   ==> mdr m' q a bs) /\
                         (!x. ~(x = word 0)
                              ==> blkv m' x = blkv m x /\
                                  cipv m' x = cipv m x) /\
                         (!x. ~(x = word 0) /\ ~(blkv m x = NONE)
                              ==> aeadv m' x = aeadv m x)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(new_params,8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(word_sub stackpointer (word(sk + 1232)),
                                      sk + 1232)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_CRYPTO_PARAMETERS_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CRYPTO_PARAMETERS_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
