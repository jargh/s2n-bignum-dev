(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_async_pkey_sign(conn, sig_alg, digest, on_complete) in the image, for *)
(* the struct s2n_connection at conn, the 32-bit s2n_signature_algorithm     *)
(* sig_alg, the struct s2n_hash_state at st (digest) and the callback        *)
(* on_complete, in the case without an asynchronous private key callback:    *)
(* the async_pkey_cb of the config of the connection (the pointer at         *)
(* s2n_connection__config) is NULL, which the precondition assumes, and so   *)
(* is verify_after_sign of the config (bit 13 of its first 32-bit word). The *)
(* function then signs synchronously: with the private key pkey of the       *)
(* certificate chain and key at s2n_connection__handshake_params__our_chain_ *)
(* and_key, it gets the size of the signatures of the key (s2n_pkey_size, at *)
(* most ksz k for the key k of its AWS-LC key epk), allocates a blob of that *)
(* size on the heap (s2n_alloc), signs the digest of the state into it       *)
(* (s2n_pkey_sign), passes it to on_complete(conn, &signature), and frees it *)
(* (s2n_free); the result is 0, or -1 if one of the steps fails (with the    *)
(* error of that step, which the statement does not specify), when the blob  *)
(* is freed too.                                                             *)
(*                                                                           *)
(* The statement takes on_complete to be s2n_tls13_write_signature (the      *)
(* callback of s2n_tls13_write_cert_verify_signature; other callers pass     *)
(* other callbacks), so that on success the signature sg, in an opaque       *)
(* vector with a length of two bytes, is at the write cursor wc of the       *)
(* stuffer handshake.io of the connection (see                               *)
(* s2n_tls13_write_signature_spec.ml) and the cursor and the high water mark *)
(* have advanced over it. With the abstract signing of                       *)
(* crypto_sign_contracts.ml, sg is SIGN v (H alg bs) rnd for some random     *)
(* choices rnd, with v the value of the pkey context of                      *)
(* s2n_pkey_evp_sign_spec.ml, and its length is at most ksz k. In every case *)
(* no key or pkey context of AWS-LC changes, the digest contexts other than  *)
(* ctx keep their relations (evp_sign_frame at NULL) and ctx is still a      *)
(* context; the allocator is in a state h' with the live blocks of its       *)
(* initial state h, which keep their contents cont.                          *)
(*                                                                           *)
(* The statement assumes that conn and st are not NULL (the function reports *)
(* S2N_ERR_NULL for them, and for a NULL on_complete; these paths are not    *)
(* covered), that the config, the private key and its AWS-LC key are not     *)
(* NULL, that the size and sign functions of the key are s2n_pkey_evp_size   *)
(* and s2n_pkey_evp_sign (s2n_pkey_evp_init sets them), the hypotheses of    *)
(* s2n_pkey_evp_sign_spec.ml about the state and the algorithm, those of     *)
(* s2n_tls13_write_signature_spec.ml about the stuffer (the signature fits   *)
(* or the stuffer is not growable), and that the allocator's state after the *)
(* allocation of ksz k bytes is alloc h (val(ksz k)) = (p,h1). The allocator *)
(* and AWS-LC's region are as in s2n_alloc_spec.ml and                       *)
(* s2n_pkey_evp_sign_spec.ml; the connection, the config, the key, the state *)
(* and the data of the stuffer are apart from the owned regions. The         *)
(* function uses 176 bytes of stack for its frame and sk + 224 below it.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_sign_contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_sign_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_write_signature_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;

install_layout ["s2n_cert_chain_and_key__private_key",8];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_async_pkey_sign"; "s2n_pkey_size"; "s2n_pkey_evp_size"; "s2n_alloc";
   "s2n_pkey_sign"; "s2n_pkey_evp_sign"; "s2n_tls13_write_signature";
   "s2n_free"; "s2n_connection__config"; "s2n_config__async_pkey_cb";
   "s2n_connection__handshake_params__our_chain_and_key";
   "s2n_cert_chain_and_key__private_key"; "s2n_pkey__size";
   "s2n_pkey__sign"; "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__io__high_water_mark"; "got_malloc";
   "got_free"; "got_memset"; "got_memmove"; "got_EVP_PKEY_size";
   "data_s2n_mem_malloc_cb"; "data_s2n_mem_free_cb"; "data_initialized";
   "s2n_mem_malloc_no_mlock_impl"; "s2n_mem_free_no_mlock_impl";
   "s2n_connection_size"];;

let S2N_ASYNC_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sig_alg st config cfw cak pkey epk k ctx alg bs fips mds
   (H:num->byte list->byte list) HL
   (SIGN:evp_sign_ctx->byte list->num->byte list) (dps:num->int32#int32) m
   h cont p h1 bdata bsize wc hwm fl pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free fm ff msf mmf
   tga psf cnf cff sif sgf smf spf slf mpf dsf mdf szf fnf xff sk ka kl
   (pkv:num->int64->num option) (ksz:num->int32)
   (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     evp_pkey_size_contract psf ea el ev sk ka kl pkv ksz /\
     evp_pkey_ctx_new_sign_contract cnf ea el ev sk ka kl pkv scv mdr ko
       dps /\
     evp_pkey_ctx_free_sign_contract cff ea el ev sk ka kl pkv scv mdr ko /\
     evp_pkey_sign_init_contract sif ea el ev sk ka kl pkv scv mdr ko /\
     evp_pkey_sign_contract sgf ea el ev sk ka kl pkv scv mdr ko SIGN /\
     evp_pkey_ctx_set_signature_md_contract smf ea el ev sk ka kl pkv scv mdr
       ko mds /\
     evp_pkey_ctx_set_rsa_padding_contract spf ea el ev sk ka kl pkv scv mdr
       ko /\
     evp_pkey_ctx_set_rsa_pss_saltlen_contract slf ea el ev sk ka kl pkv scv
       mdr ko /\
     evp_md_ctx_set_pkey_ctx_contract mpf ea el ev sk ka kl pkv scv mpc mdr
       ko /\
     evp_digestsignfinal_contract dsf ea el ev sk ka kl pkv scv mpc mdr ko H
       SIGN /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr
       (\m. pkv m,scv m,ko m) H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr
       (\m. pkv m,scv m,ko m) H HL /\
     alloc h (val(ksz k)) = (p,h1) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 400)),sk + 400]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 400)),sk + 400))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 400)),sk + 400] /\
     ~(st = word 0) /\
     ALL (nonoverlapping (st,56)) regions /\
     ALL (nonoverlapping (st,56))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 400)),sk + 400;
       conn,s2n_connection_size] /\
     ~(config = word 0) /\ ~bit 13 cfw /\
     ALL (nonoverlapping (config,376)) regions /\
     ALL (nonoverlapping (config,376))
      [tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 400)),sk + 400] /\
     nonoverlapping (cak,16)
       (word_sub stackpointer (word(sk + 400)),sk + 400) /\
     ~(pkey = word 0) /\ ~(epk = word 0) /\ pkv m epk = SOME k /\
     ALL (nonoverlapping (pkey,24)) regions /\
     ALL (nonoverlapping (pkey,24))
      [tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 400)),sk + 400] /\
     ~(alg = 0) /\ HL alg = EL alg s2n_hash_digest_sizes_gcc13_O2 /\
     (bit 0 fips /\ ~(val sig_alg = 226) ==> alg <= 7) /\
     val wc <= val bsize /\
     (val bsize < val wc + 2 + val(ksz k) ==> ~bit 1 fl) /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (bdata,val bsize)) regions /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 400)),sk + 400;
       conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_async_pkey_sign) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = sig_alg /\ read X2 s = st /\
               read X3 s = word(pc + s2n_tls13_write_signature) /\
               read (memory :> bytes64
                      (word_add conn (word s2n_connection__config))) s =
               config /\
               read (memory :> bytes32 config) s = cfw /\
               read (memory :> bytes64
                      (word_add config (word s2n_config__async_pkey_cb))) s =
               word 0 /\
               read (memory :> bytes64(word_add conn (word
                      s2n_connection__handshake_params__our_chain_and_key)))
                    s = cak /\
               read (memory :> bytes64(word_add cak
                      (word s2n_cert_chain_and_key__private_key))) s = pkey /\
               read (memory :> bytes64 pkey) s = epk /\
               read (memory :> bytes64(word_add pkey (word s2n_pkey__size)))
                    s = word(pc + s2n_pkey_evp_size) /\
               read (memory :> bytes64(word_add pkey (word s2n_pkey__sign)))
                    s = word(pc + s2n_pkey_evp_sign) /\
               s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg T bs s /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               wc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__high_water_mark)))
                    s = hwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__growable))) s =
               fl /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_size))) s =
               psf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new))) s =
               cnf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_sign_init))) s =
               sif /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_sign))) s =
               sgf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_CTX_set_signature_md))) s =
               smf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_CTX_set_rsa_padding))) s = spf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_CTX_set_rsa_pss_saltlen))) s =
               slf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_MD_CTX_set_pkey_ctx))) s = mpf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestSignFinal))) s =
               dsf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               ?m' h'.
                 read (memory :> bytes(ka,kl)) s = m' /\
                 evp_sign_frame pkv scv mdr ko m (word 0) ctx m' /\
                 mdr m' ctx 0 [] /\
                 heap_repr h' s /\ live h' = live h /\
                 ((read X0 s = word 0 /\
                   ?sg rnd.
                     sg = SIGN (s2n_pkey_evp_sign_ctx_gcc13_O2 dps k sig_alg
                                 alg) (H alg bs) rnd /\
                     LENGTH sg <= val(ksz k) /\
                     read (memory :> bytes32(word_add conn (word
                            s2n_connection__handshake__io__write_cursor)))
                          s = word(val wc + 2 + LENGTH sg) /\
                     read (memory :> bytes32(word_add conn (word
                            s2n_connection__handshake__io__high_water_mark)))
                          s = word(MAX (val hwm) (val wc + 2 + LENGTH sg)) /\
                     read (memory :> bytelist(word_add bdata (word(val wc)),
                                              2 + LENGTH sg)) s =
                     tls_vector 2 sg) \/
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 400)),
                                      sk + 400);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(word_add st (word 12),12);
                      memory :> bytes(word_add conn (word
                        s2n_connection__handshake__io__write_cursor),8);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_ASYNC_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_ASYNC_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
