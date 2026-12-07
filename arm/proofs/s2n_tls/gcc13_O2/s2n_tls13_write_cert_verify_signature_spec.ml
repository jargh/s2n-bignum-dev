(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_write_cert_verify_signature(conn, chosen_sig_scheme) in the     *)
(* image: the body of a CertificateVerify message (RFC 8446, 4.4.3), written *)
(* to the stuffer handshake.io of the struct s2n_connection at conn, for the *)
(* struct s2n_signature_scheme at scheme (its 16-bit iana_value iana, its    *)
(* 32-bit hash algorithm halg and signature algorithm sig_alg). If the       *)
(* certificate chain and key cak of the connection (at s2n_connection__      *)
(* handshake_params__our_chain_and_key) is NULL the error S2N_ERR_NULL is    *)
(* reported (a path the statement does not cover: it assumes cak is not      *)
(* NULL). Otherwise it writes iana (s2n_stuffer_write_uint16), makes a hash  *)
(* state in the frame (s2n_hash_new, s2n_hash_init with halg), prepares it   *)
(* for the private key pkey of cak (s2n_pkey_init_hash: for ML-DSA it        *)
(* absorbs the prefix mup halg k of the contract of s2n_mldsa_init_mu_hash), *)
(* makes the content to sign in a stuffer of the frame                       *)
(* (s2n_tls13_generate_unsigned_cert_verify_content, for the mode of the     *)
(* connection), absorbs it (s2n_hash_update), and signs the state with       *)
(* s2n_async_pkey_sign, with the callback s2n_tls13_write_signature, which   *)
(* writes the signature as an opaque vector with a length of two bytes after *)
(* iana; then it frees the stuffer and the hash state (s2n_stuffer_free and  *)
(* s2n_hash_free, whose results it ignores). The result is 0, or -1 if a     *)
(* step fails (with the error of the step, which the statement does not      *)
(* specify).                                                                 *)
(*                                                                           *)
(* So, on success, the 4 + LENGTH sg bytes at the write cursor wc of the     *)
(* stuffer are tls_certificate_verify (iana,sg) of common/tls13.ml (the      *)
(* CertificateVerify structure: algorithm, then signature), and the write    *)
(* cursor and the high water mark have advanced over them, where the         *)
(* signature sg is, with the abstract signing of crypto_sign_contracts.ml,   *)
(* SIGN v (H halg bs) rnd for some random choices rnd: v is the value of the *)
(* pkey context of s2n_pkey_evp_sign_spec.ml and bs the content of RFC 8446, *)
(* 4.4.3 (tls_certificate_verify_content of                                  *)
(* s2n_tls13_generate_unsigned_cert_verify_content_spec.ml, for the          *)
(* Transcript-Hash of the handshake messages ms with the hash algorithm ha   *)
(* of the PRF), after mup halg k for ML-DSA. The handshake hashes are        *)
(* unchanged except for the workspace. In every case no key or pkey context  *)
(* of AWS-LC changes, the digest contexts other than the workspace's keep    *)
(* their relations, and the allocator has the live blocks of its initial     *)
(* state h, with their contents cont.                                        *)
(*                                                                           *)
(* The statement has the hypotheses of the callees' statements: the          *)
(* contracts of AWS-LC (the digest group with the keys, the pkey contexts    *)
(* and the other objects as its other objects) and the allocator, the        *)
(* contract hypothesis of s2n_mldsa_init_mu_hash, assumed only when sig_alg  *)
(* is 226 (ML-DSA: val sig_alg = 226 ==> contract; see                       *)
(* s2n_pkey_init_hash_spec.ml), the contract hypotheses of                   *)
(* s2n_tls13_keys_from_conn and s2n_tls13_keys_free                          *)
(* (s2n_tls13_generate_unsigned_cert_verify_content_spec.ml), the states of  *)
(* the allocator after the two allocations (the content of 98 + HL ha bytes  *)
(* and the signature of ksz k bytes), and the conditions of                  *)
(* s2n_async_pkey_sign_spec.ml (the synchronous path), with room in the      *)
(* stuffer for iana and a signature of ksz k bytes with its length (the      *)
(* statement of s2n_async_pkey_sign does not say that the signature it       *)
(* writes fits, which the frees after it need). The objects that the         *)
(* function reads (the connection, its config, cak, the key, the scheme, the *)
(* handshake hashes) and the data of the stuffer are apart from the owned    *)
(* regions, AWS-LC's region and the stack, and the config, cak, the key and  *)
(* the scheme from the connection too (the function writes its stuffer       *)
(* before it reads them); the security parameters sec and the PRF field of   *)
(* the cipher suite cs, which s2n_tls13_keys_from_conn reads, are apart from *)
(* the connection, the data of the stuffer, AWS-LC's region and the          *)
(* thread-local block. The function uses 144 bytes of stack for its frame,   *)
(* and sk + 2832 below it.                                                   *)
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
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_init_hash_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_generate_unsigned_cert_verify_content_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_update_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_async_pkey_sign_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_free_spec.ml";;

install_layout [
  "s2n_signature_scheme__iana_value",0;
  "s2n_signature_scheme__hash_alg",16;
  "s2n_signature_scheme__sig_alg",20];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_write_cert_verify_signature"; "s2n_stuffer_write_uint16";
   "s2n_hash_new"; "s2n_hash_init"; "s2n_pkey_init_hash";
   "s2n_tls13_generate_unsigned_cert_verify_content"; "s2n_hash_update";
   "s2n_async_pkey_sign"; "s2n_tls13_write_signature"; "s2n_stuffer_free";
   "s2n_hash_free"; "s2n_connection__mode";
   "s2n_connection__handshake_params__our_chain_and_key";
   "s2n_cert_chain_and_key__private_key"; "s2n_hash__update";
   "s2n_hash__init"; "s2n_hash__reset"; "s2n_hash__copy";
   "s2n_hash__digest"; "s2n_hash__free"; "s2n_evp_hash_update";
   "s2n_evp_hash_init"; "s2n_evp_hash_reset"; "s2n_evp_hash_copy";
   "s2n_evp_hash_digest"; "s2n_evp_hash_free"; "got_EVP_MD_CTX_new";
   "got_EVP_DigestInit_ex"; "got_EVP_MD_CTX_reset"; "got_EVP_DigestUpdate";
   "got_EVP_MD_CTX_copy_ex"; "got_EVP_MD_CTX_free";
   "got_EVP_PKEY_get_raw_public_key"];;

let S2N_TLS13_WRITE_CERT_VERIFY_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn scheme iana halg sig_alg mode cak pkey epk k config cfw
   bdata bsize wc hwm fl hs sec cs prf ha ms ctx bss wa wr fips mds
   (H:num->byte list->byte list) HL
   (SIGN:evp_sign_ctx->byte list->num->byte list) (dps:num->int32#int32)
   (mup:num->num->byte list) m h cont p1 h1 p2 h2 pc returnaddress
   stackpointer regions align (heap_repr:H->armstate->bool) live alloc free
   fm ff msf mmf tga nwf dif rsf grf mdf duf szf fnf xff cpf fcf psf cnf cff
   sif sgf smf spf slf mpf dsf sk ka kl (pkv:num->int64->num option)
   (ksz:num->int32) (scv:num->int64->evp_sign_ctx option)
   (mpc:num->int64->int64) (mdr:num->int64->num->byte list->bool)
   (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr
       (\m. pkv m,scv m,ko m) /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr
       (\m. pkv m,scv m,ko m) mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr
       (\m. pkv m,scv m,ko m) /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr
       (\m. pkv m,scv m,ko m) H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr
       (\m. pkv m,scv m,ko m) H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr
       (\m. pkv m,scv m,ko m) /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr
       (\m. pkv m,scv m,ko m) /\
     (val sig_alg = 226
      ==> s2n_mldsa_init_mu_hash_contract_gcc13_O2 pc mds mup tga msf grf mdf
            duf szf fnf xff rsf dif sk ka kl pkv mdr (\m. pkv m,scv m,ko m)
            tlsb ea el ev) /\
     s2n_tls13_keys_from_conn_contract_gcc13_O2 pc conn sec cs prf ha tga nwf
       sk ka kl mdr (\m. pkv m,scv m,ko m) tlsb ea el ev /\
     s2n_tls13_keys_free_contract_gcc13_O2 pc tga fcf sk ka kl mdr
       (\m. pkv m,scv m,ko m) tlsb ea el ev /\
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
     alloc h (98 + HL ha) = (p1,h1) /\ alloc h1 (val(ksz k)) = (p2,h2) /\
     1 <= ha /\ ha <= 7 /\ HL ha = EL ha s2n_hash_digest_sizes_gcc13_O2 /\
     bss ha = tls_transcript (H ha) ms /\
     ~(val halg = 0) /\ val halg <= 8 /\
     HL(val halg) = EL (val halg) s2n_hash_digest_sizes_gcc13_O2 /\
     (bit 0 fips /\ ~(val sig_alg = 226) ==> val halg <= 7) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(hs = word 0) /\ val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
     ~(cak = word 0) /\ ~(pkey = word 0) /\ ~(epk = word 0) /\
     pkv m epk = SOME k /\ ~(config = word 0) /\ ~bit 13 cfw /\
     val wc <= val bsize /\
     val wc + 4 + val(ksz k) <= val bsize /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 2976)),sk + 2976]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 2976)),sk + 2976))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; sec,8;
       word_add cs (word s2n_cipher_suite__prf_alg),4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 2976)),sk + 2976] /\
     ALL (nonoverlapping (hs,s2n_handshake_hashes_size)) regions /\
     ALL (nonoverlapping (hs,s2n_handshake_hashes_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 2976)),sk + 2976;
       conn,s2n_connection_size] /\
     ALL (nonoverlapping (bdata,val bsize)) regions /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 2976)),sk + 2976;
       conn,s2n_connection_size; hs,s2n_handshake_hashes_size] /\
     ALL (\r. ALL (nonoverlapping r) regions /\
              ALL (nonoverlapping r)
               [tlsb,libs2n_tls_size; ka,kl;
                word_sub stackpointer (word(sk + 2976)),sk + 2976;
                bdata,val bsize; hs,s2n_handshake_hashes_size;
                conn,s2n_connection_size])
         [config,376; cak,16; pkey,24; scheme,24] /\
     ALL (\r. ALL (nonoverlapping r)
               [tlsb,libs2n_tls_size; ka,kl; bdata,val bsize;
                conn,s2n_connection_size])
         [sec,8; word_add cs (word s2n_cipher_suite__prf_alg),4]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_write_cert_verify_signature) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = scheme /\
               read (memory :> bytes16 scheme) s = iana /\
               read (memory :> bytes32(word_add scheme
                      (word s2n_signature_scheme__hash_alg))) s = halg /\
               read (memory :> bytes32(word_add scheme
                      (word s2n_signature_scheme__sig_alg))) s = sig_alg /\
               read (memory :> bytes32
                      (word_add conn (word s2n_connection__mode))) s = mode /\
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
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__hashes))) s = hs /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = prf /\
               s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__reset))) s =
               word(pc + s2n_evp_hash_reset) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_reset))) s =
               rsf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_get_raw_public_key))) s = grf /\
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
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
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
                 evp_sign_frame pkv scv mdr ko m (word 0) (ctx 0) m' /\
                 heap_repr h' s /\ live h' = live h /\
                 ((read X0 s = word 0 /\
                   ?sg rnd.
                     sg = SIGN (s2n_pkey_evp_sign_ctx_gcc13_O2 dps k sig_alg
                                 (val halg))
                               (H (val halg)
                                  (APPEND (if val sig_alg = 226
                                           then mup (val halg) k else [])
                                   (tls_certificate_verify_content
                                     (~(val mode = 1))
                                     (tls_transcript_hash (H ha) ms))))
                               rnd /\
                     LENGTH sg <= val(ksz k) /\
                     read (memory :> bytes32(word_add conn (word
                            s2n_connection__handshake__io__write_cursor)))
                          s = word(val wc + 4 + LENGTH sg) /\
                     read (memory :> bytes32(word_add conn (word
                            s2n_connection__handshake__io__high_water_mark)))
                          s = word(MAX (val hwm) (val wc + 4 + LENGTH sg)) /\
                     read (memory :> bytelist(word_add bdata (word(val wc)),
                                              4 + LENGTH sg)) s =
                     tls_certificate_verify (iana,sg) /\
                     s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx
                       (\a. if a = 0 then [] else bss a) ha F s) \/
                  read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 2976)),
                                      sk + 2976);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(word_add conn (word
                        s2n_connection__handshake__io__write_cursor),8);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add hs
                        (word s2n_handshake_hashes__hash_workspace),24)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_TLS13_WRITE_CERT_VERIFY_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_WRITE_CERT_VERIFY_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
