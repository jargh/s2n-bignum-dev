(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_key_schedule_set_key(conn, secret_type, mode) with the private  *)
(* keys and the key exchange objects of AWS-LC kept. The statement of        *)
(* s2n_tls13_key_schedule_set_key_spec.ml (the hypotheses, the state, the    *)
(* frame, and the postcondition: see that file for what the function does)   *)
(* with two more ghosts, the decoders pkv and kv of the contents of AWS-LC's *)
(* region (ka,kl) for the private keys of the configuration and for the key  *)
(* exchange objects, the four ties of the antecedent that say that they are  *)
(* functions of the observation ko of the objects other than digest contexts *)
(* (which the digest functions keep) and of the observation ko' of the       *)
(* objects other than AEAD contexts (which the AEAD functions keep), and two *)
(* more conjuncts in the postcondition for a connection and crypto           *)
(* parameters that are not NULL: pkv m' = pkv m and kv m' = kv m. The keying *)
(* material is derived by calls of the digest functions, which keep ko, and  *)
(* the key is installed by a callback, which keeps ko': by the ties neither  *)
(* changes the private keys or the key exchange objects. The committed       *)
(* statement says nothing of them, and the key schedule of the server, whose *)
(* callers need that its calls keep both (the invariant of the drivers has   *)
(* parts that read pkv and kv), cannot have it from the theorem of this      *)
(* function: s2n_server_key_schedule_ws_spec.ml needs this statement. The    *)
(* committed statement follows from this one (the instance of pkv and kv at  *)
(* the functions with the value NONE makes the four ties true; see           *)
(* s2n_tls13_key_schedule_set_key_ws_proof.ml).                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_set_key_spec.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;

let S2N_TLS13_KEY_SCHEDULE_SET_KEY_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn ty md sec cs ra ciph prf kms est slot sv cmode fenc fdec calg actxc
   actxs fips mds (H:num->byte list->byte list) HL m pc returnaddress
   stackpointer tga nwf fcf dif mdf duf szf fnf xff cpf mmf msf agf5 agf6
   agf7 itf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
   (cipv:num->int64->C option) (ko':num->L) tlsb ea el ev
   (pkv:num->int64->num option) (kv:num->int64->kex_obj option).
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_tls13_secrets_get_contract_gcc13_O2 pc conn ty md slot tga tlsb ea
       el ev /\
     s2n_tls13_set_key_cb_contract_gcc13_O2 fenc calg (val kms) pc tga agf5
       agf6 agf7 itf sk ka kl aeadv blkv cipv ko' tlsb ea el ev /\
     s2n_tls13_set_key_cb_contract_gcc13_O2 fdec calg (val kms) pc tga agf5
       agf6 agf7 itf sk ka kl aeadv blkv cipv ko' tlsb ea el ev /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ko' m1 = ko' m2 ==> mdr m1 = mdr m2) /\
     (!m1 m2. ko m1 = ko m2 ==> pkv m1 = pkv m2) /\
     (!m1 m2. ko' m1 = ko' m2 ==> pkv m1 = pkv m2) /\
     (!m1 m2. ko m1 = ko m2 ==> kv m1 = kv m2) /\
     (!m1 m2. ko' m1 = ko' m2 ==> kv m1 = kv m2) /\
     (val prf = 4 \/ val prf = 5) /\
     HL(val prf) = EL (val prf) s2n_hash_digest_sizes_gcc13_O2 /\
     val ty <= val est /\ val md <= 1 /\ ~bit 0 fips /\
     ~(aeadv m (if val md = 1 then actxc else actxs) = NONE) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1856)),sk + 1856))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1856)),sk + 1856;
             tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
          (~(sec = word 0)
           ==> ALL (nonoverlapping (sec,s2n_crypto_parameters_size))
                 [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                  word_sub stackpointer (word(sk + 1856)),sk + 1856;
                  tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
                  conn,s2n_connection_size] /\
               (~(cs = word 0)
                ==> ALL (nonoverlapping (cs,s2n_cipher_suite_size))
                      [word_sub stackpointer (word(sk + 1856)),sk + 1856;
                       tlsb,libs2n_tls_size; ka,kl;
                       word_add conn (word s2n_connection__client),16;
                       word_add sec
                         (word s2n_crypto_parameters__client_implicit_iv),
                       48] /\
                    (~(ra = word 0)
                     ==> ALL (nonoverlapping (ra,s2n_record_algorithm_size))
                           [word_sub stackpointer (word(sk + 1856)),
                            sk + 1856; tlsb,libs2n_tls_size; ka,kl;
                            word_add conn (word s2n_connection__client),16;
                            word_add sec
                              (word s2n_crypto_parameters__client_implicit_iv),
                            48] /\
                         (~(ciph = word 0)
                          ==> ALL (nonoverlapping (ciph,s2n_cipher_size))
                                [word_sub stackpointer (word(sk + 1856)),
                                 sk + 1856; tlsb,libs2n_tls_size; ka,kl;
                                 word_add conn
                                   (word s2n_connection__client),16;
                                 word_add sec (word
                                   s2n_crypto_parameters__client_implicit_iv),
                                 48] /\
                              ALL (nonoverlapping
                                (slot,EL (val prf)
                                        s2n_hmac_digest_sizes_gcc13_O2))
                                [word_sub stackpointer (word(sk + 1856)),
                                 sk + 1856; tlsb,libs2n_tls_size;
                                 word_add conn
                                   (word s2n_connection__client),16;
                                 word_add sec (word
                                   s2n_crypto_parameters__client_implicit_iv),
                                 48])))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_key_schedule_set_key) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = ty /\ read W2 s = md /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = sec /\
                    read (memory :> bytes32(word_add conn
                       (word s2n_connection__secrets__extract_secret_type)))
                         s = est /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = cmode /\
                    (~(sec = word 0)
                     ==> read (memory :> bytes64(word_add sec
                           (word s2n_crypto_parameters__cipher_suite))) s =
                         cs /\
                         read (memory :> bytes64(word_add sec
                           (word(s2n_crypto_parameters__client_key + 8)))) s =
                         actxc /\
                         read (memory :> bytes64(word_add sec
                           (word(s2n_crypto_parameters__server_key + 8)))) s =
                         actxs /\
                         (~(cs = word 0)
                          ==> read (memory :> bytes64(word_add cs
                                     (word s2n_cipher_suite__record_alg))) s =
                              ra /\
                              read (memory :> bytes32(word_add cs
                                     (word s2n_cipher_suite__prf_alg))) s =
                              prf /\
                              (~(ra = word 0)
                               ==> read (memory :> bytes64(word_add ra
                                          (word s2n_record_algorithm__cipher)))
                                        s = ciph /\
                                   (~(ciph = word 0)
                                    ==> read (memory :> bytes8(word_add ciph
                                          (word
                                           s2n_cipher__key_material_size)))
                                             s = kms /\
                                        read (memory :> bytes64(word_add ciph
                                          (word
                                           s2n_cipher__set_decryption_key)))
                                             s = fdec /\
                                        read (memory :> bytes64(word_add ciph
                                          (word
                                           s2n_cipher__set_encryption_key)))
                                             s = fenc /\
                                        read (memory :> bytelist(slot,
                                          EL (val prf)
                                            s2n_hmac_digest_sizes_gcc13_O2))
                                             s = sv))))) /\
               read (memory :> bytes64
                      (word(pc + got_s2n_tls13_label_traffic_secret_key))) s =
               word(pc + data_s2n_tls13_label_traffic_secret_key) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_tls13_label_traffic_secret_key))) s =
               word(pc + data_s2n_tls13_label_traffic_secret_key_data) /\
               read (memory :> bytes32
                      (word(pc + data_s2n_tls13_label_traffic_secret_key +
                            8))) s = word 3 /\
               read (memory :> bytelist
                      (word(pc + data_s2n_tls13_label_traffic_secret_key_data),
                       3)) s = tls_ascii "key" /\
               read (memory :> bytes64
                      (word(pc + got_s2n_tls13_label_traffic_secret_iv))) s =
               word(pc + data_s2n_tls13_label_traffic_secret_iv) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_tls13_label_traffic_secret_iv))) s =
               word(pc + data_s2n_tls13_label_traffic_secret_iv_data) /\
               read (memory :> bytes32
                      (word(pc + data_s2n_tls13_label_traffic_secret_iv +
                            8))) s = word 2 /\
               read (memory :> bytelist
                      (word(pc + data_s2n_tls13_label_traffic_secret_iv_data),
                       2)) s = tls_ascii "iv" /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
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
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_aead_aes_128_gcm_tls13))) s = agf5 /\
               read (memory :> bytes64
                      (word(pc + got_EVP_aead_aes_256_gcm_tls13))) s = agf6 /\
               read (memory :> bytes64
                      (word(pc + got_EVP_aead_chacha20_poly1305))) s = agf7 /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_init))) s =
               itf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ sec = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read (memory :> bytes64(word_add conn
                         (word(if val md = 1 then s2n_connection__client
                               else s2n_connection__server)))) s = sec /\
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        (!q a bs. ~(q = word 0) /\ mdr m q a bs
                                  ==> mdr m' q a bs) /\
                        (!p. ~(p = (if val md = 1 then actxc else actxs))
                             ==> aeadv m' p = aeadv m p) /\
                        blkv m' = blkv m /\ cipv m' = cipv m /\
                        pkv m' = pkv m /\ kv m' = kv m /\
                        (read X0 s = word 0 /\
                         aeadv m' (if val md = 1 then actxc else actxs) =
                         SOME(calg,
                              tls_hkdf_expand_label
                               (s2n_hmac_hash_gcc13_O2 H (val prf))
                               (s2n_hmac_block_gcc13_O2 (val prf))
                               (EL (val prf) s2n_hmac_digest_sizes_gcc13_O2)
                               sv (tls_ascii "key") [] (val kms)) /\
                         read (memory :> bytelist
                           ((if val md = 1
                             then word_add sec (word
                               s2n_crypto_parameters__client_implicit_iv)
                             else word_add sec (word
                               s2n_crypto_parameters__server_implicit_iv)),
                            12)) s =
                         tls_hkdf_expand_label
                           (s2n_hmac_hash_gcc13_O2 H (val prf))
                           (s2n_hmac_block_gcc13_O2 (val prf))
                           (EL (val prf) s2n_hmac_digest_sizes_gcc13_O2)
                           sv (tls_ascii "iv") [] 12 /\
                         read (memory :> bytes64
                           (if val md = 1
                            then word_add sec (word
                              s2n_crypto_parameters__client_sequence_number)
                            else word_add sec (word
                              s2n_crypto_parameters__server_sequence_number)))
                           s = word 0 \/
                         read X0 s = word 0xffffffff))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1856)),
                                      sk + 1856)] ,,
           (if conn = word 0 \/ sec = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if val md = 1
            then MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__client),8);
                            memory :> bytes(word_add sec
                              (word s2n_crypto_parameters__client_implicit_iv),
                              12);
                            memory :> bytes(word_add sec (word
                              s2n_crypto_parameters__client_sequence_number),
                              8);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__server),8);
                            memory :> bytes(word_add sec
                              (word s2n_crypto_parameters__server_implicit_iv),
                              12);
                            memory :> bytes(word_add sec (word
                              s2n_crypto_parameters__server_sequence_number),
                              8);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_TLS13_KEY_SCHEDULE_SET_KEY_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_KEY_SCHEDULE_SET_KEY_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees
      S2N_TLS13_KEY_SCHEDULE_SET_KEY_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> [] then failwith "S2N_TLS13_KEY_SCHEDULE_SET_KEY_WS: free variables";;
