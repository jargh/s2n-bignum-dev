(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_key_schedule(conn) in the image switches the record keys of    *)
(* the struct s2n_connection at conn as the server side of a TLS 1.3         *)
(* handshake does at its current message:                                    *)
(*                                                                           *)
(*  - if conn is NULL, the error S2N_ERR_NULL is reported and the result is  *)
(*    -1;                                                                    *)
(*  - otherwise, with md the 32-bit mode at s2n_connection__mode (0 for the  *)
(*    server and 1 for the client, which the statement assumes it is) and    *)
(*    the peer mode 1 - md (computed as (md + 1) AND 1), the message type of *)
(*    the current message, as s2n_conn_get_current_message_type(conn)        *)
(*    computes it (see its spec file), selects the calls                     *)
(*    s2n_tls13_key_schedule_set_key(conn, ty, mode) (see its spec file),    *)
(*    for the secret types ty 1 (early), 2 (handshake) and 3 (master), which *)
(*    have no names in offsets.ml:                                           *)
(*      SERVER_HELLO: (2, md);                                               *)
(*      SERVER_FINISHED: (3, md), then, if it returned 0, (1, peer) if the   *)
(*        handshake has early data (s2n_handshake_type_check_tls13_flag      *)
(*        with WITH_EARLY_DATA, see its spec file) and (2, peer) otherwise;  *)
(*      END_OF_EARLY_DATA: (2, peer);                                        *)
(*      CLIENT_FINISHED: (3, peer);                                          *)
(*    no call for the other message types. The result is -1 as soon as a     *)
(*    call returns nonzero (in w0), and 0 otherwise.                         *)
(*                                                                           *)
(* The pairs (ty, mode) of the calls, in order, are the list                 *)
(* s2n_server_key_schedule_keys_gcc13_O2 below (keys in the statement). For  *)
(* a nonempty keys the statement has the hypotheses of                       *)
(* s2n_tls13_key_schedule_set_key (the contracts of the callbacks of the     *)
(* cipher, of AWS-LC's digest functions, of memmove and memset, and the ties *)
(* of the two views of AWS-LC's objects), with the contract of               *)
(* s2n_tls13_secrets_get, the bound ty <= est of the extracted secrets and   *)
(* an AEAD context with no algorithm for each pair, the secret of the pair   *)
(* (ty, d) being at slot ty d (hl bytes, hl the length of the digests of the *)
(* PRF prf of the cipher suite) with the contents secret ty d. It assumes    *)
(* that the crypto parameters sec of the connection, their cipher suite cs,  *)
(* its record algorithm ra and cipher ciph are not NULL, that the AEAD       *)
(* contexts actxc and actxs of the session keys of the client and the server *)
(* are different, and that the secrets are apart from what the calls write.  *)
(* (The AEAD context of each pair must have no algorithm, as the theorem of  *)
(* s2n_tls13_key_schedule_set_key requires through the contract of           *)
(* EVP_AEAD_CTX_init; in a handshake of the server the first call of         *)
(* SERVER_FINISHED and the calls of END_OF_EARLY_DATA and CLIENT_FINISHED    *)
(* replace a key that an earlier call installed, which these contracts do    *)
(* not cover yet.)                                                           *)
(*                                                                           *)
(* Then, outside FIPS mode: for a nonempty keys the relations of the digest  *)
(* contexts are kept and the AEAD objects other than the contexts of the     *)
(* modes of keys are unchanged; on success (0) the AEAD context of each pair *)
(* (ty, d) of keys holds calg and the key                                    *)
(* tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H prf)                      *)
(* (s2n_hmac_block_gcc13_O2 prf) hl (secret ty d) (tls_ascii "key") [] kms,  *)
(* and for the last pair the record protection of d is sec, the 12 bytes of  *)
(* the implicit IV of d are those with the label "iv" and the length 12, and *)
(* the sequence number of d is 0. (The frame of the theorem of               *)
(* s2n_tls13_key_schedule_set_key covers the record pointers, the IVs and    *)
(* the sequence numbers of both modes, so after the two calls of             *)
(* SERVER_FINISHED those of the first one are not stated.)                   *)
(*                                                                           *)
(* The frame is conditional: for a NULL conn the 32 bytes of the frame of    *)
(* the function and the thread-local block are written, for an empty keys    *)
(* only the frame, and otherwise the frame and the stack below it (1856 + sk *)
(* bytes for s2n_tls13_key_schedule_set_key), the 16 bytes of the record     *)
(* pointers s2n_connection__client and __server of conn, the 48 bytes of the *)
(* IVs and sequence numbers of sec, (ka,kl) and the thread-local block.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_get_current_message_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_check_tls13_flag_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_set_key_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_key_schedule"; "s2n_conn_get_current_message_type";
   "s2n_handshake_type_check_tls13_flag"; "s2n_tls13_key_schedule_set_key";
   "s2n_connection__mode"; "s2n_connection__secure";
   "s2n_connection__secrets__extract_secret_type";
   "s2n_connection__client"; "s2n_connection__server";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_crypto_parameters__client_implicit_iv";
   "s2n_crypto_parameters__server_implicit_iv";
   "s2n_crypto_parameters__client_sequence_number";
   "s2n_crypto_parameters__server_sequence_number";
   "s2n_connection_size"; "s2n_crypto_parameters_size";
   "s2n_cipher_suite_size"; "s2n_record_algorithm_size"; "s2n_cipher_size";
   "data_tls13_handshakes"; "data_handshakes"; "SERVER_HELLO";
   "SERVER_FINISHED"; "END_OF_EARLY_DATA"; "CLIENT_FINISHED";
   "WITH_EARLY_DATA"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The pairs (secret type, mode) of the calls of                             *)
(* s2n_tls13_key_schedule_set_key for the message type mt, whether the       *)
(* handshake has early data (early) and the mode md: the secret types 1      *)
(* (early), 2 (handshake) and 3 (master), the peer mode 1 - md.              *)
(* ------------------------------------------------------------------------- *)

let s2n_server_key_schedule_keys_gcc13_O2 = new_definition
 `s2n_server_key_schedule_keys_gcc13_O2 (mt:num) (early:bool) (md:int32) =
    if mt = SERVER_HELLO then [word 2:int32,md]
    else if mt = SERVER_FINISHED
    then [word 3,md; (if early then word 1 else word 2),word(1 - val md)]
    else if mt = END_OF_EARLY_DATA then [word 2,word(1 - val md)]
    else if mt = CLIENT_FINISHED then [word 3,word(1 - val md)]
    else []`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_KEY_SCHEDULE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn md sm htype mn hs12 actual cv sv keys sec cs ra ciph prf kms est
   fenc fdec calg actxc actxs fips mds (H:num->byte list->byte list) HL m
   (slot:int32->int32->int64) (secret:int32->int32->byte list) pc
   returnaddress stackpointer tga nwf fcf dif mdf duf szf fnf xff cpf mmf
   msf agf5 agf6 agf7 itf sk ka kl (mdr:num->int64->num->byte list->bool)
   (ko:num->K) (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko':num->L)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_server_key_schedule_keys_gcc13_O2
       (s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn))
       (33 < val(s2n_connection_protocol_version_gcc13_O2 actual md cv sv) /\
        ~(word_and (word WITH_EARLY_DATA) htype = word 0)) md = keys /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1888)),sk + 1888))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> val htype < 256 /\ val mn < 32 /\ val md <= 1 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
            [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
             word_sub stackpointer (word(sk + 1888)),sk + 1888;
             tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
          (~(keys = [])
           ==> s2n_tls13_set_key_cb_contract_gcc13_O2 fenc calg (val kms) pc
                 tga agf5 agf6 agf7 itf sk ka kl aeadv blkv cipv ko' tlsb ea
                 el ev /\
               s2n_tls13_set_key_cb_contract_gcc13_O2 fdec calg (val kms) pc
                 tga agf5 agf6 agf7 itf sk ka kl aeadv blkv cipv ko' tlsb ea
                 el ev /\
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
               (val prf = 4 \/ val prf = 5) /\
               HL(val prf) = EL (val prf) s2n_hash_digest_sizes_gcc13_O2 /\
               ~bit 0 fips /\ ~(sec = word 0) /\ ~(cs = word 0) /\
               ~(ra = word 0) /\ ~(ciph = word 0) /\ ~(actxc = actxs) /\
               ALL (\(ty,d).
                     s2n_tls13_secrets_get_contract_gcc13_O2 pc conn ty d
                       (slot ty d) tga tlsb ea el ev /\
                     val ty <= val est /\
                     aeadv m (if val d = 1 then actxc else actxs) =
                     SOME(0,[]) /\
                     ALL (nonoverlapping
                           (slot ty d,
                            EL (val prf) s2n_hmac_digest_sizes_gcc13_O2))
                       [tlsb,libs2n_tls_size; ka,kl;
                        word_add conn (word s2n_connection__client),16;
                        word_add sec
                          (word s2n_crypto_parameters__client_implicit_iv),
                        48])
                   keys /\
               ALL (nonoverlapping
                     (word_sub stackpointer (word(sk + 1888)),sk + 1888))
                   (MAP (\(ty,d). slot ty d,
                                 EL (val prf) s2n_hmac_digest_sizes_gcc13_O2)
                        keys) /\
               ALL (nonoverlapping (sec,s2n_crypto_parameters_size))
                 [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                  word_sub stackpointer (word(sk + 1888)),sk + 1888;
                  tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
                  conn,s2n_connection_size] /\
               ALL (nonoverlapping (cs,s2n_cipher_suite_size))
                 [word_sub stackpointer (word(sk + 1888)),sk + 1888;
                  tlsb,libs2n_tls_size; ka,kl;
                  word_add conn (word s2n_connection__client),16;
                  word_add sec
                    (word s2n_crypto_parameters__client_implicit_iv),48] /\
               ALL (nonoverlapping (ra,s2n_record_algorithm_size))
                 [word_sub stackpointer (word(sk + 1888)),sk + 1888;
                  tlsb,libs2n_tls_size; ka,kl;
                  word_add conn (word s2n_connection__client),16;
                  word_add sec
                    (word s2n_crypto_parameters__client_implicit_iv),48] /\
               ALL (nonoverlapping (ciph,s2n_cipher_size))
                 [word_sub stackpointer (word(sk + 1888)),sk + 1888;
                  tlsb,libs2n_tls_size; ka,kl;
                  word_add conn (word s2n_connection__client),16;
                  word_add sec
                    (word s2n_crypto_parameters__client_implicit_iv),48]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_key_schedule) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__state_machine)))
                         s = sm /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__message_number)))
                         s = mn /\
                    read (memory :> bytes(word(pc + data_tls13_handshakes),
                                          32768)) s =
                    num_of_wordlist tls13_handshakes_gcc13_O2 /\
                    read (memory :> bytes(word(pc + data_handshakes),32768))
                         s = hs12 /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = md /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    actual /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__client_protocol_version))) s =
                    cv /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__server_protocol_version))) s =
                    sv /\
                    (~(keys = [])
                     ==> read (memory :> bytes64(word_add conn
                                (word s2n_connection__secure))) s = sec /\
                         read (memory :> bytes32(word_add conn
                          (word s2n_connection__secrets__extract_secret_type)))
                              s = est /\
                         read (memory :> bytes64(word_add sec
                           (word s2n_crypto_parameters__cipher_suite))) s =
                         cs /\
                         read (memory :> bytes64(word_add sec
                           (word(s2n_crypto_parameters__client_key + 8)))) s =
                         actxc /\
                         read (memory :> bytes64(word_add sec
                           (word(s2n_crypto_parameters__server_key + 8)))) s =
                         actxs /\
                         read (memory :> bytes64(word_add cs
                                (word s2n_cipher_suite__record_alg))) s = ra /\
                         read (memory :> bytes32(word_add cs
                                (word s2n_cipher_suite__prf_alg))) s = prf /\
                         read (memory :> bytes64(word_add ra
                                (word s2n_record_algorithm__cipher))) s =
                         ciph /\
                         read (memory :> bytes8(word_add ciph
                                (word s2n_cipher__key_material_size))) s =
                         kms /\
                         read (memory :> bytes64(word_add ciph
                                (word s2n_cipher__set_decryption_key))) s =
                         fdec /\
                         read (memory :> bytes64(word_add ciph
                                (word s2n_cipher__set_encryption_key))) s =
                         fenc /\
                         ALL (\(ty,d).
                                read (memory :> bytelist(slot ty d,
                                  EL (val prf) s2n_hmac_digest_sizes_gcc13_O2))
                                     s =
                                secret ty d) keys /\
                         read (memory :> bytes64
                           (word(pc + got_s2n_tls13_label_traffic_secret_key)))
                              s =
                         word(pc + data_s2n_tls13_label_traffic_secret_key) /\
                         read (memory :> bytes64
                           (word(pc +
                                 data_s2n_tls13_label_traffic_secret_key))) s =
                         word(pc +
                              data_s2n_tls13_label_traffic_secret_key_data) /\
                         read (memory :> bytes32
                           (word(pc + data_s2n_tls13_label_traffic_secret_key +
                                 8))) s = word 3 /\
                         read (memory :> bytelist
                           (word(pc +
                                 data_s2n_tls13_label_traffic_secret_key_data),
                            3)) s = tls_ascii "key" /\
                         read (memory :> bytes64
                           (word(pc + got_s2n_tls13_label_traffic_secret_iv)))
                              s =
                         word(pc + data_s2n_tls13_label_traffic_secret_iv) /\
                         read (memory :> bytes64
                           (word(pc + data_s2n_tls13_label_traffic_secret_iv)))
                              s =
                         word(pc +
                              data_s2n_tls13_label_traffic_secret_iv_data) /\
                         read (memory :> bytes32
                           (word(pc + data_s2n_tls13_label_traffic_secret_iv +
                                 8))) s = word 2 /\
                         read (memory :> bytelist
                           (word(pc +
                                 data_s2n_tls13_label_traffic_secret_iv_data),
                            2)) s = tls_ascii "iv" /\
                         read (memory :> bytes8
                           (word(pc + data_s2n_fips_mode_enabled))) s = fips /\
                         read (memory :> bytes64
                           (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
                         word(pc + s2n_evp_hash_init) /\
                         read (memory :> bytes64
                           (word(pc + data_s2n_evp_hash + s2n_hash__update)))
                              s =
                         word(pc + s2n_evp_hash_update) /\
                         read (memory :> bytes64
                           (word(pc + data_s2n_evp_hash + s2n_hash__digest)))
                              s =
                         word(pc + s2n_evp_hash_digest) /\
                         read (memory :> bytes64
                           (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
                         word(pc + s2n_evp_hash_copy) /\
                         read (memory :> bytes64
                           (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
                         word(pc + s2n_evp_hash_free) /\
                         read (memory :> bytes(word(pc + data_s2n_evp_mds),72))
                              s =
                         s2n_evp_mds_gcc13_O2 mds /\
                         read (memory :> bytes64
                           (word(pc + got_EVP_MD_CTX_new))) s = nwf /\
                         read (memory :> bytes64
                           (word(pc + got_EVP_MD_CTX_free))) s = fcf /\
                         read (memory :> bytes64
                           (word(pc + got_EVP_DigestInit_ex))) s = dif /\
                         read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md)))
                              s = mdf /\
                         read (memory :> bytes64
                           (word(pc + got_EVP_DigestUpdate))) s = duf /\
                         read (memory :> bytes64
                           (word(pc + got_EVP_MD_CTX_size))) s = szf /\
                         read (memory :> bytes64
                           (word(pc + got_EVP_DigestFinal_ex))) s = fnf /\
                         read (memory :> bytes64
                           (word(pc + got_EVP_DigestFinalXOF))) s = xff /\
                         read (memory :> bytes64
                           (word(pc + got_EVP_MD_CTX_copy_ex))) s = cpf /\
                         read (memory :> bytes64(word(pc + got_memmove))) s =
                         mmf /\
                         read (memory :> bytes64(word(pc + got_memset))) s =
                         msf /\
                         read (memory :> bytes64
                           (word(pc + got_EVP_aead_aes_128_gcm_tls13))) s =
                         agf5 /\
                         read (memory :> bytes64
                           (word(pc + got_EVP_aead_aes_256_gcm_tls13))) s =
                         agf6 /\
                         read (memory :> bytes64
                           (word(pc + got_EVP_aead_chacha20_poly1305))) s =
                         agf7 /\
                         read (memory :> bytes64
                           (word(pc + got_EVP_AEAD_CTX_init))) s = itf /\
                         read (memory :> bytes(ka,kl)) s = m)) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if keys = [] then read X0 s = word 0
                else
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       (!q a bs. ~(q = word 0) /\ mdr m q a bs
                                 ==> mdr m' q a bs) /\
                       (!p. ALL (\(ty,d).
                                   ~(p = (if val d = 1 then actxc else actxs)))
                                keys
                            ==> aeadv m' p = aeadv m p) /\
                       blkv m' = blkv m /\ cipv m' = cipv m /\
                       (read X0 s = word 0 /\
                        ALL (\(ty,d).
                               aeadv m' (if val d = 1 then actxc else actxs) =
                               SOME(calg,
                                    tls_hkdf_expand_label
                                     (s2n_hmac_hash_gcc13_O2 H (val prf))
                                     (s2n_hmac_block_gcc13_O2 (val prf))
                                     (EL (val prf)
                                         s2n_hmac_digest_sizes_gcc13_O2)
                                     (secret ty d) (tls_ascii "key") []
                                     (val kms)))
                            keys /\
                        (\(ty,d).
                           read (memory :> bytes64(word_add conn
                                  (word(if val d = 1
                                        then s2n_connection__client
                                        else s2n_connection__server)))) s =
                           sec /\
                           read (memory :> bytelist
                             ((if val d = 1
                               then word_add sec (word
                                 s2n_crypto_parameters__client_implicit_iv)
                               else word_add sec (word
                                 s2n_crypto_parameters__server_implicit_iv)),
                              12)) s =
                           tls_hkdf_expand_label
                             (s2n_hmac_hash_gcc13_O2 H (val prf))
                             (s2n_hmac_block_gcc13_O2 (val prf))
                             (EL (val prf) s2n_hmac_digest_sizes_gcc13_O2)
                             (secret ty d) (tls_ascii "iv") [] 12 /\
                           read (memory :> bytes64
                             (if val d = 1
                              then word_add sec (word
                                s2n_crypto_parameters__client_sequence_number)
                              else word_add sec (word
                                s2n_crypto_parameters__server_sequence_number))
                             ) s = word 0)
                        (LAST keys) \/
                        read X0 s = word 0xffffffff)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE
                  [memory :> bytes(word_sub stackpointer (word 32),32);
                   memory :> bytes(tlsb,libs2n_tls_size)]
            else if keys = []
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE
                  [memory :> bytes(word_sub stackpointer (word(sk + 1888)),
                                   sk + 1888);
                   memory :> bytes(word_add conn
                                    (word s2n_connection__client),16);
                   memory :> bytes(word_add sec
                     (word s2n_crypto_parameters__client_implicit_iv),48);
                   memory :> bytes(ka,kl);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SERVER_KEY_SCHEDULE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SERVER_KEY_SCHEDULE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
