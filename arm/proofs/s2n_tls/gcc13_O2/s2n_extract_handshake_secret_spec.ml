(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extract_handshake_secret(conn) in the image: the Handshake Secret of  *)
(* the TLS 1.3 key schedule (RFC 8446, 7.1),                                 *)
(* HKDF-Extract(Derive-Secret(Early Secret, "derived", ""), (EC)DHE shared   *)
(* secret), into the extract secret of the struct s2n_connection at conn.    *)
(* For a NULL conn the error S2N_ERR_NULL is reported (the statement assumes *)
(* conn is not NULL). Otherwise it makes a blob of a zeroed buffer of 48     *)
(* bytes in its frame (s2n_blob_init), puts there the derived secret of the  *)
(* current extract secret with s2n_derive_secret_without_context(conn, 1,    *)
(* derived) (the input secret type 1 is S2N_EARLY_SECRET; -1 if that fails), *)
(* computes the shared secret into a zeroed blob of its frame with           *)
(* s2n_tls13_compute_shared_secret(conn, shared) (on failure the result is   *)
(* -1), and calls s2n_extract_secret(alg, derived, shared, secret) for the   *)
(* PRF alg of the cipher suite and the blob of the hl bytes of the extract   *)
(* secret (s2n_tls13_secret_extract; hl the length of the digests of alg,    *)
(* from s2n_hmac_digest_size). It then releases the shared secret with       *)
(* s2n_free_or_wipe (also after a failure of the computation, ignoring its   *)
(* result), and the result is 0 if s2n_extract_secret returned 0 and -1      *)
(* otherwise.                                                                *)
(*                                                                           *)
(* So, with the statements of the callees: the error                         *)
(* S2N_ERR_SECRET_SCHEDULE_STATE if the extract secret is not that of type   *)
(* 1, and otherwise, on success, the hl bytes of the extract secret are      *)
(* tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H alg) (s2n_hmac_block_gcc13_O2  *)
(* alg) (tls_derive_secret (s2n_hmac_hash_gcc13_O2 H alg)                    *)
(* (s2n_hmac_block_gcc13_O2 alg) hl sb (tls_ascii "derived") []) ss for the  *)
(* hl bytes sb of the extract secret before (the Early Secret) and the       *)
(* shared secret ss of s2n_tls13_compute_shared_secret_spec.ml (the ECDHE    *)
(* secret, which for X25519, the group g = 948, is not all zero, as RFC      *)
(* 8446, 7.4.2 requires, or that of the KEM group, whose ECDHE part dh hg hk *)
(* hpp is not all zero for a hybrid group of X25519, the group hg = 948),    *)
(* the key shares are wiped (s2n_tcss_wiped_gcc13_O2: the four keys freed,   *)
(* the six blobs of the KEM parameters freed and zeroed), the secrets of the *)
(* pre-shared keys are wiped (s2n_pw_wiped), and the block of the shared     *)
(* secret is zeroed and freed: the allocator ends with the live blocks that  *)
(* the wipes keep, with their contents. On failure either nothing of the     *)
(* heap changed (the derivation or the computation failed) or the heap is as *)
(* on success. In AWS-LC's region every relation of a digest context that    *)
(* held before still holds, the keys are freed on success, and the other     *)
(* objects keep their values (s2n_ehs_frame_gcc13_O2).                       *)
(*                                                                           *)
(* The digest functions and the key agreement functions have contracts with  *)
(* decoders of their own of AWS-LC's region (crypto_contracts.ml and         *)
(* crypto_kex_contracts.ml), each with a decoder of the other objects that   *)
(* its calls keep (ko and ko2): the hypothesis s2n_ehs_decoders_gcc13_O2     *)
(* below says that ko determines the keys of the key agreement decoder kv    *)
(* and a decoder rest of all other objects, and that ko2 determines the      *)
(* relations of the digest contexts (at least those that held) and rest. It  *)
(* holds for ko the pair of kv and rest and ko2 the pair of the digest       *)
(* relation and rest.                                                        *)
(*                                                                           *)
(* The statement is for the PRFs of TLS 1.3, alg 4 or 5, and assumes that    *)
(* conn is not NULL, the assumptions of the callees (with the hashes of the  *)
(* empty string and the label as in                                          *)
(* s2n_derive_secret_without_context_spec.ml, and those of                   *)
(* s2n_tls13_compute_shared_secret for the connection's key shares,          *)
(* pre-shared keys and allocator), and the connection, its crypto parameters *)
(* and cipher suite and the structures that the shared secret's computation  *)
(* reads apart from what the function and its callees write and from the     *)
(* owned regions of the allocator. The function uses 176 bytes of stack for  *)
(* its frame, and its callees 1696 + sk below it.                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_without_context_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_compute_shared_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_or_wipe_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_extract_handshake_secret"; "s2n_blob_init";
   "s2n_derive_secret_without_context"; "s2n_tls13_compute_shared_secret";
   "s2n_hmac_digest_size_fn"; "s2n_extract_secret"; "s2n_free_or_wipe";
   "s2n_tls13_secret_extract"; "s2n_connection__secure";
   "s2n_connection__secrets__extract_secret_type";
   "s2n_crypto_parameters__cipher_suite"; "s2n_cipher_suite__prf_alg";
   "S2N_ERR_SECRET_SCHEDULE_STATE"];;

(* ------------------------------------------------------------------------- *)
(* The decoders of AWS-LC's region: the decoder ko of the objects other than *)
(* digest contexts (which the digest functions keep) determines the key      *)
(* agreement decoder kv and the decoder rest of the remaining objects, and   *)
(* the decoder ko2 of the objects other than those of key agreement (which   *)
(* the key agreement functions keep) determines the relations of the digest  *)
(* contexts that hold and rest. The change of the region from m to m' by    *)
(* the function: the relations of the digest contexts that held still hold,  *)
(* the keys ks are freed, the other keys keep their values, and so do the    *)
(* remaining objects.                                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_ehs_decoders_gcc13_O2 = new_definition
 `s2n_ehs_decoders_gcc13_O2 (mdr:num->int64->num->byte list->bool)
      (ko:num->K) (kv:num->int64->kex_obj option) (ko2:num->K)
      (rest:num->K) <=>
    (!m m'. ko m' = ko m ==> kv m' = kv m /\ rest m' = rest m) /\
    (!m m'. ko2 m' = ko2 m
            ==> (!q a bs. mdr m q a bs ==> mdr m' q a bs) /\
                rest m' = rest m)`;;

let s2n_ehs_frame_gcc13_O2 = new_definition
 `s2n_ehs_frame_gcc13_O2 (mdr:num->int64->num->byte list->bool)
      (kv:num->int64->kex_obj option) (rest:num->K) m (ks:int64 list) m' <=>
    (!q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m' q a bs) /\
    (!q. ~(q = word 0) /\ ~MEM q ks ==> kv m' q = kv m q) /\
    ALL (\q. ~(q = word 0) ==> kv m' q = NONE) ks /\
    rest m' = rest m`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTRACT_HANDSHAKE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sec cs alg est sb config override cpolicy prefs scurve spkey ccurve
   cpkey mode own peer iana g k pp kssd kssz kss kg kem curve kfirst ksl
   spcurve spk cpcurve cpk spiana cpiana pcurve hown qcurve hpeer piana qiana
   hg hk hpp b1 b2 b3 b4 b5 b6 ad asz aal ag len es ss fips mds
   (H:num->byte list->byte list) HL m h cont pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free fm ff sk tga
   nwf fcf dif mdf duf szf fnf xff cpf mmf msf gkf kff kcf eff cxf kdf spf
   dvf cff pff ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   (kv:num->int64->kex_obj option) (ko2:num->K) (rest:num->K)
   (dh:num->num->byte list->byte list) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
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
     evp_pkey_get1_ec_key_contract gkf ea el ev sk ka kl kv ko2 /\
     ec_key_check_contract kff ea el ev sk ka kl kv ko2 /\
     ec_key_check_contract kcf ea el ev sk ka kl kv ko2 /\
     ec_key_free_contract eff ea el ev sk ka kl kv ko2 /\
     evp_pkey_ctx_new_contract cxf ea el ev sk ka kl kv ko2 /\
     evp_pkey_ctx_init_contract kdf ea el ev sk ka kl kv ko2 /\
     evp_pkey_derive_set_peer_contract spf ea el ev sk ka kl kv ko2 /\
     evp_pkey_derive_contract dvf ea el ev sk ka kl kv ko2 dh /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko2 /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko2 /\
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     (val alg = 4 \/ val alg = 5) /\
     HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2 /\
     ~bit 0 fips /\ ~(conn = word 0) /\
     own = (if mode = word 1 then cpkey else spkey) /\
     peer = (if mode = word 1 then spkey else cpkey) /\
     (~(own = word 0) /\ ~(peer = word 0)
      ==> kv m own = SOME(Kex_pkey(Evp_pkey_pair g k)) /\
          kv m peer = SOME(Kex_pkey(Evp_pkey_public g pp))) /\
     pcurve = (if mode = word 1 then cpcurve else spcurve) /\
     hown = (if mode = word 1 then cpk else spk) /\
     qcurve = (if mode = word 1 then spcurve else cpcurve) /\
     hpeer = (if mode = word 1 then spk else cpk) /\
     piana = (if mode = word 1 then cpiana else spiana) /\
     qiana = (if mode = word 1 then spiana else cpiana) /\
     (~(hown = word 0) /\ ~(hpeer = word 0)
      ==> kv m hown = SOME(Kex_pkey(Evp_pkey_pair hg hk)) /\
          kv m hpeer = SOME(Kex_pkey(Evp_pkey_public hg hpp))) /\
     (~(curve = word(pc + data_s2n_ecc_curve_none))
      ==> LENGTH(dh hg hk hpp) + val kssz < 2 EXP 32) /\
     s2n_tcss_secret_gcc13_O2 (kg = word 0) (dh g k pp)
       (s2n_pqss_secret_gcc13_O2 (curve = word(pc + data_s2n_ecc_curve_none))
          (bit 0 kfirst) kss (dh hg hk hpp)) = ss /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 1872)),sk + 1872]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1872)),sk + 1872))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size; sec,8;
       word_add cs (word s2n_cipher_suite__prf_alg),4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size)
                    (word 0,1) /\
     ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (sec,8)) regions /\
     ALL (nonoverlapping (sec,8))
      [tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size] /\
     ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4))
      regions /\
     ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4))
      [tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size] /\
     (~(config = word 0)
      ==> ALL (nonoverlapping (config,s2n_config_size))
           [word_sub stackpointer (word(sk + 1872)),sk + 1872;
            tlsb,libs2n_tls_size; ka,kl] /\
          (~(override = word 0 /\ cpolicy = word 0)
           ==> ALL (nonoverlapping
                     ((if override = word 0 then cpolicy else override),
                      s2n_security_policy_size))
                [word_sub stackpointer (word(sk + 1872)),sk + 1872;
                 tlsb,libs2n_tls_size; ka,kl])) /\
     (~(scurve = word 0)
      ==> ALL (nonoverlapping (scurve,2))
           [word_sub stackpointer (word(sk + 1872)),sk + 1872;
            tlsb,libs2n_tls_size; ka,kl]) /\
     (~(kssd = word 0) ==> MEM (kssd,val kssz) (live h)) /\
     (~(kg = word 0)
      ==> ALL (nonoverlapping (kg,s2n_kem_group_size)) regions /\
          ALL (nonoverlapping (kg,s2n_kem_group_size))
           [tlsb,libs2n_tls_size; ka,kl;
            word_sub stackpointer (word(sk + 1872)),sk + 1872] /\
          (~(kem = word 0)
           ==> ALL (nonoverlapping
                     (word_add kem (word s2n_kem__shared_secret_key_length),2))
                regions /\
               ALL (nonoverlapping
                     (word_add kem (word s2n_kem__shared_secret_key_length),2))
                [tlsb,libs2n_tls_size; ka,kl;
                 word_sub stackpointer (word(sk + 1872)),sk + 1872])) /\
     (~(spcurve = word 0)
      ==> ALL (nonoverlapping (spcurve,2))
           [word_sub stackpointer (word(sk + 1872)),sk + 1872;
            tlsb,libs2n_tls_size; ka,kl]) /\
     (~(cpcurve = word 0)
      ==> ALL (nonoverlapping (cpcurve,2))
           [word_sub stackpointer (word(sk + 1872)),sk + 1872;
            tlsb,libs2n_tls_size; ka,kl]) /\
     s2n_evp_keys_freeable kv m [spkey; cpkey; spk; cpk] /\
     ALL (s2n_blob_freeable (live h)) [b1; b2; b3; b4; b5; b6] /\
     s2n_blobs_distinct [b1; b2; b3; b4; b5; b6] /\
     (~(len = word 0)
      ==> ~(es = word 0) /\ s2n_psk_size <= val es /\
          val len * val es <= val asz /\ val asz <= val aal /\
          (~(asz = word 0) ==> bit 0 ag) /\ ~(ad = word 0) /\
          MEM (ad,val aal) (live h) /\
          ~MEM ad (MAP s2n_blobv_data [b1; b2; b3; b4; b5; b6]) /\
          ALL (s2n_blob_freeable (live h))
              (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len)) /\
          s2n_blobs_distinct
           (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len)) /\
          ALL (\v. ~(s2n_blobv_data v = ad) /\
                   (s2n_blobv_data v = word 0 \/
                    ~MEM (s2n_blobv_data v)
                         (MAP s2n_blobv_data [b1; b2; b3; b4; b5; b6])))
              (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extract_handshake_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__secrets__extract_secret_type))) s =
               est /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = alg /\
               read (memory :> bytelist(word_add conn
                      (word s2n_tls13_secret_extract),
                      EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s = sb /\
               s2n_tls13_empty_digests_gcc13_O2 H pc s /\
               s2n_tls13_label_gcc13_O2 pc got_s2n_tls13_label_derived_secret
                 data_s2n_tls13_label_derived_secret
                 data_s2n_tls13_label_derived_secret_data "derived" s /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__security_policy_override))) s =
               override /\
               (~(config = word 0)
                ==> read (memory :> bytes64(word_add config
                           (word s2n_config__security_policy))) s = cpolicy /\
                    (~(override = word 0 /\ cpolicy = word 0)
                     ==> read (memory :> bytes64(word_add
                                (if override = word 0 then cpolicy
                                 else override)
                                (word s2n_security_policy__ecc_preferences)))
                               s = prefs)) /\
               read (memory :> bytes64(word_add conn
                      (word s2n_ecdhe_server_curve))) s = scurve /\
               read (memory :> bytes64(word_add conn
                      (word s2n_ecdhe_server_pkey))) s = spkey /\
               read (memory :> bytes64(word_add conn
                      (word s2n_ecdhe_client_curve))) s = ccurve /\
               read (memory :> bytes64(word_add conn
                      (word s2n_ecdhe_client_pkey))) s = cpkey /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               (~(scurve = word 0)
                ==> read (memory :> bytes16 scurve) s = iana) /\
               read (memory :> bytes64(word_add conn
                      (word s2n_pqss_ckss))) s = kssd /\
               read (memory :> bytes32(word_add conn
                      (word s2n_pqss_ckss_sz))) s = kssz /\
               (~(kssd = word 0)
                ==> read (memory :> bytelist(kssd,val kssz)) s = kss) /\
               read (memory :> bytes64(word_add conn
                      (word s2n_kss_pq_skg))) s = kg /\
               (~(kg = word 0)
                ==> read (memory :> bytes64(word_add kg
                           (word s2n_kem_group__kem))) s = kem /\
                    read (memory :> bytes64(word_add kg
                           (word s2n_kem_group__curve))) s = curve /\
                    read (memory :> bytes8(word_add kg
                           (word s2n_kem_group__send_kem_first))) s =
                    kfirst /\
                    (~(kem = word 0)
                     ==> read (memory :> bytes16(word_add kem
                                (word s2n_kem__shared_secret_key_length)))
                              s = ksl)) /\
               read (memory :> bytes64(word_add conn
                      (word s2n_kss_hpe_ecc))) s = spcurve /\
               read (memory :> bytes64(word_add conn
                      (word s2n_kss_hpe_pkey))) s = spk /\
               read (memory :> bytes64(word_add conn
                      (word s2n_pqss_cecc))) s = cpcurve /\
               read (memory :> bytes64(word_add conn
                      (word s2n_pqss_cecc_pkey))) s = cpk /\
               (~(spcurve = word 0)
                ==> read (memory :> bytes16 spcurve) s = spiana) /\
               (~(cpcurve = word 0)
                ==> read (memory :> bytes16 cpcurve) s = cpiana) /\
               read (memory :> bytes(word_add conn (word s2n_wak_spub),24)) s =
               b1 /\
               read (memory :> bytes(word_add conn (word s2n_wak_spriv),24))
                    s = b2 /\
               read (memory :> bytes(word_add conn (word s2n_wak_sss),24)) s =
               b3 /\
               read (memory :> bytes(word_add conn (word s2n_wak_cpub),24)) s =
               b4 /\
               read (memory :> bytes(word_add conn (word s2n_wak_cpriv),24))
                    s = b5 /\
               read (memory :> bytes(word_add conn (word s2n_wak_css),24)) s =
               b6 /\
               read (memory :> bytes64(word_add conn
                 (word(s2n_connection__psk_params +
                       s2n_psk_parameters__psk_list__mem__data)))) s = ad /\
               read (memory :> bytes32(word_add conn
                 (word(s2n_connection__psk_params +
                       s2n_psk_parameters__psk_list__mem__size)))) s = asz /\
               read (memory :> bytes32(word_add conn
                 (word(s2n_connection__psk_params +
                       s2n_psk_parameters__psk_list__mem__allocated)))) s =
               aal /\
               read (memory :> bytes8(word_add conn
                 (word(s2n_connection__psk_params +
                       s2n_psk_parameters__psk_list__mem__growable)))) s =
               ag /\
               read (memory :> bytes32(word_add conn
                 (word(s2n_connection__psk_params +
                       s2n_psk_parameters__psk_list__len)))) s = len /\
               read (memory :> bytes32(word_add conn
                 (word(s2n_connection__psk_params +
                       s2n_psk_parameters__psk_list__element_size)))) s =
               es /\
               read (memory :> bytes64(word(pc + got_s2n_ecc_curve_none))) s =
               word(pc + data_s2n_ecc_curve_none) /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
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
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_get1_EC_KEY))) s = gkf /\
               read (memory :> bytes64(word(pc + got_EC_KEY_check_fips))) s =
               kff /\
               read (memory :> bytes64(word(pc + got_EC_KEY_check_key))) s =
               kcf /\
               read (memory :> bytes64(word(pc + got_EC_KEY_free))) s = eff /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new))) s =
               cxf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_derive_init))) s = kdf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_derive_set_peer))) s = spf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_derive))) s =
               dvf /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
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
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               ?m' h'.
                 read (memory :> bytes(ka,kl)) s = m' /\ heap_repr h' s /\
                 (if est = word 1 then
                    (read X0 s = word 0 /\
                     (kg = word 0 /\ g = 948
                      ==> ~ALL (\b:byte. b = word 0) ss) /\
                     (~(kg = word 0) /\
                      ~(curve = word(pc + data_s2n_ecc_curve_none)) /\
                      hg = 948
                      ==> ~ALL (\b:byte. b = word 0) (dh hg hk hpp)) /\
                     read (memory :> bytelist(word_add conn
                            (word s2n_tls13_secret_extract),
                            EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                     tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H (val alg))
                       (s2n_hmac_block_gcc13_O2 (val alg))
                       (tls_derive_secret (s2n_hmac_hash_gcc13_O2 H (val alg))
                         (s2n_hmac_block_gcc13_O2 (val alg))
                         (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb
                         (tls_ascii "derived") [])
                       ss /\
                     s2n_ehs_frame_gcc13_O2 mdr kv rest m
                       [spkey; cpkey; spk; cpk] m' /\
                     s2n_tcss_wiped_gcc13_O2 conn b1 b2 b3 b4 b5 b6 s /\
                     live h' =
                     s2n_tcss_kept_gcc13_O2 b1 b2 b3 b4 b5 b6
                       (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len))
                       (live h) /\
                     ALL (\blk. read (memory :> bytes blk) s =
                                (if blk = (ad,val aal)
                                 then s2n_pw_wiped (cont blk) (val es)
                                                   (val len)
                                 else cont blk))
                         (live h')) \/
                    (read X0 s = word 0xffffffff /\
                     (s2n_ehs_frame_gcc13_O2 mdr kv rest m [] m' /\
                      live h' = live h /\
                      ALL (\blk. read (memory :> bytes blk) s = cont blk)
                          (live h) \/
                      s2n_ehs_frame_gcc13_O2 mdr kv rest m
                        [spkey; cpkey; spk; cpk] m' /\
                      s2n_tcss_wiped_gcc13_O2 conn b1 b2 b3 b4 b5 b6 s /\
                      live h' =
                      s2n_tcss_kept_gcc13_O2 b1 b2 b3 b4 b5 b6
                        (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len))
                        (live h) /\
                      ALL (\blk. read (memory :> bytes blk) s =
                                 (if blk = (ad,val aal)
                                  then s2n_pw_wiped (cont blk) (val es)
                                                    (val len)
                                  else cont blk))
                          (live h')))
                  else
                    read X0 s = word 0xffffffff /\
                    read (memory :> bytes32(word_add tlsb
                           (word tls_s2n_errno))) s =
                    word S2N_ERR_SECRET_SCHEDULE_STATE /\
                    s2n_ehs_frame_gcc13_O2 mdr kv rest m [] m' /\
                    live h' = live h /\
                    ALL (\blk. read (memory :> bytes blk) s = cont blk)
                        (live h)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1872)),
                                      sk + 1872);
                      memory :> bytes(word_add conn
                                 (word s2n_tls13_secret_extract),48);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn (word s2n_wak_sekey),8);
                      memory :> bytes(word_add conn (word s2n_wak_cekey),8);
                      memory :> bytes(word_add conn (word s2n_wak_skkey),8);
                      memory :> bytes(word_add conn (word s2n_wak_ckkey),8);
                      memory :> bytes(word_add conn (word s2n_wak_spub),24);
                      memory :> bytes(word_add conn (word s2n_wak_spriv),24);
                      memory :> bytes(word_add conn (word s2n_wak_sss),24);
                      memory :> bytes(word_add conn (word s2n_wak_cpub),24);
                      memory :> bytes(word_add conn (word s2n_wak_cpriv),24);
                      memory :> bytes(word_add conn (word s2n_wak_css),24)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_EXTRACT_HANDSHAKE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EXTRACT_HANDSHAKE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
