(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_extract_secret(conn, secret_type) in the image: the steps of    *)
(* the TLS 1.3 key schedule (RFC 8446, 7.1) that compute the extract secret  *)
(* of the struct s2n_connection at conn up to the 32-bit type stype (an      *)
(* s2n_extract_secret_type_t: 1 the Early Secret, 2 the Handshake Secret, 3  *)
(* the Master Secret). It tests conn, the crypto parameters sec (at          *)
(* s2n_connection__secure), their cipher suite cs and the handshake hashes   *)
(* (at s2n_connection__handshake__hashes) for NULL (S2N_ERR_NULL), and       *)
(* reports S2N_ERR_SAFETY for the types 0 and above 3. Then, from the type   *)
(* est + 1 after the current type est of the extract secret (at              *)
(* s2n_connection__secrets__extract_secret_type) up to stype, it calls the   *)
(* method of each type from the table data_extract_methods (relocated        *)
(* pointers: s2n_extract_early_secret_for_schedule,                          *)
(* s2n_extract_handshake_secret, s2n_extract_master_secret; a NULL entry is  *)
(* S2N_ERR_NULL), with the result -1 as soon as one returns non-zero, and    *)
(* after each success sets est to that type; the result is 0 (also when est  *)
(* is already at least stype, when nothing is written).                      *)
(*                                                                           *)
(* So, with the statements of the three methods: for est 0 and stype 1 the   *)
(* extract secret is the Early Secret of                                     *)
(* s2n_extract_early_secret_for_schedule_spec.ml (HKDF-Extract(0, 0) without *)
(* a pre-shared key, or the key's early secret eb) and est becomes 1; for    *)
(* est 2 and stype 3 it is the Master Secret, tls_hkdf_extract of the        *)
(* Derive-Secret of the Handshake Secret sb with tls_ascii "derived", and of *)
(* the zeros, and est becomes 3 (on success). For est below 2 and stype 2 or *)
(* 3 the steps go through the Handshake Secret of                            *)
(* s2n_extract_handshake_secret_spec.ml, from the Early Secret (sb for est   *)
(* 1, or the one just computed for est 0) and the shared secret ss of the    *)
(* key exchange, and then for stype 3 the Master Secret from it: on success  *)
(* est becomes stype and the extract secret is s2n_tes_secret_gcc13_O2       *)
(* below, with the key shares and the secrets of the pre-shared keys wiped   *)
(* and the allocator and AWS-LC's region as in that spec; on failure either  *)
(* nothing of the heap changed or it is as on success.                       *)
(*                                                                           *)
(* The statement assumes est at most 3, the slots of the table, and the      *)
(* assumptions of the methods (whose statements exclude the client with      *)
(* early data requested and are for the PRFs of TLS 1.3); the facts that     *)
(* only the extraction steps need (the slots, the mode, the early data       *)
(* state, the pre-shared key, the hashes of the empty string, the label      *)
(* "derived" and the zeros) are assumed only when est is below stype, and    *)
(* those of the Handshake Secret (the slot, the key shares, the pre-shared   *)
(* keys, the allocator, the contracts of key agreement, an early secret of a *)
(* key of the length of the digests, and the structures that the method      *)
(* reads apart from the connection, which the Early Secret step writes)      *)
(* only for est below 2 and stype 2 or 3. The function uses 48 bytes of      *)
(* stack for its frame, and its callees 1872 + sk below it.                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_without_context_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_early_secret_for_schedule_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_master_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_handshake_secret_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_extract_secret"; "data_extract_methods";
   "s2n_extract_early_secret_for_schedule"; "s2n_extract_master_secret";
   "s2n_extract_handshake_secret";
   "s2n_connection__handshake__hashes";
   "s2n_connection__secrets__extract_secret_type"; "S2N_ERR_NULL";
   "S2N_ERR_SAFETY"];;


(* ------------------------------------------------------------------------- *)
(* The next extract secret of RFC 8446, 7.1 (HKDF-Extract of the Derive-     *)
(* Secret of secret with the label "derived", and of the input keying        *)
(* material ikm), and the extract secret after the steps from est (0 or 1)   *)
(* to stype (2 or 3): the Handshake Secret from the Early Secret (sb for est *)
(* 1, otherwise HKDF-Extract(0, 0) without a pre-shared key, nopsk, or the   *)
(* key's early secret eb) and the shared secret ss, then for stype 3 the     *)
(* Master Secret from it.                                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_tes_next_gcc13_O2 = new_definition
 `s2n_tes_next_gcc13_O2 (H:num->byte list->byte list) alg secret ikm =
    tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H alg)
      (s2n_hmac_block_gcc13_O2 alg)
      (tls_derive_secret (s2n_hmac_hash_gcc13_O2 H alg)
        (s2n_hmac_block_gcc13_O2 alg)
        (EL alg s2n_hmac_digest_sizes_gcc13_O2) secret
        (tls_ascii "derived") [])
      ikm`;;

let s2n_tes_secret_gcc13_O2 = new_definition
 `s2n_tes_secret_gcc13_O2 (H:num->byte list->byte list) alg est stype sb
                          nopsk eb ss =
    let zeros = REPLICATE (EL alg s2n_hmac_digest_sizes_gcc13_O2) (word 0) in
    let early =
      if nopsk
      then tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H alg)
             (s2n_hmac_block_gcc13_O2 alg) zeros zeros
      else eb in
    let hs = s2n_tes_next_gcc13_O2 H alg (if est = 1 then sb else early) ss in
    if stype = 2 then hs else s2n_tes_next_gcc13_O2 H alg hs zeros`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn stype sec cs alg est hs sb mode eds psk palg edata esize eb fips mds
   (H:num->byte list->byte list) HL m pc returnaddress stackpointer tga nwf
   fcf dif mdf duf szf fnf xff cpf mmf msf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev
   config override cpolicy prefs scurve spkey ccurve cpkey own peer iana g k
   pp kssd kssz kss kg kem curve kfirst ksl spcurve spk cpcurve cpk spiana
   cpiana pcurve hown qcurve hpeer piana qiana hg hk hpp b1 b2 b3 b4 b5 b6 ad
   asz aal ag len es ss h cont regions align (heap_repr:H->armstate->bool)
   live alloc free fm ff gkf kff kcf eff cxf kdf spf dvf cff pff
   (kv:num->int64->kex_obj option) (ko2:num->K) (rest:num->K)
   (dh:num->num->byte list->byte list).
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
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
     (val alg = 4 \/ val alg = 5) /\
     HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2 /\
     ~bit 0 fips /\ ~(conn = word 0) /\ ~(sec = word 0) /\ ~(cs = word 0) /\
     ~(hs = word 0) /\ val est <= 3 /\
     (val est < val stype ==> ~(mode = word S2N_CLIENT /\ eds = word 1)) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size)
                    (word 0,1) /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1] /\
     ALL (nonoverlapping (sec,8)) [tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4))
         [tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1920)),sk + 1920))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
          conn,s2n_connection_size; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4] /\
     (val est < val stype /\ ~(psk = word 0)
      ==> val esize <= 48 /\ (~(esize = word 0) ==> ~(edata = word 0)) /\
          ALL (nonoverlapping (word_sub stackpointer (word(sk + 1920)),
                               sk + 1920))
            [psk,s2n_psk_size; edata,val esize] /\
          ALL (nonoverlapping (edata,val esize))
            [tlsb,libs2n_tls_size; ka,kl]) /\
     (val est < 2 /\ 2 <= val stype /\ val stype <= 3
      ==> allocator_model regions align heap_repr live alloc free /\
          malloc_contract fm ea el ev sk regions heap_repr live alloc /\
          free_contract ff ea el ev sk regions heap_repr live free /\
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
          (val est = 0 /\ ~(psk = word 0)
           ==> val esize = EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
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
            (s2n_pqss_secret_gcc13_O2
               (curve = word(pc + data_s2n_ecc_curve_none))
               (bit 0 kfirst) kss (dh hg hk hpp)) = ss /\
          ALLPAIRS nonoverlapping
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size; ka,kl;
            word_sub stackpointer (word(sk + 1920)),sk + 1920]
           regions /\
          ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
          ALL (nonoverlapping (sec,8)) regions /\
          nonoverlapping (sec,8) (conn,s2n_connection_size) /\
          ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),
                               4)) regions /\
          nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4)
                         (conn,s2n_connection_size) /\
          (~(config = word 0)
           ==> ALL (nonoverlapping (config,s2n_config_size))
                [word_sub stackpointer (word(sk + 1920)),sk + 1920;
                 tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size] /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> ALL (nonoverlapping
                          ((if override = word 0 then cpolicy
                            else override),
                           s2n_security_policy_size))
                     [word_sub stackpointer (word(sk + 1920)),sk + 1920;
                      tlsb,libs2n_tls_size; ka,kl;
                      conn,s2n_connection_size])) /\
          (~(scurve = word 0)
           ==> ALL (nonoverlapping (scurve,2))
                [word_sub stackpointer (word(sk + 1920)),sk + 1920;
                 tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size]) /\
          (~(kssd = word 0) ==> MEM (kssd,val kssz) (live h)) /\
          (~(kg = word 0)
           ==> ALL (nonoverlapping (kg,s2n_kem_group_size)) regions /\
               ALL (nonoverlapping (kg,s2n_kem_group_size))
                [tlsb,libs2n_tls_size; ka,kl;
                 word_sub stackpointer (word(sk + 1920)),sk + 1920;
                 conn,s2n_connection_size] /\
               (~(kem = word 0)
                ==> ALL (nonoverlapping
                          (word_add kem
                            (word s2n_kem__shared_secret_key_length),2))
                     regions /\
                    ALL (nonoverlapping
                          (word_add kem
                            (word s2n_kem__shared_secret_key_length),2))
                     [tlsb,libs2n_tls_size; ka,kl;
                      word_sub stackpointer (word(sk + 1920)),
                      sk + 1920; conn,s2n_connection_size])) /\
          (~(spcurve = word 0)
           ==> ALL (nonoverlapping (spcurve,2))
                [word_sub stackpointer (word(sk + 1920)),sk + 1920;
                 tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size]) /\
          (~(cpcurve = word 0)
           ==> ALL (nonoverlapping (cpcurve,2))
                [word_sub stackpointer (word(sk + 1920)),sk + 1920;
                 tlsb,libs2n_tls_size; ka,kl; conn,s2n_connection_size]) /\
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
                              (MAP s2n_blobv_data
                                [b1; b2; b3; b4; b5; b6])))
                   (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_extract_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = stype /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = alg /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__hashes))) s = hs /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__secrets__extract_secret_type))) s =
               est /\
               read (memory :> bytelist(word_add conn
                      (word s2n_tls13_secret_extract),
                      EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s = sb /\
               (val est < val stype
                ==> read (memory :> bytes64
                           (word(pc + data_extract_methods + 8))) s =
                    word(pc + s2n_extract_early_secret_for_schedule) /\
                    read (memory :> bytes64
                           (word(pc + data_extract_methods + 24))) s =
                    word(pc + s2n_extract_master_secret) /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s =
                    eds /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__psk_params__chosen_psk)))
                         s = psk /\
                    (~(psk = word 0)
                     ==> read (memory :> bytes32(word_add psk
                                (word s2n_psk__hmac_alg))) s = palg /\
                         read (memory :> bytes64(word_add psk
                                (word s2n_psk__early_secret__data))) s =
                         edata /\
                         read (memory :> bytes32(word_add psk
                                (word s2n_psk__early_secret__size))) s =
                         esize /\
                         read (memory :> bytelist(edata,val esize)) s =
                         eb) /\
                    s2n_tls13_empty_digests_gcc13_O2 H pc s /\
                    s2n_tls13_label_gcc13_O2 pc
                      got_s2n_tls13_label_derived_secret
                      data_s2n_tls13_label_derived_secret
                      data_s2n_tls13_label_derived_secret_data "derived" s /\
                    read (memory :> bytes(word(pc + data_zero_value_bytes),
                                          48)) s = 0) /\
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
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               (val est < 2 /\ 2 <= val stype /\ val stype <= 3
                ==> read (memory :> bytes64
                           (word(pc + data_extract_methods + 16))) s =
                    word(pc + s2n_extract_handshake_secret) /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__security_policy_override)))
                         s = override /\
                    (~(config = word 0)
                     ==> read (memory :> bytes64(word_add config
                                (word s2n_config__security_policy))) s =
                         cpolicy /\
                         (~(override = word 0 /\ cpolicy = word 0)
                          ==> read (memory :> bytes64(word_add
                                     (if override = word 0 then cpolicy
                                      else override)
                                     (word
                                      s2n_security_policy__ecc_preferences)))
                                    s = prefs)) /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_server_curve))) s = scurve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_server_pkey))) s = spkey /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_client_curve))) s = ccurve /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ecdhe_client_pkey))) s = cpkey /\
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
                    read (memory :> bytes(word_add conn (word s2n_wak_spub),
                                          24)) s = b1 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_spriv),
                                          24)) s = b2 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_sss),
                                          24)) s = b3 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_cpub),
                                          24)) s = b4 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_cpriv),
                                          24)) s = b5 /\
                    read (memory :> bytes(word_add conn (word s2n_wak_css),
                                          24)) s = b6 /\
                    read (memory :> bytes64(word_add conn
                      (word(s2n_connection__psk_params +
                            s2n_psk_parameters__psk_list__mem__data)))) s =
                    ad /\
                    read (memory :> bytes32(word_add conn
                      (word(s2n_connection__psk_params +
                            s2n_psk_parameters__psk_list__mem__size)))) s =
                    asz /\
                    read (memory :> bytes32(word_add conn
                      (word(s2n_connection__psk_params +
                            s2n_psk_parameters__psk_list__mem__allocated))))
                         s = aal /\
                    read (memory :> bytes8(word_add conn
                      (word(s2n_connection__psk_params +
                            s2n_psk_parameters__psk_list__mem__growable))))
                         s = ag /\
                    read (memory :> bytes32(word_add conn
                      (word(s2n_connection__psk_params +
                            s2n_psk_parameters__psk_list__len)))) s = len /\
                    read (memory :> bytes32(word_add conn
                      (word(s2n_connection__psk_params +
                            s2n_psk_parameters__psk_list__element_size))))
                         s = es /\
                    read (memory :> bytes64(word(pc + got_s2n_ecc_curve_none)))
                         s = word(pc + data_s2n_ecc_curve_none) /\
                    read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
                    read (memory :> bytes64(word(pc + got_free))) s = ff /\
                    read (memory :> bytes64
                           (word(pc + got_EVP_PKEY_get1_EC_KEY))) s = gkf /\
                    read (memory :> bytes64(word(pc + got_EC_KEY_check_fips)))
                         s = kff /\
                    read (memory :> bytes64(word(pc + got_EC_KEY_check_key)))
                         s = kcf /\
                    read (memory :> bytes64(word(pc + got_EC_KEY_free))) s =
                    eff /\
                    read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new)))
                         s = cxf /\
                    read (memory :> bytes64
                           (word(pc + got_EVP_PKEY_derive_init))) s = kdf /\
                    read (memory :> bytes64
                           (word(pc + got_EVP_PKEY_derive_set_peer))) s =
                    spf /\
                    read (memory :> bytes64(word(pc + got_EVP_PKEY_derive)))
                         s = dvf /\
                    read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free)))
                         s = cff /\
                    read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
                    pff /\
                    read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb)))
                         s = word(pc + s2n_mem_malloc_no_mlock_impl) /\
                    read (memory :> bytes64(word(pc + data_s2n_mem_free_cb)))
                         s = word(pc + s2n_mem_free_no_mlock_impl) /\
                    read (memory :> bytes8(word(pc + data_initialized))) s =
                    word 1 /\
                    heap_repr h s /\
                    ALL (\blk. read (memory :> bytes blk) s = cont blk)
                        (live h)))
          (\s. read PC s = returnaddress /\
               (if val est < 2 /\ 2 <= val stype /\ val stype <= 3 then
                  ?m' h'.
                    read (memory :> bytes(ka,kl)) s = m' /\ heap_repr h' s /\
                    (read X0 s = word 0 /\
                     read (memory :> bytes32(word_add conn (word
                            s2n_connection__secrets__extract_secret_type))) s =
                     stype /\
                     read (memory :> bytelist(word_add conn
                            (word s2n_tls13_secret_extract),
                            EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                     s2n_tes_secret_gcc13_O2 H (val alg) (val est)
                       (val stype) sb (psk = word 0) eb ss /\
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
                         (live h') \/
                     read X0 s = word 0xffffffff /\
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
                 (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       evp_md_ctx_frame mdr ko m (word 0) m') /\
                 (if val stype = 0 \/ 3 < val stype then
                    read X0 s = word 0xffffffff /\
                    read (memory :> bytes32(word_add tlsb
                           (word tls_s2n_errno))) s = word S2N_ERR_SAFETY
                  else if val stype <= val est then
                    read X0 s = word 0 /\
                    read (memory :> bytes32(word_add conn (word
                           s2n_connection__secrets__extract_secret_type))) s =
                    est /\
                    read (memory :> bytelist(word_add conn
                           (word s2n_tls13_secret_extract),
                           EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s = sb
                  else if val est = 0 then
                    (if psk = word 0 then
                       read X0 s = word 0 /\
                       read (memory :> bytes32(word_add conn (word
                              s2n_connection__secrets__extract_secret_type)))
                            s = word 1 /\
                       read (memory :> bytelist(word_add conn
                              (word s2n_tls13_secret_extract),
                              EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                       tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H (val alg))
                         (s2n_hmac_block_gcc13_O2 (val alg))
                         (REPLICATE
                            (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)
                            (word 0))
                         (REPLICATE
                            (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)
                            (word 0)) \/
                       read X0 s = word 0xffffffff
                     else if ~(palg = alg) then
                       read X0 s = word 0xffffffff /\
                       read (memory :> bytes32
                              (word_add tlsb (word tls_s2n_errno))) s =
                       word S2N_ERR_SAFETY
                     else
                       read X0 s = word 0 /\
                       read (memory :> bytes32(word_add conn (word
                              s2n_connection__secrets__extract_secret_type)))
                            s = word 1 /\
                       read (memory :> bytelist(word_add conn
                              (word s2n_tls13_secret_extract),val esize)) s =
                       eb)
                  else
                    read X0 s = word 0 /\
                    read (memory :> bytes32(word_add conn (word
                           s2n_connection__secrets__extract_secret_type))) s =
                    word 3 /\
                    read (memory :> bytelist(word_add conn
                           (word s2n_tls13_secret_extract),
                           EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                    tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H (val alg))
                      (s2n_hmac_block_gcc13_O2 (val alg))
                      (tls_derive_secret (s2n_hmac_hash_gcc13_O2 H (val alg))
                        (s2n_hmac_block_gcc13_O2 (val alg))
                        (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb
                        (tls_ascii "derived") [])
                      (REPLICATE (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)
                         (word 0)) \/
                    read X0 s = word 0xffffffff)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE
            (if val est < 2 /\ 2 <= val stype /\ val stype <= 3
             then [memory :> bytes(word_sub stackpointer (word(sk + 1920)),
                                   sk + 1920);
                   memory :> bytes(word_add conn
                                    (word s2n_tls13_secret_extract),48);
                   memory :> bytes(word_add conn (word
                     s2n_connection__secrets__extract_secret_type),4);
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
                   memory :> bytes(word_add conn (word s2n_wak_css),24)]
             else [memory :> bytes(word_sub stackpointer (word(sk + 1920)),
                                   sk + 1920);
                   memory :> bytes(word_add conn
                                    (word s2n_tls13_secret_extract),48);
                   memory :> bytes(word_add conn (word
                     s2n_connection__secrets__extract_secret_type),4);
                   memory :> bytes(ka,kl);
                   memory :> bytes(tlsb,libs2n_tls_size)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r)
                      (if val est < 2 /\ 2 <= val stype /\ val stype <= 3
                       then regions else [tlsb,libs2n_tls_size])))`;;

let S2N_TLS13_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
