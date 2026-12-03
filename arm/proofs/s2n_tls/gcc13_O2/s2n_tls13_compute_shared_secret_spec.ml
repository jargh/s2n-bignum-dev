(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_compute_shared_secret(conn, shared_secret) in the image: the    *)
(* shared secret of a TLS 1.3 connection (the input of HKDF-Extract for the  *)
(* handshake secret, RFC 8446 7.1) into the struct s2n_blob at               *)
(* shared_secret, for the struct s2n_connection at conn, by the negotiated   *)
(* group: if the server's KEM group parameters have no KEM group (kg, at     *)
(* s2n_kss_pq_skg, is NULL) it is the ECDHE secret of                        *)
(* s2n_tls13_compute_ecc_shared_secret (dh g k pp for the connection's ECDHE *)
(* keys, see its spec, which for X25519, the group g = 948, is not all zero  *)
(* on success, as RFC 8446, 7.4.2 requires), and otherwise the secret of the *)
(* KEM group of s2n_tls13_compute_pq_shared_secret (s2n_pqss_secret_gcc13_O2 *)
(* of the KEM's secret kss and dh hg hk hpp for the keys of the group's      *)
(* curve, see its spec, whose ECDHE part dh hg hk hpp is not all zero on     *)
(* success for a hybrid group of X25519, the group hg = 948). On success it  *)
(* then wipes the key shares with s2n_connection_wipe_all_keyshares (the     *)
(* four keys spkey, cpkey, spk and cpk freed and their fields NULL, and the  *)
(* blobs b1 to b6 of the KEM parameters freed and zeroed) and the secrets of *)
(* the pre-shared keys with s2n_psk_parameters_wipe_secrets (for the         *)
(* parameters at s2n_connection__psk_params: the early secret and the secret *)
(* of each of the len keys of the array psk_list, whose memory is the block  *)
(* (ad,aal) with the element size es, freed and zeroed); the result is 0.    *)
(*                                                                           *)
(* For a NULL conn the error S2N_ERR_NULL is reported. If the computation of *)
(* the secret fails, the result is -1 (with the error of the callee, which   *)
(* the statement does not specify), the blob keeps its bytes blob or has its *)
(* fields 0, nothing is wiped, the allocator keeps the live blocks of h and  *)
(* AWS-LC's objects keep their values (evp_kex_frame at NULL). On success    *)
(* AWS-LC's objects other than the four keys keep their values               *)
(* (s2n_evp_keys_frame), the allocator ends with the live blocks of h other  *)
(* than those that the two wipes free (the block of the secret in front of   *)
(* them unless the secret is empty), and those blocks keep their contents,   *)
(* but for the array of the pre-shared keys, whose secrets' blobs are zeroed *)
(* (s2n_pw_wiped).                                                           *)
(*                                                                           *)
(* The statement assumes the preconditions of the four callees (see their    *)
(* specs; s2n_connection_wipe_all_keyshares and                              *)
(* s2n_psk_parameters_wipe_secrets are assumed contracts), and that the      *)
(* connection is apart from the owned regions and from what the function and *)
(* its callees write, and that the blocks of the pre-shared keys' blobs and  *)
(* of their array are not those of the KEM parameters' blobs. The function   *)
(* uses 32 bytes of stack for its frame and, below it, the stack of its      *)
(* callees (at most sk + 384 bytes, for s2n_tls13_compute_pq_shared_secret). *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_compute_ecc_shared_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_compute_pq_shared_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_wipe_all_keyshares_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_parameters_wipe_secrets_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_compute_shared_secret"; "s2n_tls13_compute_ecc_shared_secret";
   "s2n_tls13_compute_pq_shared_secret";
   "s2n_connection_wipe_all_keyshares"; "s2n_psk_parameters_wipe_secrets";
   "s2n_connection_size"; "s2n_connection__psk_params";
   "s2n_connection__config"; "s2n_connection__security_policy_override";
   "s2n_config__security_policy"; "s2n_security_policy__ecc_preferences";
   "s2n_config_size"; "s2n_security_policy_size"; "s2n_wak_sekey";
   "s2n_wak_cekey"; "s2n_wak_skkey"; "s2n_wak_ckkey"; "s2n_wak_spub";
   "s2n_wak_spriv"; "s2n_wak_sss"; "s2n_wak_cpub"; "s2n_wak_cpriv";
   "s2n_wak_css"; "got_EVP_PKEY_free"; "S2N_ERR_NULL"];;

let () = assert (layout "s2n_connection__psk_params" = 1544 &&
                 layout "s2n_ecdhe_server_pkey" = layout "s2n_wak_sekey" &&
                 layout "s2n_ecdhe_client_pkey" = layout "s2n_wak_cekey" &&
                 layout "s2n_kss_hpe_pkey" = layout "s2n_wak_skkey" &&
                 layout "s2n_pqss_cecc_pkey" = layout "s2n_wak_ckkey" &&
                 layout "s2n_pqss_ckss" = layout "s2n_wak_css");;

(* ------------------------------------------------------------------------- *)
(* The secret by the group (the ECDHE secret if ecdhe), the blob of the      *)
(* secret (data p, the sizes, the bytes and the growable flag of a nonempty  *)
(* secret, as in s2n_ecc_evp_compute_shared_secret_spec.ml), the fields of   *)
(* the key shares after s2n_connection_wipe_all_keyshares, and the live      *)
(* blocks that the two wipes keep (those of the blobs of the KEM parameters  *)
(* and of the pre-shared keys' secrets pb freed).                            *)
(* ------------------------------------------------------------------------- *)

let s2n_tcss_secret_gcc13_O2 = new_definition
 `s2n_tcss_secret_gcc13_O2 (ecdhe:bool) (ecc:byte list) (hyb:byte list) =
    if ecdhe then ecc else hyb`;;

let s2n_tcss_blob_gcc13_O2 = new_definition
 `s2n_tcss_blob_gcc13_O2 (b:int64) (p:int64) (sec:byte list) (s:armstate) <=>
    read (memory :> bytes64 b) s = p /\
    read (memory :> bytes32(word_add b (word 8))) s = word(LENGTH sec) /\
    read (memory :> bytes32(word_add b (word 12))) s = word(LENGTH sec) /\
    read (memory :> bytelist(p,LENGTH sec)) s = sec /\
    (if LENGTH sec = 0 then p = word 0
     else bit 0 (read (memory :> bytes8(word_add b (word 16))) s))`;;

let s2n_tcss_wiped_gcc13_O2 = new_definition
 `s2n_tcss_wiped_gcc13_O2 (conn:int64) (b1:num) b2 b3 b4 b5 b6
                          (s:armstate) <=>
    read (memory :> bytes64(word_add conn (word s2n_wak_sekey))) s =
    word 0 /\
    read (memory :> bytes64(word_add conn (word s2n_wak_cekey))) s =
    word 0 /\
    read (memory :> bytes64(word_add conn (word s2n_wak_skkey))) s =
    word 0 /\
    read (memory :> bytes64(word_add conn (word s2n_wak_ckkey))) s =
    word 0 /\
    read (memory :> bytes(word_add conn (word s2n_wak_spub),24)) s =
    (if s2n_blobv_data b1 = word 0 then b1 else 0) /\
    read (memory :> bytes(word_add conn (word s2n_wak_spriv),24)) s =
    (if s2n_blobv_data b2 = word 0 then b2 else 0) /\
    read (memory :> bytes(word_add conn (word s2n_wak_sss),24)) s =
    (if s2n_blobv_data b3 = word 0 then b3 else 0) /\
    read (memory :> bytes(word_add conn (word s2n_wak_cpub),24)) s =
    (if s2n_blobv_data b4 = word 0 then b4 else 0) /\
    read (memory :> bytes(word_add conn (word s2n_wak_cpriv),24)) s =
    (if s2n_blobv_data b5 = word 0 then b5 else 0) /\
    read (memory :> bytes(word_add conn (word s2n_wak_css),24)) s =
    (if s2n_blobv_data b6 = word 0 then b6 else 0)`;;

let s2n_tcss_kept_gcc13_O2 = new_definition
 `s2n_tcss_kept_gcc13_O2 (b1:num) b2 b3 b4 b5 b6 (pb:num list)
                         (l:(int64#num)list) =
    FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data pb))
     (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data [b1; b2; b3; b4; b5; b6]))
             l)`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn shared_secret blob config override cpolicy prefs scurve spkey ccurve
   cpkey mode own peer iana g k pp kssd kssz kss kg kem curve kfirst ksl
   spcurve spk cpcurve cpk spiana cpiana pcurve hown qcurve hpeer piana qiana
   hg hk hpp b1 b2 b3 b4 b5 b6 ad asz aal ag len es fips m h cont pc
   returnaddress stackpointer regions align (heap_repr:H->armstate->bool)
   live alloc free fm ff sk tga msf mmf gkf fcf kcf eff cxf dif spf dvf cff
   pff ka kl (kv:num->int64->kex_obj option) (ko:num->K)
   (dh:num->num->byte list->byte list) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     evp_pkey_get1_ec_key_contract gkf ea el ev sk ka kl kv ko /\
     ec_key_check_contract fcf ea el ev sk ka kl kv ko /\
     ec_key_check_contract kcf ea el ev sk ka kl kv ko /\
     ec_key_free_contract eff ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_new_contract cxf ea el ev sk ka kl kv ko /\
     evp_pkey_ctx_init_contract dif ea el ev sk ka kl kv ko /\
     evp_pkey_derive_set_peer_contract spf ea el ev sk ka kl kv ko /\
     evp_pkey_derive_contract dvf ea el ev sk ka kl kv ko dh /\
     evp_pkey_ctx_free_contract cff ea el ev sk ka kl kv ko /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko /\
     ~(shared_secret = word 0) /\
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
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 416)),sk + 416]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 416)),sk + 416))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (shared_secret,24)) regions /\
     ALL (nonoverlapping (shared_secret,24))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 416)),sk + 416] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el;
            tlsb,libs2n_tls_size; ka,kl; shared_secret,24;
            word_sub stackpointer (word(sk + 416)),sk + 416] /\
          (~(config = word 0)
           ==> nonoverlapping (config,s2n_config_size)
                              (word_sub stackpointer (word(sk + 416)),
                               sk + 416) /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> nonoverlapping
                     ((if override = word 0 then cpolicy else override),
                      s2n_security_policy_size)
                     (word_sub stackpointer (word(sk + 416)),sk + 416))) /\
          (~(scurve = word 0)
           ==> ALL (nonoverlapping (scurve,2))
                [word_sub stackpointer (word(sk + 416)),sk + 416;
                 tlsb,libs2n_tls_size]) /\
          (~(kssd = word 0) ==> MEM (kssd,val kssz) (live h)) /\
          (~(kg = word 0)
           ==> ALL (nonoverlapping (kg,s2n_kem_group_size)) regions /\
               ALL (nonoverlapping (kg,s2n_kem_group_size))
                [tlsb,libs2n_tls_size; ka,kl; shared_secret,24;
                 word_sub stackpointer (word(sk + 416)),sk + 416] /\
               (~(kem = word 0)
                ==> ALL (nonoverlapping
                          (word_add kem
                            (word s2n_kem__shared_secret_key_length),2))
                     regions /\
                    ALL (nonoverlapping
                          (word_add kem
                            (word s2n_kem__shared_secret_key_length),2))
                     [tlsb,libs2n_tls_size; ka,kl; shared_secret,24;
                      word_sub stackpointer (word(sk + 416)),sk + 416])) /\
          (~(spcurve = word 0)
           ==> nonoverlapping (spcurve,2)
                (word_sub stackpointer (word(sk + 416)),sk + 416)) /\
          (~(cpcurve = word 0)
           ==> nonoverlapping (cpcurve,2)
                (word_sub stackpointer (word(sk + 416)),sk + 416)) /\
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
                   (s2n_pw_blobs (cont(ad,val aal)) (val es) (val len))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_compute_shared_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = shared_secret /\
               read (memory :> bytes(shared_secret,24)) s = blob /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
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
                         s = es) /\
               read (memory :> bytes64(word(pc + got_s2n_ecc_curve_none))) s =
               word(pc + data_s2n_ecc_curve_none) /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_get1_EC_KEY))) s = gkf /\
               read (memory :> bytes64(word(pc + got_EC_KEY_check_fips))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_EC_KEY_check_key))) s =
               kcf /\
               read (memory :> bytes64(word(pc + got_EC_KEY_free))) s = eff /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new))) s =
               cxf /\
               read (memory :> bytes64
                      (word(pc + got_EVP_PKEY_derive_init))) s = dif /\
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
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m /\ heap_repr h s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk)
                      (live h) /\
                  read (memory :> bytes(shared_secret,24)) s = blob
                else
                  ?m' h'.
                    read (memory :> bytes(ka,kl)) s = m' /\
                    heap_repr h' s /\
                    (if read X0 s = word 0 then
                       LENGTH(s2n_tcss_secret_gcc13_O2 (kg = word 0)
                               (dh g k pp)
                               (s2n_pqss_secret_gcc13_O2
                                 (curve = word(pc + data_s2n_ecc_curve_none))
                                 (bit 0 kfirst) kss (dh hg hk hpp))) <
                       2 EXP 32 /\
                       (kg = word 0 /\ g = 948
                        ==> ~ALL (\b:byte. b = word 0) (dh g k pp)) /\
                       (~(kg = word 0) /\
                        ~(curve = word(pc + data_s2n_ecc_curve_none)) /\
                        hg = 948
                        ==> ~ALL (\b:byte. b = word 0) (dh hg hk hpp)) /\
                       s2n_evp_keys_frame kv ko m [spkey; cpkey; spk; cpk]
                                          m' /\
                       s2n_tcss_wiped_gcc13_O2 conn b1 b2 b3 b4 b5 b6 s /\
                       ALL (\blk. read (memory :> bytes blk) s =
                                  (if blk = (ad,val aal)
                                   then s2n_pw_wiped (cont blk) (val es)
                                                     (val len)
                                   else cont blk))
                           (s2n_tcss_kept_gcc13_O2 b1 b2 b3 b4 b5 b6
                             (s2n_pw_blobs (cont(ad,val aal)) (val es)
                                           (val len))
                             (live h)) /\
                       ?p. s2n_tcss_blob_gcc13_O2 shared_secret p
                            (s2n_tcss_secret_gcc13_O2 (kg = word 0)
                              (dh g k pp)
                              (s2n_pqss_secret_gcc13_O2
                                (curve = word(pc + data_s2n_ecc_curve_none))
                                (bit 0 kfirst) kss (dh hg hk hpp))) s /\
                           live h' =
                           (if LENGTH(s2n_tcss_secret_gcc13_O2 (kg = word 0)
                                (dh g k pp)
                                (s2n_pqss_secret_gcc13_O2
                                  (curve = word(pc + data_s2n_ecc_curve_none))
                                  (bit 0 kfirst) kss (dh hg hk hpp))) = 0
                            then s2n_tcss_kept_gcc13_O2 b1 b2 b3 b4 b5 b6
                                  (s2n_pw_blobs (cont(ad,val aal)) (val es)
                                                (val len))
                                  (live h)
                            else CONS (p,LENGTH(s2n_tcss_secret_gcc13_O2
                                    (kg = word 0) (dh g k pp)
                                    (s2n_pqss_secret_gcc13_O2
                                      (curve =
                                       word(pc + data_s2n_ecc_curve_none))
                                      (bit 0 kfirst) kss (dh hg hk hpp))))
                                 (s2n_tcss_kept_gcc13_O2 b1 b2 b3 b4 b5 b6
                                   (s2n_pw_blobs (cont(ad,val aal)) (val es)
                                                 (val len))
                                   (live h)))
                     else
                       read X0 s = word 0xffffffff /\
                       evp_kex_frame kv ko m (word 0) m' /\
                       live h' = live h /\
                       ALL (\blk. read (memory :> bytes blk) s = cont blk)
                           (live h) /\
                       (read (memory :> bytes(shared_secret,24)) s = blob \/
                        read (memory :> bytes64 shared_secret) s = word 0 /\
                        read (memory :> bytes32
                               (word_add shared_secret (word 8))) s =
                        word 0 /\
                        read (memory :> bytes32
                               (word_add shared_secret (word 12))) s =
                        word 0 /\
                        read (memory :> bytes8
                               (word_add shared_secret (word 16))) s =
                        word 0))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 416)),sk + 416)]
            else MAYCHANGE [memory :> bytes(shared_secret,24);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 416)),sk + 416);
                            memory :> bytes(word_add conn
                                              (word s2n_wak_sekey),8);
                            memory :> bytes(word_add conn
                                              (word s2n_wak_cekey),8);
                            memory :> bytes(word_add conn
                                              (word s2n_wak_skkey),8);
                            memory :> bytes(word_add conn
                                              (word s2n_wak_ckkey),8);
                            memory :> bytes(word_add conn
                                             (word s2n_wak_spub),24);
                            memory :> bytes(word_add conn
                                             (word s2n_wak_spriv),24);
                            memory :> bytes(word_add conn
                                             (word s2n_wak_sss),24);
                            memory :> bytes(word_add conn
                                             (word s2n_wak_cpub),24);
                            memory :> bytes(word_add conn
                                             (word s2n_wak_cpriv),24);
                            memory :> bytes(word_add conn
                                             (word s2n_wak_css),24)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_TLS13_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
