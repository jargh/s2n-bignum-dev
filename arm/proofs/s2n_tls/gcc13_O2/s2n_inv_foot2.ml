(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* READ SETS AND AGREEMENT LEMMAS OF THE INVARIANT, SECOND BATCH.            *)
(*                                                                           *)
(* As s2n_inv_foot.ml: for a part P of the invariant that reads memory, the  *)
(* list s2n_fpl_P of the regions that it reads (with the pointers followed   *)
(* from the state s) and the lemma                                           *)
(*     s2n_agree (s2n_fpl_P args s) s s' ==> (P args s' <=> P args s)        *)
(* for two states that agree on the list. This file: the buffers, the        *)
(* signature scheme, the stored suite, the choices, the key exchange, the    *)
(* state of the hello handlers (s2n_int_fresh), the output buffer, the       *)
(* session keys, the position of an event in flight (the fields of the state *)
(* machine, with the lemmas that change the flag negotiate_in_use), the      *)
(* configuration scope (s2n_cfg_ok: the fields of the connection, the        *)
(* configuration, the map, the policy and its predicates, the default        *)
(* certificates) and the heap conjunct (s2n_int_heap).                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_eq.ml";;

(* the six stuffers of s2n_int_bufs and the views of in and buffer_in *)
let s2n_fpl_bufs6 = new_definition
 `s2n_fpl_bufs6 (conn:int64) : (int64#num)list =
    APPEND (s2n_fpl_bufs conn)
           (s2n_fp_stuffer (word_add conn (word
             s2n_connection__handshake__io)))`;;

let S2N_AGREE_BUFS = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_bufs6 conn) s s'
     ==> (s2n_int_bufs conn live h s' <=> s2n_int_bufs conn live h s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_bufs6; s2n_fpl_bufs; s2n_fp_stuffer]
   [s2n_int_bufs; s2n_int_stuffer; ALL] []);;

(* the signature scheme *)
let s2n_fpl_scheme = new_definition
 `s2n_fpl_scheme (conn:int64) : (int64#num)list =
    [word_add conn
       (word s2n_connection__handshake_params__server_cert_sig_scheme),8]`;;

let S2N_AGREE_SCHEME = prove
 (`!pc (conn:int64) ms (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_scheme conn) s s'
     ==> (s2n_int_scheme pc conn ms s' <=> s2n_int_scheme pc conn ms s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_scheme] [s2n_int_scheme] []);;

(* the stored suite and the curves of the key exchange *)
let s2n_fpl_suite = new_definition
 `s2n_fpl_suite (conn:int64) (s:armstate) : (int64#num)list =
    APPEND (s2n_fpl_roots conn s)
     (APPEND (s2n_fp_suite conn s)
      (APPEND [word_add conn
                 (word s2n_connection__kex_params__server_ecc_evp_params),8;
               word_add conn
                 (word s2n_connection__kex_params__client_ecc_evp_params),8;
               word_add conn (word s2n_connection__initial),8;
               word_add (read (memory :> bytes64
                          (word_add conn (word s2n_connection__initial))) s)
                 (word s2n_crypto_parameters__cipher_suite),8]
              (s2n_fpl_pol conn s)))`;;

let S2N_AGREE_SUITE = prove
 (`!pc (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_suite conn s) s s'
     ==> (s2n_int_suite pc conn s' <=> s2n_int_suite pc conn s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_suite; s2n_fpl_roots; s2n_fp_suite]
   [s2n_int_suite; ALL; s2n_fp_be16]
   [S2N_POL_CURVE_LIST_EQ]);;

(* the choices: the suite, the curve, the scheme, the certificate *)
let s2n_fpl_choice = new_definition
 `s2n_fpl_choice (ms:(byte list)list) (conn:int64) (s:armstate) :
    (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    APPEND (s2n_fpl_roots conn s)
     (APPEND [word_add conn
                (word s2n_connection__handshake_params__our_chain_and_key),8]
      (APPEND (s2n_fp_default_certs config)
       (APPEND (s2n_fp_suite conn s) (s2n_fp_choice ms conn s))))`;;

let S2N_AGREE_CHOICE = prove
 (`!cfg (conn:int64) ms (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_choice ms conn s) s s'
     ==> (s2n_int_choice cfg conn ms s' <=> s2n_int_choice cfg conn ms s)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `ms:(byte list)list = []` THEN
  S2N_AGREE_BODY_TAC [s2n_fpl_choice; s2n_fpl_roots; s2n_fp_suite;
                      s2n_fp_choice]
   [s2n_int_choice; s2n_conn_suite; MAP]
   [S2N_AGREE_DEFAULT_CERTS; S2N_AGREE_BE16]);;

(* the key exchange: the key objects, the curves and AWS-LC's region *)
let s2n_fpl_kex = new_definition
 `s2n_fpl_kex (ka:int64) (kl:num) (conn:int64) (s:armstate) :
    (int64#num)list =
    APPEND [word_add conn
              (word (s2n_connection__kex_params__server_ecc_evp_params +
                     s2n_ecc_evp_params__evp_pkey)),8;
            word_add conn
              (word (s2n_connection__kex_params__client_ecc_evp_params +
                     s2n_ecc_evp_params__evp_pkey)),8;
            word_add conn
              (word (s2n_connection__kex_params__server_ecc_evp_params +
                     s2n_ecc_evp_params__negotiated_curve)),8;
            word_add conn
              (word (s2n_connection__kex_params__client_ecc_evp_params +
                     s2n_ecc_evp_params__negotiated_curve)),8;
            word_add conn (word (
  s2n_connection__kex_params__server_kem_group_params__ecc_params +
  s2n_ecc_evp_params__evp_pkey)),8]
      (APPEND (s2n_fp_kex conn s) [ka,kl])`;;

let S2N_AGREE_KEX = prove
 (`!P ka kl kv (conn:int64) ms fl ss (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_kex ka kl conn s) s s'
     ==> (s2n_int_kex P ka kl kv conn ms fl ss s' <=>
          s2n_int_kex P ka kl kv conn ms fl ss s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_kex; s2n_fp_kex] [s2n_int_kex] []);;

(* the state of the handshake that the handlers of the hello find *)
let s2n_fpl_fresh_c = new_definition
 `s2n_fpl_fresh_c (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__client_hello__callback_invoked),1;
     word_add conn (word s2n_connection__config),8;
     word_add conn
       (word s2n_connection__handshake_params__exact_sni_matches),64;
     word_add conn
       (word s2n_connection__handshake_params__exact_sni_match_exists),1;
     word_add conn
       (word s2n_connection__handshake_params__wc_sni_match_exists),1;
     word_add conn (word s2n_connection__server_name),1;
     word_add conn (word s2n_connection__extension_requests_received),3;
     word_add conn
       (word s2n_connection__kex_params__server_ecc_evp_params),8;
     word_add conn
       (word s2n_connection__kex_params__mutually_supported_curves),8;
     word_add conn
       (word (s2n_connection__kex_params__mutually_supported_curves + 8)),8;
     word_add conn
       (word (s2n_connection__kex_params__mutually_supported_curves + 16)),8;
     word_add conn
       (word (s2n_connection__kex_params__mutually_supported_curves + 24)),8;
     word_add conn
       (word s2n_connection__kex_params__client_ecc_evp_params),8;
     word_add conn
       (word (s2n_connection__kex_params__client_ecc_evp_params +
              s2n_ecc_evp_params__evp_pkey)),8;
     word_add conn (word s2n_connection__handshake__client_hello_received),1;
     word_add conn (word s2n_connection__actual_protocol_version),1;
     word_add conn (word s2n_connection__server_protocol_version),1;
     word_add conn (word s2n_connection__psk_params__chosen_psk),8;
     word_add conn (word s2n_connection__server_name),
       s2n_connection__server_name_size;
     word_add conn
       (word s2n_connection__handshake__early_data_async_state__conn),8;
     word_add conn (word s2n_connection__client_hello),832;
     word_add conn
       (word s2n_connection__handshake_params__peer_sig_scheme_list__len),1;
     word_add conn (word(s2n_connection__server_name + 255)),1;
     word_add conn
       (word (s2n_connection__kex_params__client_kem_group_params + 16)),72;
     word_add conn
       (word (s2n_connection__kex_params__client_kem_group_params + 96)),8;
     word_add conn (word s2n_kem_srv_pkey),8;
     word_add conn
       (word (s2n_connection__kex_params__server_kem_group_params + 16)),72]`;;

let s2n_fpl_fresh_sni = new_definition
 `s2n_fpl_fresh_sni (conn:int64) (s:armstate) : (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    APPEND
     (MAP (\k. (word_add conn
                 (word(s2n_connection__handshake_params__exact_sni_matches +
                       8 * k)),8)) [0;1;2;3;4;5;6;7])
     (MAP (\k. (word_add config
                 (word(s2n_config__default_certs_by_type + 8 * (k MOD 4))),8))
          [0;1;2;3;4;5;6;7])`;;

let s2n_fpl_fresh_curves = new_definition
 `s2n_fpl_fresh_curves (conn:int64) (s:armstate) : (int64#num)list =
    APPEND
     (MAP (\j. (word_add conn
                 (word(s2n_connection__kex_params__mutually_supported_curves +
                       8 * j)),8)) [0;1;2;3])
     (MAP (\j. (read (memory :> bytes64
               (word_add conn
                 (word(s2n_connection__kex_params__mutually_supported_curves +
                       8 * j)))) s,2)) [0;1;2;3])`;;

let s2n_fpl_fresh = new_definition
 `s2n_fpl_fresh (conn:int64) (s:armstate) : (int64#num)list =
    APPEND (s2n_fpl_fresh_c conn)
     (APPEND (s2n_fpl_fresh_sni conn s)
      (APPEND (s2n_fpl_fresh_curves conn s) (s2n_fpl_pol conn s)))`;;

let S2N_AGREE_FRESH = prove
 (`!(conn:int64) ms (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_fresh conn s) s s'
     ==> (s2n_int_fresh conn ms s' <=> s2n_int_fresh conn ms s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_fresh; s2n_fpl_fresh_c; s2n_fpl_fresh_sni;
                      s2n_fpl_fresh_curves; MAP]
   [s2n_int_fresh; s2n_sni_ptr; ALL; MAP] [S2N_POL_CURVE_LIST_EQ]);;

(* the output buffer and the first send *)
let s2n_fpl_int_out = new_definition
 `s2n_fpl_int_out (conn:int64) (s:armstate) : (int64#num)list =
    let ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s in
    APPEND (s2n_fp_stuffer (word_add conn (word s2n_connection__out)))
     [word_add (word_add conn (word s2n_connection__out)) (word 12),4;
      word_add (word_add conn (word s2n_connection__out)) (word 16),1;
      word_add conn (word s2n_connection__max_outgoing_fragment_length),2;
      word_add conn (word s2n_connection__initial),8;
      word_add conn (word s2n_connection__server),8;
      word_add conn (word s2n_connection__client),8;
      word_add ini (word s2n_crypto_parameters__cipher_suite),8;
      word_add ini (word s2n_crypto_parameters__server_sequence_number),8]`;;

let S2N_AGREE_INT_OUT = prove
 (`!pc (conn:int64) live (h:H) g (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_int_out conn s) s s'
     ==> (s2n_int_out pc conn live h g s' <=> s2n_int_out pc conn live h g s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_int_out; s2n_fp_stuffer] [s2n_int_out] []);;

(* the session keys of a completed handshake *)
let s2n_fpl_rel_keys = new_definition
 `s2n_fpl_rel_keys (ka:int64) (kl:num) (conn:int64) (s:armstate) :
    (int64#num)list =
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s in
    [word_add conn (word s2n_connection__secure),8;
     word_add sec (word s2n_crypto_parameters__server_key__evp_aead_ctx),8;
     word_add sec (word s2n_crypto_parameters__client_key__evp_aead_ctx),8;
     word_add sec (word s2n_crypto_parameters__server_implicit_iv),12;
     word_add sec (word s2n_crypto_parameters__client_implicit_iv),12;
     word_add sec (word s2n_crypto_parameters__server_sequence_number),8;
     word_add sec (word s2n_crypto_parameters__client_sequence_number),8;
     ka,kl]`;;

let S2N_AGREE_REL_KEYS = prove
 (`!P aeadv ka kl (conn:int64) ms ss (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_rel_keys ka kl conn s) s s'
     ==> (s2n_rel_keys P aeadv ka kl conn ms ss s' <=>
          s2n_rel_keys P aeadv ka kl conn ms ss s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_rel_keys] [s2n_rel_keys] []);;

(* the position of an event in flight *)
let s2n_fpl_pos = new_definition
 `s2n_fpl_pos (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__handshake__state_machine),4;
     word_add conn (word s2n_connection__handshake__handshake_type),4;
     word_add conn (word s2n_connection__handshake__message_number),4]`;;

let S2N_AGREE_FL_POS = prove
 (`!(conn:int64) tr fl (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pos conn) s s'
     ==> (s2n_srv_fl_pos conn tr fl s' <=> s2n_srv_fl_pos conn tr fl s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_pos] [s2n_srv_fl_pos] []);;

(* the fields without the flag, and the flip of the flag *)
let s2n_fpl_fields_nf = new_definition
 `s2n_fpl_fields_nf (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__mode),4;
     word_add conn (word s2n_connection__handshake__state_machine),4;
     word_add conn (word s2n_connection__handshake__handshake_type),4;
     word_add conn (word s2n_connection__handshake__message_number),4;
     word_add conn (word s2n_connection__actual_protocol_version),1]`;;

let S2N_FIELDS_FLIP_IN = prove
 (`!(conn:int64) tr (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_fields_nf conn) s s' /\
     read (memory :> bytes8
       (word_add conn (word s2n_connection__negotiate_in_use))) s' = word 1 /\
     s2n_srv_fields conn tr s
     ==> s2n_srv_fields_in conn tr s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_fields; s2n_srv_fields_in] THEN
  S2N_AGREE_BODY_TAC [s2n_fpl_fields_nf] [] []);;

let S2N_FIELDS_FLIP_OUT = prove
 (`!(conn:int64) tr (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_fields_nf conn) s s' /\
     read (memory :> bytes8
       (word_add conn (word s2n_connection__negotiate_in_use))) s' = word 0 /\
     s2n_srv_fields_in conn tr s
     ==> s2n_srv_fields conn tr s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_fields; s2n_srv_fields_in] THEN
  S2N_AGREE_BODY_TAC [s2n_fpl_fields_nf] [] []);;

(* generic helpers *)
let S2N_ALL_CONG = prove
 (`!(P:A->bool) (Q:A->bool) (l:A list).
     (!x. MEM x l ==> (P x <=> Q x)) ==> (ALL P l <=> ALL Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; MEM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(P:A->bool) h <=> Q h` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ALL (P:A->bool) t <=> ALL Q t` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_AGREE_ITLIST_MEM = prove
 (`!(f:A->(int64#num)list) (l:A list) (p:A) (s:armstate) (s':armstate).
     s2n_agree (ITLIST (\x acc. APPEND (f x) acc) l ([]:(int64#num)list))
               s s' /\ MEM p l
     ==> s2n_agree (f p) s s'`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; ITLIST] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_AGREE_APPEND] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ----------------------------------------------------------------------- *)
(* The read sets.                                                          *)
(* ----------------------------------------------------------------------- *)

(* the fields of the connection that s2n_cfg_ok reads (the fields of the   *)
(* configuration are in the block of the configuration, s2n_fp_config)     *)
let s2n_fpl_cfgok_c = new_definition
 `s2n_fpl_cfgok_c (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__config),8;
     word_add conn (word s2n_connection__client_cert_auth_type_overridden),1;
     word_add conn (word s2n_connection__client_cert_auth_type),4;
     word_add conn (word s2n_connection__psk_params__psk_list__len),4;
     word_add conn (word s2n_connection__key_update_pending),4;
     word_add conn (word s2n_connection__recv_buffering),1;
     word_add conn (word s2n_connection__quic_enabled),1;
     word_add conn (word s2n_connection__dynamic_buffers),1;
     word_add conn
       (word s2n_connection__server_max_early_data_size_overridden),1;
     word_add conn (word s2n_connection__handshake__paused),1;
     word_add conn (word s2n_connection__handshake__end_of_messages),4;
     word_add conn (word s2n_connection__deserialized_conn),1;
     word_add conn (word s2n_connection__secret_cb),8;
     word_add conn (word s2n_connection__async_offload_op__op_data_free),8;
     word_add conn (word s2n_connection__application_protocol),
       s2n_connection__application_protocol_size;
     word_add conn (word s2n_connection__our_quic_transport_parameters__size),
       4;
     word_add conn (word s2n_connection__negotiated_mfl_code),1;
     word_add conn (word s2n_connection__handshake__async_state),4;
     word_add conn (word s2n_connection__kex_params__server_kem_group_params),
       8;
     word_add conn
       (word s2n_connection__kex_params__server_kem_group_params__kem_params),
       8;
     word_add conn
       (word s2n_connection__kex_params__server_kem_group_params__ecc_params),
       8;
     word_add conn (word s2n_connection__kex_params__client_kem_group_params),
       8;
     word_add conn
       (word s2n_connection__kex_params__client_kem_group_params__kem_params),
       8;
     word_add conn
       (word s2n_connection__kex_params__client_kem_group_params__ecc_params),
       8;
     word_add conn (word s2n_connection__multirecord_send),1;
     word_add conn (word s2n_connection__ktls_send_enabled),1;
     word_add conn
       (word s2n_connection__application_protocols_overridden__size),4;
     word_add conn (word s2n_connection__corked_io),1;
     word_add conn (word s2n_connection__managed_send_io),1;
     word_add conn (word s2n_connection__managed_recv_io),1;
     word_add conn (word s2n_connection__reader_warning_out),1;
     word_add conn (word s2n_connection__early_data_expected),1;
     word_add conn (word s2n_connection__handshake__renegotiation),1;
     word_add conn (word s2n_connection__cookie__data),8;
     word_add conn (word s2n_connection__cookie__size),4]`;;

(* the fields of a default certificate (a chain-and-key struct) that       *)
(* s2n_cfg_ok reads, and what it says about them                           *)
let s2n_cfgok_cert_fields = new_definition
 `s2n_cfgok_cert_fields (p:num#int64) (s:armstate) : (int64#num)list =
    let pkey = read (memory :> bytes64
                (word_add (SND p)
                  (word s2n_cert_chain_and_key__private_key))) s in
    [word_add (SND p) (word s2n_cert_chain_and_key__ocsp_status__size),4;
     word_add (SND p) (word s2n_cert_chain_and_key__sct_list__size),4;
     word_add (SND p) (word s2n_cert_chain_and_key__private_key),8;
     word_add pkey (word s2n_pkey__pkey),8;
     word_add pkey (word s2n_pkey__size),8;
     word_add pkey (word s2n_pkey__sign),8]`;;

let s2n_cfgok_cert_ok = new_definition
 `s2n_cfgok_cert_ok (pc:num) (p:num#int64) (s:armstate) <=>
    read (memory :> bytes32
           (word_add (SND p)
             (word s2n_cert_chain_and_key__ocsp_status__size))) s =
    word 0 /\
    read (memory :> bytes32
           (word_add (SND p)
             (word s2n_cert_chain_and_key__sct_list__size))) s =
    word 0 /\
    (let pkey = read (memory :> bytes64
                  (word_add (SND p)
                    (word s2n_cert_chain_and_key__private_key))) s in
     ~(read (memory :> bytes64
          (word_add pkey (word s2n_pkey__pkey))) s = word 0) /\
     read (memory :> bytes64
       (word_add pkey (word s2n_pkey__size))) s =
     word(pc + s2n_pkey_evp_size) /\
     read (memory :> bytes64
       (word_add pkey (word s2n_pkey__sign))) s =
     word(pc + s2n_pkey_evp_sign))`;;

(* the default certificates of the configuration of the connection *)
let s2n_fpl_cfgok_certs = new_definition
 `s2n_fpl_cfgok_certs (conn:int64) (s:armstate) : (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    ITLIST (\p acc. APPEND (s2n_cfgok_cert_fields p s) acc)
           (s2n_default_certs config s) ([]:(int64#num)list)`;;

(* the read set of s2n_cfg_ok: its fields of the connection, the block of  *)
(* the configuration, the map of domain names behind it (s2n_fp_cfg_ok),   *)
(* the chain of the security policy, the fields of the default             *)
(* certificates and the data of the image (the table of the policies)      *)
let s2n_fpl_cfg_ok = new_definition
 `s2n_fpl_cfg_ok (pc:num) (conn:int64) (s:armstate) : (int64#num)list =
    APPEND (s2n_fpl_cfgok_c conn)
     (APPEND (s2n_fp_config conn s)
      (APPEND (s2n_fp_cfg_ok conn s)
       (APPEND (s2n_fpl_pol conn s)
        (APPEND (s2n_fpl_cfgok_certs conn s) (s2n_fpl_env pc)))))`;;

(* ----------------------------------------------------------------------- *)
(* The fields of a default certificate.                                    *)
(* ----------------------------------------------------------------------- *)

let S2N_CFGOK_CERT_AGREE = prove
 (`!pc (p:num#int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_cfgok_cert_fields p s) s s'
     ==> (s2n_cfgok_cert_ok pc p s' <=> s2n_cfgok_cert_ok pc p s)`,
  S2N_AGREE_LEAF_TAC [s2n_cfgok_cert_fields] [s2n_cfgok_cert_ok] []);;

let S2N_CFGOK_CERTS_AGREE = prove
 (`!pc (certs:(num#int64)list) (s:armstate) (s':armstate).
     s2n_agree (ITLIST (\p acc. APPEND (s2n_cfgok_cert_fields p s) acc)
                       certs ([]:(int64#num)list)) s s'
     ==> (ALL (\p. s2n_cfgok_cert_ok pc p s') certs <=>
          ALL (\p. s2n_cfgok_cert_ok pc p s) certs)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ALL_CONG THEN
  X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC S2N_CFGOK_CERT_AGREE THEN
  MP_TAC(ISPECL [`\p:num#int64. s2n_cfgok_cert_fields p (s:armstate)`;
                 `certs:(num#int64)list`; `p:num#int64`; `s:armstate`;
                 `s':armstate`] S2N_AGREE_ITLIST_MEM) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[]);;

(* the form of the statement of s2n_cfg_ok: the reads normalised and the   *)
(* body unfolded (the lemma for the tactic of the leaf lemmas)              *)
let S2N_CFGOK_CERTS_AGREE_N =
  REWRITE_RULE (S2N_RD_NORM @ [s2n_cfgok_cert_ok; LET_DEF; LET_END_DEF])
    S2N_CFGOK_CERTS_AGREE;;

(* ----------------------------------------------------------------------- *)
(* The chain of the security policy: the lists of pointers and the fields  *)
(* of the suites.                                                          *)
(* ----------------------------------------------------------------------- *)

let S2N_POL_ARR_LENGTH = prove
 (`!n (arr:int64) (s:armstate). LENGTH (s2n_pol_arr arr n s) = n`,
  INDUCT_TAC THEN REWRITE_TAC[s2n_pol_arr; LENGTH] THEN
  ASM_REWRITE_TAC[]);;

let S2N_POL_SUITE_LIST_LENGTH = prove
 (`!(conn:int64) (s:armstate).
     LENGTH (s2n_pol_suite_list conn s) =
     val(read (memory :> bytes16 (s2n_pol_cp conn s)) s)`,
  REWRITE_TAC[s2n_pol_suite_list; LET_DEF; LET_END_DEF; S2N_POL_ARR_LENGTH]);;

let S2N_ITLIST_SUITE_MEM = prove
 (`!(l:int64 list) (s:armstate) (cs:int64).
     MEM cs l
     ==> MEM (cs,s2n_cipher_suite_size)
             (ITLIST (\cs acc. APPEND (s2n_pol_suite_regions cs s) acc) l
                     ([]:(int64#num)list))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; ITLIST; MEM_APPEND] THEN
  REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[s2n_pol_suite_regions; LET_DEF; LET_END_DEF; MEM;
                    PAIR_EQ];
    DISJ2_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_POL_SUITE_MEM_REGIONS = prove
 (`!(conn:int64) (s:armstate) (cs:int64).
     MEM cs (s2n_pol_suite_list conn s)
     ==> MEM (cs,s2n_cipher_suite_size) (s2n_pol_regions conn s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s2n_pol_suite_list (conn:int64) (s:armstate)`;
                `s:armstate`; `cs:int64`] S2N_ITLIST_SUITE_MEM) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND] THEN
  MESON_TAC[]);;

(* the bytes of a suite of the policy are the same at two states that      *)
(* agree on the chain                                                      *)
let S2N_POL_SUITE_BYTES_AGREE = prove
 (`!(conn:int64) (s:armstate) (s':armstate) (cs:int64) k m.
     s2n_agree (s2n_fpl_pol conn s) s s' /\
     MEM cs (s2n_pol_suite_list conn s) /\ k + m <= s2n_cipher_suite_size
     ==> read (memory :> bytes(word_add cs (word k),m)) s' =
         read (memory :> bytes(word_add cs (word k),m)) s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes(cs:int64,s2n_cipher_suite_size)) (s':armstate) =
    read (memory :> bytes(cs,s2n_cipher_suite_size)) (s:armstate)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_AGREE_MEM THEN
    EXISTS_TAC `s2n_fpl_pol (conn:int64) (s:armstate)` THEN
    CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[s2n_fpl_pol; MEM_APPEND] THEN DISJ2_TAC THEN
      MATCH_MP_TAC S2N_POL_SUITE_MEM_REGIONS THEN ASM_REWRITE_TAC[]];
    MP_TAC(SPECL [`s:armstate`; `s':armstate`; `cs:int64`; `k:num`;
                  `(s2n_cipher_suite_size:num)`; `m:num`]
                 S2N_AGREE_SUBREG) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_POL_SUITE_READ64_AGREE = prove
 (`!(conn:int64) (s:armstate) (s':armstate) (cs:int64) k.
     s2n_agree (s2n_fpl_pol conn s) s s' /\
     MEM cs (s2n_pol_suite_list conn s) /\ k + 8 <= s2n_cipher_suite_size
     ==> read (memory :> bytes64 (word_add cs (word k))) s' =
         read (memory :> bytes64 (word_add cs (word k))) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_RD64] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`; `cs:int64`;
                `k:num`; `8`] S2N_POL_SUITE_BYTES_AGREE) THEN
  ASM_REWRITE_TAC[]);;

let S2N_POL_SUITE_READ8_AGREE = prove
 (`!(conn:int64) (s:armstate) (s':armstate) (cs:int64) k.
     s2n_agree (s2n_fpl_pol conn s) s s' /\
     MEM cs (s2n_pol_suite_list conn s) /\ k + 1 <= s2n_cipher_suite_size
     ==> read (memory :> bytes8 (word_add cs (word k))) s' =
         read (memory :> bytes8 (word_add cs (word k))) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_RD8] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`; `cs:int64`;
                `k:num`; `1`] S2N_POL_SUITE_BYTES_AGREE) THEN
  ASM_REWRITE_TAC[]);;

let S2N_POL_REGIONS_MEM_BASE = prove
 (`!(conn:int64) (s:armstate).
     MEM (s2n_policy_of conn s,s2n_security_policy_size)
         (s2n_pol_regions conn s) /\
     MEM (s2n_pol_cp conn s,s2n_cipher_preferences_size)
         (s2n_pol_regions conn s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM;
              PAIR_EQ]);;

(* everything about the chain that the equalities of the lists give *)
let S2N_POL_ALL_EQ = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> s2n_policy_of conn s' = s2n_policy_of conn s /\
         s2n_pol_cp conn s' = s2n_pol_cp conn s /\
         s2n_pol_gp conn s' = s2n_pol_gp conn s /\
         s2n_pol_suite_list conn s' = s2n_pol_suite_list conn s /\
         read (memory :> bytes(s2n_pol_cp conn s,2)) s' =
         read (memory :> bytes(s2n_pol_cp conn s,2)) s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `s2n_agree (s2n_fpl_polbase (conn:int64) (s:armstate)) s s' /\
    s2n_agree (s2n_pol_regions conn s) s s'`
   STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_agree (s2n_fpl_pol (conn:int64) (s:armstate)) s s'` THEN
    REWRITE_TAC[s2n_fpl_pol; S2N_AGREE_APPEND];
    ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_POL_REGIONS_MEM_BASE) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes(s2n_policy_of (conn:int64) (s:armstate),
                          s2n_security_policy_size)) (s':armstate) =
    read (memory :> bytes(s2n_policy_of conn s,s2n_security_policy_size)) s`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_AGREE_MEM THEN
    EXISTS_TAC `s2n_pol_regions (conn:int64) (s:armstate)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(s2n_pol_cp (conn:int64) (s:armstate),
                          s2n_cipher_preferences_size)) (s':armstate) =
    read (memory :> bytes(s2n_pol_cp conn s,s2n_cipher_preferences_size)) s`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_AGREE_MEM THEN
    EXISTS_TAC `s2n_pol_regions (conn:int64) (s:armstate)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes(s2n_pol_cp (conn:int64) (s:armstate),2))
         (s':armstate) =
    read (memory :> bytes(s2n_pol_cp conn s,2)) s`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:armstate`; `s':armstate`;
                  `s2n_pol_cp (conn:int64) (s:armstate)`; `0`;
                  `(s2n_cipher_preferences_size:num)`; `2`]
                 S2N_AGREE_SUBREG) THEN
    REWRITE_TAC[WORD_ADD_0] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `conn:int64`]
               S2N_POL_BASE_EQ) THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `conn:int64`]
               S2N_POL_PTRS_EQ) THEN
  MP_TAC(SPECL [`s:armstate`; `s':armstate`; `conn:int64`]
               S2N_POL_SUITE_LIST_EQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ----------------------------------------------------------------------- *)
(* The predicates about the policy.                                        *)
(* ----------------------------------------------------------------------- *)

let S2N_AGREE_POL_STATIC = prove
 (`!pc (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> (s2n_pol_static pc conn s' <=> s2n_pol_static pc conn s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_pol; s2n_pol_regions] [s2n_pol_static]
    [S2N_POL_REGIONS_EQ; S2N_POL_DATA_REGIONS_EQ]);;

let S2N_AGREE_POL_CLOSED = prove
 (`!pc (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> (s2n_pol_closed pc conn s' <=> s2n_pol_closed pc conn s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_pol; s2n_pol_regions] [s2n_pol_closed]
    [S2N_POL_SUITE_LIST_EQ; S2N_POL_SCHEME_LIST_EQ; S2N_POL_CURVE_LIST_EQ]);;

let S2N_AGREE_POL_NO_SPG = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> (s2n_pol_no_spg conn s' <=> s2n_pol_no_spg conn s)`,
  S2N_AGREE_CASE_TAC `s2n_pol_gp (conn:int64) (s:armstate) = word 0`
    [s2n_fpl_pol; s2n_pol_regions] [s2n_pol_no_spg]
    [S2N_POL_BASE_EQ; S2N_POL_PTRS_EQ]);;

let S2N_AGREE_POL_ECC_LE4 = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> (s2n_pol_ecc_le4 conn s' <=> s2n_pol_ecc_le4 conn s)`,
  S2N_AGREE_CASE_TAC `s2n_pol_ep (conn:int64) (s:armstate) = word 0`
    [s2n_fpl_pol; s2n_pol_regions] [s2n_pol_ecc_le4]
    [S2N_POL_BASE_EQ; S2N_POL_PTRS_EQ]);;

let S2N_AGREE_POL_NO_RSA = prove
 (`!pc (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> (s2n_pol_no_rsa pc conn s' <=> s2n_pol_no_rsa pc conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_POL_ALL_EQ) THEN
  REWRITE_TAC[s2n_pol_no_rsa] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_ALL_CONG THEN
  X_GEN_TAC `cs:int64` THEN DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`; `cs:int64`;
                `(s2n_cipher_suite__key_exchange_alg:num)`]
               S2N_POL_SUITE_READ64_AGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_AGREE_POL_ECDHE_ONLY = prove
 (`!pc (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> (s2n_pol_ecdhe_only pc conn s' <=> s2n_pol_ecdhe_only pc conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_POL_ALL_EQ) THEN
  REWRITE_TAC[s2n_pol_ecdhe_only] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_ALL_CONG THEN
  X_GEN_TAC `cs:int64` THEN DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`; `cs:int64`;
                `(s2n_cipher_suite__key_exchange_alg:num)`]
               S2N_POL_SUITE_READ64_AGREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* ----------------------------------------------------------------------- *)
(* The TLS 1.3 support of the policy: the congruence of the predicate of   *)
(* the callee, and the agreement.                                          *)
(* ----------------------------------------------------------------------- *)

let S2N_MINIMAL_LT = prove
 (`!n (f:num->int64) (x:int64).
     (?i. i < n /\ f i = x) ==> (minimal i. i < n /\ f i = x) < n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `\i. i < n /\ (f:num->int64) i = x` MINIMAL) THEN
  REWRITE_TAC[] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_SPS_CONG = prove
 (`!(policy:int64) n (pol:num->int64) (pol':num->int64) (fl:num->byte)
    (fl':num->byte) (cp:int64) (cnt:int16) (mrv:num->byte)
    (mrv':num->byte).
     (!i. i < n ==> pol' i = pol i /\ fl' i = fl i) /\
     (!j. j < val cnt ==> mrv' j = mrv j)
     ==> (s2n_sps_supports_tls13_gcc13_O2 policy n pol' fl' cp cnt mrv' <=>
          s2n_sps_supports_tls13_gcc13_O2 policy n pol fl cp cnt mrv)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_sps_supports_tls13_gcc13_O2] THEN
  ASM_CASES_TAC `policy:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\i. i < n /\ (pol':num->int64) i = policy) =
    (\i. i < n /\ (pol:num->int64) i = policy)` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN BETA_TAC THEN
    ASM_CASES_TAC `i:num < n` THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `?i. i < n /\ (pol:num->int64) i = policy` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
      `(minimal i. i < n /\ (pol:num->int64) i = policy) < n` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_MINIMAL_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
      `(fl':num->byte)(minimal i. i < n /\ (pol:num->int64) i = policy) =
       fl(minimal i. i < n /\ pol i = policy)`
      (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

(* the entries of the table of the named policies, inside the data of the  *)
(* image                                                                   *)
let S2N_AGREE_POLSEL_ENTRY = prove
 (`!pc (s:armstate) (s':armstate).
     read (memory :> bytes(word(pc + libs2n_data):int64,libs2n_data_size))
          s' =
     read (memory :> bytes(word(pc + libs2n_data):int64,libs2n_data_size)) s
     ==> !i. i < 216
             ==> read (memory :> bytes64
                   (word(pc + data_security_policy_selection + 24 * i + 8)))
                   s' =
                 read (memory :> bytes64
                   (word(pc + data_security_policy_selection + 24 * i + 8)))
                   s /\
                 read (memory :> bytes8
                   (word(pc + data_security_policy_selection + 24 * i + 16)))
                   s' =
                 read (memory :> bytes8
                   (word(pc + data_security_policy_selection + 24 * i + 16)))
                   s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[S2N_RD64] THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`s:armstate`; `s':armstate`; `pc + libs2n_data`;
                  `libs2n_data_size:num`;
                  `pc + data_security_policy_selection + 24 * i + 8`; `8`]
                 S2N_AGREE_SUB_NUM);
    REWRITE_TAC[S2N_RD8] THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`s:armstate`; `s':armstate`; `pc + libs2n_data`;
                  `libs2n_data_size:num`;
                  `pc + data_security_policy_selection + 24 * i + 16`; `1`]
                 S2N_AGREE_SUB_NUM)] THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN ASM_ARITH_TAC;
     DISCH_THEN ACCEPT_TAC]));;

let S2N_AGREE_POL_TLS13 = prove
 (`!pc (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pol conn s) s s'
     ==> read (memory :> bytes(word(pc + libs2n_data):int64,
                               libs2n_data_size)) s' =
         read (memory :> bytes(word(pc + libs2n_data):int64,
                               libs2n_data_size)) s
         ==> (s2n_pol_tls13 pc conn s' <=> s2n_pol_tls13 pc conn s)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_POL_ALL_EQ) THEN
  MP_TAC(SPECL [`pc:num`; `s:armstate`; `s':armstate`]
               S2N_AGREE_POLSEL_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_pol_tls13; S2N_RD16] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_SPS_CONG THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`;
                  `EL j (s2n_pol_suite_list (conn:int64) (s:armstate))`;
                  `(s2n_cipher_suite__minimum_required_tls_version:num)`]
                 S2N_POL_SUITE_READ8_AGREE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC MEM_EL THEN
        REWRITE_TAC[S2N_POL_SUITE_LIST_LENGTH; S2N_RD16] THEN
        ASM_REWRITE_TAC[];
        CONV_TAC NUM_REDUCE_CONV];
      DISCH_THEN ACCEPT_TAC]]);;

(* ----------------------------------------------------------------------- *)
(* The part s2n_cfg_ok.                                                    *)
(* ----------------------------------------------------------------------- *)

let S2N_AGREE_CFG_OK = prove
 (`!pc (conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_cfg_ok pc conn s) s s'
     ==> (s2n_cfg_ok pc conn s' <=> s2n_cfg_ok pc conn s)`,
  S2N_AGREE_CASE_TAC
   `read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) (s:armstate))
                (word s2n_config__domain_name_to_cert_map))) s = word 0`
   [s2n_fpl_cfg_ok; s2n_fpl_cfgok_c; s2n_fp_config; s2n_fp_cfg_ok;
    s2n_fpl_cfgok_certs; s2n_fpl_env]
   [s2n_cfg_ok; ALL]
   [S2N_MAP_ONLY_AGREE; S2N_AGREE_DEFAULT_CERTS; S2N_CFGOK_CERTS_AGREE_N;
    S2N_AGREE_POL_STATIC; S2N_AGREE_POL_CLOSED; S2N_AGREE_POL_NO_RSA;
    S2N_AGREE_POL_NO_SPG; S2N_AGREE_POL_ECDHE_ONLY; S2N_AGREE_POL_TLS13;
    S2N_AGREE_POL_ECC_LE4]);;

(* ----------------------------------------------------------------------- *)
(* The position at a head state (s2n_srv_pos_ok): it reads the state       *)
(* machine and the message number, two fields of s2n_fpl_pos.              *)
(* ----------------------------------------------------------------------- *)

let S2N_AGREE_POS_OK = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_pos conn) s s'
     ==> (s2n_srv_pos_ok conn s' <=> s2n_srv_pos_ok conn s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_pos] [s2n_srv_pos_ok] []);;

(* ----------------------------------------------------------------------- *)
(* The status of the record at a head state (s2n_srv_in_status): one       *)
(* word of the connection.                                                 *)
(* ----------------------------------------------------------------------- *)

let s2n_fpl_in_status = new_definition
 `s2n_fpl_in_status (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__in_status),4]`;;

let S2N_AGREE_IN_STATUS = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_in_status conn) s s'
     ==> (s2n_srv_in_status conn s' <=> s2n_srv_in_status conn s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_in_status] [s2n_srv_in_status] []);;

(* ----------------------------------------------------------------------- *)
(* The records written against the read cursor of handshake.io             *)
(* (s2n_srv_io_ro): one word of the connection (the ghost g is not read    *)
(* from the state).                                                        *)
(* ----------------------------------------------------------------------- *)

let s2n_fpl_io_ro = new_definition
 `s2n_fpl_io_ro (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__handshake__io__read_cursor),4]`;;

let S2N_AGREE_IO_RO = prove
 (`!(conn:int64) (g:tls_ghost) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_io_ro conn) s s'
     ==> (s2n_srv_io_ro conn g s' <=> s2n_srv_io_ro conn g s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_io_ro] [s2n_srv_io_ro] []);;

(* the fields of a stuffer that the shape, the blobs and the list of the    *)
(* blocks read, in the two forms in which the definitions address them:    *)
(* from the stuffer (word_add st (word 8)) and from the connection         *)
(* (word_add conn (word (off + 8)))                                         *)
let s2n_fpl_hi_stuffer = new_definition
 `s2n_fpl_hi_stuffer (conn:int64) (off:num) : (int64#num)list =
    [word_add conn (word off),8;
     word_add (word_add conn (word off)) (word 8),4;
     word_add (word_add conn (word off)) (word 12),4;
     word_add (word_add conn (word off)) (word 16),1;
     word_add (word_add conn (word off)) (word 36),1;
     word_add conn (word (off + 8)),4;
     word_add conn (word (off + 12)),4;
     word_add conn (word (off + 16)),1;
     word_add conn (word (off + 36)),1]`;;

(* the fields of the connection that s2n_int_heap reads: the six stuffers,  *)
(* the pointers to the blocks that the connection owns and the stored hello *)
(*                                                                           *)
(* D1b-xiv (a210): handshake.io has no flags byte in the list (the byte at  *)
(* 36 of its stuffer, the two forms): s2n_owned does not read it (the        *)
(* stuffer owns its blob whatever the byte says: the handlers of the         *)
(* messages write it) and nothing else of s2n_int_heap does; the other five  *)
(* stuffers keep theirs (s2n_owned reads their alloced bit).                 *)
let s2n_fpl_hi_c = new_definition
 `s2n_fpl_hi_c (conn:int64) : (int64#num)list =
    APPEND (s2n_fpl_hi_stuffer conn s2n_connection__header_in)
     (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__buffer_in)
      (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__in)
       (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__out)
        (APPEND (s2n_fpl_hi_stuffer conn s2n_connection__alert_in)
         (APPEND
           [word_add conn (word s2n_connection__handshake__io),8;
            word_add (word_add conn (word s2n_connection__handshake__io))
              (word 8),4;
            word_add (word_add conn (word s2n_connection__handshake__io))
              (word 12),4;
            word_add (word_add conn (word s2n_connection__handshake__io))
              (word 16),1;
            word_add conn (word (s2n_connection__handshake__io + 8)),4;
            word_add conn (word (s2n_connection__handshake__io + 12)),4;
            word_add conn (word (s2n_connection__handshake__io + 16)),1]
          [word_add conn (word s2n_connection__prf_space),8;
           word_add conn (word s2n_connection__handshake__hashes),8;
           word_add conn (word s2n_connection__initial),8;
           word_add conn (word s2n_connection__secure),8;
           word_add conn
             (word s2n_connection__client_hello__raw_message__data),8;
           word_add conn
             (word s2n_connection__client_hello__raw_message__size),4])))))`;;

let s2n_fpl_heap_int = new_definition
 `s2n_fpl_heap_int (cfg:tls_cfg) (conn:int64) (ms:(byte list)list)
                   (s:armstate) : (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    APPEND (s2n_fpl_hi_c conn)
     (APPEND (s2n_fpl_roots conn s)
      (APPEND (s2n_fpl_map conn s)
       (APPEND (s2n_fp_default_certs config)
        (APPEND (s2n_fp_default_pkeys config s)
         (APPEND (s2n_fp_certs (s2n_default_certs config s)
                               (tls_cfg_certs cfg) s)
                 (s2n_fp_foreign cfg conn ms s))))))`;;

(* the blocks that the connection owns are a function of the fields *)
let S2N_OWNED_EQ = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_hi_c conn) s s'
     ==> s2n_owned conn s' = s2n_owned conn s`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_hi_c; s2n_fpl_hi_stuffer] [s2n_owned; s2n_fp_blk]
    []);;

(* the private keys of the default certificates: the reads through the     *)
(* certificates of the list (bound variable of a lambda)                   *)
let S2N_HEAP_PKEYS_AGREE = prove
 (`!(config:int64) (live:H->(int64#num)list) (h:H) (s:armstate)
    (s':armstate).
     s2n_agree (s2n_fp_default_pkeys config s) s s'
     ==> (ALL (\p. MEM (SND p,s2n_cert_chain_and_key_size) (live h) /\
                   MEM (read (memory :> bytes64
                         (word_add (SND p)
                           (word s2n_cert_chain_and_key__private_key))) s',48)
                       (live h))
              (s2n_default_certs config s) <=>
          ALL (\p. MEM (SND p,s2n_cert_chain_and_key_size) (live h) /\
                   MEM (read (memory :> bytes64
                         (word_add (SND p)
                           (word s2n_cert_chain_and_key__private_key))) s,48)
                       (live h))
              (s2n_default_certs config s))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ALL_CONG THEN
  X_GEN_TAC `p:num#int64` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN
   `read (memory :> bytes64
      (word_add (SND (p:num#int64))
                (word s2n_cert_chain_and_key__private_key))) (s':armstate) =
    read (memory :> bytes64
      (word_add (SND p) (word s2n_cert_chain_and_key__private_key)))
      (s:armstate)`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[S2N_RD64] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC S2N_AGREE_MEM THEN
  EXISTS_TAC `s2n_fp_default_pkeys (config:int64) (s:armstate)` THEN
  CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[s2n_fp_default_pkeys; MEM_MAP] THEN
    EXISTS_TAC `p:num#int64` THEN ASM_REWRITE_TAC[]]);;

let S2N_HEAP_PKEYS_AGREE_N =
  REWRITE_RULE (S2N_RD_NORM @ [LET_DEF; LET_END_DEF]) S2N_HEAP_PKEYS_AGREE;;

let S2N_AGREE_HEAP_INT = prove
 (`!pc cfg (conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate)
    (s':armstate).
     s2n_agree (s2n_fpl_heap_int cfg conn ms s) s s'
     ==> (s2n_int_heap pc cfg conn live h ms s' <=>
          s2n_int_heap pc cfg conn live h ms s)`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC
   `read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) (s:armstate))
                (word s2n_config__domain_name_to_cert_map))) s = word 0` THEN
  DISCH_TAC THEN
  (SUBGOAL_THEN `s2n_owned (conn:int64) (s':armstate) = s2n_owned conn s`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_OWNED_EQ THEN
    UNDISCH_TAC `s2n_agree (s2n_fpl_heap_int cfg (conn:int64) ms
                              (s:armstate)) s s'` THEN
    REWRITE_TAC[s2n_fpl_heap_int; LET_DEF; LET_END_DEF; S2N_AGREE_APPEND] THEN
    MESON_TAC[];
    ALL_TAC]) THEN
  UNDISCH_TAC `s2n_agree (s2n_fpl_heap_int cfg (conn:int64) ms
                            (s:armstate)) s s'` THEN
  S2N_AGREE_BODY_TAC
   [s2n_fpl_heap_int; s2n_fpl_hi_c; s2n_fpl_hi_stuffer; s2n_fpl_map;
    s2n_fpl_map_c; s2n_fpl_map_f]
   [s2n_int_heap; s2n_int_shape; s2n_int_blobs; ALL]
   [S2N_AGREE_DEFAULT_CERTS; S2N_FP_CERTS_AGREE; S2N_FP_MAP_ONLY_EQ;
    S2N_FP_FOREIGN_EQ; S2N_HEAP_PKEYS_AGREE_N]);;
