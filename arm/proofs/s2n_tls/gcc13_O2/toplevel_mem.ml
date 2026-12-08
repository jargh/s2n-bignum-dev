(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The memory part of the invariant of the top-level theorem: a connection   *)
(* between two calls of s2n_negotiate satisfies s2n_srv_mem. Its fields      *)
(* carry the position in the handshake and the partial input, its            *)
(* configuration is the one that the legality predicates are stated for      *)
(* (s2n_cfg_rel) and has the flags of the scope (s2n_cfg_ok: pinned          *)
(* settings; the scope is checked against the fields that the code reads,    *)
(* TOPLEVEL_DESIGN.md 7.3 (7)), and the writable data of the image is as the *)
(* loader leaves it (s2n_srv_env). The definitions are evaluated on the      *)
(* memory of the image at 760 call boundaries by the memory regression       *)
(* (TOPLEVEL_DESIGN.md, 1.6).                                                *)
(* ========================================================================= *)

needs "common/tls13_server_machine.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables_rfc.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_send_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/relocs_env.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_negotiate"; "s2n_connection_size"; "s2n_connection__mode";
   "s2n_connection__negotiate_in_use"; "s2n_connection__recv";
   "s2n_connection__send"; "s2n_connection__recv_io_context";
   "s2n_connection__send_io_context";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__header_in_data"; "s2n_connection__header_in__write_cursor";
   "s2n_connection__buffer_in__blob__data";
   "s2n_connection__buffer_in__read_cursor";
   "s2n_connection__buffer_in__write_cursor"; "S2N_ERR_IO_BLOCKED";
   "s2n_config__alert_behavior"; "s2n_connection__key_update_pending"];;

(* ------------------------------------------------------------------------- *)
(* PART 8. The memory part of the invariant and the statements. A connection *)
(* between two calls of s2n_negotiate satisfies s2n_srv_mem: its fields      *)
(* carry the position in the handshake and the partial input, its            *)
(* configuration is the one that the legality predicates are stated for      *)
(* (s2n_cfg_rel: an equality, for the suites, the groups and the             *)
(* certificates with their keys and signature schemes), the configuration    *)
(* has the flags of the scope (s2n_cfg_ok), and the writable data of the     *)
(* image is as the loader leaves it (s2n_srv_env). The primitives of the     *)
(* RFC side are built from the parameters of the contracts of the library    *)
(* (s2n_prims_of): the hash H of the digest contracts, SEAL and OPEN of the  *)
(* AEAD contracts, pub, pt and dh of the key agreement contracts, SIGN of    *)
(* the signing contracts; s2n_lib_prims states the contracts that mention    *)
(* them for the imports of the image.                                        *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_sign_contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/utils/alloc_inblock.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kem_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_dh_params_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_public_random_data_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alpn_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cipher_suite_from_iana_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_key_exchange_group_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_char_to_lower_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_default_monotonic_clock_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_write_cork_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_callees_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_send_stuffer_spec.ml";;

(* The fields of structures that offsets.ml does not have: the same numbers  *)
(* as the specs of s2n_send_cert_chain, s2n_is_sig_scheme_valid_for_auth,    *)
(* s2n_pkey_evp_size, s2n_signature_scheme_validate_for_send, s2n_prf_new    *)
(* and s2n_handshake_hashes_new install.                                     *)

install_layout
 ["s2n_ecc_named_curve__iana_id",0;
  "s2n_cert_chain_and_key__cert_chain",0;
  "s2n_cert_chain_and_key__private_key",8;
  "s2n_cert_chain__head",8;
  "s2n_cert__raw__data",80;
  "s2n_cert__raw__size",88;
  "s2n_cert__next",104;
  "s2n_map__capacity",0;
  "s2n_map__table",16;
  "s2n_map_entry__key",0;
  "s2n_map_entry__value",24;
  "s2n_cert__pkey_type",0;
  "s2n_cert__info__public_key_nid",64;
  "s2n_pkey__pkey",0;
  "s2n_signature_scheme__iana_value",0;
  "s2n_prf_working_space_size",560;
  "s2n_handshake_hashes_size",496];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__config"; "s2n_connection__security_policy_override";
   "s2n_config__security_policy"; "s2n_config__default_certs_by_type";
   "s2n_security_policy__cipher_preferences";
   "s2n_security_policy__ecc_preferences";
   "s2n_security_policy__signature_preferences";
   "s2n_cipher_preferences__suites"; "s2n_cipher_suite__iana_value";
   "s2n_ecc_preferences__ecc_curves";
   "s2n_signature_preferences__signature_schemes";
   "s2n_config__use_tickets"; "s2n_config__quic_enabled";
   "s2n_config__client_hello_cb"; "s2n_config__psk_selection_cb";
   "s2n_config__client_cert_auth_type";
   "s2n_config__server_max_early_data_size";
   "s2n_config__use_session_cache"; "s2n_config__async_pkey_cb";
   "s2n_config__async_offload_cb"; "s2n_config__key_log_cb";
   "s2n_config__session_ticket_cb"; "s2n_config__on_handshake_event";
   "s2n_config__on_timing_checkpoint_cb"; "s2n_config__monotonic_clock";
   "s2n_default_monotonic_clock"; "s2n_cert__pkey_type";
   "s2n_cert__info__public_key_nid"; "s2n_cert_chain__head";
   "s2n_connection__client_cert_auth_type_overridden";
   "s2n_connection__client_cert_auth_type";
   "s2n_connection__psk_params__psk_list__len";
   "s2n_connection__recv_buffering"; "s2n_connection__quic_enabled";
   "s2n_connection__dynamic_buffers";
   "s2n_connection__server_max_early_data_size_overridden";
   "s2n_connection__recv"; "s2n_connection__send";
   "s2n_connection__recv_io_context"; "s2n_connection__send_io_context";
   "s2n_security_policy__kem_preferences";
   "s2n_kem_preferences__tls13_kem_group_count";
   "s2n_config__domain_name_to_cert_map"; "s2n_blob__size";
   "s2n_connection__in__blob__data"; "s2n_connection__in__read_cursor";
   "s2n_connection__in__write_cursor";
   "s2n_connection__out__blob__data"; "s2n_connection__out__read_cursor";
   "s2n_connection__out__write_cursor";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__secure";
   "s2n_connection__mode"; "s2n_connection__negotiate_in_use";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__header_in_data"; "s2n_connection__header_in__write_cursor";
   "s2n_connection__buffer_in__blob__data";
   "s2n_connection__buffer_in__read_cursor";
   "s2n_connection__buffer_in__write_cursor";
   "data_tls13_handshakes"; "data_tls13_state_machine"; "data_handshakes";
   "data_state_machine"; "data_s_s2n_stack_traces_enabled";
   "s2n_connection__handshake__paused";
   "s2n_connection__handshake__end_of_messages";
   "s2n_connection__deserialized_conn";
   "s2n_connection__handshake__io__high_water_mark"; "APPLICATION_DATA";
   "s2n_config__early_data_cb"; "s2n_config__cache_delete";
   "s2n_connection__secret_cb";
   "s2n_connection__async_offload_op__op_data_free";
   "data_hello_retry_req_random"; "data_extension_lists";
   "data_s2n_extension_ianas_to_ids";
   "data_s2n_server_supported_versions_extension";
   "data_s2n_server_cookie_extension"; "data_s2n_server_key_share_extension";
   "data_s2n_server_psk_extension"; "s2n_extension_type_list_size";
   "s2n_extension_type_list__count"; "s2n_extension_type__iana_value";
   "s2n_extension_type__is_response"; "s2n_extension_type__minimum_version";
   "data_s2n_ecc_curve_x25519"; "data_s2n_ecc_curve_secp521r1";
   "data_s2n_ecc_curve_secp384r1"; "data_s2n_ecc_curve_secp256r1";
   "data_s2n_tls13_chacha20_poly1305_sha256";
   "data_s2n_tls13_aes_256_gcm_sha384"; "data_s2n_tls13_aes_128_gcm_sha256";
   "data_s2n_server_server_name_extension";
   "data_s2n_server_max_fragment_length_extension";
   "data_s2n_server_alpn_extension";
   "data_s2n_quic_transport_parameters_extension";
   "data_s2n_server_early_data_indication_extension";
   "s2n_connection__application_protocol";
   "s2n_connection__our_quic_transport_parameters__size";
   "s2n_connection__negotiated_mfl_code";
   "s2n_cipher_suite__prf_alg"; "data_initialized";
   "data_s2n_mem_malloc_cb"; "data_s2n_mem_free_cb";
   "s2n_mem_malloc_no_mlock_impl"; "s2n_mem_free_no_mlock_impl";
   "data_s2n_fips_mode_enabled";
   "data_s2n_client_supported_versions_extension";
   "data_s2n_client_supported_groups_extension";
   "data_s2n_client_key_share_extension";
   "data_s2n_client_signature_algorithms_extension";
   "data_s2n_client_server_name_extension"; "data_s2n_client_alpn_extension";
   "data_s2n_client_npn_extension";
   "data_s2n_client_cert_status_request_extension";
   "data_s2n_client_sct_list_extension";
   "data_s2n_client_max_frag_len_extension";
   "data_s2n_client_session_ticket_extension";
   "data_s2n_client_ec_point_format_extension";
   "data_s2n_client_pq_kem_extension";
   "data_s2n_client_renegotiation_info_extension";
   "data_s2n_client_cookie_extension";
   "data_s2n_quic_transport_parameters_extension";
   "data_s2n_psk_key_exchange_modes_extension";
   "data_s2n_client_early_data_indication_extension";
   "data_s2n_client_ems_extension"; "data_s2n_client_psk_extension";
   "S2N_ERR_IO_BLOCKED"];;

(* ------------------------------------------------------------------------- *)
(* The configuration of the connection, read from memory: two bytes (big     *)
(* endian) are an IANA value; the suites of the cipher preferences of the    *)
(* policy (the 16-bit count at 0, the array of pointers to the suites at 8,  *)
(* the IANA value of a suite at s2n_cipher_suite__iana_value), the groups    *)
(* of the ECC preferences (the 8-bit count at 0, the array of pointers to    *)
(* curves at 8, the code of a curve, 16 bits, at 0) and the signature        *)
(* schemes of the signature preferences (the 8-bit count at 0, the array of  *)
(* pointers at 8, the code of a scheme at 0), those of the policy of the     *)
(* connection (its own if it has one, else that of its configuration); and   *)
(* the certificates: for each non-NULL default certificate of the            *)
(* configuration, the bytes of the certificates of its chain, the private    *)
(* key (the AWS-LC key of its pkey, with the key number that the signing     *)
(* contracts give it: pkv) and the signature schemes of the policy, a        *)
(* superset of those that the key can make.                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_rd_be16 = new_definition
 `s2n_rd_be16 (a:int64) (s:armstate) =
    (word(256 * val(read (memory :> bytes8 a) s) +
          val(read (memory :> bytes8 (word_add a (word 1))) s)):int16)`;;

let s2n_suites_rel = define
 `(s2n_suites_rel (arr:int64) ([]:int16 list) (s:armstate) <=> T) /\
  (s2n_suites_rel arr (CONS c cs) s <=>
     s2n_rd_be16 (word_add (read (memory :> bytes64 arr) s)
                           (word s2n_cipher_suite__iana_value)) s = c /\
     s2n_suites_rel (word_add arr (word 8)) cs s)`;;

let s2n_codes_rel = define
 `(s2n_codes_rel (arr:int64) ([]:int16 list) (s:armstate) <=> T) /\
  (s2n_codes_rel arr (CONS c cs) s <=>
     read (memory :> bytes16 (read (memory :> bytes64 arr) s)) s = c /\
     s2n_codes_rel (word_add arr (word 8)) cs s)`;;

let s2n_chain_rel = define
 `(s2n_chain_rel (link:int64) ([]:(byte list)list) (s:armstate) <=>
     read (memory :> bytes64 link) s = word 0) /\
  (s2n_chain_rel link (CONS c cs) s <=>
     ~(read (memory :> bytes64 link) s = word 0) /\
     (let p = read (memory :> bytes64 link) s in
      read (memory :> bytes32 (word_add p (word s2n_cert__raw__size))) s =
      word(LENGTH c) /\
      read (memory :> bytelist
             (read (memory :> bytes64
                     (word_add p (word s2n_cert__raw__data))) s,
              LENGTH c)) s = c /\
      s2n_chain_rel (word_add p (word s2n_cert__next)) cs s))`;;

let s2n_cert_rel = new_definition
 `s2n_cert_rel (pkv:num->int64->num option) (ka:int64) (kl:num)
               (schemes:int16 list) (t:num) (chk:int64) (cert:tls_cert)
               (s:armstate) <=>
    ~(chk = word 0) /\
    (let cch = read (memory :> bytes64
                (word_add chk (word s2n_cert_chain_and_key__cert_chain))) s
     and pkey = read (memory :> bytes64
                (word_add chk (word s2n_cert_chain_and_key__private_key))) s in
     ~(cch = word 0) /\ ~(pkey = word 0) /\
     s2n_chain_rel (word_add cch (word s2n_cert_chain__head))
                   (tls_cert_chain cert) s /\
     pkv (read (memory :> bytes(ka,kl)) s)
         (read (memory :> bytes64 (word_add pkey (word s2n_pkey__pkey))) s) =
     SOME(tls_cert_key cert) /\
     (let leaf = read (memory :> bytes64
                  (word_add cch (word s2n_cert_chain__head))) s in
      ~(leaf = word 0) /\
      read (memory :> bytes32
             (word_add leaf (word s2n_cert__pkey_type))) s = word t /\
      tls_cert_schemes cert =
      FILTER (tls_key_can_make t
               (val(read (memory :> bytes32
                      (word_add leaf
                        (word s2n_cert__info__public_key_nid))) s)))
             schemes))`;;

let s2n_certs_rel = define
 `(s2n_certs_rel pkv ka kl schemes ([]:(num#int64)list) ([]:tls_cert list)
                 s <=> T) /\
  (s2n_certs_rel pkv ka kl schemes ([]:(num#int64)list) (CONS c cs) s <=> F) /\
  (s2n_certs_rel pkv ka kl schemes (CONS p ps) ([]:tls_cert list) s <=> F) /\
  (s2n_certs_rel pkv ka kl schemes (CONS p ps) (CONS c cs) s <=>
     s2n_cert_rel pkv ka kl schemes (FST p) (SND p) c s /\
     s2n_certs_rel pkv ka kl schemes ps cs s)`;;

let s2n_default_certs = new_definition
 `s2n_default_certs (config:int64) (s:armstate) : (num#int64)list =
    FILTER (\(t,p). ~(p = word 0))
     (MAP (\t. (t, read (memory :> bytes64
                  (word_add config
                    (word(s2n_config__default_certs_by_type + 8 * t)))) s))
          [0;1;2;3])`;;

(* The signature schemes of a policy: the count n (8 bits) and the array of  *)
(* pointers to schemes at arr; the IANA code (16 bits) of each scheme.       *)

let s2n_read_codes = define
 `(s2n_read_codes (arr:int64) 0 (s:armstate) = ([]:int16 list)) /\
  (s2n_read_codes arr (SUC n) s =
     CONS (read (memory :> bytes16 (read (memory :> bytes64 arr) s)) s)
          (s2n_read_codes (word_add arr (word 8)) n s))`;;

(* The configuration of the connection, related to cfg by an equality: the  *)
(* suites, the groups and the certificates of the security policy and the    *)
(* default certificates. The policy has a TLS 1.3 cipher suite (item 1.2 of  *)
(* the third review: the image answers a ClientHello that offers TLS 1.3 and *)
(* TLS 1.2 with a TLS 1.2 flight when the policy has none, whatever the      *)
(* client prefers; s2n_security_policy_supports_tls13 scans the suites of a  *)
(* policy for a minimum version above TLS 1.2), and no TLS 1.3 KEM group.    *)

let s2n_cfg_rel = new_definition
 `s2n_cfg_rel (pkv:num->int64->num option) (ka:int64) (kl:num)
              (conn:int64) (cfg:tls_cfg) (s:armstate) <=>
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s
    and override = read (memory :> bytes64
                  (word_add conn
                    (word s2n_connection__security_policy_override))) s in
    let cpolicy = read (memory :> bytes64
                  (word_add config (word s2n_config__security_policy))) s in
    let policy = if override = word 0 then cpolicy else override in
    let cp = read (memory :> bytes64
               (word_add policy
                 (word s2n_security_policy__cipher_preferences))) s
    and ep = read (memory :> bytes64
               (word_add policy
                 (word s2n_security_policy__ecc_preferences))) s
    and sp = read (memory :> bytes64
               (word_add policy
                 (word s2n_security_policy__signature_preferences))) s in
    ~(config = word 0) /\ ~(policy = word 0) /\
    ~(cp = word 0) /\ ~(ep = word 0) /\ ~(sp = word 0) /\
    (read (memory :> bytes64
            (word_add policy (word s2n_security_policy__kem_preferences))) s =
     word 0 \/
     read (memory :> bytes8
            (word_add
              (read (memory :> bytes64
                (word_add policy
                  (word s2n_security_policy__kem_preferences))) s)
              (word s2n_kem_preferences__tls13_kem_group_count))) s =
     word 0) /\
    EX tls_suite_known (tls_cfg_suites cfg) /\
    val(read (memory :> bytes16 cp) s) = LENGTH (tls_cfg_suites cfg) /\
    s2n_suites_rel (read (memory :> bytes64
                     (word_add cp (word s2n_cipher_preferences__suites))) s)
                   (tls_cfg_suites cfg) s /\
    val(read (memory :> bytes8 ep) s) = LENGTH (tls_cfg_groups cfg) /\
    s2n_codes_rel (read (memory :> bytes64
                    (word_add ep (word s2n_ecc_preferences__ecc_curves))) s)
                  (tls_cfg_groups cfg) s /\
    (let schemes =
       s2n_read_codes (read (memory :> bytes64
                       (word_add sp
                         (word s2n_signature_preferences__signature_schemes)))
                       s) (val(read (memory :> bytes8 sp) s)) s in
     s2n_certs_rel pkv ka kl schemes (s2n_default_certs config s)
                   (tls_cfg_certs cfg) s)`;;

(* The domain-name map of a configuration holds the certificate chains that  *)
(* the library picks by the server_name of the ClientHello: the entries      *)
(* (48 bytes each from the table, free when the size of the key is 0) have   *)
(* as value the address of an array of 4 pointers to chains, one for each    *)
(* certificate type (the probe of the image shows the 32 bytes). They must   *)
(* all be NULL or default certificates, which s2n_cfg_rel lists (item 1.9:   *)
(* a second certificate of the same key type is chosen by SNI and its chain  *)
(* sent: dumps/fresh_extracert).                                             *)

let s2n_map_entry_ok = new_definition
 `s2n_map_entry_ok (tbl:int64) (n:num) (defs:int64 list) (s:armstate) <=>
    (let e = word_add tbl (word(48 * n)) in
     read (memory :> bytes32
            (word_add e (word (s2n_map_entry__key + s2n_blob__size)))) s =
     word 0 \/
     (let v = read (memory :> bytes64
                 (word_add e (word s2n_map_entry__value))) s in
      ALL (\j. read (memory :> bytes64 (word_add v (word (8 * j)))) s =
               word 0 \/
               MEM (read (memory :> bytes64 (word_add v (word (8 * j)))) s)
                   defs)
          [0;1;2;3]))`;;

let s2n_map_only = define
 `(s2n_map_only (tbl:int64) 0 (defs:int64 list) (s:armstate) <=> T) /\
  (s2n_map_only tbl (SUC n) defs s <=>
     s2n_map_entry_ok tbl n defs s /\ s2n_map_only tbl n defs s)`;;

(* The scope of version 1 as flags of the configuration and of the          *)
(* connection (item 1.9 of the second review): no tickets, no QUIC, no       *)
(* session cache, no ClientHello callback, no PSK selection callback, no     *)
(* asynchronous private key or offload callback, no key log callback, no     *)
(* ticket callback, no event callbacks (the wrapper of s2n_negotiate only    *)
(* calls them when set), the default monotonic clock, no client              *)
(* authentication (S2N_CERT_AUTH_NONE, 0) in the configuration and none set  *)
(* on the connection, no early data (a maximum of 0, none set on the         *)
(* connection), no PSK appended to the connection, receive buffering and     *)
(* dynamic buffers and QUIC off on the connection, and (item 1.1 of the      *)
(* third review) the alert behavior of the configuration FAIL_ON_WARNINGS    *)
(* (0): with IGNORE_WARNINGS (a public setting) the image ignores a warning  *)
(* alert of any description before the real ServerHello, after a             *)
(* HelloRetryRequest and between the fragments of a ClientHello, which       *)
(* tls_wire_in does not accept there; and no pending KeyUpdate request on    *)
(* the connection (s2n_connection_request_key_update sets a flag, conn+4208, *)
(* that makes the call that completes the handshake send one more record     *)
(* and rotate the server's sending keys: legal in RFC 8446, 4.6.3, but not a *)
(* message of the trace; found by the scan of the public setters of the      *)
(* fourth revision). The application's callbacks that the contracts of the   *)
(* path guard (CONTRACT_AUDIT.md, the APP rows) are NULL: the key log, the   *)
(* event callbacks, the asynchronous private key and offload callbacks (all  *)
(* above), the early data callback and the session cache delete callback of  *)
(* the configuration, the secret callback of the connection and the          *)
(* op_data_free of its asynchronous offload operation (the last four are the *)
(* first conjuncts of the tail: none of them is reached in the scope, but a  *)
(* contract of a callee through such a pointer is an antecedent of the       *)
(* statements, and NULL is what the final theorem can show for it). The last *)
(* three conjuncts are about the connection and the EncryptedExtensions: the *)
(* application protocol is a string (it has a 0 byte: no ALPN protocol is    *)
(* negotiated, the connection is zeroed when it is made and only the         *)
(* negotiation of an ALPN protocol writes it, which the configuration        *)
(* without an ALPN list never does), there are no QUIC transport parameters  *)
(* (size 0: only the QUIC setter sets it) and no maximum fragment length is  *)
(* negotiated (code 0: a configuration that does not accept the extension    *)
(* never sets it): the extensions of those kinds are not sent in the scope.  *)
(* The configuration fields that the code reachable from s2n_negotiate       *)
(* reads, and the public setters, were scanned for further settings of this  *)
(* kind (the scope survey: the field list, the list of the setters and their *)
(* dispositions; section 8 item 8 of the design). The other conditions of    *)
(* section 8 of the design (no ALPN list, no maximum fragment length         *)
(* setting, no OCSP or SCT, signatures below 2^16 bytes, messages below the  *)
(* size of the buffers) are not read by this definition; they are listed     *)
(* there. The security policy is s2n_cfg_rel's (a policy with a TLS 1.3      *)
(* suite and without KEM groups).                                            *)

let s2n_cfg_ok = new_definition
 `s2n_cfg_ok (pc:num) (conn:int64) (s:armstate) <=>
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    ~bit 0 (read (memory :> bytes8
              (word_add config (word s2n_config__use_tickets))) s) /\
    ~bit 1 (read (memory :> bytes8
              (word_add config (word s2n_config__quic_enabled))) s) /\
    ~bit 3 (read (memory :> bytes8
              (word_add config (word s2n_config__use_session_cache))) s) /\
    read (memory :> bytes64
           (word_add config (word s2n_config__client_hello_cb))) s =
    word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__psk_selection_cb))) s =
    word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__async_pkey_cb))) s = word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__async_offload_cb))) s =
    word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__key_log_cb))) s = word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__session_ticket_cb))) s =
    word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__on_handshake_event))) s =
    word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__on_timing_checkpoint_cb))) s =
    word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__monotonic_clock))) s =
    word(pc + s2n_default_monotonic_clock) /\
    read (memory :> bytes32
           (word_add config (word s2n_config__client_cert_auth_type))) s =
    word 0 /\
    read (memory :> bytes32
           (word_add config (word s2n_config__alert_behavior))) s = word 0 /\
    read (memory :> bytes32
           (word_add config (word s2n_config__server_max_early_data_size))) s =
    word 0 /\
    (read (memory :> bytes8
            (word_add conn
              (word s2n_connection__client_cert_auth_type_overridden))) s =
     word 0 \/
     read (memory :> bytes32
            (word_add conn (word s2n_connection__client_cert_auth_type))) s =
     word 0) /\
    read (memory :> bytes32
           (word_add conn
             (word s2n_connection__psk_params__psk_list__len))) s = word 0 /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__key_update_pending))) s =
    word 0 /\
    ~bit 5 (read (memory :> bytes8
              (word_add conn (word s2n_connection__recv_buffering))) s) /\
    ~bit 2 (read (memory :> bytes8
              (word_add conn (word s2n_connection__quic_enabled))) s) /\
    ~bit 7 (read (memory :> bytes8
              (word_add conn (word s2n_connection__dynamic_buffers))) s) /\
    ~bit 2 (read (memory :> bytes8
              (word_add conn
                (word s2n_connection__server_max_early_data_size_overridden)))
            s) /\
    ~bit 1 (read (memory :> bytes8
              (word_add conn (word s2n_connection__handshake__paused))) s) /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__end_of_messages))) s
    = word APPLICATION_DATA /\
    ~bit 4 (read (memory :> bytes8
              (word_add conn (word s2n_connection__deserialized_conn))) s) /\
    (let map = read (memory :> bytes64
                (word_add config (word s2n_config__domain_name_to_cert_map))) s
     in map = word 0 \/
        s2n_map_only
          (read (memory :> bytes64 (word_add map (word s2n_map__table))) s)
          (val(read (memory :> bytes32
                     (word_add map (word s2n_map__capacity))) s))
          (MAP SND (s2n_default_certs config s)) s) /\
    read (memory :> bytes64
           (word_add config (word s2n_config__early_data_cb))) s = word 0 /\
    read (memory :> bytes64
           (word_add config (word s2n_config__cache_delete))) s = word 0 /\
    read (memory :> bytes64
           (word_add conn (word s2n_connection__secret_cb))) s = word 0 /\
    read (memory :> bytes64
           (word_add conn
             (word s2n_connection__async_offload_op__op_data_free))) s =
    word 0 /\
    MEM (word 0:byte)
        (read (memory :> bytelist
          (word_add conn (word s2n_connection__application_protocol),
           s2n_connection__application_protocol_size)) s) /\
    read (memory :> bytes32
           (word_add conn
             (word s2n_connection__our_quic_transport_parameters__size))) s =
    word 0 /\
    read (memory :> bytes8
           (word_add conn (word s2n_connection__negotiated_mfl_code))) s =
    word 0`;;

(* The position of the handshake in the tables (state machine sm, handshake  *)
(* type t, message number mn) and the events done: before the ClientHello is *)
(* processed the TLS 1.2 machine is in its first state; afterwards the TLS   *)
(* 1.3 row of t, up to mn, has the events of the trace (tls13_tables_rfc.ml).*)
(* This relation is used only by the memory part (s2n_srv_fields below):     *)
(* it is defined here, so that the abstract machine of common/ needs no      *)
(* file of arm/.                                                             *)

(* The events of the table prefix and of the trace are compared without the  *)
(* client's change_cipher_spec records: the image moves the message number   *)
(* over the CLIENT_CHANGE_CIPHER_SPEC entry of the table when it advances    *)
(* past the server's Finished, whether the client has sent such a record or  *)
(* not (it is optional in TLS 1.3, RFC 8446, D.4), and drops the record when *)
(* it comes (item 1.8 of the second review); tls_srv_ccs_ok says where a     *)
(* received one may be. The server's own SendChangeCipherSpec stays.         *)

let tls_no_rccs = new_definition
 `tls_no_rccs (l:(tls_server_record_event option)list) =
    FILTER (\e. ~(e = SOME RecvChangeCipherSpec)) l`;;

let s2n_rel_progress = new_definition
 `s2n_rel_progress (sm:num) (t:num) (mn:num) (tr:tls_ev list) <=>
    if sm = 2 then
      tls_opt_all
        (\rs. tls_no_rccs (MAP tls_ev_event tr) = tls_no_rccs (MAP SOME rs))
        (tls13_rfc_records_of_gcc13_O2 t 0
           (SUB_LIST(0,mn) (tls13_handshake_row_gcc13_O2 t)))
    else mn = 0 /\ tr = []`;;

(* ------------------------------------------------------------------------- *)
(* The fields of the connection that carry the abstract state: a server      *)
(* (mode 0), not inside a call (negotiate_in_use 0), at the position (sm, t, *)
(* mn) of the tables, and the protocol version 1.3 once the ServerHello is   *)
(* sent; and the bytes read from the callback and not yet processed as a     *)
(* record: the partial header, then the unread bytes of buffer_in. With the  *)
(* TLS 1.3 state machine (sm = 2) the handshake type t has entries in the    *)
(* table of handshakes (tls13_handshake t is not empty: a complete handshake *)
(* of TLS13_RFC_COMPLETE_GCC13_O2 or one of the 4 prefixes of                *)
(* TLS13_RFC_PREFIXES_GCC13_O2 in tls13_tables_rfc.ml; the other 225 types   *)
(* have rows of CLIENT_HELLO only), is one of the full handshakes with the   *)
(* server's Certificate (FULL_HANDSHAKE, not a PSK handshake: s2n_tls13_     *)
(* secrets and the abstract machine require a Certificate and a Certificate  *)
(* Verify before the server's Finished, tls_srv_auth_ok) in the middlebox    *)
(* compatibility mode (MIDDLEBOX_COMPAT: QUIC is off, and the server sends   *)
(* its change_cipher_spec record after the first ServerHello or HelloRetry   *)
(* Request, which RFC 8446, D.4 requires when the ClientHello has a session  *)
(* id, tls_srv_ccs_first) and the message number is in the entries of the    *)
(* row (the last is APPLICATION_DATA). The drivers read the entry of the     *)
(* table at the message number as the next event of the machine: with these  *)
(* facts it is one that RFC 8446, A.2 allows after the trace (the lemma      *)
(* TLS13_ENTRY_EVENT of tls13_entry_event.ml; with a type that only has      *)
(* entries it need not be: a PSK type has no Certificate before the          *)
(* Finished, a type without the compatibility mode sends no change_cipher_   *)
(* spec record after a ServerHello whose ClientHello had a session id, and   *)
(* the row after its last entry is CLIENT_HELLO again). The types of the     *)
(* image in the scope are 35 and 51 (HELLO_RETRY_REQUEST added), the only    *)
(* types at the states of the regressions.                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_srv_fields = new_definition
 `s2n_srv_fields (conn:int64) (tr:tls_ev list) (s:armstate) <=>
    read (memory :> bytes32 (word_add conn (word s2n_connection__mode))) s =
    word 0 /\
    read (memory :> bytes8
           (word_add conn (word s2n_connection__negotiate_in_use))) s =
    word 0 /\
    (let sm = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__state_machine))) s)
     and t = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__handshake_type))) s)
     and mn = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__message_number))) s) in
     t < 256 /\ mn < 30 /\ s2n_rel_progress sm t mn tr /\
     (sm = 2 ==> ~(tls13_handshake_gcc13_O2 t = []) /\
                 ODD(t DIV FULL_HANDSHAKE) /\ ODD(t DIV MIDDLEBOX_COMPAT) /\
                 mn < LENGTH(tls13_handshake_gcc13_O2 t))) /\
    (tls_sent_sh (tls_ev_msgs tr)
     ==> read (memory :> bytes8
                (word_add conn
                  (word s2n_connection__actual_protocol_version))) s =
         word 34)`;;

(* The callbacks of the connection: the receive and send functions and their *)
(* contexts, which the application sets and the call may not change (item    *)
(* 2.1 of the second review: they were only in the precondition of the step *)
(* statement, so that a second call could not be derived from the first).    *)

let s2n_srv_cb = new_definition
 `s2n_srv_cb (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64)
             (sctx:int64) (s:armstate) <=>
    read (memory :> bytes64
           (word_add conn (word s2n_connection__recv))) s = recvf /\
    read (memory :> bytes64
           (word_add conn (word s2n_connection__send))) s = sendf /\
    read (memory :> bytes64
           (word_add conn (word s2n_connection__recv_io_context))) s = rctx /\
    read (memory :> bytes64
           (word_add conn (word s2n_connection__send_io_context))) s = sctx`;;

let s2n_srv_pending_in = new_definition
 `s2n_srv_pending_in (conn:int64) (s:armstate) : byte list =
    let hwc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__header_in__write_cursor))) s)
    and bdata = read (memory :> bytes64
                  (word_add conn
                    (word s2n_connection__buffer_in__blob__data))) s
    and brc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__buffer_in__read_cursor))) s)
    and bwc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__buffer_in__write_cursor))) s)
    and idata = read (memory :> bytes64
                  (word_add conn (word s2n_connection__in__blob__data))) s
    and irc = val(read (memory :> bytes32
                  (word_add conn (word s2n_connection__in__read_cursor))) s)
    and iwc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__in__write_cursor))) s) in
    APPEND
     (read (memory :> bytelist
             (word_add conn (word s2n_connection__header_in_data),hwc)) s)
     (if hwc = 5
      then read (memory :> bytelist(word_add idata (word irc),iwc - irc)) s
      else read (memory :> bytelist(word_add bdata (word brc),bwc - brc)) s)`;;

(* The pending input is the partial header and then, when the 5 bytes of the *)
(* header are there, the fragment bytes received so far, which are in the    *)
(* `in` stuffer (a view of buffer_in after the header, whose read cursor has *)
(* been moved past them), and otherwise the unread bytes of buffer_in (item  *)
(* 1.7 of the second review: the first draft looked at buffer_in only).      *)
(*                                                                           *)
(* The bytes of a handshake message that spans records (complete records     *)
(* read, the message not yet complete: hb) are in handshake.io, from its     *)
(* read cursor to its write cursor; the bytes written to the output stuffer  *)
(* and not yet given to the send callback are in `out`, from its read cursor *)
(* to its write cursor; when the call blocked while sending a message m the  *)
(* whole message is in handshake.io (write cursor |m|, read cursor at most   *)
(* that). All three are read in the shapes that the probes of the image      *)
(* show (the probes): partial records, a handshake message split over two    *)
(* records, and calls blocked on write.                                      *)

let s2n_srv_hs_in = new_definition
 `s2n_srv_hs_in (conn:int64) (hb:byte list) (s:armstate) <=>
    let data = read (memory :> bytes64
                (word_add conn
                  (word s2n_connection__handshake__io__blob__data))) s
    and rc = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__io__read_cursor))) s)
    and wc = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__io__write_cursor))) s)
    and hwm = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__io__high_water_mark))) s)
    in
    rc = 0 /\ wc = hwm /\
    read (memory :> bytelist(word_add data (word rc),wc - rc)) s = hb`;;

let s2n_srv_io_sending = new_definition
 `s2n_srv_io_sending (conn:int64) (m:byte list) (s:armstate) <=>
    let data = read (memory :> bytes64
                (word_add conn
                  (word s2n_connection__handshake__io__blob__data))) s
    and rc = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__io__read_cursor))) s)
    and wc = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__io__write_cursor))) s) in
    rc <= wc /\ wc = LENGTH m /\
    read (memory :> bytelist(data,LENGTH m)) s = m`;;

let s2n_srv_out = new_definition
 `s2n_srv_out (conn:int64) (outb:byte list) (s:armstate) <=>
    let data = read (memory :> bytes64
                (word_add conn (word s2n_connection__out__blob__data))) s
    and rc = val(read (memory :> bytes32
                (word_add conn (word s2n_connection__out__read_cursor))) s)
    and wc = val(read (memory :> bytes32
                (word_add conn (word s2n_connection__out__write_cursor))) s) in
    rc <= wc /\
    read (memory :> bytelist(word_add data (word rc),wc - rc)) s = outb`;;

(* The state of handshake.io at a boundary: the partial message of the bytes *)
(* read (no message in flight), or the message that is being sent.           *)

let s2n_srv_io_state = new_definition
 `s2n_srv_io_state (conn:int64) (fl:tls_ev list) (hb:byte list)
                   (s:armstate) <=>
    (fl = [] ==> s2n_srv_hs_in conn hb s) /\
    (!m. fl = [EvMsg F m] ==> s2n_srv_io_sending conn m s)`;;

(* The ghost values that these relate to: hb, the handshake bytes of the     *)
(* records read that are not a complete message (the pending message is     *)
(* empty at a boundary), and the bytes written and not yet sent.             *)

let tls_g_hb = new_definition
 `tls_g_hb (g:tls_ghost) =
    SUB_LIST(LENGTH (ITLIST APPEND (tls_ev_recv_msgs (tls_g_tr g)) []),
             LENGTH (tls_in_hs (tls_g_ri g)) -
             LENGTH (ITLIST APPEND (tls_ev_recv_msgs (tls_g_tr g)) []))
            (tls_in_hs (tls_g_ri g))`;;

let tls_g_out = new_definition
 `tls_g_out P (g:tls_ghost) =
    SUB_LIST(LENGTH (tls_g_S g),
             LENGTH (tls_g_wire P g) - LENGTH (tls_g_S g)) (tls_g_wire P g)`;;

(* The record layer state: the implicit IVs and the sequence numbers of the *)
(* two directions in the crypto parameters (secure). The image installs the *)
(* keys at the end of the messages that call for them (s2n_server_key_       *)
(* schedule): after the server's ServerHello the server's write parameters   *)
(* hold the handshake key IV and count the protected records written; after  *)
(* the server's Finished they hold the APPLICATION key IV, sequence number   *)
(* 0, and the read parameters the client's handshake key IV, counting the    *)
(* protected records read (those that the library drops, a protected CCS or  *)
(* an ignored alert, take a number too); after the client's Finished the     *)
(* read parameters hold the client's application key IV and 0 (item 2.6 of   *)
(* the second review). The AEAD contexts are those of the decoders aeadv of  *)
(* AWS-LC's region (s2n_rel_keys). A sequence number is 8 bytes in NETWORK   *)
(* order (tls_uint 8 n): the first form of this relation read it as a 64-bit *)
(* word and was false of the image after one protected record (found by the  *)
(* evaluation on the dumps of the protected alerts, the memory regression).  *)

let s2n_rel_rec = new_definition
 `s2n_rel_rec P (conn:int64) (tr:tls_ev list) (ri:tls_rec list)
              (ro:tls_rec list) (ss:byte list) (s:armstate) <=>
    let ms = tls_ev_msgs tr in
    let H = tls_p_H P and c = tls_ms_suite ms in
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s in
    let siv = read (memory :> bytelist
                (word_add sec (word s2n_crypto_parameters__server_implicit_iv),
                 12)) s
    and civ = read (memory :> bytelist
                (word_add sec (word s2n_crypto_parameters__client_implicit_iv),
                 12)) s
    and sseq = read (memory :> bytelist
                (word_add sec
                  (word s2n_crypto_parameters__server_sequence_number),
                 8)) s
    and cseq = read (memory :> bytelist
                (word_add sec
                  (word s2n_crypto_parameters__client_sequence_number),
                 8)) s in
    (tls_sent_sh ms ==> ~(sec = word 0)) /\
    (tls_sent_sh ms /\ tls_nfin ms = 0
     ==> siv = tls_s_hs_iv P c ss (tls_sh_prefix ms) /\
         sseq = tls_uint 8 (LENGTH (FILTER tls_rec_prot ro))) /\
    (tls_nfin ms = 1
     ==> siv = tls_traffic_iv H c (tls_s_ap_secret H c ss (tls_ms_to_sfin ms))
         /\ sseq = tls_uint 8 0 /\
         civ = tls_c_hs_iv P c ss (tls_sh_prefix ms) /\
         cseq = tls_uint 8 (LENGTH (FILTER tls_rec_prot ri))) /\
    (tls_nfin ms = 2
     ==> siv = tls_traffic_iv H c (tls_s_ap_secret H c ss (tls_ms_to_sfin ms))
         /\ civ = tls_traffic_iv H c
                    (tls_c_ap_secret H c ss (tls_ms_to_sfin ms)) /\
         sseq = tls_uint 8 0 /\ cseq = tls_uint 8 0)`;;

(* What the invariant says of the buffers, the record layer, the hash        *)
(* states, the secrets, the stored choices and the objects of AWS-LC, beyond *)
(* the parts of memory that s2n_srv_mem has, is s2n_srv_int2 of              *)
(* toplevel_internal.ml: it has s2n_srv_io_state, s2n_srv_out and            *)
(* s2n_rel_rec above as its first parts.                                     *)

(* The initialised data of the image that the committed theorems of the      *)
(* handlers of the hello messages read through the library's own pointers    *)
(* (TOPLEVEL_DESIGN.md 7.3): the bytes that are not relocated slots.         *)
(*                                                                           *)
(*  s2n_lib_static pc s (STATIC: the initialisers of the image, which the    *)
(*  loader copies and nothing writes): the 32 bytes of the random of the     *)
(*  HelloRetryRequest; the counts of the lists hello_retry_request_          *)
(*  extensions (entry 1 of extension_lists) and tls13_server_hello_          *)
(*  extensions (entry 3): 3; the types supported_versions (43, response,     *)
(*  from version 0), cookie (44, not a response, from 34), key_share (51,    *)
(*  response, 34) and pre_shared_key (41, response, 34) (the fields of an    *)
(*  extension type are iana_value (16 bits), is_response (8 bits) and        *)
(*  minimum_version (16 bits at 4)); the table of the ids of the 60 ianas    *)
(*  of the extensions; the descriptors of the curves x25519 (29, nid 948,    *)
(*  share of 32 bytes), secp521r1 (25, 716, 133), secp384r1 (24, 715, 97)    *)
(*  and secp256r1 (23, 415, 65) (iana at 0, libcrypto nid at 4, share size   *)
(*  at 16); the three TLS 1.3 cipher suites with their iana values and the   *)
(*  algorithm of their PRF in s2n-tls (SHA-256: 4, SHA-384: 5); and, for     *)
(*  the EncryptedExtensions, the count of the list (entry 4 of               *)
(*  extension_lists: 5) and the fields of its five types: server_name (0,    *)
(*  response, from version 0), max_fragment_length (1, response, 0), alpn    *)
(*  (16, response, 0), quic_transport_parameters (57, not a response, 34)    *)
(*  and early_data_indication (42, response, 0).                             *)
(*                                                                           *)
(*  s2n_lib_init pc s (INIT: what s2n_init leaves, the hypothesis that the   *)
(*  library is initialised): the flag initialized is 1 and the FIPS mode is  *)
(*  off (AWS-LC without FIPS). The table of the digest algorithms of AWS-LC  *)
(*  (data_s2n_evp_mds) holds the objects of the decoders mds of the digest   *)
(*  contracts: s2n_int_hashes has that fact, which names mds. The callbacks  *)
(*  of the allocator (data_s2n_mem_malloc_cb and _free_cb) are the           *)
(*  implementations without mlock, s2n_mem_malloc_no_mlock_impl and          *)
(*  s2n_mem_free_no_mlock_impl: a DEPLOYMENT ASSUMPTION (H-ALLOC-NOMLOCK:    *)
(*  S2N_DONT_MLOCK is set in the environment, or mlock is not available,     *)
(*  and s2n_init then installs them; the default implementations, which the  *)
(*  loader writes (relocs.ml) and s2n_init leaves otherwise, allocate whole  *)
(*  pages with mlock and are not covered). The committed theorems of         *)
(*  s2n_alloc, s2n_realloc, s2n_free and the functions that call them state  *)
(*  the slots with the implementations without mlock, so s2n_srv_env does    *)
(*  not say what the loader writes in the two slots (its list of the         *)
(*  relocated slots is s2n_srv_env_relocated of relocs_env.ml). The final    *)
(*  theorem has to say that after s2n_init the two slots hold the functions  *)
(*  without mlock.                                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_lib_static = new_definition
 `s2n_lib_static (pc:num) (s:armstate) <=>
    read (memory :> bytes(word(pc + data_hello_retry_req_random),32)) s =
    num_of_bytelist tls_hello_retry_request_random /\
    read (memory :> bytes8(word(pc + data_extension_lists +
          s2n_extension_type_list_size * 1 +
          s2n_extension_type_list__count))) s = word 3 /\
    read (memory :> bytes8(word(pc + data_extension_lists +
          s2n_extension_type_list_size * 3 +
          s2n_extension_type_list__count))) s = word 3 /\
    read (memory :> bytes16(word(pc +
          data_s2n_server_supported_versions_extension +
          s2n_extension_type__iana_value))) s = word 43 /\
    read (memory :> bytes8(word(pc +
          data_s2n_server_supported_versions_extension +
          s2n_extension_type__is_response))) s = word 1 /\
    read (memory :> bytes16(word(pc +
          data_s2n_server_supported_versions_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc + data_s2n_server_cookie_extension +
          s2n_extension_type__iana_value))) s = word 44 /\
    read (memory :> bytes8(word(pc + data_s2n_server_cookie_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc + data_s2n_server_cookie_extension +
          s2n_extension_type__minimum_version))) s = word 34 /\
    read (memory :> bytes16(word(pc + data_s2n_server_key_share_extension +
          s2n_extension_type__iana_value))) s = word 51 /\
    read (memory :> bytes8(word(pc + data_s2n_server_key_share_extension +
          s2n_extension_type__is_response))) s = word 1 /\
    read (memory :> bytes16(word(pc + data_s2n_server_key_share_extension +
          s2n_extension_type__minimum_version))) s = word 34 /\
    read (memory :> bytes16(word(pc + data_s2n_server_psk_extension +
          s2n_extension_type__iana_value))) s = word 41 /\
    read (memory :> bytes8(word(pc + data_s2n_server_psk_extension +
          s2n_extension_type__is_response))) s = word 1 /\
    read (memory :> bytes16(word(pc + data_s2n_server_psk_extension +
          s2n_extension_type__minimum_version))) s = word 34 /\
    (!i. i < 60
         ==> read (memory :> bytes8(word(pc +
               data_s2n_extension_ianas_to_ids + i))) s =
             word(s2n_extension_id_gcc13_O2(word i))) /\
    read (memory :> bytes16(word(pc + data_s2n_ecc_curve_x25519))) s =
    word 29 /\
    read (memory :> bytes32(word(pc + data_s2n_ecc_curve_x25519 + 4))) s =
    word 948 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_x25519 + 16))) s =
    word 32 /\
    read (memory :> bytes16(word(pc + data_s2n_ecc_curve_secp521r1))) s =
    word 25 /\
    read (memory :> bytes32(word(pc + data_s2n_ecc_curve_secp521r1 + 4))) s =
    word 716 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp521r1 + 16))) s =
    word 133 /\
    read (memory :> bytes16(word(pc + data_s2n_ecc_curve_secp384r1))) s =
    word 24 /\
    read (memory :> bytes32(word(pc + data_s2n_ecc_curve_secp384r1 + 4))) s =
    word 715 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp384r1 + 16))) s =
    word 97 /\
    read (memory :> bytes16(word(pc + data_s2n_ecc_curve_secp256r1))) s =
    word 23 /\
    read (memory :> bytes32(word(pc + data_s2n_ecc_curve_secp256r1 + 4))) s =
    word 415 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp256r1 + 16))) s =
    word 65 /\
    read (memory :> bytelist(word(pc +
          data_s2n_tls13_aes_128_gcm_sha256 + s2n_cipher_suite__iana_value),
          2)) s = [word 0x13; word 0x01] /\
    read (memory :> bytes32(word(pc + data_s2n_tls13_aes_128_gcm_sha256 +
          s2n_cipher_suite__prf_alg))) s = word 4 /\
    read (memory :> bytelist(word(pc +
          data_s2n_tls13_aes_256_gcm_sha384 + s2n_cipher_suite__iana_value),
          2)) s = [word 0x13; word 0x02] /\
    read (memory :> bytes32(word(pc + data_s2n_tls13_aes_256_gcm_sha384 +
          s2n_cipher_suite__prf_alg))) s = word 5 /\
    read (memory :> bytelist(word(pc +
          data_s2n_tls13_chacha20_poly1305_sha256 +
          s2n_cipher_suite__iana_value),2)) s = [word 0x13; word 0x03] /\
    read (memory :> bytes32(word(pc + data_s2n_tls13_chacha20_poly1305_sha256 +
          s2n_cipher_suite__prf_alg))) s = word 4 /\
    read (memory :> bytes8(word(pc + data_extension_lists +
          s2n_extension_type_list_size * 4 +
          s2n_extension_type_list__count))) s = word 5 /\
    read (memory :> bytes16(word(pc + data_s2n_server_server_name_extension +
          s2n_extension_type__iana_value))) s = word 0 /\
    read (memory :> bytes8(word(pc + data_s2n_server_server_name_extension +
          s2n_extension_type__is_response))) s = word 1 /\
    read (memory :> bytes16(word(pc + data_s2n_server_server_name_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_server_max_fragment_length_extension +
          s2n_extension_type__iana_value))) s = word 1 /\
    read (memory :> bytes8(word(pc +
          data_s2n_server_max_fragment_length_extension +
          s2n_extension_type__is_response))) s = word 1 /\
    read (memory :> bytes16(word(pc +
          data_s2n_server_max_fragment_length_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc + data_s2n_server_alpn_extension +
          s2n_extension_type__iana_value))) s = word 16 /\
    read (memory :> bytes8(word(pc + data_s2n_server_alpn_extension +
          s2n_extension_type__is_response))) s = word 1 /\
    read (memory :> bytes16(word(pc + data_s2n_server_alpn_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_quic_transport_parameters_extension +
          s2n_extension_type__iana_value))) s = word 57 /\
    read (memory :> bytes8(word(pc +
          data_s2n_quic_transport_parameters_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_quic_transport_parameters_extension +
          s2n_extension_type__minimum_version))) s = word 34 /\
    read (memory :> bytes16(word(pc +
          data_s2n_server_early_data_indication_extension +
          s2n_extension_type__iana_value))) s = word 42 /\
    read (memory :> bytes8(word(pc +
          data_s2n_server_early_data_indication_extension +
          s2n_extension_type__is_response))) s = word 1 /\
    read (memory :> bytes16(word(pc +
          data_s2n_server_early_data_indication_extension +
          s2n_extension_type__minimum_version))) s = word 0`;;

let s2n_lib_init = new_definition
 `s2n_lib_init (pc:num) (s:armstate) <=>
    read (memory :> bytes8(word(pc + data_initialized))) s = word 1 /\
    read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled))) s =
    word 0 /\
    read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
    word(pc + s2n_mem_malloc_no_mlock_impl) /\
    read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
    word(pc + s2n_mem_free_no_mlock_impl)`;;

(* The types of the extensions of the ClientHello (list 0 of the extension   *)
(* lists, 20 types, in the data of the image): the IANA value, whether the   *)
(* extension is a response and the minimum version of each. The cookie type  *)
(* (44) is a response; the others are requests. The IANA values are pairwise *)
(* different and in s2n_supported_extensions (checked in                     *)
(* s2n_inv_foot.ml).                                                         *)

let s2n_lib_static_ch = new_definition
 `s2n_lib_static_ch (pc:num) (s:armstate) <=>
    read (memory :> bytes8(word(pc + data_extension_lists +
          s2n_extension_type_list_size * 0 +
          s2n_extension_type_list__count))) s = word 20 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_supported_versions_extension +
          s2n_extension_type__iana_value))) s = word 43 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_supported_versions_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_supported_versions_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_supported_groups_extension +
          s2n_extension_type__iana_value))) s = word 10 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_supported_groups_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_supported_groups_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_key_share_extension +
          s2n_extension_type__iana_value))) s = word 51 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_key_share_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_key_share_extension +
          s2n_extension_type__minimum_version))) s = word 34 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_signature_algorithms_extension +
          s2n_extension_type__iana_value))) s = word 13 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_signature_algorithms_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_signature_algorithms_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_server_name_extension +
          s2n_extension_type__iana_value))) s = word 0 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_server_name_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_server_name_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_alpn_extension +
          s2n_extension_type__iana_value))) s = word 16 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_alpn_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_alpn_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_npn_extension +
          s2n_extension_type__iana_value))) s = word 13172 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_npn_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_npn_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_cert_status_request_extension +
          s2n_extension_type__iana_value))) s = word 5 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_cert_status_request_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_cert_status_request_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_sct_list_extension +
          s2n_extension_type__iana_value))) s = word 18 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_sct_list_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_sct_list_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_max_frag_len_extension +
          s2n_extension_type__iana_value))) s = word 1 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_max_frag_len_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_max_frag_len_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_session_ticket_extension +
          s2n_extension_type__iana_value))) s = word 35 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_session_ticket_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_session_ticket_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_ec_point_format_extension +
          s2n_extension_type__iana_value))) s = word 11 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_ec_point_format_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_ec_point_format_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_pq_kem_extension +
          s2n_extension_type__iana_value))) s = word 65025 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_pq_kem_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_pq_kem_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_renegotiation_info_extension +
          s2n_extension_type__iana_value))) s = word 65281 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_renegotiation_info_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_renegotiation_info_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_cookie_extension +
          s2n_extension_type__iana_value))) s = word 44 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_cookie_extension +
          s2n_extension_type__is_response))) s = word 1 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_cookie_extension +
          s2n_extension_type__minimum_version))) s = word 34 /\
    read (memory :> bytes16(word(pc +
          data_s2n_quic_transport_parameters_extension +
          s2n_extension_type__iana_value))) s = word 57 /\
    read (memory :> bytes8(word(pc +
          data_s2n_quic_transport_parameters_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_quic_transport_parameters_extension +
          s2n_extension_type__minimum_version))) s = word 34 /\
    read (memory :> bytes16(word(pc +
          data_s2n_psk_key_exchange_modes_extension +
          s2n_extension_type__iana_value))) s = word 45 /\
    read (memory :> bytes8(word(pc +
          data_s2n_psk_key_exchange_modes_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_psk_key_exchange_modes_extension +
          s2n_extension_type__minimum_version))) s = word 34 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_early_data_indication_extension +
          s2n_extension_type__iana_value))) s = word 42 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_early_data_indication_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_early_data_indication_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_ems_extension +
          s2n_extension_type__iana_value))) s = word 23 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_ems_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_ems_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_psk_extension +
          s2n_extension_type__iana_value))) s = word 41 /\
    read (memory :> bytes8(word(pc +
          data_s2n_client_psk_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc +
          data_s2n_client_psk_extension +
          s2n_extension_type__minimum_version))) s = word 34`;;

(* The writable data of the image, as the loader leaves it and as the code   *)
(* of s2n_negotiate and its callees need it: the relocated slots (the GOT    *)
(* slots and the pointers of the tables and of the extension lists) for the  *)
(* addresses imp of the imported functions, the TLS 1.3 tables as bytes      *)
(* (the TLS 1.2 tables are the ghosts hs12 and sm12), and the flag of the    *)
(* stack traces off. Nothing here is written by a call: the frame of the     *)
(* statement excludes the data of the image.                                 *)

let s2n_srv_env = new_definition
 `s2n_srv_env (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
              (s:armstate) <=>
    elf_relocated memory s (s2n_srv_env_relocated pc imp) /\
    read (memory :> bytes(word(pc + data_tls13_handshakes),32768)) s =
    num_of_wordlist tls13_handshakes_gcc13_O2 /\
    read (memory :> bytes(word(pc + data_tls13_state_machine),504)) s =
    num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
    read (memory :> bytes(word(pc + data_handshakes),32768)) s = hs12 /\
    read (memory :> bytes(word(pc + data_state_machine),504)) s = sm12 /\
    read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s =
    word 0 /\
    s2n_lib_static pc s /\ s2n_lib_static_ch pc s /\ s2n_lib_init pc s`;;

(* THE MEMORY PART OF THE INVARIANT.                                         *)

let s2n_srv_mem = new_definition
 `s2n_srv_mem (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (conn:int64)
    (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (cfg:tls_cfg) (tr:tls_ev list) (rest:byte list) (s:armstate) <=>
    s2n_srv_env pc imp hs12 sm12 s /\
    s2n_srv_fields conn tr s /\
    s2n_srv_pending_in conn s = rest /\
    s2n_srv_cb conn recvf sendf rctx sctx s /\
    s2n_cfg_rel pkv ka kl conn cfg s /\
    s2n_cfg_ok pc conn s`;;
