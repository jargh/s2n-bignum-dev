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

needs "common/tls13_hkdf.ml";;
needs "common/tls13_server_machine.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables_rfc.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_send_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/relocs_env.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_static_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_security_policy_supports_tls13_spec.ml";;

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
(* s2n_pkey_evp_size, s2n_signature_scheme_validate_for_send, s2n_prf_new,   *)
(* s2n_handshake_hashes_new, s2n_record_algorithm (the encryption limit),    *)
(* s2n_cert_status_should_send, s2n_server_sct_list_should_send and          *)
(* s2n_is_sig_scheme_valid_for_auth install.                                 *)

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
  "s2n_signature_scheme_size",56;
  "s2n_signature_scheme__hash_alg",16;
  "s2n_signature_scheme__sig_alg",20;
  "s2n_signature_scheme__minimum_protocol_version",24;
  "s2n_signature_scheme__maximum_protocol_version",25;
  "s2n_signature_scheme__libcrypto_nid",26;
  "s2n_signature_scheme__signature_curve",32;
  "s2n_record_algorithm_size",24;
  "s2n_record_algorithm__cipher",0;
  "s2n_record_algorithm__hmac_alg",8;
  "s2n_record_algorithm__flags",12;
  "s2n_record_algorithm__encryption_limit",16;
  "s2n_cert_chain_and_key_size",88;
  "s2n_cert_chain_and_key__ocsp_status__size",24;
  "s2n_cert_chain_and_key__sct_list__size",48;
  "s2n_cert_size",112;
  "s2n_pkey__size",8;
  "s2n_pkey__sign",16;
  "s2n_prf_working_space_size",560;
  "s2n_handshake_hashes_size",496];;

let () = List.iter (fun n -> ignore(layout n))
  ["data_s2n_null_cipher"; "data_s2n_tls13_aes128_gcm";
   "data_s2n_tls13_aes256_gcm"; "data_s2n_chacha20_poly1305";
   "data_s2n_tls13_record_alg_aes128_gcm";
   "data_s2n_tls13_record_alg_aes256_gcm";
   "data_s2n_tls13_record_alg_chacha20_poly1305";
   "data_s2n_unknown_protocol_version";
   "data_s2n_tls13_label_client_early_traffic_secret";
   "data_s2n_tls13_label_client_handshake_traffic_secret";
   "data_s2n_tls13_label_server_handshake_traffic_secret";
   "data_s2n_tls13_label_client_application_traffic_secret";
   "data_s2n_tls13_label_server_application_traffic_secret";
   "data_s2n_tls13_label_finished";
   "data_s2n_tls13_label_exporter_master_secret";
   "data_s2n_tls13_label_resumption_master_secret";
   "data_s2n_tls13_label_traffic_secret_key";
   "data_s2n_tls13_label_traffic_secret_iv";
   "data_s2n_tls13_label_client_early_traffic_secret_data";
   "data_s2n_tls13_label_client_handshake_traffic_secret_data";
   "data_s2n_tls13_label_server_handshake_traffic_secret_data";
   "data_s2n_tls13_label_client_application_traffic_secret_data";
   "data_s2n_tls13_label_server_application_traffic_secret_data";
   "data_s2n_tls13_label_finished_data";
   "data_s2n_tls13_label_exporter_master_secret_data";
   "data_s2n_tls13_label_resumption_master_secret_data";
   "data_s2n_tls13_label_traffic_secret_key_data";
   "data_s2n_tls13_label_traffic_secret_iv_data";
   "data_s2n_tls13_label_derived_secret";
   "data_s2n_tls13_label_derived_secret_data"; "data_zero_value_bytes";
   "data_sha256_empty_digest"; "data_sha384_empty_digest";
   "data_s2n_ecc_curve_x25519"; "data_s2n_ecc_curve_secp256r1";
   "data_s2n_ecc_curve_secp384r1"; "data_s2n_ecc_curve_secp521r1";
   "s2n_connection__ktls_recv_enabled";
   "s2n_connection__ktls_recv_enabled_bit";
   "s2n_connection__early_data_expected";
   "s2n_connection__early_data_expected_bit";
   "s2n_connection__handshake__renegotiation";
   "s2n_connection__handshake__renegotiation_bit"];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__config"; "s2n_connection__security_policy_override";
   "s2n_config__security_policy"; "s2n_config__default_certs_by_type";
   "s2n_security_policy__cipher_preferences";
   "s2n_security_policy__ecc_preferences"; "s2n_connection__in_status";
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
   "s2n_kem_preferences_size";
   "s2n_connection__kex_params__client_kem_group_params";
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
   "s2n_cipher_suite__key_exchange_alg"; "s2n_cipher_suite__record_alg";
   "s2n_cipher_suite__auth_method"; "s2n_cipher_suite_size";
   "s2n_cipher_suite__minimum_required_tls_version";
   "s2n_security_policy_size";
   "s2n_security_policy__strongly_preferred_groups";
   "s2n_cipher_preferences_size"; "data_s2n_rsa";
   "data_s2n_null_sig_scheme";
   "data_security_policy_selection"; "s2n_connection__psk_params__chosen_psk";
   "data_s2n_mem_malloc_cb"; "data_s2n_mem_free_cb";
   "s2n_mem_malloc_no_mlock_impl"; "s2n_mem_free_no_mlock_impl";
   "data_s2n_fips_mode_enabled"; "data_s2n_in_integ_test_value";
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
   "s2n_connection__extension_requests_received";
   "s2n_connection__handshake__async_state"; "s2n_config__verify_after_sign";
   "s2n_config__verify_after_sign_bit"; "S2N_EXTENSION_LIST_CERTIFICATE";
   "s2n_config__accept_mfl"; "s2n_config__accept_mfl_bit";
   "s2n_connection__multirecord_send"; "s2n_connection__ktls_send_enabled";
   "s2n_connection__multirecord_send_bit";
   "s2n_connection__ktls_send_enabled_bit";
   "s2n_connection__reader_warning_out";
   "s2n_config__send_buffer_size_override";
   "s2n_connection__max_outgoing_fragment_length";
   "s2n_crypto_parameters__server_sequence_number";
   "data_s2n_null_cipher_suite"; "data_s2n_record_alg_null";
   "data_s2n_null_cipher";
   "s2n_connection__cookie__data"; "s2n_connection__cookie__size";
   "data_s2n_in_unit_test_value";
   "S2N_EXTENSION_LIST_EMPTY"; "data_s2n_cert_status_extension";
   "data_s2n_server_sct_list_extension"; "s2n_pkey_evp_size";
   "s2n_pkey_evp_sign";
   "s2n_connection__kex_params__server_ecc_evp_params";
   "s2n_connection__kex_params__mutually_supported_curves";
   "s2n_connection__kex_params__client_ecc_evp_params";
   "s2n_connection__kex_params__server_kem_group_params";
   "s2n_config__application_protocols__size";
   "s2n_connection__application_protocols_overridden__size";
   "s2n_connection__corked_io"; "s2n_connection__corked_io_bit";
   "s2n_connection__managed_send_io"; "s2n_connection__managed_send_io_bit";
   "s2n_connection__managed_recv_io"; "s2n_connection__managed_recv_io_bit";
   "S2N_ERR_IO_BLOCKED"];;

(* the slot of the key object (evp_pkey) of the curve of the server's KEM   *)
(* group of the connection, under a shorter name                             *)

install_layout
 ["s2n_kem_srv_pkey",
  layout ("s2n_connection__kex_params__server_kem_group_params__" ^
          "ecc_params__evp_pkey")];;

let () = assert (layout "s2n_kem_srv_pkey" = 760);;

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
(* superset of those that the key can make. The certificates of the          *)
(* configuration have lengths in 1 to 2^24 - 1 (the length of a certificate  *)
(* in the message is 3 bytes), and the whole chain, with the 4 bytes of the  *)
(* header and the 16 of the callbacks that the handler of the Certificate    *)
(* message leaves, fits in the 17413 bytes of handshake.io (so the message   *)
(* is written with no growth of the blob: the chain of 17393 bytes or more   *)
(* is outside the scope).                                                    *)
(* ------------------------------------------------------------------------- *)

(* The room that the Certificate message of TLS 1.3 needs in handshake.io   *)
(* for the certificates of a chain: 3 bytes of length, the certificate and   *)
(* 2 bytes of extensions each (s2n_scc_room_gcc13_O2 T).                     *)

let s2n_chain_room = define
 `(s2n_chain_room ([]:(byte list)list) = 0) /\
  (s2n_chain_room (CONS c cs) = 5 + LENGTH c + s2n_chain_room cs)`;;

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
      ~(read (memory :> bytes64
           (word_add p (word s2n_cert__raw__data))) s = word 0) /\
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
(* policy for a minimum version above TLS 1.2), and no TLS 1.3 KEM group    *)
(* (D1b-xiv, G5: the pointer to the KEM preferences of the policy is not     *)
(* NULL, it is the structure s2n_kem_preferences_null of the image, and its  *)
(* count of TLS 1.3 KEM groups is 0; s2n_pol_regions has its 32 bytes).      *)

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
    ~(read (memory :> bytes64
         (word_add policy (word s2n_security_policy__kem_preferences))) s =
      word 0) /\
    read (memory :> bytes8
           (word_add
             (read (memory :> bytes64
               (word_add policy
                 (word s2n_security_policy__kem_preferences))) s)
             (word s2n_kem_preferences__tls13_kem_group_count))) s =
    word 0 /\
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
                   (tls_cfg_certs cfg) s) /\
    ALL (\cert. ALL (\c. 1 <= LENGTH c /\ LENGTH c < 2 EXP 24)
                    (tls_cert_chain cert) /\
               s2n_chain_room (tls_cert_chain cert) + 20 <= 17413)
        (tls_cfg_certs cfg)`;;

(* The domain-name map of a configuration holds the certificate chains that  *)
(* the library picks by the server_name of the ClientHello: the entries      *)
(* (48 bytes each from the table, free when the size of the key is 0) have   *)
(* as value the address of an array of 4 pointers to chains, one for each    *)
(* certificate type (the probe of the image shows the 32 bytes). Each must   *)
(* be NULL or the default certificate of its own type, which s2n_cfg_rel    *)
(* lists (item 1.9: a second certificate of the same key type is chosen by   *)
(* SNI and its chain sent: dumps/fresh_extracert).                           *)

let s2n_map_entry_ok = new_definition
 `s2n_map_entry_ok (tbl:int64) (n:num) (config:int64) (s:armstate) <=>
    (let e = word_add tbl (word(48 * n)) in
     read (memory :> bytes32
            (word_add e (word (s2n_map_entry__key + s2n_blob__size)))) s =
     word 0 \/
     (let v = read (memory :> bytes64
                 (word_add e (word s2n_map_entry__value))) s in
      ALL (\j. read (memory :> bytes64 (word_add v (word (8 * j)))) s =
               word 0 \/
               read (memory :> bytes64 (word_add v (word (8 * j)))) s =
               read (memory :> bytes64
                 (word_add config
                   (word(s2n_config__default_certs_by_type + 8 * j)))) s)
          [0;1;2;3]))`;;

let s2n_map_only = define
 `(s2n_map_only (tbl:int64) 0 (config:int64) (s:armstate) <=> T) /\
  (s2n_map_only tbl (SUC n) config s <=>
     s2n_map_entry_ok tbl n config s /\ s2n_map_only tbl n config s)`;;

(* ------------------------------------------------------------------------- *)
(* THE SECURITY POLICY of the connection is a static object of the image:    *)
(* the setters of the policy take the names of the entries of the table      *)
(* security_policy_selection (216 entries, 200 different policies) or the    *)
(* default policy, and everything that the chain of the ClientHello reads    *)
(* through the policy is in the image: the policy (72 bytes), its cipher     *)
(* preferences (24), the array of the suites (8 bytes each), each suite (104 *)
(* bytes), the key exchange of the suite (its flag byte and its two          *)
(* function pointers, 1 and 16 bytes) and its record algorithm (24), the     *)
(* signature preferences (16), the array of the schemes, each scheme (56)    *)
(* and the number of its curve (4 bytes at the offset 4 of the curve), the   *)
(* ECC preferences (16), the array of the curves and each curve (8), and the *)
(* strongly preferred groups (16 bytes and the array of their ids, 2 bytes   *)
(* each). s2n_pol_regions lists these regions (a NULL pointer gives an empty *)
(* region: the signature, ECC and group preferences, the key exchange of a   *)
(* TLS 1.3 suite, the record algorithm of an unavailable suite, a scheme     *)
(* without a curve), s2n_pol_static says that they lie in the image: in the *)
(* code and read-only data (10 regions of the 200 policies: a few of the     *)
(* structs are there) or in the writable data, and not at address 0; and    *)
(* that the policy, the cipher preferences, the array and the suites, the   *)
(* functions of the key exchanges and the record algorithms, the regions     *)
(* that the selection of the cipher suite requires in the writable data     *)
(* (s2n_pol_data_regions), are there.                                        *)
(* s2n_pol_closed says that every suite, scheme and curve that the arrays    *)
(* point to is one of the objects of s2n_static_tables.ml (a scheme is not   *)
(* NULL and not the null scheme), whose fields s2n_lib_static_tab states,    *)
(* and s2n_pol_no_rsa is a condition of the scope                            *)
(* of the statement: no suite of the policy has the key exchange RSA (the    *)
(* model of the ClientHello chain selects the signature algorithm without    *)
(* the RSA branch of the image): 115 of the 200 policies, and 40 of the 80   *)
(* named policies that the scope covers, have a suite with it. These three   *)
(* are conjuncts of s2n_cfg_ok below, established by the application's       *)
(* choice of the policy (the configuration and the connection are made with  *)
(* the setters, which only point to the static policies) and kept because    *)
(* nothing writes the data of the image except the loader's own (the         *)
(* statement of every handler excludes it). Regions that the chain reads     *)
(* are in s2n_fp_foreign (toplevel_foot.ml).                                 *)
(* ------------------------------------------------------------------------- *)

(* the region (p,n), empty if p is NULL, and the region (p + off,n)          *)

let s2n_fp_blk = new_definition
 `s2n_fp_blk (p:int64) (n:num) : int64#num =
    (p, if p = word 0 then 0 else n)`;;

let s2n_fp_blko = new_definition
 `s2n_fp_blko (p:int64) (off:num) (n:num) : int64#num =
    (word_add p (word off), if p = word 0 then 0 else n)`;;

(* the policy of the connection: its own if it has one, else that of its    *)
(* configuration                                                             *)

let s2n_policy_of = new_definition
 `s2n_policy_of (conn:int64) (s:armstate) : int64 =
    let override = read (memory :> bytes64
          (word_add conn (word s2n_connection__security_policy_override))) s in
    if override = word 0
    then read (memory :> bytes64
          (word_add (read (memory :> bytes64
                     (word_add conn (word s2n_connection__config))) s)
                    (word s2n_config__security_policy))) s
    else override`;;

(* the n pointers of the array at arr *)

let s2n_pol_arr = define
 `(s2n_pol_arr (arr:int64) 0 (s:armstate) = ([]:int64 list)) /\
  (s2n_pol_arr arr (SUC n) s =
     CONS (read (memory :> bytes64 arr) s)
          (s2n_pol_arr (word_add arr (word 8)) n s))`;;

(* the suites, the schemes and the curves of the policy, as lists of        *)
(* pointers (the schemes and the curves of a policy without the preferences  *)
(* are none)                                                                 *)

let s2n_pol_cp = new_definition
 `s2n_pol_cp (conn:int64) (s:armstate) : int64 =
    read (memory :> bytes64
      (word_add (s2n_policy_of conn s)
                (word s2n_security_policy__cipher_preferences))) s`;;

let s2n_pol_sp = new_definition
 `s2n_pol_sp (conn:int64) (s:armstate) : int64 =
    read (memory :> bytes64
      (word_add (s2n_policy_of conn s)
                (word s2n_security_policy__signature_preferences))) s`;;

let s2n_pol_ep = new_definition
 `s2n_pol_ep (conn:int64) (s:armstate) : int64 =
    read (memory :> bytes64
      (word_add (s2n_policy_of conn s)
                (word s2n_security_policy__ecc_preferences))) s`;;

let s2n_pol_gp = new_definition
 `s2n_pol_gp (conn:int64) (s:armstate) : int64 =
    read (memory :> bytes64
      (word_add (s2n_policy_of conn s)
                (word s2n_security_policy__strongly_preferred_groups))) s`;;

let s2n_pol_suite_list = new_definition
 `s2n_pol_suite_list (conn:int64) (s:armstate) : int64 list =
    let cp = s2n_pol_cp conn s in
    s2n_pol_arr (read (memory :> bytes64
                  (word_add cp (word s2n_cipher_preferences__suites))) s)
                (val(read (memory :> bytes16 cp) s)) s`;;

let s2n_pol_scheme_list = new_definition
 `s2n_pol_scheme_list (conn:int64) (s:armstate) : int64 list =
    let sp = s2n_pol_sp conn s in
    if sp = word 0 then []
    else s2n_pol_arr (read (memory :> bytes64
                       (word_add sp
                         (word s2n_signature_preferences__signature_schemes)))
                       s)
                     (val(read (memory :> bytes8 sp) s)) s`;;

let s2n_pol_curve_list = new_definition
 `s2n_pol_curve_list (conn:int64) (s:armstate) : int64 list =
    let ep = s2n_pol_ep conn s in
    if ep = word 0 then []
    else s2n_pol_arr (read (memory :> bytes64
                       (word_add ep (word s2n_ecc_preferences__ecc_curves)))
                       s)
                     (val(read (memory :> bytes8 ep) s)) s`;;

(* the regions read through a suite and through a scheme *)

let s2n_pol_suite_regions = new_definition
 `s2n_pol_suite_regions (cs:int64) (s:armstate) : (int64#num)list =
    let kx = read (memory :> bytes64
               (word_add cs (word s2n_cipher_suite__key_exchange_alg))) s
    and ra = read (memory :> bytes64
               (word_add cs (word s2n_cipher_suite__record_alg))) s in
    [cs,s2n_cipher_suite_size; s2n_fp_blk kx 1; s2n_fp_blko kx 24 16;
     s2n_fp_blk ra s2n_record_algorithm_size]`;;

let s2n_pol_scheme_regions = new_definition
 `s2n_pol_scheme_regions (sc:int64) (s:armstate) : (int64#num)list =
    if sc = word 0 then []
    else [sc,s2n_signature_scheme_size;
          s2n_fp_blko (read (memory :> bytes64
                        (word_add sc
                          (word s2n_signature_scheme__signature_curve))) s)
                      4 4]`;;

let s2n_pol_regions = new_definition
 `s2n_pol_regions (conn:int64) (s:armstate) : (int64#num)list =
    let pol = s2n_policy_of conn s in
    let cp = s2n_pol_cp conn s
    and sp = s2n_pol_sp conn s
    and ep = s2n_pol_ep conn s
    and gp = s2n_pol_gp conn s
    and kp = read (memory :> bytes64
               (word_add pol (word s2n_security_policy__kem_preferences))) s in
    APPEND [pol,s2n_security_policy_size;
            cp,s2n_cipher_preferences_size;
            read (memory :> bytes64
              (word_add cp (word s2n_cipher_preferences__suites))) s,
            8 * val(read (memory :> bytes16 cp) s)]
     (APPEND (ITLIST (\cs acc. APPEND (s2n_pol_suite_regions cs s) acc)
                     (s2n_pol_suite_list conn s) ([]:(int64#num)list))
      (APPEND (if sp = word 0 then []
               else [sp,16;
                     read (memory :> bytes64
                       (word_add sp
                         (word s2n_signature_preferences__signature_schemes)))
                       s,
                     8 * val(read (memory :> bytes8 sp) s)])
       (APPEND (ITLIST (\sc acc. APPEND (s2n_pol_scheme_regions sc s) acc)
                       (s2n_pol_scheme_list conn s) ([]:(int64#num)list))
        (APPEND (if ep = word 0 then []
                 else [ep,16;
                       read (memory :> bytes64
                         (word_add ep (word s2n_ecc_preferences__ecc_curves)))
                         s,
                       8 * val(read (memory :> bytes8 ep) s)])
         (APPEND (MAP (\cu. s2n_fp_blk cu 8) (s2n_pol_curve_list conn s))
                 (APPEND
                   (if gp = word 0 then []
                    else [gp,16;
                          read (memory :> bytes64 (word_add gp (word 8))) s,
                          2 * val(read (memory :> bytes8 gp) s)])
                   [s2n_fp_blk kp s2n_kem_preferences_size]))))))`;;

(* the regions of the chain that the selection of the cipher suite reads   *)
(* (s2n_set_cipher_as_server) and that lie in the writable data segment, in *)
(* all 200 policies: the policy, its cipher preferences with the array of   *)
(* the suites, each suite, the functions of its key exchange, its record    *)
(* algorithm                                                                 *)

let s2n_pol_data_regions = new_definition
 `s2n_pol_data_regions (conn:int64) (s:armstate) : (int64#num)list =
    let cp = s2n_pol_cp conn s in
    APPEND [s2n_policy_of conn s,s2n_security_policy_size;
            cp,s2n_cipher_preferences_size;
            read (memory :> bytes64
              (word_add cp (word s2n_cipher_preferences__suites))) s,
            8 * val(read (memory :> bytes16 cp) s)]
     (ITLIST (\cs acc. APPEND (s2n_pol_suite_regions cs s) acc)
             (s2n_pol_suite_list conn s) ([]:(int64#num)list))`;;

let s2n_pol_static = new_definition
 `s2n_pol_static (pc:num) (conn:int64) (s:armstate) <=>
    ALL (\r. SND r = 0 \/
             (~(FST r = word 0) /\
              EX (contained r) [word pc,libs2n_size;
                                word(pc + libs2n_data),libs2n_data_size]))
        (s2n_pol_regions conn s) /\
    ALL (\r. SND r = 0 \/
             (~(FST r = word 0) /\
              contained r (word(pc + libs2n_data),libs2n_data_size)))
        (s2n_pol_data_regions conn s)`;;

let s2n_pol_closed = new_definition
 `s2n_pol_closed (pc:num) (conn:int64) (s:armstate) <=>
    ALL (\cs. EX (\t. cs = word(pc + FST t)) s2n_static_suites_gcc13_O2)
        (s2n_pol_suite_list conn s) /\
    ALL (\sc. ~(sc = word(pc + data_s2n_null_sig_scheme)) /\
              EX (\t. sc = word(pc + FST t)) s2n_static_schemes_gcc13_O2)
        (s2n_pol_scheme_list conn s) /\
    ALL (\cu. EX (\t. cu = word(pc + FST t)) s2n_static_curves_gcc13_O2)
        (s2n_pol_curve_list conn s)`;;

let s2n_pol_no_rsa = new_definition
 `s2n_pol_no_rsa (pc:num) (conn:int64) (s:armstate) <=>
    ALL (\cs. ~(read (memory :> bytes64
                  (word_add cs (word s2n_cipher_suite__key_exchange_alg))) s =
                word(pc + data_s2n_rsa)))
        (s2n_pol_suite_list conn s)`;;

(* s2n_pol_no_spg: the security policy has no strongly preferred groups: the *)
(* pointer to the list (the field strongly_preferred_groups of the policy)   *)
(* is NULL or the count of the list (its first byte) is 0. The selection of  *)
(* the key share of the ClientHello chain has a case (kind 4) in which a     *)
(* strongly preferred group asks for a HelloRetryRequest although the client *)
(* already sent a key share for another group: then the key object of the    *)
(* client stays while the group of the connection changes, which the part    *)
(* s2n_int_kex of the internal invariant excludes. The policies of the image *)
(* that have such a list are out of the scope of the statement.              *)

let s2n_pol_no_spg = new_definition
 `s2n_pol_no_spg (conn:int64) (s:armstate) <=>
    s2n_pol_gp conn s = word 0 \/
    read (memory :> bytes8 (s2n_pol_gp conn s)) s = word 0`;;

(* s2n_pol_ecdhe_only: every suite of the policy has the key exchange        *)
(* ECDHE or the pseudo key exchange of TLS 1.3 (the pointer in the suite is  *)
(* one of the two static structs of the image, s2n_ecdhe or s2n_tls13_kex):  *)
(* no DHE, no RSA, no KEM. The callbacks of the key exchange that the        *)
(* selection of the suite calls for the suites of the policy read the        *)
(* parameters of a DHE key exchange (the configuration) and the default      *)
(* certificates (RSA), which the contracts of the callbacks do not cover.    *)

let s2n_pol_ecdhe_only = new_definition
 `s2n_pol_ecdhe_only (pc:num) (conn:int64) (s:armstate) <=>
    ALL (\cs. read (memory :> bytes64
                  (word_add cs (word s2n_cipher_suite__key_exchange_alg))) s =
              word(pc + data_s2n_ecdhe) \/
              read (memory :> bytes64
                  (word_add cs (word s2n_cipher_suite__key_exchange_alg))) s =
              word(pc + data_s2n_tls13_kex))
        (s2n_pol_suite_list conn s)`;;

(* s2n_pol_tls13: the policy of the connection supports TLS 1.3 (the        *)
(* predicate of s2n_security_policy_supports_tls13, which s2n_negotiate's   *)
(* ClientHello handler decides on: the cached bit of the entry of the table *)
(* of the named policies that has the policy, or, for a policy that is not  *)
(* in the table, a suite of the cipher preferences with a minimum version   *)
(* above TLS 1.2). The table has 216 entries (s2n_lib_static_tab). Without  *)
(* it the handler lowers the server version of the connection to TLS 1.2.   *)

let s2n_pol_tls13 = new_definition
 `s2n_pol_tls13 (pc:num) (conn:int64) (s:armstate) <=>
    s2n_sps_supports_tls13_gcc13_O2 (s2n_policy_of conn s) 216
      (\i. read (memory :> bytes64(word(pc + data_security_policy_selection +
                 24 * i + 8))) s)
      (\i. read (memory :> bytes8(word(pc + data_security_policy_selection +
                 24 * i + 16))) s)
      (s2n_pol_cp conn s)
      (read (memory :> bytes16 (s2n_pol_cp conn s)) s)
      (\j. read (memory :> bytes8
              (word_add (EL j (s2n_pol_suite_list conn s))
                        (word s2n_cipher_suite__minimum_required_tls_version)))
              s)`;;

(* s2n_pol_ecc_le4: the list of the elliptic curves of the policy has at    *)
(* most four entries (the pointer to the list is NULL, or its first byte,   *)
(* the count, is at most 4). The handler of the extension of the supported  *)
(* groups writes the curve j of the policy to the slot j of the four        *)
(* mutually supported curves of the connection: with a longer list it would *)
(* write past the slots. The count is 4 or less in all 200 policies of the  *)
(* table of the named policies (23 policies have 4, 115 have 3, 53 have 2,  *)
(* 21 have 1 and 4 have none).                                              *)

let s2n_pol_ecc_le4 = new_definition
 `s2n_pol_ecc_le4 (conn:int64) (s:armstate) <=>
    s2n_pol_ep conn s = word 0 \/
    val(read (memory :> bytes8 (s2n_pol_ep conn s)) s) <= 4`;;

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
(* suite and without KEM groups). The next three conjuncts say that it is a  *)
(* static policy of the image, whose suites, schemes and curves are those of *)
(* the static tables, and that it has no RSA key exchange suite (s2n_pol_*   *)
(* above). The last ones are about what the handlers of the ClientHello and  *)
(* of the Certificate and CertificateVerify messages read: the default       *)
(* certificate of type 3 (ML-DSA) is NULL, the flag verify_after_sign is     *)
(* off, no asynchronous operation is in progress (async_state 0), the        *)
(* parameters of the KEM groups of the server and of the client are NULL    *)
(* (the policy has no KEM group; the key object of the curve of the server's *)
(* group, the slot evp_pkey at 760, is not here since D1b-xv: s2n_int_fresh  *)
(* gives it at the entries of the two hellos and s2n_int_kex while a hello   *)
(* is pending), the maximum fragment length is not                           *)
(* accepted (accept_mfl off), the send buffer has no size override, the     *)
(* connection does not send several records at once (multirecord_send) or   *)
(* through the kernel (kTLS), has no warning alert to send (reader_warning_  *)
(* out 0), the cookie of the connection is empty (a client's), and the       *)
(* chain-and-key struct of each                                              *)
(* default certificate has no OCSP response and no SCT list (the sizes are   *)
(* 0) and a private key whose pkey object is not NULL and whose functions    *)
(* size and sign are those of EVP keys.                                      *)
(*                                                                           *)
(* The key exchange of every suite of the policy is ECDHE or the one of TLS  *)
(* 1.3 (s2n_pol_ecdhe_only) and the policy supports TLS 1.3 (s2n_pol_tls13, *)
(* the last conjunct). The policy has no strongly                            *)
(* preferred groups (s2n_pol_no_spg), and the                                *)
(* connection has no socket managed by the library: the flags corked_io,     *)
(* managed_send_io and managed_recv_io (the first word of the connection)    *)
(* are clear, because s2n_advance_message, which s2n_finish_read and the     *)
(* driver call, calls the quickack function of the library when              *)
(* managed_recv_io is set, and that function writes a byte of the context of *)
(* the receive callback outside every frame of the statement (the            *)
(* application sets its own callbacks: s2n_srv_cb). The ALPN lists of the    *)
(* configuration and of the connection are empty (the sizes of the blobs are *)
(* 0: the callbacks of the extension read them).                             *)

(* D1b-xii (a228, a231): the last three conjuncts are three flags of the     *)
(* connection that only the code of a client or of the early data sets: the  *)
(* receive flag of the kernel TLS (the byte at conn + 2, the same byte as    *)
(* the send flag), the early data expected flag and the renegotiation flag.  *)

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
          config s) /\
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
    word 0 /\
    s2n_pol_static pc conn s /\ s2n_pol_closed pc conn s /\
    s2n_pol_no_rsa pc conn s /\ s2n_pol_no_spg conn s /\
    read (memory :> bytes64
           (word_add config
             (word(s2n_config__default_certs_by_type + 24)))) s = word 0 /\
    ~bit s2n_config__verify_after_sign_bit
       (read (memory :> bytes8
         (word_add config (word s2n_config__verify_after_sign))) s) /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__async_state))) s =
    word 0 /\
    ALL (\off. read (memory :> bytes64 (word_add conn (word off))) s = word 0)
        [s2n_connection__kex_params__server_kem_group_params;
         s2n_connection__kex_params__server_kem_group_params__kem_params;
         s2n_connection__kex_params__server_kem_group_params__ecc_params;
         s2n_connection__kex_params__client_kem_group_params;
         s2n_connection__kex_params__client_kem_group_params__kem_params;
         s2n_connection__kex_params__client_kem_group_params__ecc_params] /\
    ~bit s2n_config__accept_mfl_bit
       (read (memory :> bytes8
         (word_add config (word s2n_config__accept_mfl))) s) /\
    read (memory :> bytes32
           (word_add config (word s2n_config__send_buffer_size_override))) s =
    word 0 /\
    ~bit s2n_connection__multirecord_send_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__multirecord_send))) s) /\
    ~bit s2n_connection__ktls_send_enabled_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__ktls_send_enabled))) s) /\
    read (memory :> bytes32
           (word_add config
             (word s2n_config__application_protocols__size))) s = word 0 /\
    read (memory :> bytes32
           (word_add conn
             (word s2n_connection__application_protocols_overridden__size)))
         s = word 0 /\
    ~bit s2n_connection__corked_io_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__corked_io))) s) /\
    ~bit s2n_connection__managed_send_io_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__managed_send_io))) s) /\
    ~bit s2n_connection__managed_recv_io_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__managed_recv_io))) s) /\
    read (memory :> bytes8
           (word_add conn (word s2n_connection__reader_warning_out))) s =
    word 0 /\
    read (memory :> bytes64
           (word_add conn (word s2n_connection__cookie__data))) s = word 0 /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__cookie__size))) s = word 0 /\
    ALL (\p. read (memory :> bytes32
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
              word(pc + s2n_pkey_evp_sign)))
        (s2n_default_certs config s) /\
    s2n_pol_ecdhe_only pc conn s /\ s2n_pol_tls13 pc conn s /\
    s2n_pol_ecc_le4 conn s /\
    ~bit s2n_connection__ktls_recv_enabled_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__ktls_recv_enabled))) s) /\
    ~bit s2n_connection__early_data_expected_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__early_data_expected))) s) /\
    ~bit s2n_connection__handshake__renegotiation_bit
       (read (memory :> bytes8
         (word_add conn (word s2n_connection__handshake__renegotiation))) s)`;;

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
(* scope are exactly 35 (NEGOTIATED + FULL_HANDSHAKE + MIDDLEBOX_COMPAT)     *)
(* and 51 (the same with HELLO_RETRY_REQUEST): the invariant says t = 35 or  *)
(* t = 51 at sm = 2, because the other types that satisfy the rest (the     *)
(* client authentication types 39, 47, 55, 63 with a CertificateRequest      *)
(* and a client Certificate, and the early data variants) have messages      *)
(* that the statements do not describe (s2n_cfg_ok pins the client           *)
(* authentication to none, no PSK and no early data: s2n_conn_set_handshake_ *)
(* type, with the chosen PSK NULL, the early data state not 3 and the        *)
(* authentication type 0, gives NEGOTIATED + FULL_HANDSHAKE +                *)
(* MIDDLEBOX_COMPAT, and keeps HELLO_RETRY_REQUEST). Before the TLS 1.3      *)
(* machine is chosen the type is 0 (as s2n_connection_wipe makes it).        *)
(* ------------------------------------------------------------------------- *)

(* The server's HelloRetryRequest in the trace (the second message) has no   *)
(* cookie extension (the machine allows one: RFC 8446, 4.2.2; the image      *)
(* never sends it, the handler of the extension is not called).              *)

let tls_hrr_nocookie = new_definition
 `tls_hrr_nocookie (ms:(byte list)list) <=>
    tls_has_hrr ms
    ==> tls_opt_all (\hrr. tls_hrr_cookie hrr = NONE)
          (tls_dec_typed tls_msg_server_hello tls_get_server_hello
                         (EL 1 ms))`;;

(* D1b-xii (a228): the last conjunct of s2n_srv_fields and of                *)
(* s2n_srv_fields_in: the protocol version of the connection is 0 (no hello  *)
(* yet), 33 (TLS 1.2: only an exit class) or 34 (TLS 1.3), never SSLv3: the  *)
(* record reader tests it.                                                   *)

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
     (sm = 2 ==> (t = 35 \/ t = 51) /\ ~(tls13_handshake_gcc13_O2 t = []) /\
                 ODD(t DIV FULL_HANDSHAKE) /\ ODD(t DIV MIDDLEBOX_COMPAT) /\
                 mn < LENGTH(tls13_handshake_gcc13_O2 t)) /\
     (~(sm = 2) ==> t = 0)) /\
    (tls_sent_sh (tls_ev_msgs tr)
     ==> read (memory :> bytes8
                (word_add conn
                  (word s2n_connection__actual_protocol_version))) s =
         word 34) /\
    tls_hrr_nocookie (tls_ev_msgs tr) /\
    (let apv = val(read (memory :> bytes8
                 (word_add conn
                   (word s2n_connection__actual_protocol_version))) s) in
     apv = 0 \/ apv = 33 \/ apv = 34)`;;

(* THE POSITION AT A HEAD STATE.  Once the TLS 1.3 state machine is selected *)
(* (sm = 2: the handler of the ClientHello selects it) the message number is *)
(* at least 1 at every state between two handlers: the hello is in the       *)
(* trace and s2n_advance_message, which the end of the processing of a       *)
(* message calls (s2n_finish_read), has moved past its entry.  Only inside   *)
(* the processing of the first hello, between the return of its handler and  *)
(* s2n_finish_read, is the number still 0 with sm = 2: the invariants inside *)
(* a handler (s2n_srv_mem_in, s2n_drv_mem_mid) do not have this conjunct.    *)
(* The receive of a change_cipher_spec record needs it (the record is legal  *)
(* only after the hello): the predicate reads the two fields that            *)
(* s2n_srv_fields reads.  It is the last conjunct of s2n_srv_mem and of      *)
(* s2n_drv_mem.                                                              *)

let s2n_srv_pos_ok = new_definition
 `s2n_srv_pos_ok (conn:int64) (s:armstate) <=>
    (let sm = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__state_machine))) s)
     and mn = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__message_number))) s) in
     sm = 2 ==> 1 <= mn)`;;

(* THE STATUS OF THE RECORD AT A HEAD STATE.  The word in_status of the      *)
(* connection (conn + 1792) is 0 (S2N_NOT_IN_PROGRESS: no record is being    *)
(* read) at every state between two handlers, where the stuffer `in` has no  *)
(* record in it; it is 1 (a record in `in`) while the handler of a message   *)
(* is called, which the invariants inside a call (s2n_srv_mem_in,            *)
(* s2n_drv_mem_mid) do not say, and s2n_record_wipe clears it when the       *)
(* record is consumed.  The read of the next record (s2n_read_full_record)   *)
(* has a different outcome for the status 1 (a record that is partly read),  *)
(* so that the head states need the fact.  It is the last conjunct of        *)
(* s2n_srv_mem and of s2n_drv_mem, after s2n_srv_pos_ok.                     *)

let s2n_srv_in_status = new_definition
 `s2n_srv_in_status (conn:int64) (s:armstate) <=>
    read (memory :> bytes32
           (word_add conn (word s2n_connection__in_status))) s = word 0`;;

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

(* s2n_srv_in_rel: the cursors of the stuffer `in` and of buffer_in at a     *)
(* boundary (between two calls, and at the boundaries of the drivers: not    *)
(* inside s2n_handshake_message_process, where the header and the fragment   *)
(* of the record being processed are still in header_in and `in`). When `in` *)
(* has a data pointer (it is then the view of buffer_in after the header,    *)
(* which s2n_recv_in_init makes) and the header is complete (5 bytes), the   *)
(* read cursor of buffer_in is the 5 bytes of the header and the bytes of    *)
(* `in` (its write cursor): the bytes of the fragment that were read; and    *)
(* while the header is incomplete `in` is empty (its read cursor is its      *)
(* write cursor). Established by s2n_connection_wipe (all cursors 0) and     *)
(* kept by the record reader, which moves the cursors of buffer_in and of    *)
(* `in` together and wipes them together at the end of a record.             *)

(* D1b-xii (a228): the last conjunct: a complete header means that buffer_in *)
(* has a block and that nothing is unread in it beyond the bytes of the      *)
(* record (its write cursor is its read cursor): the reader of a record does *)
(* not buffer more than the record.                                          *)

(* D1b-xiv (a228): two more last conjuncts: while the header is incomplete  *)
(* the bytes of the partial header are the first bytes read into buffer_in   *)
(* (the read cursor of buffer_in is the write cursor of header_in); with a   *)
(* complete header the stuffer `in` has a data pointer (the view of          *)
(* buffer_in after the header) and nothing of it has been read yet (its read *)
(* cursor is 0): the fragment of the record is at the offset 5 of buffer_in. *)

let s2n_srv_in_rel = new_definition
 `s2n_srv_in_rel (conn:int64) (s:armstate) <=>
    let hwc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__header_in__write_cursor))) s)
    and ind = read (memory :> bytes64
                  (word_add conn (word s2n_connection__in__blob__data))) s
    and irc = val(read (memory :> bytes32
                  (word_add conn (word s2n_connection__in__read_cursor))) s)
    and iwc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__in__write_cursor))) s)
    and brc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__buffer_in__read_cursor))) s)
    and bwc = val(read (memory :> bytes32
                  (word_add conn
                    (word s2n_connection__buffer_in__write_cursor))) s)
    and bbd = read (memory :> bytes64
                  (word_add conn
                    (word s2n_connection__buffer_in__blob__data))) s in
    (~(ind = word 0) /\ hwc = 5 ==> brc = 5 + iwc) /\
    (hwc < 5 ==> irc = iwc) /\
    (hwc = 5 ==> ~(bbd = word 0) /\ bwc = brc) /\
    (hwc < 5 ==> brc = hwc) /\
    (hwc = 5 ==> ~(ind = word 0) /\ irc = 0)`;;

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

(* D1b-xv (a247, a203): the clause on the HelloRetryRequest that a sender    *)
(* hands to the write pass. A message that the server sends and that is the *)
(* second message of the trace is a HelloRetryRequest without a cookie when *)
(* it is one at all (tls_hrr_nocookie of the trace with the message): the    *)
(* machine allows the optional cookie extension, the image never sends it    *)
(* (the HelloRetryRequest sender writes the two extensions supported_       *)
(* versions and key_share). The clause is a pure fact of the trace and of    *)
(* the flight (no read of the state), only for the flight of one message of  *)
(* the server: the received messages and the records of change_cipher_spec   *)
(* have nothing to say, so that it reduces to T for them by rewriting with   *)
(* the definition. It is the second conjunct of the consequent of            *)
(* s2n_srv_fl_pos below, so that s2n_drv_inv carries it from the sender to   *)
(* the end of the iteration of the write pass, where the message joins the   *)
(* trace and s2n_srv_fields_in says tls_hrr_nocookie of the trace.           *)

let s2n_srv_fl_nc = define
 `(s2n_srv_fl_nc (tr:tls_ev list) ([]:tls_ev list) <=> T) /\
  (s2n_srv_fl_nc tr (CONS (EvMsg b m) rest) <=>
     (b = F /\ rest = []
      ==> tls_hrr_nocookie (tls_ev_msgs (APPEND tr [EvMsg b m])))) /\
  (s2n_srv_fl_nc tr (CONS (EvCcs b) rest) <=> T)`;;

(* The position of the handshake at a boundary with an event in flight: the  *)
(* image advances the message number after the message (or the change_cipher *)
(* _spec record) has been written, so while the event is in flight the      *)
(* number is still that of its entry, and the entries of the row up to and   *)
(* including that one have the events of the trace and of the flight         *)
(* (s2n_rel_progress with the number + 1; the fields of s2n_srv_fields say   *)
(* the same of the events of the trace and the number). The loop of          *)
(* s2n_negotiate_impl that resumes a blocked write takes the record type,    *)
(* the message type for the key schedule and the next position from the     *)
(* entry of the table, while the bytes that it sends are those of            *)
(* handshake.io: without this clause an event in flight that the table does  *)
(* not have at that position would let the pass step over an entry whose     *)
(* event was never appended (found by the proof of the write pass). With     *)
(* nothing in flight there is nothing to say (S2N_SRV_FL_POS_NIL). D1b-xv:   *)
(* the consequent has the second conjunct s2n_srv_fl_nc tr fl (above).       *)

let s2n_srv_fl_pos = new_definition
 `s2n_srv_fl_pos (conn:int64) (tr:tls_ev list) (fl:tls_ev list)
                 (s:armstate) <=>
    ~(fl = [])
    ==> (let sm = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__state_machine))) s)
         and t = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__handshake_type))) s)
         and mn = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__handshake__message_number))) s) in
         s2n_rel_progress sm t (mn + 1) (APPEND tr fl) /\
         s2n_srv_fl_nc tr fl)`;;

let S2N_SRV_FL_POS_NIL = prove
 (`!(conn:int64) (tr:tls_ev list) (s:armstate). s2n_srv_fl_pos conn tr [] s`,
  REWRITE_TAC[s2n_srv_fl_pos]);;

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
(*  and early_data_indication (42, response, 0); for the Certificate        *)
(*  message the count of its list (entry S2N_EXTENSION_LIST_CERTIFICATE: 2), *)
(*  the count of the empty list (0) and the types cert_status (5, response,  *)
(*  0) and sct_list (18, response, 0); the flag of the unit test API         *)
(*  (data_s2n_in_unit_test_value) is 0.                                      *)
(*                                                                           *)
(*  s2n_lib_init pc s (INIT: what s2n_init leaves, the hypothesis that the   *)
(*  library is initialised): the flag initialized is 1, the FIPS mode is off *)
(*  (AWS-LC without FIPS) and the flag of the integration tests is 0         *)
(*  (s2n_init sets it when the environment variable S2N_INTEG_TEST is        *)
(*  defined: it is not; with the flag of the unit tests of s2n_lib_static,   *)
(*  which is 0, the function s2n_in_test that the comparison of the second   *)
(*  ClientHello asks is then false). The table of the digest algorithms of   *)
(*  AWS-LC (data_s2n_evp_mds) holds the objects of the decoders mds of the   *)
(*  digest contracts: s2n_int_hashes has that fact, which names mds. The     *)
(*  callbacks of the allocator (data_s2n_mem_malloc_cb and _free_cb) are the *)
(*  implementations without mlock, s2n_mem_malloc_no_mlock_impl and          *)
(*  s2n_mem_free_no_mlock_impl: a DEPLOYMENT ASSUMPTION (H-ALLOC-NOMLOCK:    *)
(*  S2N_DONT_MLOCK is set in the environment, or mlock is not available, and *)
(*  s2n_init then installs them; the default implementations, which the      *)
(*  loader writes (relocs.ml) and s2n_init leaves otherwise, allocate whole  *)
(*  pages with mlock and are not covered). The committed theorems of         *)
(*  s2n_alloc, s2n_realloc, s2n_free and the functions that call them state  *)
(*  the slots with the implementations without mlock, so s2n_srv_env does    *)
(*  not say what the loader writes in the two slots (its list of the         *)
(*  relocated slots is s2n_srv_env_relocated of relocs_env.ml). The final    *)
(*  theorem has to say that after s2n_init the two slots hold the functions  *)
(*  without mlock. s2n_init also chooses the record algorithm of every suite *)
(*  of the static tables: the field record_alg, 0 in the file, is one of the *)
(*  record algorithms of the tables (s2n_static_ras_gcc13_O2) or 0 for a     *)
(*  suite whose cipher is not available: it sets the bit available of the    *)
(*  suite and the record algorithm together, so a suite that is available    *)
(*  has a record algorithm that is not 0; and (D16, a207) the three suites   *)
(*  of TLS 1.3 have the record algorithm of their cipher (the last three     *)
(*  conjuncts, as the null suite has its own).                               *)
(*                                                                           *)
(*  s2n_lib_static_tab pc s (STATIC): the static tables of the image         *)
(*  (s2n_static_tables.ml), defined below the types of the extensions; the   *)
(*  last four conjuncts (D1b-xiv, a238 and a198) are the share sizes, the    *)
(*  byte at the offset 16 of the descriptors of the four curves: 32 for      *)
(*  x25519, 65 for secp256r1, 97 for secp384r1 and 133 for secp521r1 (the    *)
(*  value tls_nid_share_size of their libcrypto NIDs, toplevel_env.ml), and  *)
(*  the last conjunct (a228): the cipher of a static record algorithm other  *)
(*  than the null one (its first field, a relocated pointer) is not the null *)
(*  cipher.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* D1b-xii (a228): the last nineteen conjuncts of s2n_lib_static are the     *)
(* static objects of the record layer that the proof of the read of a record *)
(* needs: the null cipher has the type 0, the three AEAD ciphers of TLS 1.3  *)
(* (AES-128-GCM, AES-256-GCM, ChaCha20-Poly1305) have the type 2, the IV     *)
(* size 12, the byte 0 at the offset 9 and the tag size 16, and the three    *)
(* record algorithms of TLS 1.3 have the flag bit 2 and not the flag bit 0.  *)
(* The bytes are in the data of the library (the pointers between the        *)
(* objects are relocations).                                                 *)
(* D16 (a207): after them, seven more last conjuncts: the byte of            *)
(* s2n_unknown_protocol_version is 0, and the three record algorithms of     *)
(* TLS 1.3 have the HMAC algorithm 0 (none) and the flags word exactly 4     *)
(* (the two bits above are consequences). The suite structs of TLS 1.3 have  *)
(* the matching record algorithm after s2n_init (s2n_lib_init, below).       *)
(* D1b-xiv (a205): after them, thirteen more last conjuncts: the size field *)
(* (4 bytes at the offset 8 of the blob, a writable initialiser that is not  *)
(* relocated) of the ten blobs of the TLS 1.3 labels is the length of the    *)
(* string, and the byte key_material_size (at the offset 48) of the three    *)
(* ciphers of TLS 1.3 is the key size: 16 for AES-128-GCM, 32 for AES-256-   *)
(* GCM and ChaCha20-Poly1305.                                                *)
(* D1b-xv (a205): after them, ten more last conjuncts: the bytes of the     *)
(* strings of the labels (the data pointer of each blob is a relocated slot  *)
(* of the environment): the string without its final 0 byte is tls_ascii of  *)
(* the label of RFC 8446 ("c e traffic", ..., "key", "iv"; the strings lie   *)
(* in the initialised part of the writable data, each followed by 0 bytes).  *)
(* D1b-xv-b (a249, a258): after them, three more last conjuncts for the     *)
(* secrets update that follows the ServerHello: the size field of the blob   *)
(* of the label "derived" (7), the bytes of its string, and the 48 bytes of  *)
(* the constant zero_value_bytes of the library (the zero input of the       *)
(* extraction of the early and the master secret, in the part of the data    *)
(* that the loader zeroes and nothing writes).                               *)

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
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes8(word(pc + data_extension_lists +
          s2n_extension_type_list_size * S2N_EXTENSION_LIST_CERTIFICATE +
          s2n_extension_type_list__count))) s = word 2 /\
    read (memory :> bytes8(word(pc + data_extension_lists +
          s2n_extension_type_list_size * S2N_EXTENSION_LIST_EMPTY +
          s2n_extension_type_list__count))) s = word 0 /\
    read (memory :> bytes16(word(pc + data_s2n_cert_status_extension +
          s2n_extension_type__iana_value))) s = word 5 /\
    read (memory :> bytes8(word(pc + data_s2n_cert_status_extension +
          s2n_extension_type__is_response))) s = word 1 /\
    read (memory :> bytes16(word(pc + data_s2n_cert_status_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc + data_s2n_server_sct_list_extension +
          s2n_extension_type__iana_value))) s = word 18 /\
    read (memory :> bytes8(word(pc + data_s2n_server_sct_list_extension +
          s2n_extension_type__is_response))) s = word 1 /\
    read (memory :> bytes16(word(pc + data_s2n_server_sct_list_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes8(word(pc + data_s2n_in_unit_test_value))) s =
    word 0 /\
    read (memory :> bytes32(word(pc + data_s2n_record_alg_null +
          s2n_record_algorithm__hmac_alg))) s = word 0 /\
    read (memory :> bytes32(word(pc + data_s2n_record_alg_null +
          s2n_record_algorithm__flags))) s = word 0 /\
    read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s = word 0 /\
    read (memory :> bytes32(word(pc + data_s2n_tls13_aes128_gcm))) s =
    word 2 /\
    read (memory :> bytes8(word(pc + data_s2n_tls13_aes128_gcm + 8))) s =
    word 12 /\
    read (memory :> bytes8(word(pc + data_s2n_tls13_aes128_gcm + 9))) s =
    word 0 /\
    read (memory :> bytes8(word(pc + data_s2n_tls13_aes128_gcm + 10))) s =
    word 16 /\
    read (memory :> bytes32(word(pc + data_s2n_tls13_aes256_gcm))) s =
    word 2 /\
    read (memory :> bytes8(word(pc + data_s2n_tls13_aes256_gcm + 8))) s =
    word 12 /\
    read (memory :> bytes8(word(pc + data_s2n_tls13_aes256_gcm + 9))) s =
    word 0 /\
    read (memory :> bytes8(word(pc + data_s2n_tls13_aes256_gcm + 10))) s =
    word 16 /\
    read (memory :> bytes32(word(pc + data_s2n_chacha20_poly1305))) s =
    word 2 /\
    read (memory :> bytes8(word(pc + data_s2n_chacha20_poly1305 + 8))) s =
    word 12 /\
    read (memory :> bytes8(word(pc + data_s2n_chacha20_poly1305 + 9))) s =
    word 0 /\
    read (memory :> bytes8(word(pc + data_s2n_chacha20_poly1305 + 10))) s =
    word 16 /\
    bit 2 (read (memory :> bytes32(word(pc +
          data_s2n_tls13_record_alg_aes128_gcm +
          s2n_record_algorithm__flags))) s) /\
    ~bit 0 (read (memory :> bytes32(word(pc +
          data_s2n_tls13_record_alg_aes128_gcm +
          s2n_record_algorithm__flags))) s) /\
    bit 2 (read (memory :> bytes32(word(pc +
          data_s2n_tls13_record_alg_aes256_gcm +
          s2n_record_algorithm__flags))) s) /\
    ~bit 0 (read (memory :> bytes32(word(pc +
          data_s2n_tls13_record_alg_aes256_gcm +
          s2n_record_algorithm__flags))) s) /\
    bit 2 (read (memory :> bytes32(word(pc +
          data_s2n_tls13_record_alg_chacha20_poly1305 +
          s2n_record_algorithm__flags))) s) /\
    ~bit 0 (read (memory :> bytes32(word(pc +
          data_s2n_tls13_record_alg_chacha20_poly1305 +
          s2n_record_algorithm__flags))) s) /\
    read (memory :> bytes8(word(pc + data_s2n_unknown_protocol_version))) s =
    word 0 /\
    read (memory :> bytes32(word(pc + data_s2n_tls13_record_alg_aes128_gcm +
          s2n_record_algorithm__hmac_alg))) s = word 0 /\
    read (memory :> bytes32(word(pc + data_s2n_tls13_record_alg_aes128_gcm +
          s2n_record_algorithm__flags))) s = word 4 /\
    read (memory :> bytes32(word(pc + data_s2n_tls13_record_alg_aes256_gcm +
          s2n_record_algorithm__hmac_alg))) s = word 0 /\
    read (memory :> bytes32(word(pc + data_s2n_tls13_record_alg_aes256_gcm +
          s2n_record_algorithm__flags))) s = word 4 /\
    read (memory :> bytes32(word(pc +
          data_s2n_tls13_record_alg_chacha20_poly1305 +
          s2n_record_algorithm__hmac_alg))) s = word 0 /\
    read (memory :> bytes32(word(pc +
          data_s2n_tls13_record_alg_chacha20_poly1305 +
          s2n_record_algorithm__flags))) s = word 4 /\
    read (memory :> bytes32(word(pc +
          data_s2n_tls13_label_client_early_traffic_secret +
          s2n_blob__size))) s = word(LENGTH "c e traffic") /\
    read (memory :> bytes32(word(pc +
          data_s2n_tls13_label_client_handshake_traffic_secret +
          s2n_blob__size))) s = word(LENGTH "c hs traffic") /\
    read (memory :> bytes32(word(pc +
          data_s2n_tls13_label_server_handshake_traffic_secret +
          s2n_blob__size))) s = word(LENGTH "s hs traffic") /\
    read (memory :> bytes32(word(pc +
          data_s2n_tls13_label_client_application_traffic_secret +
          s2n_blob__size))) s = word(LENGTH "c ap traffic") /\
    read (memory :> bytes32(word(pc +
          data_s2n_tls13_label_server_application_traffic_secret +
          s2n_blob__size))) s = word(LENGTH "s ap traffic") /\
    read (memory :> bytes32(word(pc +
          data_s2n_tls13_label_finished +
          s2n_blob__size))) s = word(LENGTH "finished") /\
    read (memory :> bytes32(word(pc +
          data_s2n_tls13_label_exporter_master_secret +
          s2n_blob__size))) s = word(LENGTH "exp master") /\
    read (memory :> bytes32(word(pc +
          data_s2n_tls13_label_resumption_master_secret +
          s2n_blob__size))) s = word(LENGTH "res master") /\
    read (memory :> bytes32(word(pc +
          data_s2n_tls13_label_traffic_secret_key +
          s2n_blob__size))) s = word(LENGTH "key") /\
    read (memory :> bytes32(word(pc +
          data_s2n_tls13_label_traffic_secret_iv +
          s2n_blob__size))) s = word(LENGTH "iv") /\
    read (memory :> bytes8(word(pc + data_s2n_tls13_aes128_gcm +
          48))) s = word 16 /\
    read (memory :> bytes8(word(pc + data_s2n_tls13_aes256_gcm +
          48))) s = word 32 /\
    read (memory :> bytes8(word(pc + data_s2n_chacha20_poly1305 +
          48))) s = word 32 /\
    read (memory :> bytelist
      (word(pc + data_s2n_tls13_label_client_early_traffic_secret_data),
       LENGTH "c e traffic")) s = tls_ascii "c e traffic" /\
    read (memory :> bytelist
      (word(pc + data_s2n_tls13_label_client_handshake_traffic_secret_data),
       LENGTH "c hs traffic")) s = tls_ascii "c hs traffic" /\
    read (memory :> bytelist
      (word(pc + data_s2n_tls13_label_server_handshake_traffic_secret_data),
       LENGTH "s hs traffic")) s = tls_ascii "s hs traffic" /\
    read (memory :> bytelist
      (word(pc + data_s2n_tls13_label_client_application_traffic_secret_data),
       LENGTH "c ap traffic")) s = tls_ascii "c ap traffic" /\
    read (memory :> bytelist
      (word(pc + data_s2n_tls13_label_server_application_traffic_secret_data),
       LENGTH "s ap traffic")) s = tls_ascii "s ap traffic" /\
    read (memory :> bytelist
      (word(pc + data_s2n_tls13_label_finished_data),
       LENGTH "finished")) s = tls_ascii "finished" /\
    read (memory :> bytelist
      (word(pc + data_s2n_tls13_label_exporter_master_secret_data),
       LENGTH "exp master")) s = tls_ascii "exp master" /\
    read (memory :> bytelist
      (word(pc + data_s2n_tls13_label_resumption_master_secret_data),
       LENGTH "res master")) s = tls_ascii "res master" /\
    read (memory :> bytelist
      (word(pc + data_s2n_tls13_label_traffic_secret_key_data),
       LENGTH "key")) s = tls_ascii "key" /\
    read (memory :> bytelist
      (word(pc + data_s2n_tls13_label_traffic_secret_iv_data),
       LENGTH "iv")) s = tls_ascii "iv" /\
    read (memory :> bytes32(word(pc +
          data_s2n_tls13_label_derived_secret +
          s2n_blob__size))) s = word(LENGTH "derived") /\
    read (memory :> bytelist
      (word(pc + data_s2n_tls13_label_derived_secret_data),
       LENGTH "derived")) s = tls_ascii "derived" /\
    read (memory :> bytes(word(pc + data_zero_value_bytes),48)) s = 0`;;

(* D1b-xv (a205): the hashes of the empty string, SHA-256 and SHA-384 (the  *)
(* algorithms 4 and 5 of s2n_hash_algorithm), as bytes: s2n_init computes    *)
(* them with the library and stores them (data_sha256_empty_digest and       *)
(* data_sha384_empty_digest, in the part of the writable data that the       *)
(* loader zeroes): the last two conjuncts of s2n_lib_init; the environment   *)
(* says that the hash function H of the library has them (s2n_hfr_empty_     *)
(* digests, toplevel_env.ml).                                                *)

let s2n_empty_digest_sha256 = new_definition
 `s2n_empty_digest_sha256 : byte list =
   [word 0xe3:byte; word 0xb0; word 0xc4; word 0x42; word 0x98; word 0xfc;
    word 0x1c; word 0x14; word 0x9a; word 0xfb; word 0xf4; word 0xc8;
    word 0x99; word 0x6f; word 0xb9; word 0x24; word 0x27; word 0xae;
    word 0x41; word 0xe4; word 0x64; word 0x9b; word 0x93; word 0x4c;
    word 0xa4; word 0x95; word 0x99; word 0x1b; word 0x78; word 0x52;
    word 0xb8; word 0x55]`;;

let s2n_empty_digest_sha384 = new_definition
 `s2n_empty_digest_sha384 : byte list =
   [word 0x38:byte; word 0xb0; word 0x60; word 0xa7; word 0x51; word 0xac;
    word 0x96; word 0x38; word 0x4c; word 0xd9; word 0x32; word 0x7e;
    word 0xb1; word 0xb1; word 0xe3; word 0x6a; word 0x21; word 0xfd;
    word 0xb7; word 0x11; word 0x14; word 0xbe; word 0x07; word 0x43;
    word 0x4c; word 0x0c; word 0xc7; word 0xbf; word 0x63; word 0xf6;
    word 0xe1; word 0xda; word 0x27; word 0x4e; word 0xde; word 0xbf;
    word 0xe7; word 0x6f; word 0x65; word 0xfb; word 0xd5; word 0x1a;
    word 0xd2; word 0xf1; word 0x48; word 0x98; word 0xb9; word 0x5b]`;;

(* D1b-xiv (a228): the last conjunct of s2n_lib_init: no static suite other  *)
(* than the null suite has the null record algorithm (the field record_alg   *)
(* is set by s2n_init). With the last conjunct of s2n_lib_static_tab (the    *)
(* cipher of a static record algorithm other than the null one is not        *)
(* s2n_null_cipher) a block of crypto parameters whose suite is a static     *)
(* suite other than the null suite does not use the null cipher.             *)

let s2n_lib_init = new_definition
 `s2n_lib_init (pc:num) (s:armstate) <=>
    read (memory :> bytes8(word(pc + data_initialized))) s = word 1 /\
    read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled))) s =
    word 0 /\
    read (memory :> bytes8(word(pc + data_s2n_in_integ_test_value))) s =
    word 0 /\
    read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
    word(pc + s2n_mem_malloc_no_mlock_impl) /\
    read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
    word(pc + s2n_mem_free_no_mlock_impl) /\
    read (memory :> bytes64(word(pc + data_s2n_null_cipher_suite +
          s2n_cipher_suite__record_alg))) s =
    word(pc + data_s2n_record_alg_null) /\
    ALL (\t. read (memory :> bytes64(word(pc + FST t +
                     s2n_cipher_suite__record_alg))) s = word 0 \/
             EX (\r. read (memory :> bytes64(word(pc + FST t +
                          s2n_cipher_suite__record_alg))) s =
                     word(pc + FST r))
                s2n_static_ras_gcc13_O2)
        s2n_static_suites_gcc13_O2 /\
    ALL (\t. bit s2n_cipher_suite__available_bit
               (read (memory :> bytes8(word(pc + FST t +
                 s2n_cipher_suite__available))) s)
             ==> ~(read (memory :> bytes64(word(pc + FST t +
                          s2n_cipher_suite__record_alg))) s = word 0))
        s2n_static_suites_gcc13_O2 /\
    read (memory :> bytes64(word(pc + data_s2n_tls13_aes_128_gcm_sha256 +
          s2n_cipher_suite__record_alg))) s =
    word(pc + data_s2n_tls13_record_alg_aes128_gcm) /\
    read (memory :> bytes64(word(pc + data_s2n_tls13_aes_256_gcm_sha384 +
          s2n_cipher_suite__record_alg))) s =
    word(pc + data_s2n_tls13_record_alg_aes256_gcm) /\
    read (memory :> bytes64(word(pc + data_s2n_tls13_chacha20_poly1305_sha256 +
          s2n_cipher_suite__record_alg))) s =
    word(pc + data_s2n_tls13_record_alg_chacha20_poly1305) /\
    ALL (\t. ~(FST t = data_s2n_null_cipher_suite)
             ==> ~(read (memory :> bytes64(word(pc + FST t +
                          s2n_cipher_suite__record_alg))) s =
                   word(pc + data_s2n_record_alg_null)))
        s2n_static_suites_gcc13_O2 /\
    read (memory :> bytelist(word(pc + data_sha256_empty_digest),32)) s =
    s2n_empty_digest_sha256 /\
    read (memory :> bytelist(word(pc + data_sha384_empty_digest),48)) s =
    s2n_empty_digest_sha384`;;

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

(* The static tables of the image that the ClientHello chain reads through   *)
(* the policy (s2n_static_tables.ml: the suites, the key exchange structs,   *)
(* the signature schemes, the curves and the record algorithms), with the    *)
(* fields that the chain and the later handlers use, as the file of the     *)
(* image has them: for a suite the IANA value, the authentication method,    *)
(* the hash of the PRF and the minimum protocol version; for a key exchange  *)
(* struct the flag is_ephemeral; for a scheme the IANA value, the hash and   *)
(* signature algorithms, the minimum and maximum versions and the libcrypto  *)
(* nid; for a curve the IANA value and the nid; for a record algorithm the   *)
(* encryption limit. Also the table of the security policies: its 216        *)
(* entries have a name and the entry after them has none                     *)
(* (security_policy_selection, 24 bytes per entry). The pointers of these    *)
(* objects are relocated slots, in s2n_srv_env_relocated.                    *)

let s2n_lib_static_tab = new_definition
 `s2n_lib_static_tab (pc:num) (s:armstate) <=>
    ALL (\(a,iana,auth,prf,minv).
          read (memory :> bytes16(word(pc + a +
                  s2n_cipher_suite__iana_value))) s = word iana /\
          read (memory :> bytes32(word(pc + a +
                  s2n_cipher_suite__auth_method))) s = word auth /\
          read (memory :> bytes32(word(pc + a +
                  s2n_cipher_suite__prf_alg))) s = word prf /\
          read (memory :> bytes8(word(pc + a +
                  s2n_cipher_suite__minimum_required_tls_version))) s =
          word minv)
        s2n_static_suites_gcc13_O2 /\
    ALL (\(a,eph). read (memory :> bytes8(word(pc + a +
                          s2n_kex__is_ephemeral))) s = word eph)
        s2n_static_kexs_gcc13_O2 /\
    ALL (\(a,iana,hash,sigalg,minv,maxv,nid).
          read (memory :> bytes16(word(pc + a +
                  s2n_signature_scheme__iana_value))) s = word iana /\
          read (memory :> bytes32(word(pc + a +
                  s2n_signature_scheme__hash_alg))) s = word hash /\
          read (memory :> bytes32(word(pc + a +
                  s2n_signature_scheme__sig_alg))) s = word sigalg /\
          read (memory :> bytes8(word(pc + a +
                  s2n_signature_scheme__minimum_protocol_version))) s =
          word minv /\
          read (memory :> bytes8(word(pc + a +
                  s2n_signature_scheme__maximum_protocol_version))) s =
          word maxv /\
          read (memory :> bytes16(word(pc + a +
                  s2n_signature_scheme__libcrypto_nid))) s = word nid)
        s2n_static_schemes_gcc13_O2 /\
    ALL (\(a,iana,nid).
          read (memory :> bytes16(word(pc + a +
                  s2n_ecc_named_curve__iana_id))) s = word iana /\
          read (memory :> bytes32(word(pc + a + 4))) s = word nid)
        s2n_static_curves_gcc13_O2 /\
    ALL (\(a,lim).
          read (memory :> bytes64(word(pc + a +
                  s2n_record_algorithm__encryption_limit))) s = word lim)
        s2n_static_ras_gcc13_O2 /\
    (!i. i < 216
         ==> ~(read (memory :> bytes64(word(pc +
                  data_security_policy_selection + 24 * i))) s = word 0)) /\
    read (memory :> bytes64(word(pc + data_security_policy_selection +
                                 24 * 216))) s = word 0 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_x25519 + 16))) s =
    word 32 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp256r1 + 16))) s =
    word 65 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp384r1 + 16))) s =
    word 97 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp521r1 + 16))) s =
    word 133 /\
    ALL (\r. ~(FST r = data_s2n_record_alg_null)
             ==> ~(read (memory :> bytes64(word(pc + FST r))) s =
                   word(pc + data_s2n_null_cipher)))
        s2n_static_ras_gcc13_O2`;;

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
    s2n_lib_static pc s /\ s2n_lib_static_ch pc s /\
    s2n_lib_static_tab pc s /\ s2n_lib_init pc s`;;

(* THE MEMORY PART OF THE INVARIANT.                                         *)

let s2n_srv_mem = new_definition
 `s2n_srv_mem (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (conn:int64)
    (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (cfg:tls_cfg) (tr:tls_ev list) (rest:byte list) (s:armstate) <=>
    s2n_srv_env pc imp hs12 sm12 s /\
    s2n_srv_fields conn tr s /\
    s2n_srv_pending_in conn s = rest /\
    s2n_srv_in_rel conn s /\
    s2n_srv_cb conn recvf sendf rctx sctx s /\
    s2n_cfg_rel pkv ka kl conn cfg s /\
    s2n_cfg_ok pc conn s /\
    s2n_srv_pos_ok conn s /\
    s2n_srv_in_status conn s`;;
