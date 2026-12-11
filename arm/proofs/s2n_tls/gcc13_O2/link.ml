(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The proofs of this build in one session: each proof file proves its       *)
(* theorems relative to the contracts of the callees, which relative_close   *)
(* discharges with the proved theorems for them; relative_report checks that *)
(* every stated contract has been proved.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_add_overflow_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_slice_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_zero_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_bytes_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_space_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_written_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_erase_and_read_bytes_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_supported_iana_value_to_id_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint24_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_parse_header_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_bytes_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint16_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint24_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_write_header_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_rewrite_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_finish_header_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_parse_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_parse_raw_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mem_malloc_no_mlock_impl_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mem_free_no_mlock_impl_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_without_wipe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_read_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_supported_sig_scheme_list_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_signature_algorithms_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_server_name_parse_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_server_name_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_version_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_security_policy_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_minimum_supported_version_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_check_tls13_flag_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_hello_retry_handshake_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_queue_reader_unsupported_protocol_version_alert_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extensions_client_supported_versions_process_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_supported_versions_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_validate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_uint16_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reservation_validate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_network_order_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_reservation_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_vector_size_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_supported_versions_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_write_message_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_realloc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alloc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_type_list_get_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_if_tls13_connection_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_supported_versions_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_actual_protocol_version_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_renegotiation_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kex_includes_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_compatible_cert_chain_and_key_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_cipher_suite_valid_for_auth_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cipher_suite_from_iana_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_get_parsed_extension_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_in_unit_test_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_constant_time_equals_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pq_is_enabled_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_evp_apis_supported_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_libcrypto_supports_evp_kem_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_group_is_available_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_ecc_preferences_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_kem_preferences_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_supported_groups_parse_count_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_cookie_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_supported_groups_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_noop_if_missing_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_is_missing_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_process_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_process_server_name_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_key_exchange_modes_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_max_fragment_length_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_max_frag_len_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_cert_status_request_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_protocol_preferences_read_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_preferences_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_early_data_state_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_end_of_early_data_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_protocol_preferences_contain_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_select_server_preference_protocol_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_alpn_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_check_flag_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_set_flag_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_reset_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_choose_state_machine_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_set_tls13_flag_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_get_current_message_type_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_managed_corked_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_was_corked_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_write_cork_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_write_uncork_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_quickack_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_advance_message_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_alloc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_growable_alloc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_resize_if_empty_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_copy_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_resize_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_collect_client_hello_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_psk_should_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_psk_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_validate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_write_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_n_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_hello_retry_message_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_complete_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_extensions_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_retry_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_extensions_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_name_should_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_name_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_max_fragment_length_should_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_max_fragment_length_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_alpn_should_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alpn_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_transport_params_should_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_transport_params_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_early_data_indication_should_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_early_data_indication_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_encrypted_extensions_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_queue_reader_handshake_failure_alert_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reread_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_header_parse_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sslv2_record_header_parse_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_set_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_closed_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_client_auth_type_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_client_auth_enabled_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_allowed_to_cache_connection_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alerts_write_error_or_close_notify_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_alert_fragment_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_middlebox_compat_enabled_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_set_handshake_type_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_validate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_is_valid_for_connection_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_is_trial_decryption_allowed_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_get_server_max_size_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_accept_or_reject_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_setup_middlebox_compat_for_early_data_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_signature_preferences_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_auth_method_for_cert_type_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_algorithm_get_pkey_type_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_rsa_pss_signing_supported_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_rsa_pss_certs_supported_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_scheme_validate_for_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_scheme_validate_for_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_algorithms_get_legacy_default_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_sig_scheme_valid_for_auth_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_algorithm_select_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_handshake_type_rfc.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_in_test_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_parse_client_hello_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_parse_ecc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_parse_ecc_hvc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_hybrid_partial_ecc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_hello_retry_required_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_kv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_hvc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_io_check_read_result_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_in_bytes_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_in_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_parse_record_type_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_preferences_includes_curve_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_security_policy_supports_tls13_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_validate_tls13_support_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_supports_tls13_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_to_char_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_create_wildcard_hostname_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_char_to_lower_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_find_cert_matches_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_find_name_matching_certs_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_select_certs_for_server_auth_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ec_point_format_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_transport_params_if_missing_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_psk_is_missing_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_early_data_indication_is_missing_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_psk_mode_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_object_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_or_wipe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_free_raw_message_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_is_consumed_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_free_without_wipe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_dynamic_free_in_buffer_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_dynamic_free_out_buffer_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_size_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls_record_overhead_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_max_write_size_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_max_write_payload_size_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_should_flush_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_test_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_check_io_status_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ccs_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_basic_ccs_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_cipher_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_secure_cipher_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_kem_group_name_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_pq_hybrid_supported_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_curve_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_key_exchange_group_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_find_version_from_security_policy_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_preferences_includes_tls13_kem_group_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kex_configure_noop_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_hash_required_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_require_all_hashes_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_tls13_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_in_fips_mode_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_libcrypto_is_awslc_fips_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_timer_start_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_timer_elapsed_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_default_monotonic_clock_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_event_handshake_populate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_event_handshake_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_event_checkpoint_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mul_overflow_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sub_overflow_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_align_to_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_error_get_type_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_erase_and_read_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_writev_bytes_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_increment_sequence_number_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sequence_number_to_uint64_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_enlarge_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_parameters_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_uint24_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_send_cert_chain_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_cert_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_session_key_alloc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_session_key_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes_gcm_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes_gcm_destroy_key_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes128_gcm_set_encryption_key_tls13_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes128_gcm_set_decryption_key_tls13_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes256_gcm_set_encryption_key_tls13_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes256_gcm_set_decryption_key_tls13_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes_gcm_encrypt_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_cipher_aes_gcm_decrypt_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_aead_aad_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_chacha20_poly1305_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_chacha20_poly1305_destroy_key_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_chacha20_poly1305_set_encryption_key_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_chacha20_poly1305_set_decryption_key_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_chacha20_poly1305_encrypt_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_aead_chacha20_poly1305_decrypt_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_alg_to_evp_md_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_new_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_update_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_digest_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_copy_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_reset_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_hash_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_update_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_copy_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_reset_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_state_validate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_get_currently_in_hash_total_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alerts_write_warning_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_rewind_read_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_write_handshake_message_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_io_check_write_result_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_blocked_error_from_errno_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_send_stuffer_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_send_stuffer_fair_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_flush_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_message_send_alloc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_writev_alloc_aead_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_message_send_alloc_hwm_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alloc_wide.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_hwm_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_ccs_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_ccs_hwm_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_ob_fair_hwm_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_noop_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_check_ecdhe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_generate_key_x25519_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_generate_key_nist_curves_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_generate_ephemeral_key_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_write_params_point_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_compute_shared_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_compute_shared_secret_from_params_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_compute_ecc_shared_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_wipe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_shutdown_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_shutdown_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_hash_alg_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_xor_pad_size_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_hash_block_size_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_state_validate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_reset_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_update_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_verify_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_copy_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_set_finished_len_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_get_hash_state_ptr_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_copy_hash_state_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_wipe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_update_handshake_hashes_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_transcript_update_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_transcript_digest_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_update_required_handshake_hashes_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_aead_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_stream_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_retry_recreate_transcript_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_evp_size_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_size_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_init_hash_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_evp_sign_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_sign_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_write_signature_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_async_pkey_sign_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_generate_unsigned_cert_verify_content_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_write_cert_verify_signature_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_cert_verify_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_evp_kem_encapsulate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_encapsulate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_send_ciphertext_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_check_pq_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_hybrid_partial_ecc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecdhe_send_public_key_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecdhe_parameters_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_custom_hkdf_extract_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_custom_hkdf_expand_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_custom_hkdf_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hkdf_extract_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hkdf_expand_label_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hkdf_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_from_conn_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_compute_pq_shared_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_params_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_group_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_wipe_all_keyshares_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_validate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_get_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_parameters_wipe_secrets_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_zero_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pkey_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_compute_shared_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_derive_traffic_keys_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_reset_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_derive_finished_key_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_compute_finished_key_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_calculate_finished_mac_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_mac_verify_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_get_keying_material_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_server_finished_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_client_finished_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_without_context_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_with_context_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_client_application_traffic_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_server_application_traffic_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_client_early_traffic_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_client_handshake_traffic_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_server_handshake_traffic_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_exporter_master_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_resumption_master_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_master_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_early_secret_for_schedule_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_extract_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_derive_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_derive_secret_ext_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_get_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_clean_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_read_params_point_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_parse_params_point_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_evp_parse_params_point_hvc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_recv_public_key_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_public_random_data_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_callees_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_callees_hvc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_always_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_update_u16_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_ems_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_early_data_io_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_max_early_data_size_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_record_bytes_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_validate_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_1.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_2.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_init_no_x509_validation_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_set_max_chain_depth_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_wipe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_prf_new_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_prf_wipe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_prf_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_dh_params_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_async_offload_op_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_3.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_4.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_sequence_number_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_set_key_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_set_key_ws_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_key_material_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_generate_key_material_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_set_key_cb_instances.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_gen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_send_gen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_encapsulate_live_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_send_ciphertext_live_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_live_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_gen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_send_callbacks_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_slot_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_lookup_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_find_cert_matches_callees_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_wipe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_wipe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_cookie_should_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cookie_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_hrr_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_retry_send_callbacks_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_hex_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_key_log_tls13_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_call_secret_callbacks_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_handshake_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_read_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_write_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_5.ml";;
needs "arm/proofs/s2n_tls/contract_report.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_parameters_wipe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_wipe_keys_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/alloc_inblock_examples.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_reset_hash_state_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_inblock_callees.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_free_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_new_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_early_secret_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_update_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_schedule_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_schedule_ws_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_new_keep_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_new_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_config_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_wipe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kex_supported_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_configure_kex_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_cipher_as_server_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_cipher_as_tls_server_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sendv_with_offset_total_size_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_validate_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_post_handshake_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extensions_server_key_share_select_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_gen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_establish_session_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_es.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sendv_with_offset_impl_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_sendv.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stream_cipher_null_endecrypt_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_writev_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_calculate_blinding_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_blinding.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_keep_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_impl_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cert_status_should_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_sct_list_should_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cert_status_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_sct_list_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stream_cipher_null_destroy_key_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_certcb.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_clear_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_key_update_write_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_record_limit_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_server_nst_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_post_handshake_write_records_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_key_update_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_ecdhe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_dhe_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_rsa_key_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_tls13_fields_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_error_if_missing_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_renegotiation_if_missing_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_sct_list_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_alpn_should_send_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_npn_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_early_data_indiction_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_pq_kem_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_renegotiation_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_kexrecv.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_decode.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_c.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pgc_tail_c.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pgc_tail_d.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pgc_tail_e.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_b.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_a.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pg_tails_p3.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_suite.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_group.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_cert.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_update_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_update_ws_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_hsfin.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_try_delete_session_cache_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_calculate_finished_mac_ws_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_server_finished_send_ws_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_client_finished_recv_ws_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_request_validate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_finish_read_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_glue_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_kept_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_kept_cfg_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_hsfr.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_hsfr_labels.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hfr_transcript_bound_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_ek_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_add_overflow_ek_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_space_ek_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_ek_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_copy_ek_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_ek_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_ek_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_ek_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_key_update_send_clear_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_post_handshake_write_records_empty_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_post_handshake_send_callees_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_in_init_ek_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_fair_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cbw_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_fair_cbw_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_in_bytes_fair_cbw_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_in_bytes_fair_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_fair_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sslv2_record_header_parse_inconn_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_sslv2_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_lookup_regs_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_find_cert_matches_regs_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_fcm_regs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_parse_raw_keep_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_ek_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_calculate_blinding_ek_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_timer_start_ek_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_ek_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_blinding_ek.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_find_name_matching_certs_keep_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_establish_session_gen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_shift_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_flush_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_flush_fair_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_in_init_free0_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_fcm_regs_kv.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_gen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_gen_kv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_gen_hvc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_is_missing_gen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_process_gen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_gen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_recv_gen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_extensions_recv_gen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_recvgen.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_cdx.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_writev_alloc_tail_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_carve.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_carve_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_parts_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_parts_a_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_transport_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_transport2_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kept_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_geom_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_skmono_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_skmono2_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_skmono3_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_append_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_agree.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_eq.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot2_agr.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot2_ch.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot2_hashes.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_foot2.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_zone.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_zone2_ch.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_zone2_hashes.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_xfer.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_cfgsep_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_obligations_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_ev_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_env_blind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imx_env_blind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ikc_zone.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_kblind_ccs_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_wh_blind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_imw_blind.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_fh_blind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_blind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_n_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_c_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_a_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_x_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_am_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_r_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_amc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_rt_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_tx_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t23_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t23_bits_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_pure_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t21_geom_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t21_close_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t21_head_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t21_kblind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t20_kblind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_entry_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_call_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_head_extra_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_head_extra_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_ant_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_kx5_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_postq_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_rd_special_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_rd_tls_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_head5_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_ih5_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_alloc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_n5_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_rdf_n5b_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_env_clock_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_ant_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_frame_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_postq_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_alloc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_hdr_f_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_hdr_b_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_frag_f_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_frag_b_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_bad_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_cfail_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_rrs_rrt.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_rrt_inst.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_ok_extra_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdok_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_rd_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t20_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t20_abs_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t21_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t22_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_read_io_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_rio.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_sendblind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_midblind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_kblind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_11.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_rt23_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t1a_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t1inc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t1hr_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t1m6f_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t1ch_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t1fn_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t2a0_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t2a1_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t2binc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t2bhr_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t2bm6f_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t2bch_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l13_t2bfn_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t1a_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t1inc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t1hr_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t1ch_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t1x_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t2a0_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t2a1_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t2binc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t2bhr_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t2bch_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_l12_t2bx_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_process_loop_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_process_call_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_process_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_pol.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_keptp_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_esd2_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_rs2_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_b79p_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_instance.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_choices_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_retry_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kex_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_hrr_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kemb_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_entry_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_reads_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_loop_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_read_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_tail_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_env_blind_done_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_clean_lift_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_resize_lift_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_psend_lift_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_tailx_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_flight_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_loop_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_l176_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_l944_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_l308_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_glue_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_ent_class_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_ccs_glue_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_ccs_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_fin_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_fin_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_a0_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_a1_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_sh_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_l972_sh_ws.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_sh_blind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_sh_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_l972_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_l972_statics.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_kept_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_kept_cfg_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_blind1_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_blind1_cfg_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972cc_blind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_complete_x67_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_l1040_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_l1360_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_l928_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imx_ck.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imx_flight_len_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_l848c_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_l848_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_l1320_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_wh_lift_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_fh_lift_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_flush_lift_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_flush_blind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_imw_ms.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_flush0_lift_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_flight_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_nfin_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_recv_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ccs_pre_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kt_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_gaps_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_cbl_rs2_gaps_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_kt_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_pres_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kw_rs2_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_rs2_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hvc_leaf_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_vers_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_cbl_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_cbl_rs2_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_ch_cb_rs2.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_hsee.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_hssh.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_hssh_sh.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_ee_flags_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_ee_callbacks_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_ee_sx_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_ee_sxlift_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_es_gen.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_glue.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_ch.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_jgen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_extensions_send_jgen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_server_hello_send_kx_callbacks_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_get_public_random_data_fair_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_server_hello_send_kx_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_sh_fair_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_hrr_flags_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_hrr_callbacks_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_parse_client_hello_keep_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_heap_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_heap_cbw_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_codes_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_header_parse_vb_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_aead_vb_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_stream_vb_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_vb_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_hdr2_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_tailvb_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_heap_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_prefix_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_body2_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_writev_alloc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_iow.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_fl_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_sh_kem_keep_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_kept_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_gen_kept_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_send_jgen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_recv_gen_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_runs_closed.ml";;

let S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ADD_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ADD_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_BLOB_SLICE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_BLOB_SLICE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_RESERVE_SPACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_RESERVE_SPACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_INIT_WRITTEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_INIT_WRITTEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_ERASE_AND_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_STUFFER_ERASE_AND_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_READ_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_READ_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_PARSE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HANDSHAKE_PARSE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_WRITE_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_WRITE_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_WRITE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HANDSHAKE_WRITE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_REWRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_REWRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_FINISH_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_HANDSHAKE_FINISH_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTENSION_LIST_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CLIENT_HELLO_PARSE_RAW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_MEM_MALLOC_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_MEM_MALLOC_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_MEM_FREE_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_MEM_FREE_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_FREE_WITHOUT_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_FREE_WITHOUT_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_SKIP_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_SKIP_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_RECV_SUPPORTED_SIG_SCHEME_LIST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_SIGNATURE_ALGORITHMS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_SIGNATURE_ALGORITHMS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_SERVER_NAME_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_SERVER_NAME_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_SERVER_NAME_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_SERVER_NAME_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_GET_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_CONNECTION_GET_MINIMUM_SUPPORTED_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_TYPE_CHECK_TLS13_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_HANDSHAKE_TYPE_CHECK_TLS13_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_QUEUE_READER_UNSUPPORTED_PROTOCOL_VERSION_ALERT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_QUEUE_READER_UNSUPPORTED_PROTOCOL_VERSION_ALERT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSIONS_CLIENT_SUPPORTED_VERSIONS_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_EXTENSIONS_CLIENT_SUPPORTED_VERSIONS_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_SUPPORTED_VERSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_SUPPORTED_VERSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_RESERVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_RESERVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_RESERVE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_RESERVE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_RESERVATION_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_STUFFER_RESERVATION_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_WRITE_NETWORK_ORDER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_STUFFER_WRITE_NETWORK_ORDER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_WRITE_RESERVATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_STUFFER_WRITE_RESERVATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_SUPPORTED_VERSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SERVER_SUPPORTED_VERSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_HELLO_WRITE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SERVER_HELLO_WRITE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_REALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_REALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_TYPE_LIST_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EXTENSION_TYPE_LIST_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTENSION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_SEND_IF_TLS13_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EXTENSION_SEND_IF_TLS13_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_SEND_SUPPORTED_VERSIONS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EXTENSION_SEND_SUPPORTED_VERSIONS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_ACTUAL_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_CONNECTION_GET_ACTUAL_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_IS_RENEGOTIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_HANDSHAKE_IS_RENEGOTIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_KEX_INCLUDES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_KEX_INCLUDES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_GET_COMPATIBLE_CERT_CHAIN_AND_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_GET_COMPATIBLE_CERT_CHAIN_AND_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_IS_CIPHER_SUITE_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_IS_CIPHER_SUITE_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CIPHER_SUITE_FROM_IANA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CIPHER_SUITE_FROM_IANA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTENSION_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_HELLO_GET_PARSED_EXTENSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_HELLO_GET_PARSED_EXTENSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_IN_UNIT_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_IN_UNIT_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PQ_IS_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PQ_IS_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_IS_EVP_APIS_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_IS_EVP_APIS_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_LIBCRYPTO_SUPPORTS_EVP_KEM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_LIBCRYPTO_SUPPORTS_EVP_KEM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_KEM_GROUP_IS_AVAILABLE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_KEM_GROUP_IS_AVAILABLE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_ECC_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_GET_ECC_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_KEM_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_GET_KEM_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SUPPORTED_GROUPS_PARSE_COUNT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SUPPORTED_GROUPS_PARSE_COUNT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_COOKIE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CLIENT_COOKIE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_SUPPORTED_GROUPS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_SUPPORTED_GROUPS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_NOOP_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EXTENSION_NOOP_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTENSION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTENSION_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTENSION_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_PROCESS_SERVER_NAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EXTENSION_PROCESS_SERVER_NAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_PSK_KEY_EXCHANGE_MODES_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_SET_MAX_FRAGMENT_LENGTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_SET_MAX_FRAGMENT_LENGTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_MAX_FRAG_LEN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_MAX_FRAG_LEN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_CERT_STATUS_REQUEST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_CERT_STATUS_REQUEST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PROTOCOL_PREFERENCES_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_PROTOCOL_PREFERENCES_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_PROTOCOL_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_GET_PROTOCOL_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_END_OF_EARLY_DATA_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_END_OF_EARLY_DATA_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PROTOCOL_PREFERENCES_CONTAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_PROTOCOL_PREFERENCES_CONTAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SELECT_SERVER_PREFERENCE_PROTOCOL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SELECT_SERVER_PREFERENCE_PROTOCOL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_ALPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CLIENT_ALPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_TYPE_SET_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_HANDSHAKE_TYPE_SET_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_TYPE_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HANDSHAKE_TYPE_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONN_CHOOSE_STATE_MACHINE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONN_CHOOSE_STATE_MACHINE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_TYPE_SET_TLS13_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_HANDSHAKE_TYPE_SET_TLS13_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_IS_MANAGED_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_IS_MANAGED_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SOCKET_WAS_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SOCKET_WAS_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SOCKET_WRITE_CORK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SOCKET_WRITE_CORK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SOCKET_WRITE_UNCORK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SOCKET_WRITE_UNCORK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SOCKET_QUICKACK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SOCKET_QUICKACK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ADVANCE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ADVANCE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_GROWABLE_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_GROWABLE_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_RESIZE_IF_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_STUFFER_RESIZE_IF_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_RESIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_RESIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_COLLECT_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_COLLECT_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_PSK_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SERVER_PSK_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_PSK_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SERVER_PSK_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HANDSHAKE_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_RAW_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_RAW_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_WIPE_N_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_WIPE_N_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SERVER_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_HELLO_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SERVER_HELLO_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_HELLO_RETRY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SERVER_HELLO_RETRY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_LIST_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTENSION_LIST_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_LIST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTENSION_LIST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_EXTENSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SERVER_EXTENSIONS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_NAME_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SERVER_NAME_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_NAME_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SERVER_NAME_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_MAX_FRAGMENT_LENGTH_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_MAX_FRAGMENT_LENGTH_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_MAX_FRAGMENT_LENGTH_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_MAX_FRAGMENT_LENGTH_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SERVER_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ALPN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ALPN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_QUIC_TRANSPORT_PARAMS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_QUIC_TRANSPORT_PARAMS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_QUIC_TRANSPORT_PARAMS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_EARLY_DATA_INDICATION_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_SERVER_EARLY_DATA_INDICATION_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_EARLY_DATA_INDICATION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SERVER_EARLY_DATA_INDICATION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_QUEUE_READER_HANDSHAKE_FAILURE_ALERT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_QUEUE_READER_HANDSHAKE_FAILURE_ALERT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RECORD_HEADER_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECORD_HEADER_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SSLV2_RECORD_HEADER_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SSLV2_RECORD_HEADER_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ATOMIC_FLAG_SET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ATOMIC_FLAG_SET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_SET_CLOSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CONNECTION_SET_CLOSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_CLIENT_AUTH_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_GET_CLIENT_AUTH_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_IS_CLIENT_AUTH_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_IS_CLIENT_AUTH_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ALLOWED_TO_CACHE_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_ALLOWED_TO_CACHE_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ALERTS_WRITE_ERROR_OR_CLOSE_NOTIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_ALERTS_WRITE_ERROR_OR_CLOSE_NOTIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PROCESS_ALERT_FRAGMENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PROCESS_ALERT_FRAGMENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_IS_MIDDLEBOX_COMPAT_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_IS_MIDDLEBOX_COMPAT_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONN_SET_HANDSHAKE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONN_SET_HANDSHAKE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EARLY_DATA_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EARLY_DATA_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EARLY_DATA_IS_VALID_FOR_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EARLY_DATA_IS_VALID_FOR_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EARLY_DATA_IS_TRIAL_DECRYPTION_ALLOWED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_EARLY_DATA_IS_TRIAL_DECRYPTION_ALLOWED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EARLY_DATA_GET_SERVER_MAX_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EARLY_DATA_GET_SERVER_MAX_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EARLY_DATA_ACCEPT_OR_REJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EARLY_DATA_ACCEPT_OR_REJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SETUP_MIDDLEBOX_COMPAT_FOR_EARLY_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_SETUP_MIDDLEBOX_COMPAT_FOR_EARLY_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_SIGNATURE_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_CONNECTION_GET_SIGNATURE_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_GET_AUTH_METHOD_FOR_CERT_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_GET_AUTH_METHOD_FOR_CERT_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SIGNATURE_ALGORITHM_GET_PKEY_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SIGNATURE_ALGORITHM_GET_PKEY_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_IS_RSA_PSS_SIGNING_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_IS_RSA_PSS_SIGNING_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_IS_RSA_PSS_CERTS_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_IS_RSA_PSS_CERTS_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SIGNATURE_SCHEME_VALIDATE_FOR_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SIGNATURE_SCHEME_VALIDATE_FOR_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SIGNATURE_SCHEME_VALIDATE_FOR_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SIGNATURE_SCHEME_VALIDATE_FOR_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SIGNATURE_ALGORITHMS_GET_LEGACY_DEFAULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_SIGNATURE_ALGORITHMS_GET_LEGACY_DEFAULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_IS_SIG_SCHEME_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_IS_SIG_SCHEME_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SIGNATURE_ALGORITHM_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SIGNATURE_ALGORITHM_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_IN_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_IN_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PARSE_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PARSE_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_KEY_SHARE_PARSE_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_KEY_SHARE_RECV_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_CLIENT_KEY_SHARE_RECV_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SET_HELLO_RETRY_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SET_HELLO_RETRY_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_RECV_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_RECV_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_IO_CHECK_READ_RESULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_IO_CHECK_READ_RESULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_READ_IN_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_READ_IN_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RECV_IN_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECV_IN_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RECV_BUFFER_IN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECV_BUFFER_IN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ECC_PREFERENCES_INCLUDES_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_ECC_PREFERENCES_INCLUDES_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SECURITY_POLICY_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_VALIDATE_TLS13_SUPPORT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_VALIDATE_TLS13_SUPPORT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_SKIP_TO_CHAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_SKIP_TO_CHAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CREATE_WILDCARD_HOSTNAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CREATE_WILDCARD_HOSTNAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_BLOB_CHAR_TO_LOWER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_BLOB_CHAR_TO_LOWER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_FIND_CERT_MATCHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_FIND_CERT_MATCHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONN_FIND_NAME_MATCHING_CERTS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONN_FIND_NAME_MATCHING_CERTS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SELECT_CERTS_FOR_SERVER_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SELECT_CERTS_FOR_SERVER_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EC_POINT_FORMAT_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EC_POINT_FORMAT_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_QUIC_TRANSPORT_PARAMS_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_QUIC_TRANSPORT_PARAMS_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_PSK_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CLIENT_PSK_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_EARLY_DATA_INDICATION_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_CLIENT_EARLY_DATA_INDICATION_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_SET_PSK_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_SET_PSK_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_FREE_OBJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_FREE_OBJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_FREE_OR_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_FREE_OR_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_HELLO_FREE_RAW_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_HELLO_FREE_RAW_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_IS_CONSUMED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_IS_CONSUMED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_FREE_WITHOUT_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_STUFFER_FREE_WITHOUT_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_DYNAMIC_FREE_IN_BUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_DYNAMIC_FREE_IN_BUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_DYNAMIC_FREE_OUT_BUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_DYNAMIC_FREE_OUT_BUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HASH_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HASH_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS_RECORD_OVERHEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TLS_RECORD_OVERHEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RECORD_MAX_WRITE_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECORD_MAX_WRITE_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RECORD_MAX_WRITE_PAYLOAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_RECORD_MAX_WRITE_PAYLOAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SHOULD_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SHOULD_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_CHECK_IO_STATUS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_CHECK_IO_STATUS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CCS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CCS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_BASIC_CCS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_BASIC_CCS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_CIPHER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CONNECTION_GET_CIPHER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_SECURE_CIPHER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_GET_SECURE_CIPHER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_KEM_GROUP_NAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_GET_KEM_GROUP_NAME_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_PQ_HYBRID_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_PQ_HYBRID_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CONNECTION_GET_CURVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_KEY_EXCHANGE_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_GET_KEY_EXCHANGE_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_FIND_VERSION_FROM_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_FIND_VERSION_FROM_SECURITY_POLICY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_KEM_PREFERENCES_INCLUDES_TLS13_KEM_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_KEM_PREFERENCES_INCLUDES_TLS13_KEM_GROUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_KEX_CONFIGURE_NOOP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_KEX_CONFIGURE_NOOP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_IS_HASH_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_HANDSHAKE_IS_HASH_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_REQUIRE_ALL_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_HANDSHAKE_REQUIRE_ALL_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CHECK_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CHECK_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_IS_IN_FIPS_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_IS_IN_FIPS_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_LIBCRYPTO_IS_AWSLC_FIPS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_LIBCRYPTO_IS_AWSLC_FIPS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TIMER_START_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TIMER_START_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TIMER_ELAPSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TIMER_ELAPSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_DEFAULT_MONOTONIC_CLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_DEFAULT_MONOTONIC_CLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EVENT_HANDSHAKE_POPULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EVENT_HANDSHAKE_POPULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EVENT_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EVENT_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EVENT_CHECKPOINT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_MUL_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_MUL_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SUB_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SUB_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ALIGN_TO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ALIGN_TO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ERROR_GET_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ERROR_GET_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_ERASE_AND_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_ERASE_AND_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_WRITEV_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_WRITEV_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_INCREMENT_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_INCREMENT_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SEQUENCE_NUMBER_TO_UINT64_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SEQUENCE_NUMBER_TO_UINT64_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ARRAY_ENLARGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ARRAY_ENLARGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ARRAY_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ARRAY_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PSK_PARAMETERS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PSK_PARAMETERS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_RESERVE_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_RESERVE_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SEND_CERT_CHAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SEND_CERT_CHAIN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_CERT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SERVER_CERT_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SESSION_KEY_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SESSION_KEY_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SESSION_KEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SESSION_KEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_AEAD_CIPHER_AES_GCM_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_AEAD_CIPHER_AES_GCM_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_AEAD_CIPHER_AES_GCM_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_AEAD_CIPHER_AES_GCM_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_AEAD_CIPHER_AES128_GCM_SET_ENCRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_AEAD_CIPHER_AES128_GCM_SET_ENCRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_AEAD_CIPHER_AES128_GCM_SET_DECRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_AEAD_CIPHER_AES128_GCM_SET_DECRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_AEAD_CIPHER_AES256_GCM_SET_ENCRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_AEAD_CIPHER_AES256_GCM_SET_ENCRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_AEAD_CIPHER_AES256_GCM_SET_DECRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_AEAD_CIPHER_AES256_GCM_SET_DECRYPTION_KEY_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_AEAD_CIPHER_AES_GCM_ENCRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_AEAD_CIPHER_AES_GCM_ENCRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_AEAD_CIPHER_AES_GCM_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_AEAD_CIPHER_AES_GCM_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_AEAD_AAD_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TLS13_AEAD_AAD_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_AEAD_CHACHA20_POLY1305_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_AEAD_CHACHA20_POLY1305_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_AEAD_CHACHA20_POLY1305_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_AEAD_CHACHA20_POLY1305_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_AEAD_CHACHA20_POLY1305_SET_ENCRYPTION_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_AEAD_CHACHA20_POLY1305_SET_ENCRYPTION_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_AEAD_CHACHA20_POLY1305_SET_DECRYPTION_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_AEAD_CHACHA20_POLY1305_SET_DECRYPTION_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_AEAD_CHACHA20_POLY1305_ENCRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_AEAD_CHACHA20_POLY1305_ENCRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_AEAD_CHACHA20_POLY1305_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_AEAD_CHACHA20_POLY1305_DECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HASH_ALG_TO_EVP_MD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HASH_ALG_TO_EVP_MD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EVP_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EVP_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EVP_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EVP_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EVP_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EVP_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EVP_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EVP_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EVP_HASH_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EVP_HASH_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EVP_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EVP_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EVP_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EVP_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HASH_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HASH_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HASH_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HASH_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HASH_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HASH_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HASH_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HASH_STATE_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HASH_STATE_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HASH_GET_CURRENTLY_IN_HASH_TOTAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_HASH_GET_CURRENTLY_IN_HASH_TOTAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RECORD_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECORD_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ALERTS_WRITE_WARNING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ALERTS_WRITE_WARNING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_REWIND_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_REWIND_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_QUIC_WRITE_HANDSHAKE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_QUIC_WRITE_HANDSHAKE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_IO_CHECK_WRITE_RESULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_IO_CHECK_WRITE_RESULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SET_BLOCKED_ERROR_FROM_ERRNO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SET_BLOCKED_ERROR_FROM_ERRNO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_SEND_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_SEND_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_MESSAGE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HANDSHAKE_MESSAGE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_KEY_SHARE_SEND_CHECK_ECDHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SERVER_KEY_SHARE_SEND_CHECK_ECDHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ECC_EVP_GENERATE_KEY_X25519_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_ECC_EVP_GENERATE_KEY_X25519_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ECC_EVP_GENERATE_KEY_NIST_CURVES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_ECC_EVP_GENERATE_KEY_NIST_CURVES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ECC_EVP_GENERATE_EPHEMERAL_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_ECC_EVP_GENERATE_EPHEMERAL_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ECC_EVP_WRITE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_ECC_EVP_WRITE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ECC_EVP_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_ECC_EVP_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ECC_EVP_COMPUTE_SHARED_SECRET_FROM_PARAMS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_ECC_EVP_COMPUTE_SHARED_SECRET_FROM_PARAMS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_COMPUTE_ECC_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_COMPUTE_ECC_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RECORD_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECORD_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SHUTDOWN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SHUTDOWN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SHUTDOWN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SHUTDOWN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HMAC_HASH_ALG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HMAC_HASH_ALG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HMAC_XOR_PAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HMAC_XOR_PAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HMAC_HASH_BLOCK_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HMAC_HASH_BLOCK_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HMAC_STATE_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HMAC_STATE_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HMAC_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HMAC_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HMAC_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HMAC_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HMAC_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HMAC_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HMAC_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HMAC_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HMAC_DIGEST_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HMAC_DIGEST_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HMAC_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HMAC_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HMAC_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HMAC_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HMAC_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HMAC_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_SET_FINISHED_LEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_HANDSHAKE_SET_FINISHED_LEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_GET_HASH_STATE_PTR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_HANDSHAKE_GET_HASH_STATE_PTR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_COPY_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_HANDSHAKE_COPY_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_HASHES_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HANDSHAKE_HASHES_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_HASHES_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HANDSHAKE_HASHES_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONN_UPDATE_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONN_UPDATE_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_TRANSCRIPT_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_HANDSHAKE_TRANSCRIPT_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CALCULATE_TRANSCRIPT_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CALCULATE_TRANSCRIPT_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONN_UPDATE_REQUIRED_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_CONN_UPDATE_REQUIRED_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RECORD_PARSE_AEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECORD_PARSE_AEAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RECORD_PARSE_STREAM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECORD_PARSE_STREAM_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RECORD_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECORD_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_HASHES_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HANDSHAKE_HASHES_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PKEY_EVP_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PKEY_EVP_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PKEY_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PKEY_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PKEY_INIT_HASH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PKEY_INIT_HASH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PKEY_EVP_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PKEY_EVP_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_WRITE_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TLS13_WRITE_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ASYNC_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ASYNC_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_WRITE_CERT_VERIFY_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_WRITE_CERT_VERIFY_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_CERT_VERIFY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TLS13_CERT_VERIFY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EVP_KEM_ENCAPSULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EVP_KEM_ENCAPSULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_KEM_ENCAPSULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_KEM_ENCAPSULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_KEM_SEND_CIPHERTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_KEM_SEND_CIPHERTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_KEY_SHARE_SEND_CHECK_PQ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SERVER_KEY_SHARE_SEND_CHECK_PQ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_KEY_SHARE_SEND_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_SERVER_KEY_SHARE_SEND_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ECDHE_SEND_PUBLIC_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ECDHE_SEND_PUBLIC_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ECDHE_PARAMETERS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ECDHE_PARAMETERS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_KEY_SHARE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SERVER_KEY_SHARE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CUSTOM_HKDF_EXTRACT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CUSTOM_HKDF_EXTRACT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CUSTOM_HKDF_EXPAND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CUSTOM_HKDF_EXPAND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CUSTOM_HKDF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CUSTOM_HKDF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HKDF_EXTRACT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HKDF_EXTRACT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HKDF_EXPAND_LABEL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HKDF_EXPAND_LABEL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HKDF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HKDF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_KEYS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TLS13_KEYS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_KEYS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TLS13_KEYS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_KEYS_FROM_CONN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TLS13_KEYS_FROM_CONN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_DERIVE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_DERIVE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_COMPUTE_PQ_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_COMPUTE_PQ_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ECC_EVP_PARAMS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ECC_EVP_PARAMS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_KEM_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_KEM_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_KEM_GROUP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_KEM_GROUP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_WIPE_ALL_KEYSHARES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_WIPE_ALL_KEYSHARES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ARRAY_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ARRAY_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ARRAY_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ARRAY_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PSK_PARAMETERS_WIPE_SECRETS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_PSK_PARAMETERS_WIPE_SECRETS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PKEY_ZERO_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PKEY_ZERO_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PKEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PKEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_COMPUTE_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_DERIVE_TRAFFIC_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_DERIVE_TRAFFIC_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_KEY_SCHEDULE_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_KEY_SCHEDULE_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_DERIVE_FINISHED_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_DERIVE_FINISHED_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_COMPUTE_FINISHED_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_COMPUTE_FINISHED_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_CALCULATE_FINISHED_MAC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_CALCULATE_FINISHED_MAC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_MAC_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TLS13_MAC_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_KEY_SCHEDULE_GET_KEYING_MATERIAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_TLS13_KEY_SCHEDULE_GET_KEYING_MATERIAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_SERVER_FINISHED_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_SERVER_FINISHED_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_CLIENT_FINISHED_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_CLIENT_FINISHED_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_DERIVE_SECRET_WITHOUT_CONTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_DERIVE_SECRET_WITHOUT_CONTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_DERIVE_SECRET_WITH_CONTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_DERIVE_SECRET_WITH_CONTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_DERIVE_CLIENT_APPLICATION_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_DERIVE_CLIENT_APPLICATION_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_DERIVE_SERVER_APPLICATION_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_DERIVE_SERVER_APPLICATION_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_DERIVE_CLIENT_EARLY_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_DERIVE_CLIENT_EARLY_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_DERIVE_CLIENT_HANDSHAKE_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_DERIVE_CLIENT_HANDSHAKE_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_DERIVE_SERVER_HANDSHAKE_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_DERIVE_SERVER_HANDSHAKE_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_DERIVE_EXPORTER_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_DERIVE_EXPORTER_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_DERIVE_RESUMPTION_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_DERIVE_RESUMPTION_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTRACT_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTRACT_MASTER_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTRACT_EARLY_SECRET_FOR_SCHEDULE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EXTRACT_EARLY_SECRET_FOR_SCHEDULE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TLS13_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_DERIVE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TLS13_DERIVE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_SECRETS_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TLS13_SECRETS_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_SECRETS_CLEAN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TLS13_SECRETS_CLEAN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ECC_EVP_READ_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_ECC_EVP_READ_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ECC_EVP_PARSE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_ECC_EVP_PARSE_PARAMS_POINT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_KEM_RECV_PUBLIC_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_KEM_RECV_PUBLIC_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_GET_PUBLIC_RANDOM_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_GET_PUBLIC_RANDOM_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_ALWAYS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTENSION_ALWAYS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HMAC_UPDATE_U16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HMAC_UPDATE_U16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_EMS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CLIENT_EMS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_IS_EARLY_DATA_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_IS_EARLY_DATA_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_MAX_EARLY_DATA_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_GET_MAX_EARLY_DATA_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EARLY_DATA_RECORD_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EARLY_DATA_RECORD_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EARLY_DATA_VALIDATE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EARLY_DATA_VALIDATE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_X509_VALIDATOR_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_X509_VALIDATOR_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_X509_VALIDATOR_INIT_NO_X509_VALIDATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_X509_VALIDATOR_INIT_NO_X509_VALIDATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_X509_VALIDATOR_SET_MAX_CHAIN_DEPTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_X509_VALIDATOR_SET_MAX_CHAIN_DEPTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ARRAY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ARRAY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_X509_VALIDATOR_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_X509_VALIDATOR_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PRF_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PRF_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PRF_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PRF_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PRF_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PRF_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_DH_PARAMS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_DH_PARAMS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ASYNC_OFFLOAD_OP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ASYNC_OFFLOAD_OP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_GET_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_GET_SEQUENCE_NUMBER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_KEY_SCHEDULE_SET_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_KEY_SCHEDULE_SET_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_KEY_MATERIAL_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_KEY_MATERIAL_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_KEY_SCHEDULE_GENERATE_KEY_MATERIAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = relative_close
   S2N_TLS13_KEY_SCHEDULE_GENERATE_KEY_MATERIAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_SEND_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTENSION_SEND_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_LIST_SEND_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EXTENSION_LIST_SEND_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_MAP_SLOT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_MAP_SLOT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_MAP_LOOKUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_MAP_LOOKUP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CRYPTO_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CRYPTO_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PSK_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PSK_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_COOKIE_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SERVER_COOKIE_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_COOKIE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_COOKIE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_KEY_SHARE_SEND_HRR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SERVER_KEY_SHARE_SEND_HRR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_WRITE_HEX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_WRITE_HEX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_KEY_LOG_TLS13_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_KEY_LOG_TLS13_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CALL_SECRET_CALLBACKS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CALL_SECRET_CALLBACKS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTRACT_HANDSHAKE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EXTRACT_HANDSHAKE_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SOCKET_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SOCKET_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SOCKET_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SOCKET_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PSK_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_PSK_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_WIPE_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CONNECTION_WIPE_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HANDSHAKE_RESET_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_HANDSHAKE_RESET_HASH_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CONNECTION_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CRYPTO_PARAMETERS_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CRYPTO_PARAMETERS_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTRACT_EARLY_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTRACT_EARLY_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_KEY_SCHEDULE_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_KEY_SCHEDULE_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_KEY_SCHEDULE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SERVER_KEY_SCHEDULE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CRYPTO_PARAMETERS_NEW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CRYPTO_PARAMETERS_NEW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CN_SET_CONFIG_FRESH =
  relative_close S2N_CN_SET_CONFIG_FRESH;;
let S2N_CN_WIPE_FRESH =
  relative_close S2N_CN_WIPE_FRESH;;
let S2N_CONNECTION_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CONNECTION_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_KEX_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_KEX_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONFIGURE_KEX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CONFIGURE_KEX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SET_CIPHER_AS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SET_CIPHER_AS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SET_CIPHER_AS_TLS_SERVER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SENDV_WITH_OFFSET_TOTAL_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SENDV_WITH_OFFSET_TOTAL_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EARLY_DATA_VALIDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EARLY_DATA_VALIDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_POST_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_POST_HANDSHAKE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSIONS_SERVER_KEY_SHARE_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EXTENSIONS_SERVER_KEY_SHARE_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SENDV_WITH_OFFSET_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SENDV_WITH_OFFSET_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STREAM_CIPHER_NULL_ENDECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STREAM_CIPHER_NULL_ENDECRYPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RECORD_WRITEV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECORD_WRITEV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_CALCULATE_BLINDING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_CALCULATE_BLINDING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_APPLY_ERROR_BLINDING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_APPLY_ERROR_BLINDING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RECV_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECV_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_PROCESS_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_PROCESS_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_HELLO_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_HELLO_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_HELLO_RECV_NULL_CONFIG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_HELLO_RECV_NULL_CONFIG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ESTABLISH_SESSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_ESTABLISH_SESSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CERT_STATUS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CERT_STATUS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_SCT_LIST_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SERVER_SCT_LIST_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CERT_STATUS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CERT_STATUS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_SCT_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_SERVER_SCT_LIST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STREAM_CIPHER_NULL_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_STREAM_CIPHER_NULL_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_ATOMIC_FLAG_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ATOMIC_FLAG_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_KEY_UPDATE_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_KEY_UPDATE_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CHECK_RECORD_LIMIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CHECK_RECORD_LIMIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_SERVER_NST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TLS13_SERVER_NST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_POST_HANDSHAKE_WRITE_RECORDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_POST_HANDSHAKE_WRITE_RECORDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_KEY_UPDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_KEY_UPDATE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CHECK_ECDHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CHECK_ECDHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CHECK_DHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CHECK_DHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CHECK_RSA_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CHECK_RSA_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CHECK_TLS13_FIELDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CHECK_TLS13_FIELDS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_ERROR_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EXTENSION_ERROR_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_RENEGOTIATION_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_RENEGOTIATION_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_SCT_LIST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CLIENT_SCT_LIST_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_NPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CLIENT_NPN_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_EARLY_DATA_INDICTION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_EARLY_DATA_INDICTION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_PQ_KEM_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CLIENT_PQ_KEM_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_RENEGOTIATION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_RENEGOTIATION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_TLS13_SECRETS_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TLS13_SECRETS_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_TRY_DELETE_SESSION_CACHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TRY_DELETE_SESSION_CACHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_TLS13_CALCULATE_FINISHED_MAC_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_CALCULATE_FINISHED_MAC_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_SERVER_FINISHED_SEND_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_SERVER_FINISHED_SEND_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TLS13_CLIENT_FINISHED_RECV_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_TLS13_CLIENT_FINISHED_RECV_WS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CLIENT_HELLO_REQUEST_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_HELLO_REQUEST_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_FINISH_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_FINISH_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_BLOB_VALIDATE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_BLOB_VALIDATE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ADD_OVERFLOW_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ADD_OVERFLOW_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_RESERVE_SPACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_STUFFER_RESERVE_SPACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ENSURE_MEMMOVE_TRACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_ENSURE_MEMMOVE_TRACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_COPY_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_COPY_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_BLOB_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_BLOB_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_RAW_READ_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_RAW_READ_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_SKIP_WRITE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_SKIP_WRITE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_KEY_UPDATE_SEND_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_KEY_UPDATE_SEND_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_POST_HANDSHAKE_WRITE_RECORDS_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_POST_HANDSHAKE_WRITE_RECORDS_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_POST_HANDSHAKE_SEND_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_POST_HANDSHAKE_SEND_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_RECV_IN_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECV_IN_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_RECV_STUFFER_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_RECV_STUFFER_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_READ_IN_BYTES_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_READ_IN_BYTES_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_RECV_BUFFER_IN_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECV_BUFFER_IN_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_SSLV2_RECORD_HEADER_PARSE_INCONN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SSLV2_RECORD_HEADER_PARSE_INCONN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_READ_FULL_RECORD_SSLV2_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_READ_FULL_RECORD_SSLV2_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_MAP_LOOKUP_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_MAP_LOOKUP_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_FIND_CERT_MATCHES_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_FIND_CERT_MATCHES_REGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CLIENT_HELLO_PARSE_RAW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CLIENT_HELLO_PARSE_RAW_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_STUFFER_WIPE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_WIPE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_CALCULATE_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_CALCULATE_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_TIMER_START_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_TIMER_START_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CONNECTION_APPLY_ERROR_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONNECTION_APPLY_ERROR_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CONN_FIND_NAME_MATCHING_CERTS_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_CONN_FIND_NAME_MATCHING_CERTS_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_ESTABLISH_SESSION_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ESTABLISH_SESSION_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_STUFFER_SHIFT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_SHIFT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_IOW_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_IOW_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_RECV_IN_INIT_FREE0_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECV_IN_INIT_FREE0_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;


let S2N_EXTENSION_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTENSION_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_KEY_SHARE_RECV_GEN_GCC13_O2 =
  relative_close S2N_CLIENT_KEY_SHARE_RECV_GEN_GCC13_O2;;
let S2N_EXTENSION_IS_MISSING_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTENSION_IS_MISSING_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTENSION_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_LIST_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EXTENSION_LIST_PROCESS_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_EXTENSION_LIST_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EXTENSION_LIST_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_EXTENSIONS_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SERVER_EXTENSIONS_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;


let S2N_EXTENSION_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_EXTENSION_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_SERVER_EXTENSIONS_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SERVER_EXTENSIONS_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HSSH_HRR_FLAGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HSSH_HRR_FLAGS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_HSSH_HRR_FLAGS_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_HSSH_HRR_FLAGS_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_PARSE_CLIENT_HELLO_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_PARSE_CLIENT_HELLO_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_RECV_BUFFER_IN_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_RECV_BUFFER_IN_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_IOW_WRITEV_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_IOW_WRITEV_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_SERVER_KEY_SHARE_SEND_FL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_SERVER_KEY_SHARE_SEND_FL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_EXTENSION_LIST_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close
   S2N_EXTENSION_LIST_SEND_JGEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_CLIENT_HELLO_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CLIENT_HELLO_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* ------------------------------------------------------------------------- *)
(* The theorem of the project: the statement of the function s2n_negotiate,  *)
(* closed (every callee, lemma and driver proved, none assumed), and with it *)
(* the runs of toplevel_stmt.ml (S2N_RUNS_CLOSED_NEG, toplevel_runs_closed.  *)
(* ml). Its antecedents are the named hypotheses of the statement only.      *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGOTIATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_NEGOTIATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_NEGOTIATE_RUNS_CLOSED =
  MP S2N_RUNS_CLOSED_NEG S2N_NEGOTIATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let () =
  Printf.printf "FINAL S2N_NEGOTIATE_RUNS_CLOSED: %d hypotheses, %d free \
                 variables, conclusion as stated: %b\n%!"
    (length (hyp S2N_NEGOTIATE_RUNS_CLOSED))
    (length (frees (concl S2N_NEGOTIATE_RUNS_CLOSED)))
    (aconv (concl S2N_NEGOTIATE_RUNS_CLOSED) S2N_RUNS_CLOSED_NEG_STMT);
  if hyp S2N_NEGOTIATE_RUNS_CLOSED <> [] ||
     frees (concl S2N_NEGOTIATE_RUNS_CLOSED) <> [] ||
     not (aconv (concl S2N_NEGOTIATE_RUNS_CLOSED) S2N_RUNS_CLOSED_NEG_STMT)
  then failwith "S2N_NEGOTIATE_RUNS_CLOSED is not closed";;

relative_report ();;

contract_report ();;
