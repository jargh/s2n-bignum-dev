(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_process_client_hello(conn) in the image: the work of a TLS server on  *)
(* a ClientHello (RFC 8446, 4.1.2; RFC 5246, 7.4.1.2) that has been parsed,  *)
(* for the struct s2n_connection at conn, whose table of parsed extensions   *)
(* is at s2n_connection__client_hello__extensions__parsed_extensions (conn + *)
(* 2808). Let sec be the pointer at s2n_connection__secure (the crypto       *)
(* parameters, whose first field is the pointer to the current cipher suite) *)
(* and pol the security policy of the connection: the override at            *)
(* s2n_connection__security_policy_override if it is not NULL, else the      *)
(* policy of the configuration (cpolicy at s2n_config__security_policy). The *)
(* statement is for connections where conn, sec, the pointer in it, the      *)
(* configuration, pol and the cipher preferences cp of pol are not NULL, as  *)
(* s2n-tls creates them; the errors that the function reports for a NULL one *)
(* are not covered. The function, in order:                                  *)
(*                                                                           *)
(*  1. If the policy does not support TLS 1.3 (s2n_connection_supports_tls13 *)
(*     and s2n_security_policy_supports_tls13 tell), the server protocol     *)
(*     version and the actual protocol version of the connection (the two    *)
(*     bytes at s2n_connection__server_protocol_version) both become the     *)
(*     server's version, or TLS 1.2 (33) if that is higher.                  *)
(*  2. It takes the ECC preferences eccp of pol                              *)
(*     (s2n_connection_get_ecc_preferences); if they are NULL the error      *)
(*     S2N_ERR_NULL is reported. The negotiated curve of the server's ECC    *)
(*     parameters                                                            *)
(*     (s2n_connection__kex_params__server_ecc_evp_params__negotiated_curve) *)
(*     becomes NULL if the preferences list no curve, the curve secp256r1    *)
(*     (IANA 23) if they list it, and the first curve of the list otherwise. *)
(*  3. It processes the extensions of the ClientHello                        *)
(*     (s2n_extension_list_process: the receive callbacks of the extension   *)
(*     types that the client sent and s2n-tls supports, in the order of the  *)
(*     library's table, and the checks of the extensions that are missing):  *)
(*     the first error stops the function with result -1 and the error that  *)
(*     s2n_elp_error_gcc13_O2 gives (as s2n_extension_list_process_spec.ml   *)
(*     describes).                                                           *)
(*  4. If the actual protocol version is then above TLS 1.2 (33), a TLS 1.3  *)
(*     handshake was negotiated (the extension supported_versions) and the   *)
(*     group of the key exchange is chosen by                                *)
(*     s2n_extensions_server_key_share_select (see its statement: the kind   *)
(*     kd of its outcome, the curve sc and hybrid group skg of the server,   *)
(*     and the state machine sm, as before the call). The call fails with    *)
(*     result -1 and its error, which is                                     *)
(*     S2N_ERR_INVALID_SUPPORTED_GROUP_STATE, S2N_ERR_NULL (kind 0) or       *)
(*     S2N_ERR_SAFETY (a HelloRetryRequest with the TLS 1.2 state machine),  *)
(*     or succeeds (s2n_prch_sel_ok_gcc13_O2 tells). Otherwise the actual    *)
(*     protocol version becomes the lower of the server's and the client's   *)
(*     version.                                                              *)
(*  5. If the minimum protocol version of pol is above the client's version, *)
(*     an alert is queued                                                    *)
(*     (s2n_queue_reader_unsupported_protocol_version_alert) and the error   *)
(*     S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED is reported. If QUIC is enabled  *)
(*     (bit 2 of the word at the start of the connection, or, with a         *)
(*     configuration, bit 1 of the first byte of the configuration:          *)
(*     s2n_prch_quic_gcc13_O2) and the actual version is TLS 1.2 or lower,   *)
(*     the same error is reported.                                           *)
(*  6. It matches the server name of the connection against the certificates *)
(*     of the configuration (s2n_conn_find_name_matching_certs; the          *)
(*     statement is for an empty name, for which nothing is matched), and    *)
(*     keeps the 2 bytes of the IANA value of the current cipher suite (with *)
(*     s2n_ensure_memmove_trace, in its stack frame) for step 8.             *)
(*  7. It chooses the cipher suite from the client's list                    *)
(*     (s2n_set_cipher_as_tls_server, with the list at                       *)
(*     s2n_connection__client_hello__cipher_suites__data and its size;       *)
(*     hellos in the SSLv2 format, bit 5 of the flags byte at                *)
(*     s2n_connection__client_hello__sslv2, are not covered): the outcome is *)
(*     s2n_prch_res_gcc13_O2, that of the loop of                            *)
(*     s2n_set_cipher_as_server_spec.ml. Its errors are                      *)
(*     S2N_ERR_FALLBACK_DETECTED (a client below the server's version that   *)
(*     lists TLS_FALLBACK_SCSV), S2N_ERR_BAD_MESSAGE (the empty              *)
(*     renegotiation SCSV in a renegotiation), S2N_ERR_NULL or the error of  *)
(*     the key exchange check, and S2N_ERR_CIPHER_NOT_SUPPORTED. Success     *)
(*     stores the pointer to the chosen s2n_cipher_suite, which is the suite *)
(*     j of the cipher preferences that the loop picks, in the 8 bytes at    *)
(*     sec, and sets bit 3 of the first word of the connection if the client *)
(*     lists the renegotiation SCSV (0x00ff).                                *)
(*  8. For the second ClientHello after a HelloRetryRequest (a TLS 1.3       *)
(*     handshake with the flag 16 in the handshake type, and a message       *)
(*     number mn of the connection above 0) the chosen suite must have the   *)
(*     IANA value la that step 6 kept; if not, the error S2N_ERR_BAD_MESSAGE *)
(*     is reported.                                                          *)
(*  9. If a PSK was chosen (s2n_connection__psk_params__chosen_psk is not    *)
(*     NULL) the result is 0 now. Otherwise the signature scheme is chosen   *)
(*     by s2n_signature_algorithm_select (see its statement; no suite of the *)
(*     policy has the RSA key exchange, for which it chooses none): its      *)
(*     error is that of s2n_prch_sa_err_gcc13_O2, and on success the scheme  *)
(*     that it stores in                                                     *)
(*     s2n_connection__handshake_params__server_cert_sig_scheme is any       *)
(*     pointer x with s2n_prch_sa_stored_gcc13_O2: for TLS 1.1 and below a   *)
(*     fixed legacy default, and from TLS 1.2 on the first scheme of the     *)
(*     server's preferences that is valid and that the client lists, or, if  *)
(*     the client lists none of the valid ones, a fallback (the last valid   *)
(*     rsa_pkcs1_sha1 or ecdsa_sha1 scheme, else the first valid scheme), so *)
(*     a scheme that the client did not offer can be chosen; with no valid   *)
(*     scheme the error is S2N_ERR_NO_VALID_SIGNATURE_SCHEME. Then the       *)
(*     certificate is chosen by s2n_select_certs_for_server_auth into        *)
(*     s2n_connection__handshake_params__our_chain_and_key                   *)
(*     (s2n_prch_sc_post_gcc13_O2 gives its result and its error), and the   *)
(*     result is 0 or -1.                                                    *)
(*                                                                           *)
(* The result is 0 on success and -1 with the error in s2n_errno otherwise;  *)
(* the postcondition has one case for each of the places above where the     *)
(* function can end, in the order of the code. After the checks of step 5    *)
(* it also gives, for every end of the function, the contents that most of   *)
(* the connection has (s2n_prch_pieces_gcc13_O2: the bytes that the steps 6  *)
(* to 9 do not write are those that step 4 leaves), so that a caller knows   *)
(* the fields that the function does not choose. The statement uses the      *)
(* statements of the callees, and takes as hypotheses the contracts of the   *)
(* callbacks that they use (the receive and is-missing callbacks of the      *)
(* extension types, those of the key exchange methods, the lookups of the    *)
(* certificate map and the hash functions of AWS-LC, with the region (ka,kl) *)
(* and the decoder ko : num -> K of the library, where K is a type           *)
(* variable), and of tls_get_addr, memmove, memset and memcmp. It does not   *)
(* assume a heap. The function uses 64 bytes of stack for its frame          *)
(* (stackpointer in the statement is the stack pointer at the entry minus    *)
(* 64, 16-aligned) and at most 4880 more below it for its callees; it writes *)
(* only these, the connection, the 8 bytes at sec and the thread-local       *)
(* variables of s2n-tls.                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_security_policy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_supports_tls13_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_security_policy_supports_tls13_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_ecc_preferences_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ecc_preferences_includes_curve_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extensions_server_key_share_select_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_find_name_matching_certs_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_cipher_as_tls_server_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_hello_retry_handshake_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_constant_time_equals_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_queue_reader_unsupported_protocol_version_alert_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_algorithm_select_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_select_certs_for_server_auth_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["S2N_ERR_BAD_MESSAGE"; "S2N_ERR_CERT_TYPE_UNSUPPORTED";
   "S2N_ERR_CIPHER_NOT_SUPPORTED"; "S2N_ERR_FALLBACK_DETECTED";
   "S2N_ERR_INVALID_SIGNATURE_ALGORITHM";
   "S2N_ERR_INVALID_SIGNATURE_ALGORITHMS_PREFERENCES";
   "S2N_ERR_INVALID_SUPPORTED_GROUP_STATE";
   "S2N_ERR_NO_VALID_SIGNATURE_SCHEME"; "S2N_ERR_NULL";
   "S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED"; "S2N_ERR_SAFETY";
   "data_extension_lists"; "data_s2n_chacha20_poly1305";
   "data_s2n_ecc_curve_secp256r1"; "data_s2n_ecdsa_sha1"; "data_s2n_evp_hash";
   "data_s2n_evp_mds"; "data_s2n_extension_ianas_to_ids";
   "data_s2n_null_sig_scheme"; "data_s2n_rsa"; "data_s2n_rsa_pkcs1_md5_sha1";
   "data_s2n_rsa_pkcs1_sha1"; "data_s_s2n_stack_traces_enabled";
   "data_security_policy_selection"; "got_EVP_DigestFinalXOF";
   "got_EVP_DigestFinal_ex"; "got_EVP_DigestInit_ex"; "got_EVP_DigestUpdate";
   "got_EVP_MD_CTX_free"; "got_EVP_MD_CTX_md"; "got_EVP_MD_CTX_new";
   "got_EVP_MD_CTX_size"; "got_ctype_tolower_loc"; "got_memcmp"; "got_memmove";
   "got_memset"; "got_s2n_chacha20_poly1305"; "got_s2n_ecc_curve_secp256r1";
   "got_s2n_ecdsa_sha1"; "got_s2n_null_sig_scheme"; "got_s2n_rsa";
   "got_s2n_rsa_pkcs1_md5_sha1"; "got_s2n_rsa_pkcs1_sha1"; "got_strlen";
   "got_tls_get_addr"; "libs2n_data"; "libs2n_data_size"; "libs2n_size";
   "libs2n_tls_size"; "s2n_config__security_policy"; "s2n_config_size";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__client_hello__cipher_suites__data";
   "s2n_connection__client_hello__cipher_suites__size";
   "s2n_connection__client_hello__extensions__parsed_extensions";
   "s2n_connection__client_hello__sslv2";
   "s2n_connection__client_protocol_version"; "s2n_connection__config";
   "s2n_connection__early_data_state";
   "s2n_connection__handshake__client_hello_received";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake_params__our_chain_and_key";
   "s2n_connection__handshake_params__server_cert_sig_scheme";
   "s2n_connection__kex_params__server_ecc_evp_params__negotiated_curve";
   "s2n_connection__mode"; "s2n_connection__psk_params__chosen_psk";
   "s2n_connection__secure"; "s2n_connection__security_policy_override";
   "s2n_connection__server_protocol_version"; "s2n_connection_is_quic_enabled";
   "s2n_connection_size"; "s2n_evp_hash_digest"; "s2n_evp_hash_free";
   "s2n_evp_hash_init"; "s2n_evp_hash_update";
   "s2n_extensions_server_key_share_select"; "s2n_kex_supported";
   "s2n_process_client_hello"; "s2n_security_policy__cipher_preferences";
   "s2n_security_policy__ecc_preferences";
   "s2n_security_policy__strongly_preferred_groups";
   "s2n_select_certs_for_server_auth"; "s2n_signature_algorithm_select";
   "tls_s2n_errno"];;

let () = List.iter (fun (n,v) -> assert (layout n = v))
  [("s2n_connection__config",8);
   ("s2n_connection__security_policy_override",16);
   ("s2n_connection__mode",92);
   ("s2n_connection__client_protocol_version",161);
   ("s2n_connection__server_protocol_version",162);
   ("s2n_connection__actual_protocol_version",163);
   ("s2n_connection__secure",176);
   ("s2n_connection__kex_params__server_ecc_evp_params__negotiated_curve",600);
   ("s2n_connection__handshake_params__server_cert_sig_scheme",1416);
   ("s2n_connection__handshake_params__our_chain_and_key",1432);
   ("s2n_connection__psk_params__chosen_psk",1592);
   ("s2n_connection__handshake__client_hello_received",2056);
   ("s2n_connection__handshake__handshake_type",2028);
   ("s2n_connection__handshake__message_number",2032);
   ("s2n_connection__handshake__state_machine",2060);
   ("s2n_connection__client_hello__extensions__parsed_extensions",2808);
   ("s2n_connection__client_hello__cipher_suites__data",3512);
   ("s2n_connection__client_hello__cipher_suites__size",3520);
   ("s2n_connection__client_hello__sslv2",3586);
   ("s2n_connection__early_data_state",4120);
   ("s2n_config__security_policy",96);
   ("s2n_security_policy__cipher_preferences",8);
   ("s2n_security_policy__ecc_preferences",40);
   ("s2n_security_policy__strongly_preferred_groups",48);
   ("s2n_connection_size",4280)];;

(* ------------------------------------------------------------------------- *)
(* The error code of an outcome with an error.                               *)
(* ------------------------------------------------------------------------- *)

let s2n_prch_code_gcc13_O2 = define
 `s2n_prch_code_gcc13_O2 (SOME (e:num)) = e`;;

(* ------------------------------------------------------------------------- *)
(* The outcome of s2n_select_certs_for_server_auth(conn, conn + 1432), at a  *)
(* state s, for the scheme and its 32-bit signature algorithm alg, the flags *)
(* ex and wc of the matches of the name and the arrays em, wm and dc of the  *)
(* certificates (indexed by the type of certificate of the scheme).          *)
(* ------------------------------------------------------------------------- *)

let s2n_prch_sc_post_gcc13_O2 = new_definition
 `s2n_prch_sc_post_gcc13_O2 (pc:num) (conn:int64) (scheme:int64) (alg:int32)
    (ex:byte) (wc:byte) (em:num->int64) (wm:num->int64) (dc:num->int64)
    (tlsb:int64) (s:armstate) <=>
    if scheme = word 0 then
      read X0 s = word 0xffffffff /\
      read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
      word S2N_ERR_NULL
    else if 4 <= s2n_scfsa_cert_type_gcc13_O2 pc scheme alg then
      read X0 s = word 0xffffffff /\
      read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
      word S2N_ERR_INVALID_SIGNATURE_ALGORITHM
    else
      read (memory :> bytes64(word_add conn (word 1432))) s =
      s2n_compatible_cert_gcc13_O2 ex wc
       (em(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg))
       (wm(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg))
       (dc(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg)) /\
      (if s2n_compatible_cert_gcc13_O2 ex wc
           (em(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg))
           (wm(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg))
           (dc(s2n_scfsa_cert_type_gcc13_O2 pc scheme alg)) = word 0
       then read X0 s = word 0xffffffff /\
            read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
            word S2N_ERR_CERT_TYPE_UNSUPPORTED
       else read X0 s = word 0)`;;

(* ------------------------------------------------------------------------- *)
(* The outcome of s2n_signature_algorithm_select(conn) for a connection that *)
(* is not NULL, with a crypto parameters pointer sec and a cipher suite that *)
(* are not NULL: its error (NONE if the result is 0), and, if it is 0, the   *)
(* value x that it leaves in s2n_connection__handshake_params__server_cert_  *)
(* sig_scheme (s2n_sig_scheme_slot_gcc13_O2 for a server). The arguments:    *)
(* the key exchange method kex of the suite, its method of authentication    *)
(* auth, the actual protocol version v, the scheme cur that was stored, the  *)
(* mode, the type ptype of certificate of the client, config, override and   *)
(* cpolicy of the security policy, the preferences prefs, count schemes sch  *)
(* with 16-bit codes iana, the validity ok of each, and the list ss of the   *)
(* schemes of the peer.                                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_prch_sa_err_gcc13_O2 = new_definition
 `s2n_prch_sa_err_gcc13_O2 (pc:num) (v:byte) (mode:int32) (ptype:int32)
    (config:int64) (override:int64) (cpolicy:int64) (prefs:int64)
    (count:num) (iana:num->int16) (ok:num->bool) (ss:int16 list) =
    (if val v <= 32 then
       (if mode = word 1 /\ ~(ptype = word 0 \/ ptype = word 1 \/
                              ptype = word 2)
        then SOME S2N_ERR_CERT_TYPE_UNSUPPORTED else NONE)
     else if config = word 0 then SOME S2N_ERR_NULL
     else if override = word 0 /\ cpolicy = word 0
     then SOME S2N_ERR_INVALID_SIGNATURE_ALGORITHMS_PREFERENCES
     else if prefs = word 0 then SOME S2N_ERR_NULL
     else if (?i. i < count /\ ok i /\ MEM (iana i) ss) \/
             (?i. i < count /\ ok i)
     then NONE
     else SOME S2N_ERR_NO_VALID_SIGNATURE_SCHEME):num option`;;

let s2n_prch_sa_stored_gcc13_O2 = new_definition
 `s2n_prch_sa_stored_gcc13_O2 (pc:num) (v:byte) (auth:int32) (mode:int32)
    (ptype:int32) (count:num) (sch:num->int64) (iana:num->int16)
    (ok:num->bool) (ss:int16 list) (x:int64) <=>
    if val v <= 32 then
      x = (if (if mode = word 1 then ptype = word 1 else auth = word 1)
           then word(pc + data_s2n_ecdsa_sha1)
           else word(pc + data_s2n_rsa_pkcs1_md5_sha1))
    else if ?i. i < count /\ ok i /\ MEM (iana i) ss then
      ?i. i < count /\ ok i /\ MEM (iana i) ss /\
          (!j. j < i ==> ~(ok j /\ MEM (iana j) ss)) /\ x = sch i
    else
      x = s2n_sig_fallback_gcc13_O2 ok
           (\i. sch i = word(pc + data_s2n_rsa_pkcs1_sha1) \/
                sch i = word(pc + data_s2n_ecdsa_sha1)) sch count`;;

(* ------------------------------------------------------------------------- *)
(* The contents of a region after writes: s2n_prch_splice_gcc13_O2 c k0 n ws *)
(* is the number of the bytes k0 to n - 1 (the first byte least significant) *)
(* of a region whose contents are the number c, after the writes ws =        *)
(* [(k,l,v); ...] of the l bytes of the number v at the byte k (the writes   *)
(* sorted and disjoint). The statement gives with it the contents of the     *)
(* connection after the steps 1 and 2 of the function.                       *)
(* ------------------------------------------------------------------------- *)
let s2n_prch_splice_gcc13_O2 = new_recursive_definition list_RECURSION
 `(!c k0 n. s2n_prch_splice_gcc13_O2 (c:num) k0 n ([]:(num#num#num)list) =
     (c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (n - k0))) /\
  (!c k0 n w rest. s2n_prch_splice_gcc13_O2 (c:num) k0 n
       (CONS (w:num#num#num) rest) =
     (c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (FST w - k0)) +
     2 EXP (8 * (FST w - k0)) *
     ((SND(SND w)) MOD 2 EXP (8 * FST(SND w)) +
      2 EXP (8 * FST(SND w)) *
      s2n_prch_splice_gcc13_O2 c (FST w + FST(SND w)) n rest))`;;

(* ------------------------------------------------------------------------- *)
(* The parts of the connection that the steps after the choice of the key    *)
(* exchange group leave as they are: the bytes 4 to 903 (a number c1, as the *)
(* region of 900 bytes at conn + 4), and the bytes 912 to 1415, 1440 to 1856 *)
(* and 1858 to 4279, which are those of the region of 3368 bytes at conn +   *)
(* 912 (a number c2). The function writes the other bytes of the connection  *)
(* (the first word, the 8 bytes at 904, the 24 bytes at 1416 and the byte at *)
(* 1857) only in steps 7 and 9, which s2n_set_cipher_as_tls_server,          *)
(* s2n_signature_algorithm_select and s2n_select_certs_for_server_auth       *)
(* describe.                                                                 *)
(* ------------------------------------------------------------------------- *)
let s2n_prch_pieces_gcc13_O2 = new_definition
 `s2n_prch_pieces_gcc13_O2 (conn:int64) (c1:num) (c2:num) (s:armstate) <=>
    read (memory :> bytes(word_add conn (word 4),900)) s = c1 /\
    read (memory :> bytes(word_add conn (word 912),504)) s =
    s2n_elp_bytes_gcc13_O2 c2 0 504 /\
    read (memory :> bytes(word_add conn (word 1440),417)) s =
    s2n_elp_bytes_gcc13_O2 c2 528 417 /\
    read (memory :> bytes(word_add conn (word 1858),2422)) s =
    s2n_elp_bytes_gcc13_O2 c2 946 2422`;;

(* ------------------------------------------------------------------------- *)
(* QUIC is enabled for the connection (s2n_connection_is_quic_enabled): bit  *)
(* 2 of the low byte of the first word flg of the connection, or, with a     *)
(* configuration (not NULL), bit 1 of the first byte fflags of the           *)
(* configuration.                                                            *)
(* ------------------------------------------------------------------------- *)
let s2n_prch_quic_gcc13_O2 = new_definition
 `s2n_prch_quic_gcc13_O2 (flg:int32) (config:int64) (fflags:byte) <=>
    bit 2 (word_subword flg (0,8):byte) \/
    ~(config = word 0) /\ bit 1 fflags`;;

(* ------------------------------------------------------------------------- *)
(* The selection of the key exchange group by                                *)
(* s2n_extensions_server_key_share_select leaves a state from which the      *)
(* processing goes on: exactly one of the curve sc and the hybrid group skg  *)
(* of the server is not NULL, the kind kd of the outcome is not 0, and       *)
(* either the client's share was kept (kind 1 or 3) or a HelloRetryRequest   *)
(* was requested and the state machine sm is not the TLS 1.2 one (1).        *)
(* Otherwise the function reports an error (the last case of the             *)
(* postcondition).                                                           *)
(* ------------------------------------------------------------------------- *)
let s2n_prch_sel_ok_gcc13_O2 = new_definition
 `s2n_prch_sel_ok_gcc13_O2 (sc:int64) (skg:int64) (kd:num) (sm:int32) <=>
    ~((sc = word 0) <=> (skg = word 0)) /\ ~(kd = 0) /\
    (kd = 1 \/ kd = 3 \/ ~(sm = word 1))`;;

(* ------------------------------------------------------------------------- *)
(* The outcome of the choice of the cipher suite at the actual protocol      *)
(* version av, from the client's list of cnt codes e and the data that the   *)
(* memory has: the loop of s2n_set_cipher_as_server_spec.ml over the ncs     *)
(* suites of the cipher preferences, whose other arguments are the flags ex  *)
(* and wcf of the matches of the server name, the arrays em, wm and dc of    *)
(* certificates, the suites cs with their bytes csv and those svv of their   *)
(* SSLv3 variants, and the results r, b and cr of the callbacks of their key *)
(* exchange methods. It is a pair (code, p): code 0 and the chosen suite p,  *)
(* code 1 or 2 for the failures of s2n_kex_supported (S2N_ERR_NULL, or the   *)
(* error of the callback), and code 3 for S2N_ERR_CIPHER_NOT_SUPPORTED.      *)
(* ------------------------------------------------------------------------- *)
let s2n_prch_res_gcc13_O2 = new_definition
 `s2n_prch_res_gcc13_O2 (pc:num) (wire:int64) (cnt:int16) (ncs:int16)
    (av:byte) (psk:int64) (hm:int32) (ex:byte) (wcf:byte) (em:num->int64)
    (wm:num->int64) (dc:num->int64) (cs:num->int64) (csv:num->num)
    (svv:num->num) (r:num->int32) (b:num->byte) (cr:num->int32)
    (fs:num->int64) (fc:num->int64) (ciph:num->int64) (boost:byte)
    (v:int16) (rafn:num->int64) (cifn:num->int64) (e:num->int16) =
  s2n_sca_loop_gcc13_O2 (val ncs) 0
   (s2n_sca_g_gcc13_O2 e (val cnt) av psk hm pc ex wcf em wm dc cs csv svv
     r b cr fs fc ciph)
   (~s2n_sca_boost_gcc13_O2 pc wire boost v rafn cifn) (word 0) (word 0)`;;

(* ========================================================================= *)
(* The statement. Besides the usual pc, returnaddress and stackpointer (the  *)
(* stack pointer at the entry minus 64), x19_init, x20_init, x29_init (the   *)
(* callee-saved registers that the function saves), the contracts and the    *)
(* addresses of the callees (tga, mmf, msf, mcf, ...), it has these groups   *)
(* of variables, whose values are read from the memory by the precondition.  *)
(* The connection: c0 is its contents (s2n_connection_size bytes) at the     *)
(* entry; cci and ccx are its contents after steps 1 and 2                   *)
(* (s2n_prch_splice_gcc13_O2 c k0 n ws is the number of the bytes k0 to n -  *)
(* 1 of a region of contents c after the writes ws = [(k,l,v); ...] of the l *)
(* bytes of v at the byte k), and ccp its contents after step 3              *)
(* (s2n_elp_conn_gcc13_O2 of s2n_extension_list_process_spec.ml), whose      *)
(* fields the variables flg (the first word), fl8 (the flags byte at         *)
(* s2n_connection__client_hello__sslv2), cv1, sv1 and av0 (the client,       *)
(* server and actual protocol versions), rf (the byte with the renegotiation *)
(* flag, bit 3), mode, htype2 (the handshake type), mn (the message number), *)
(* sm and eds (the state machine and the early data state), config,          *)
(* override, sec, psk, wire and csz (the list of cipher suites and its       *)
(* size), fex and fwc (the flags of the matches of the server name) and fem, *)
(* fwm, dc (arrays of the certificates matched and the default ones) name;   *)
(* sv0 is the server version at the entry. The policy: pol, cpolicy, minb    *)
(* (its minimum version), cp, ncs, suites, boost, cs, csv, svv, mrv, ciph,   *)
(* rafn, cifn, r, b, cr, fs, fc (the cipher preferences and their suites     *)
(* with the results r, b, cr of the callbacks of their key exchange          *)
(* methods), ver, ptab, ftab, ntab (the table of policies                    *)
(* s2n_connection_supports_tls13 searches), eccp, ecnt, ecurves, ecv, eids   *)
(* (the ECC preferences), a_prefs, a_count, a_sarr, a_sch, ... and a_ss (the *)
(* signature preferences, their schemes and the list of the schemes of the   *)
(* client), gp, cnt, ids, idv and sc, skg, skm, scv, cc, ckg, ckm, ckc, p0   *)
(* to p3, d0 to d3, cid, x2, kd (the fields and the strongly preferred       *)
(* groups read by the key share selection,                                   *)
(* s2n_extensions_server_key_share_select_spec.ml). The extensions: n, arr,  *)
(* tys, iana, resp, minv, recvf, mfn, wo, wl, ed, eb, cw', eerr, mb, mw',    *)
(* merr describe the types of the list of the ClientHello and the behaviour  *)
(* of their callbacks (as in s2n_extension_list_process_spec.ml); e and v    *)
(* are the 16-bit codes of the client's cipher suite list and the one at its *)
(* start. ka, kl, m, H, ko, mdr, mds are the AWS-LC state and the primitives *)
(* of crypto_contracts.ml. wins1 to wins7, pol, res_a, res_v, vmin, vact,    *)
(* flg1, cci and ccx abbreviate terms that occur many times, as the          *)
(* equations at the start of the antecedent say. The address pc + 1048896 is *)
(* the count of the types of list 0 of s2n_extension_list_process            *)
(* (data_extension_lists + 8).                                               *)
(* ========================================================================= *)

let S2N_PROCESS_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!(conn:int64) (sec:int64) (mode:int32) (a_cur:int64) (a_ptype:int32)
   (config:int64) (override:int64) (cpolicy:int64) (a_prefs:int64)
   (a_count:num) (a_sarr:int64) (a_sch:num->int64) (a_iana:num->int16)
   (a_hash:num->int32) (a_alg:num->int32) (a_minv:num->byte)
   (a_maxv:num->byte) (a_lnid:num->int16) (a_curve:num->int64)
   (a_cnid:num->int32) (fflags:byte) (fex:byte) (fwc:byte) (fem:num->int64)
   (fwm:num->int64) (dc:num->int64) (a_pk:num->int64) (a_ch:num->int64)
   (a_hd:num->int64) (a_hpt:num->int32) (a_hnid:num->int32)
   (a_ss:(int16)list) (pc:num) (returnaddress:int64) (stackpointer:int64)
   (tga:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num) (x29_init:int64)
   (x19_init:int64) (x20_init:int64) (psk:int64) (cv1:byte) (sv1:byte)
   (htype2:int32) (mn:int32) (la:(byte)list) (wire:int64) (flg:int32)
   (rf:byte) (cp:int64) (ncs:int16) (suites:int64) (boost:byte) (v:int16)
   (e:num->int16) (cs:num->int64) (csv:num->num) (svv:num->num)
   (r:num->int32) (b:num->byte) (cr:num->int32) (fs:num->int64)
   (fc:num->int64) (ciph:num->int64) (rafn:num->int64) (cifn:num->int64)
   (hm:int32) (c1:num) (c2:num) (xa:int64) (xv:num) (mcf:int64) (fl8:byte)
   (csz:int32) (eph:num->byte) (mmf:int64) (ocs:int64) (sn:(byte)list)
   (map:int64) (slf:int64) (tlf:int64) (tl:int64) (tt:int64) (ma:int64)
   (ml:num) (mv:num) (mfound:(byte)list->bool) (mdata:(byte)list->int64)
   (mval:(byte)list->(byte)list) (nwf:int64) (dif:int64) (mdf:int64)
   (duf:int64) (szf:int64) (fnf:int64) (xff:int64) (fcf:int64)
   (mds:num->int64) (H:num->(byte)list->(byte)list) (ka:int64) (kl:num)
   (mdr:num->int64->num->(byte)list->bool) (ko:num->K) (m:num) (minb:byte)
   (av0:byte) (sm:int32) (eds:int32) (sc:int64) (skg:int64) (skm:int64)
   (scv:int64) (cc:int64) (ckg:int64) (ckm:int64) (ckc:int64) (gp:int64)
   (cnt:byte) (ids:int64) (idv:num) (p0:int64) (p1:int64) (p2:int64)
   (p3:int64) (d0:int16) (d1:int16) (d2:int16) (d3:int16) (cid:int16)
   (kd:num) (x2:int64) (cci:num) (ccp:num) (n:num) (arr:int64)
   (tys:num->int64) (iana:num->int16) (resp:num->byte) (minv:num->int16)
   (recvf:num->int64) (mfn:num->int64) (wo:num->num) (wl:num->num)
   (ed:num->(byte)list) (eb:num->bool) (cw':num->num) (eerr:num->num)
   (mb:num->bool) (mw':num->num) (merr:num->num) (msf:int64) (eccp:int64)
   (ecnt:byte) (ecurves:int64) (ecv:num->int64) (eids:num->int16) (c0:num)
   (sv0:byte) (ntab:num) (ver:num->int64) (ptab:num->int64) (ftab:num->byte)
   (mrv:num->byte) (wins1:(int64#num)list) (pol:int64)
   (wins2:(int64#num)list) (flg1:int32) (wins3:(int64#num)list)
   (res_a:num#int64) (wins4:(int64#num)list) (wins5:(int64#num)list)
   (wins6:(int64#num)list) (wins7:(int64#num)list) (vmin:byte) (ccx:num)
   (vact:byte) (res_v:num#int64).
     wins1 = [word_sub stackpointer (word 4880),4880; tlsb,libs2n_tls_size;
       conn,s2n_connection_size] /\
     pol = (if override = word 0 then cpolicy else override) /\
     wins2 = [tlsb,libs2n_tls_size; conn,s2n_connection_size; word_sub
       stackpointer (word 4880),4944] /\
     flg1 = (if s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
       (1,16):int16))) (word 255) then word_or flg (word 8) else flg) /\
     wins3 = [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
     res_a = s2n_prch_res_gcc13_O2 pc wire ((word_subword csz (1,16):int16))
       ncs av0 psk hm fex fwc fem fwm dc cs csv svv r b cr fs fc ciph boost v
       rafn cifn e /\
     wins4 = [word_sub stackpointer (word 704),704; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; sec,8] /\
     wins5 = [tlsb,libs2n_tls_size; conn,s2n_connection_size; sec,8; word_sub
       stackpointer (word 4880),4944] /\
     wins6 = [word_sub stackpointer (word 16),16; word_add stackpointer (word
       40),2; tlsb,libs2n_tls_size] /\
     wins7 = [tlsb,libs2n_tls_size; word_sub stackpointer (word 4880),4944] /\
     vmin = (if val sv1 <= val cv1 then sv1 else cv1) /\
     ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,val (if ecnt = word 0
       then word 0 else if exists i. i < val ecnt /\ eids i = word 23 then word
       (pc + data_s2n_ecc_curve_secp256r1) else ecv 0)] /\
     vact = (if val av0 <= 33 then vmin else av0) /\
     res_v = s2n_prch_res_gcc13_O2 pc wire ((word_subword csz (1,16):int16))
       ncs vmin psk hm fex fwc fem fwm dc cs csv svv r b cr fs fc ciph boost v
       rafn cifn e /\
     aligned 4096 (word pc:int64) /\
     pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     memset_contract msf ea el ev /\
     (forall i. i < n /\ MEM (iana i) s2n_supported_extensions_gcc13_O2 /\
       s2n_elp_error_gcc13_O2 true iana resp minv recvf mfn wo wl eb cw' eerr
       mb mw' merr ccx (s2n_elp_bytes_gcc13_O2 ccx 2808 704) i = NONE ==>
       (~(recvf i = word 0) ==> s2n_extension_recv_recv_contract_gcc13_O2
       (recvf i) 512 pc tga mmf msf tlsb ea el ev conn (s2n_elp_conn_gcc13_O2
       true iana resp minv wo wl cw' mw' ccx (s2n_elp_bytes_gcc13_O2 ccx 2808
       704) i) (word_add conn (word (wo i))) (wl i) (s2n_elp_bytes_gcc13_O2
       (s2n_elp_conn_gcc13_O2 true iana resp minv wo wl cw' mw' ccx
       (s2n_elp_bytes_gcc13_O2 ccx 2808 704) i) (wo i) (wl i)) (ed i) (eb i)
       (cw' i) (eerr i)) /\ (~(mfn i = word 0) ==>
       s2n_extension_is_missing_if_missing_contract_gcc13_O2 (mfn i) 256 pc tga
       mmf msf tlsb ea el ev conn (s2n_elp_conn_gcc13_O2 true iana resp minv wo
       wl cw' mw' ccx (s2n_elp_bytes_gcc13_O2 ccx 2808 704) i) (word_add conn
       (word (wo i))) (wl i) (s2n_elp_bytes_gcc13_O2 (s2n_elp_conn_gcc13_O2
       true iana resp minv wo wl cw' mw' ccx (s2n_elp_bytes_gcc13_O2 ccx 2808
       704) i) (wo i) (wl i)) (mb i) (mw' i) (merr i))) /\
     ~(conn = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 736),736)) [word 0,1;
       word pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word (pc
       + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word pc,libs2n_size; word
       (pc + libs2n_data),libs2n_data_size; word_sub stackpointer (word
       736),736; tlsb,libs2n_tls_size; ea,el] /\
     (~(word_add conn (word 2808) = word 0) ==> val (word_add conn (word 2808))
       + 704 <= 2 EXP 64 /\ ALL (nonoverlapping (word_add conn (word
       2808),704)) [word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; word_sub stackpointer (word 736),736;
       tlsb,libs2n_tls_size; ea,el] /\ ALL (nonoverlapping (arr,8 * n))
       [word_sub stackpointer (word 736),736; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; word_add conn (word 2808),704] /\ (forall j. j
       < n ==> ~(tys j = word 0) /\ ALL (nonoverlapping (tys j,40)) [word_sub
       stackpointer (word 736),736; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; word_add conn (word 2808),704] /\ wo j + wl j
       <= 4280 /\ (wo j + wl j <= 80 \/ 89 <= wo j) /\ (wo j + wl j <= 2808 \/
       3512 <= wo j) /\ (MEM (iana j) s2n_supported_extensions_gcc13_O2 ==>
       (s2n_elp_pdata_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
       (s2n_extension_id_gcc13_O2 (iana j)) = word 0 ==> val
       (s2n_elp_psize_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
       (s2n_extension_id_gcc13_O2 (iana j))) = 0) /\ val
       (s2n_elp_pdata_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
       (s2n_extension_id_gcc13_O2 (iana j))) + val (s2n_elp_psize_gcc13_O2
       (s2n_elp_bytes_gcc13_O2 ccx 2808 704) (s2n_extension_id_gcc13_O2 (iana
       j))) < 2 EXP 64 /\ ALL (nonoverlapping (s2n_elp_pdata_gcc13_O2
       (s2n_elp_bytes_gcc13_O2 ccx 2808 704) (s2n_extension_id_gcc13_O2 (iana
       j)),val (s2n_elp_psize_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
       (s2n_extension_id_gcc13_O2 (iana j))))) [word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; word_sub stackpointer (word 736),736;
       tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size; word_add conn
       (word 2808),704]))) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
     (~((word_subword csz (1,16):int16) = word 0) ==> ~(wire = word 0)) /\
     (~(wire = word 0) ==> val wire + (val ((word_subword csz (1,16):int16)) +
       1) * 2 <= 2 EXP 64) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ~(config = word 0) /\ ~(override
       = word 0 /\ cpolicy = word 0) /\ ~(cp = word 0)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 704),704)) [word 0,1;
       word pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el; xa,0] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word (pc
       + libs2n_data),libs2n_data_size; ea,el; xa,0] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,s2n_connection_size))
       [word_sub stackpointer (word 704),704; tlsb,libs2n_tls_size; word
       pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size; ea,el; xa,0])
       /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [word_sub stackpointer (word 704),704; tlsb,libs2n_tls_size; word
       pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size; ea,el; xa,0;
       conn,s2n_connection_size]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping
       (config,s2n_config_size)) [word_sub stackpointer (word 704),704;
       tlsb,libs2n_tls_size; conn,s2n_connection_size]) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping (wire,(val ((word_subword csz (1,16):int16)) + 1) * 2))
       wins4) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) wins4) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> contained (word_add pol (word
       8),8) (word (pc + libs2n_data),libs2n_data_size) /\ contained (cp,24)
       (word (pc + libs2n_data),libs2n_data_size) /\ contained (suites,8 * val
       ncs) (word (pc + libs2n_data),libs2n_data_size) /\ (forall i. i < val
       ncs ==> ~(cs i = word 0) /\ ~(s2n_sca_eff_gcc13_O2 vact cs csv i = word
       0) /\ contained (cs i,104) (word (pc + libs2n_data),libs2n_data_size) /\
       contained (s2n_sca_eff_gcc13_O2 vact cs csv i,104) (word (pc +
       libs2n_data),libs2n_data_size) /\ (~(s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 vact csv svv i) = word 0) ==> contained (word_add
       (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 vact csv svv i)) (word
       24),16) (word (pc + libs2n_data),libs2n_data_size)) /\
       (~(s2n_sca_ra_gcc13_O2 (s2n_sca_effv_gcc13_O2 vact csv svv i) = word 0)
       ==> contained (s2n_sca_ra_gcc13_O2 (s2n_sca_effv_gcc13_O2 vact csv svv
       i),8) (word (pc + libs2n_data),libs2n_data_size))) /\ (forall i. i < 36
       /\ ~(rafn i = word 0) ==> contained (rafn i,8) (word (pc +
       libs2n_data),libs2n_data_size))) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> (forall i. i < val ncs ==>
       (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 vact csv svv i) = word 0)
       /\ ~(fs i = word 0) ==> s2n_kex_supported_callback_contract_gcc13_O2 (fs
       i) 512 pc tga tlsb ea el ev (s2n_sca_eff_gcc13_O2 vact cs csv i)
       (s2n_sca_effv_gcc13_O2 vact csv svv i) conn (if val av0 <= 33 then
       s2n_prch_splice_gcc13_O2 c1 0 900 [159,1,val vmin] else
       s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,val (if kd = 1 \/ kd = 2 then
       word 0 else if kd = 3 then cc else if kd = 4 then x2 else sc);
       660,16,val (if kd = 1 then ckg else if kd = 3 \/ kd = 4 then word 0 else
       skg) + 2 EXP 64 * val (if kd = 1 then ckm else if kd = 3 then word 0
       else skm); 748,8,val (if kd = 1 then ckc else if kd = 3 then word 0 else
       scv)]) (if val av0 <= 33 then c2 else s2n_prch_splice_gcc13_O2 c2 0 3368
       [1116,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word_or htype2 (word
       16) else htype2); 1148,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word
       2 else sm); 3208,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then if eds =
       word 1 then word 4 else eds else eds)]) xa 0 xv (r i) (b i)) /\
       (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 vact csv svv i) = word 0)
       /\ ~(fc i = word 0) ==> s2n_kex_configure_callback_contract_gcc13_O2 (fc
       i) 512 pc tga tlsb ea el ev (s2n_sca_eff_gcc13_O2 vact cs csv i)
       (s2n_sca_effv_gcc13_O2 vact csv svv i) conn (if val av0 <= 33 then
       s2n_prch_splice_gcc13_O2 c1 0 900 [159,1,val vmin] else
       s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,val (if kd = 1 \/ kd = 2 then
       word 0 else if kd = 3 then cc else if kd = 4 then x2 else sc);
       660,16,val (if kd = 1 then ckg else if kd = 3 \/ kd = 4 then word 0 else
       skg) + 2 EXP 64 * val (if kd = 1 then ckm else if kd = 3 then word 0
       else skm); 748,8,val (if kd = 1 then ckc else if kd = 3 then word 0 else
       scv)]) (if val av0 <= 33 then c2 else s2n_prch_splice_gcc13_O2 c2 0 3368
       [1116,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word_or htype2 (word
       16) else htype2); 1148,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word
       2 else sm); 3208,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then if eds =
       word 1 then word 4 else eds else eds)]) xa 0 xv (cr i)))) /\
     ~(sec = word 0) /\
     ~bit 5 fl8 /\
     704 <= val stackpointer /\
     val stackpointer + 64 <= 2 EXP 64 /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       704),704; conn,s2n_connection_size; sec,8; tlsb,libs2n_tls_size] /\
     a_count < 256 /\
     LENGTH a_ss <= 128 /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208)) [word
       pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el] /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) wins3 /\ (~(a_ch t = word 0) ==> ALL
       (nonoverlapping (word_add (a_ch t) (word 8),8)) wins3 /\ (~(a_hd t =
       word 0) ==> ALL (nonoverlapping (a_hd t,68)) wins3))) /\
     64 <= val stackpointer /\
     208 <= val stackpointer /\
     ~(config = word 0) /\
     ~(mode = word 1) /\
     ALL (nonoverlapping (stackpointer,64)) [word_sub stackpointer (word
       208),208; conn,s2n_connection_size; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word (pc +
       libs2n_data),libs2n_data_size; ea,el; config,s2n_config_size] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 64),128) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),128)) [word
       pc,libs2n_size; word (pc + got_tls_get_addr),8; word (pc +
       got_s2n_null_sig_scheme),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; tlsb,libs2n_tls_size; ea,el;
       conn,s2n_connection_size; config,s2n_config_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word (pc +
       got_tls_get_addr),8; word (pc + got_s2n_null_sig_scheme),8; word (pc +
       data_s_s2n_stack_traces_enabled),1] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,libs2n_size;
       word (pc + got_tls_get_addr),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; word_sub stackpointer (word 64),128;
       tlsb,libs2n_tls_size; ea,el] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + data_s2n_ecdsa_sha1) \/ x =
       word (pc + data_s2n_rsa_pkcs1_md5_sha1) \/ (exists i. i < a_count /\ x =
       a_sch i)) ==> nonoverlapping (word_sub stackpointer (word 64),128)
       (word_add x (word 20),4) /\ ALL (nonoverlapping (word_add x (word
       20),4)) [conn,s2n_connection_size; tlsb,libs2n_tls_size]) /\
     nonoverlapping (word_sub stackpointer (word 32),32) (word pc,libs2n_size)
       /\
     (~(conn = word 0) ==> nonoverlapping (conn,s2n_connection_size) (word_sub
       stackpointer (word 32),32)) /\
     ALL (nonoverlapping (stackpointer,64)) [word pc,libs2n_size; ea,el; word
       (pc + libs2n_data),libs2n_data_size] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,s2n_connection_size))
       (CONS (word pc,libs2n_size) wins3) /\ (~(sec = word 0) ==> ALL
       (nonoverlapping (sec,8)) wins3) /\ (~(config = word 0) ==> ALL
       (nonoverlapping (config,s2n_config_size)) wins3 /\ (~(override = word 0
       /\ cpolicy = word 0) ==> ALL (nonoverlapping (pol,72)) wins3 /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) wins3 /\ ALL
       (nonoverlapping (a_sarr,8 * a_count)) wins3 /\ (forall i. i < a_count /\
       ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) wins3 /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) wins3))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       wins4 /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping (pol,72)) wins4 /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) wins4 /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) wins4 /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==> ALL
       (nonoverlapping (a_sch i,56)) wins4 /\ ALL (nonoverlapping (word_add
       (a_curve i) (word 4),4)) wins4)))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) wins4 /\ (~(a_ch t = word 0) ==> ALL
       (nonoverlapping (word_add (a_ch t) (word 8),8)) wins4 /\ (~(a_hd t =
       word 0) ==> ALL (nonoverlapping (a_hd t,68)) wins4))) /\
     ALL (nonoverlapping (sec,8)) [config,s2n_config_size] /\
     (forall i. i < val ncs ==> ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       vact csv svv i) = word (pc + data_s2n_rsa))) /\
     (forall i. i < val ncs /\ ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
       vact csv svv i) = word 0) ==> contained (s2n_sca_kex_gcc13_O2
       (s2n_sca_effv_gcc13_O2 vact csv svv i),1) (word (pc +
       libs2n_data),libs2n_data_size)) /\
     (forall i. i < val ncs ==> val (s2n_sca_eff_gcc13_O2 vact cs csv i) + 104
       <= 2 EXP 64) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16)) [word
       pc,libs2n_size; word (pc + got_tls_get_addr),8; word (pc +
       got_memmove),8; word (pc + data_s_s2n_stack_traces_enabled),1;
       tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word (pc
       + got_tls_get_addr),8; word (pc + got_memmove),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(word_add stackpointer (word 40) = word 0) /\ ~(word_add ocs (word 24) =
       word 0) ==> nonoverlapping (word_add stackpointer (word 40),2) (word
       pc,libs2n_size) /\ nonoverlapping (word_add stackpointer (word 40),2)
       (ea,el) /\ nonoverlapping (word_add ocs (word 24),2) (word_sub
       stackpointer (word 16),16)) /\
     LENGTH la = 2 /\
     ~(word_add ocs (word 24) = word 0) /\
     ~(word_add stackpointer (word 40) = word 0) /\
     4880 <= val stackpointer /\
     nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer (word
       16),16) /\
     nonoverlapping (word_add stackpointer (word 40),2) (word_sub stackpointer
       (word 16),16) /\
     ALL (nonoverlapping (word_add stackpointer (word 40),2))
       [conn,s2n_connection_size; sec,8; word_add ocs (word 24),2; ea,el;
       tlsb,libs2n_tls_size; word (pc + libs2n_data),libs2n_data_size; word
       pc,libs2n_size] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       wins6 /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping (pol,72)) wins6 /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) wins6 /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) wins6 /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==> ALL
       (nonoverlapping (a_sch i,56)) wins6 /\ ALL (nonoverlapping (word_add
       (a_curve i) (word 4),4)) wins6)))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) wins6 /\ (~(a_ch t = word 0) ==> ALL
       (nonoverlapping (word_add (a_ch t) (word 8),8)) wins6 /\ (~(a_hd t =
       word 0) ==> ALL (nonoverlapping (a_hd t,68)) wins6))) /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word_sub stackpointer
       (word 16),16; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 16),16;
       tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word (pc + libs2n_data),libs2n_data_size)) wins6 /\
     (~(psk = word 0) ==> ALL (nonoverlapping (word_add psk (word 56),4))
       wins6) /\
     (~(wire = word 0) ==> ALL (nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2)) wins6) /\
     s2n_alpns_strlen_contract slf ea el ev /\
     s2n_bctl_tolower_loc_contract tlf ea el ev tl tt /\
     s2n_fcm_lookup_contract_gcc13_O2 pc 4096 tga mcf nwf dif mdf duf szf fnf
       xff fcf mds H ka kl mdr ko tlsb ea el ev /\
     s2n_map_gcc13_O2 H map ma ml mv mfound mdata mval /\
     (forall k. mfound k ==> LENGTH (mval k) = 32 /\ nonoverlapping (mdata
       k,32) (word_add conn (word 1440),64)) /\
     (exists i. i < 256 /\ EL i sn = word 0) /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 4880),4880) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4880)) [word
       pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size; word (pc +
       got_tls_get_addr),8; word (pc + got_memmove),8; word (pc +
       got_strlen),8; word (pc + got_ctype_tolower_loc),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; tlsb,libs2n_tls_size; ea,el; ma,ml;
       ka,kl; conn,s2n_connection_size; config,s2n_config_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size)) [word pc,libs2n_size; word (pc
       + libs2n_data),libs2n_data_size; word (pc + got_tls_get_addr),8; word
       (pc + got_memmove),8; word (pc + got_strlen),8; word (pc +
       got_ctype_tolower_loc),8; word (pc + data_s_s2n_stack_traces_enabled),1;
       ea,el; ma,ml; ka,kl; conn,s2n_connection_size; config,s2n_config_size]
       /\
     ALL (nonoverlapping (ka,kl)) [word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; word (pc + got_tls_get_addr),8; word (pc
       + got_memmove),8; word (pc + got_strlen),8; word (pc +
       got_ctype_tolower_loc),8; word (pc + data_s_s2n_stack_traces_enabled),1;
       ea,el; ma,ml; conn,s2n_connection_size; config,s2n_config_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word pc,libs2n_size; word
       (pc + libs2n_data),libs2n_data_size; word (pc + got_tls_get_addr),8;
       word (pc + got_memmove),8; word (pc + got_strlen),8; word (pc +
       got_ctype_tolower_loc),8; word (pc + data_s_s2n_stack_traces_enabled),1;
       ea,el; ma,ml] /\
     HD sn = word 0 /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       [word_sub stackpointer (word 4880),4880] /\ (~(override = word 0 /\
       cpolicy = word 0) ==> ALL (nonoverlapping (pol,72)) [word_sub
       stackpointer (word 4880),4880] /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) [word_sub stackpointer (word 4880),4880]
       /\ ALL (nonoverlapping (a_sarr,8 * a_count)) [word_sub stackpointer
       (word 4880),4880] /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==>
       ALL (nonoverlapping (a_sch i,56)) [word_sub stackpointer (word
       4880),4880] /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4))
       [word_sub stackpointer (word 4880),4880])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) [word_sub stackpointer (word
       4880),4880] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add
       (a_ch t) (word 8),8)) [word_sub stackpointer (word 4880),4880] /\
       (~(a_hd t = word 0) ==> ALL (nonoverlapping (a_hd t,68)) [word_sub
       stackpointer (word 4880),4880]))) /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 4880),4880] /\
     nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer (word
       4880),4880) /\
     (~(psk = word 0) ==> nonoverlapping (word_add psk (word 56),4) (word_sub
       stackpointer (word 4880),4880)) /\
     (~(wire = word 0) ==> nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2) (word_sub stackpointer (word 4880),4880)) /\
     nonoverlapping (word_add ocs (word 24),2) (tlsb,libs2n_tls_size) /\
     nonoverlapping (word_add ocs (word 24),2) (conn,s2n_connection_size) /\
     ~(override = word 0 /\ cpolicy = word 0) /\
     (33 < val av0 ==> s2n_sks_kind_gcc13_O2 ((sc = word 0 <=> skg = word 0) \/
       config = word 0 \/ override = word 0 /\ cpolicy = word 0) ckg ckm skg
       (~(gp = word 0) /\ s2n_sks_index_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv
       (val cnt) < val cnt) cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1
       d2 d3 idv (val cnt)) = kd) /\
     (33 < val av0 ==> s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3
       (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt)) = x2) /\
     (33 < val av0 ==> ~(gp = word 0) ==> ALL (nonoverlapping (gp,16)) wins1 /\
       ALL (nonoverlapping (ids,2 * val cnt)) wins1 /\ ALL (nonoverlapping
       (p0,2)) wins1 /\ ALL (nonoverlapping (p1,2)) wins1 /\ ALL
       (nonoverlapping (p2,2)) wins1 /\ ALL (nonoverlapping (p3,2)) wins1 /\
       ALL (nonoverlapping (cc,2)) wins1) /\
     s2n_elp_conn_gcc13_O2 true iana resp minv wo wl cw' mw' ccx
       (s2n_elp_bytes_gcc13_O2 ccx 2808 704) n = ccp /\
     (LENGTH sn = 256 /\ num_of_bytelist sn = s2n_elp_bytes_gcc13_O2 ccp 2128
       256) /\
     word (s2n_elp_bytes_gcc13_O2 ccp 0 4) = flg /\
     word (s2n_elp_bytes_gcc13_O2 ccp 1504 1) = fex /\
     word (s2n_elp_bytes_gcc13_O2 ccp 1505 1) = fwc /\
     word (s2n_elp_bytes_gcc13_O2 ccp 8 8) = config /\
     word (s2n_elp_bytes_gcc13_O2 ccp 176 8) = sec /\
     word (s2n_elp_bytes_gcc13_O2 ccp 3586 1) = fl8 /\
     word (s2n_elp_bytes_gcc13_O2 ccp 3512 8) = wire /\
     word (s2n_elp_bytes_gcc13_O2 ccp 3520 4) = csz /\
     word (s2n_elp_bytes_gcc13_O2 ccp 161 1) = cv1 /\
     word (s2n_elp_bytes_gcc13_O2 ccp 162 1) = sv1 /\
     word (s2n_elp_bytes_gcc13_O2 ccp 2056 1) = rf /\
     word (s2n_elp_bytes_gcc13_O2 ccp 16 8) = override /\
     word (s2n_elp_bytes_gcc13_O2 ccp 1592 8) = psk /\
     s2n_elp_bytes_gcc13_O2 ccp 912 3368 = c2 /\
     (forall t. t < 3 ==> word (s2n_elp_bytes_gcc13_O2 ccp (1440 + 8 * t) 8) =
       fem t) /\
     (forall t. t < 3 ==> word (s2n_elp_bytes_gcc13_O2 ccp (1472 + 8 * t) 8) =
       fwm t) /\
     word (s2n_elp_bytes_gcc13_O2 ccp 92 4) = mode /\
     word (s2n_elp_bytes_gcc13_O2 ccp 2028 4) = htype2 /\
     word (s2n_elp_bytes_gcc13_O2 ccp 2032 4) = mn /\
     word (s2n_elp_bytes_gcc13_O2 ccp 1416 8) = a_cur /\
     word (s2n_elp_bytes_gcc13_O2 ccp 1152 4) = a_ptype /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 ccp (1440 + 8 * t) 8) =
       fem t) /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 ccp (1472 + 8 * t) 8) =
       fwm t) /\
     word (s2n_elp_bytes_gcc13_O2 ccp 163 1) = av0 /\
     s2n_elp_bytes_gcc13_O2 ccp 4 900 = c1 /\
     word (s2n_elp_bytes_gcc13_O2 ccp 2060 4) = sm /\
     word (s2n_elp_bytes_gcc13_O2 ccp 4120 4) = eds /\
     word (s2n_elp_bytes_gcc13_O2 ccp 600 8) = sc /\
     word (s2n_elp_bytes_gcc13_O2 ccp 664 8) = skg /\
     word (s2n_elp_bytes_gcc13_O2 ccp 672 8) = skm /\
     word (s2n_elp_bytes_gcc13_O2 ccp 752 8) = scv /\
     word (s2n_elp_bytes_gcc13_O2 ccp 648 8) = cc /\
     word (s2n_elp_bytes_gcc13_O2 ccp 768 8) = ckg /\
     word (s2n_elp_bytes_gcc13_O2 ccp 776 8) = ckm /\
     word (s2n_elp_bytes_gcc13_O2 ccp 856 8) = ckc /\
     word (s2n_elp_bytes_gcc13_O2 ccp 616 8) = p0 /\
     word (s2n_elp_bytes_gcc13_O2 ccp (616 + 8) 8) = p1 /\
     word (s2n_elp_bytes_gcc13_O2 ccp (616 + 16) 8) = p2 /\
     word (s2n_elp_bytes_gcc13_O2 ccp (616 + 24) 8) = p3 /\
     s2n_elp_bytes_gcc13_O2 ccp 1412 1 = LENGTH a_ss /\
     (forall i. i < LENGTH a_ss ==> word (s2n_elp_bytes_gcc13_O2 ccp (1156 + 2
       * i) 2) = EL i a_ss) /\
     ~(word_add stackpointer (word 56) = word 0) /\
     ALL (nonoverlapping (word_add stackpointer (word 56),8)) [word
       pc,libs2n_size; word (pc + got_tls_get_addr),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; word_sub stackpointer (word 16),16;
       tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size;
       config,s2n_config_size] /\
     (~(override = word 0 /\ cpolicy = word 0) ==> nonoverlapping (word_add
       stackpointer (word 56),8) (pol,72)) /\
     (~(eccp = word 0) ==> contained (eccp,16) (word (pc +
       libs2n_data),libs2n_data_size) /\ contained (ecurves,8 * val ecnt) (word
       (pc + libs2n_data),libs2n_data_size) /\ (forall i. i < val ecnt ==>
       contained (ecv i,2) (word (pc + libs2n_data),libs2n_data_size))) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944)) [word 0,1;
       word pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) [word pc,libs2n_size; word
       (pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el;
       word_sub stackpointer (word 4880),4944] /\
     (~(word_add conn (word 2808) = word 0) ==> ALL (nonoverlapping (word_add
       conn (word 2808),704)) [word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size; ea,el; word_sub
       stackpointer (word 4880),4944] /\ ALL (nonoverlapping (arr,8 * n))
       [tlsb,libs2n_tls_size; conn,s2n_connection_size; word_add conn (word
       2808),704; word_sub stackpointer (word 4880),4944] /\ (forall j. j < n
       ==> ALL (nonoverlapping (tys j,40)) [tlsb,libs2n_tls_size;
       conn,s2n_connection_size; word_add conn (word 2808),704; word_sub
       stackpointer (word 4880),4944] /\ (MEM (iana j)
       s2n_supported_extensions_gcc13_O2 ==> ALL (nonoverlapping
       (s2n_elp_pdata_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
       (s2n_extension_id_gcc13_O2 (iana j)),val (s2n_elp_psize_gcc13_O2
       (s2n_elp_bytes_gcc13_O2 ccx 2808 704) (s2n_extension_id_gcc13_O2 (iana
       j))))) [word pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size; word_add conn
       (word 2808),704; word_sub stackpointer (word 4880),4944]))) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944)) [word 0,1;
       word pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el; xa,0] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,s2n_connection_size))
       [tlsb,libs2n_tls_size; word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; ea,el; xa,0; word_sub stackpointer (word
       4880),4944]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping (sec,8))
       [tlsb,libs2n_tls_size; word pc,libs2n_size; word (pc +
       libs2n_data),libs2n_data_size; ea,el; xa,0; conn,s2n_connection_size;
       word_sub stackpointer (word 4880),4944]) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ALL (nonoverlapping
       (config,s2n_config_size)) wins2) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(wire = word 0) ==> ALL
       (nonoverlapping (wire,(val ((word_subword csz (1,16):int16)) + 1) * 2))
       wins5) /\
     (~(conn = word 0) /\ ~(sec = word 0) /\ ~(psk = word 0) ==> ALL
       (nonoverlapping (word_add psk (word 56),4)) wins5) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944))
       [conn,s2n_connection_size; sec,8; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944)) [word
       pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size;
       tlsb,libs2n_tls_size; ea,el] /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) wins7 /\ (~(a_ch t = word 0) ==> ALL
       (nonoverlapping (word_add (a_ch t) (word 8),8)) wins7 /\ (~(a_hd t =
       word 0) ==> ALL (nonoverlapping (a_hd t,68)) wins7))) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944))
       [conn,s2n_connection_size; tlsb,libs2n_tls_size] /\
     nonoverlapping (word 0,1) (word_sub stackpointer (word 4880),4944) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944)) [word
       pc,libs2n_size; word (pc + got_tls_get_addr),8; word (pc +
       got_s2n_null_sig_scheme),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; tlsb,libs2n_tls_size; ea,el;
       conn,s2n_connection_size; config,s2n_config_size] /\
     ALL (nonoverlapping (word_add conn (word 1432),8)) [word pc,libs2n_size;
       word (pc + got_tls_get_addr),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; tlsb,libs2n_tls_size; ea,el;
       word_sub stackpointer (word 4880),4944] /\
     (forall x. ~(x = word 0) /\ (x = word (pc + data_s2n_ecdsa_sha1) \/ x =
       word (pc + data_s2n_rsa_pkcs1_md5_sha1) \/ (exists i. i < a_count /\ x =
       a_sch i)) ==> nonoverlapping (word_sub stackpointer (word 4880),4944)
       (word_add x (word 20),4)) /\
     nonoverlapping (word_sub stackpointer (word 4880),4944) (word
       pc,libs2n_size) /\
     (~(conn = word 0) ==> nonoverlapping (conn,s2n_connection_size) (word_sub
       stackpointer (word 4880),4944)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944)) [word
       pc,libs2n_size; ea,el; word (pc + libs2n_data),libs2n_data_size] /\
     (~(conn = word 0) ==> ALL (nonoverlapping (conn,s2n_connection_size))
       (CONS (word pc,libs2n_size) wins7) /\ (~(sec = word 0) ==> ALL
       (nonoverlapping (sec,8)) wins7) /\ (~(config = word 0) ==> ALL
       (nonoverlapping (config,s2n_config_size)) wins7 /\ (~(override = word 0
       /\ cpolicy = word 0) ==> ALL (nonoverlapping (pol,72)) wins7 /\
       (~(a_prefs = word 0) ==> ALL (nonoverlapping (a_prefs,16)) wins7 /\ ALL
       (nonoverlapping (a_sarr,8 * a_count)) wins7 /\ (forall i. i < a_count /\
       ~(a_sch i = word 0) ==> ALL (nonoverlapping (a_sch i,56)) wins7 /\ ALL
       (nonoverlapping (word_add (a_curve i) (word 4),4)) wins7))))) /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       wins5 /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping (pol,72)) wins5 /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) wins5 /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) wins5 /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==> ALL
       (nonoverlapping (a_sch i,56)) wins5 /\ ALL (nonoverlapping (word_add
       (a_curve i) (word 4),4)) wins5)))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) wins5 /\ (~(a_ch t = word 0) ==> ALL
       (nonoverlapping (word_add (a_ch t) (word 8),8)) wins5 /\ (~(a_hd t =
       word 0) ==> ALL (nonoverlapping (a_hd t,68)) wins5))) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944)) [word
       pc,libs2n_size; word (pc + got_tls_get_addr),8; word (pc +
       got_memmove),8; word (pc + data_s_s2n_stack_traces_enabled),1;
       tlsb,libs2n_tls_size; ea,el] /\
     (~(word_add stackpointer (word 40) = word 0) /\ ~(word_add ocs (word 24) =
       word 0) ==> nonoverlapping (word_sub stackpointer (word 4880),4944)
       (word pc,libs2n_size) /\ nonoverlapping (word_sub stackpointer (word
       4880),4944) (ea,el) /\ nonoverlapping (word_add ocs (word 24),2)
       (word_sub stackpointer (word 4880),4944)) /\
     nonoverlapping (word_add ocs (word 24),2) (word_sub stackpointer (word
       4880),4944) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944))
       [conn,s2n_connection_size; sec,8; word_add ocs (word 24),2; ea,el;
       tlsb,libs2n_tls_size; word (pc + libs2n_data),libs2n_data_size; word
       pc,libs2n_size] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       wins7 /\ (~(override = word 0 /\ cpolicy = word 0) ==> ALL
       (nonoverlapping (pol,72)) wins7 /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) wins7 /\ ALL (nonoverlapping (a_sarr,8 *
       a_count)) wins7 /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==> ALL
       (nonoverlapping (a_sch i,56)) wins7 /\ ALL (nonoverlapping (word_add
       (a_curve i) (word 4),4)) wins7)))) /\
     ALL (nonoverlapping (conn,s2n_connection_size)) wins7 /\
     ALL (nonoverlapping (sec,8)) wins7 /\
     ALL (nonoverlapping (word (pc + libs2n_data),libs2n_data_size)) wins7 /\
     (~(psk = word 0) ==> ALL (nonoverlapping (word_add psk (word 56),4))
       wins7) /\
     (~(wire = word 0) ==> ALL (nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2)) wins7) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4880),4944)) [word
       pc,libs2n_size; word (pc + libs2n_data),libs2n_data_size; word (pc +
       got_tls_get_addr),8; word (pc + got_memmove),8; word (pc +
       got_strlen),8; word (pc + got_ctype_tolower_loc),8; word (pc +
       data_s_s2n_stack_traces_enabled),1; tlsb,libs2n_tls_size; ea,el; ma,ml;
       ka,kl; conn,s2n_connection_size; config,s2n_config_size] /\
     (~(config = word 0) ==> ALL (nonoverlapping (config,s2n_config_size))
       [word_sub stackpointer (word 4880),4944] /\ (~(override = word 0 /\
       cpolicy = word 0) ==> ALL (nonoverlapping (pol,72)) [word_sub
       stackpointer (word 4880),4944] /\ (~(a_prefs = word 0) ==> ALL
       (nonoverlapping (a_prefs,16)) [word_sub stackpointer (word 4880),4944]
       /\ ALL (nonoverlapping (a_sarr,8 * a_count)) [word_sub stackpointer
       (word 4880),4944] /\ (forall i. i < a_count /\ ~(a_sch i = word 0) ==>
       ALL (nonoverlapping (a_sch i,56)) [word_sub stackpointer (word
       4880),4944] /\ ALL (nonoverlapping (word_add (a_curve i) (word 4),4))
       [word_sub stackpointer (word 4880),4944])))) /\
     (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t)
       (dc t) = word 0) ==> ALL (nonoverlapping (s2n_compatible_cert_gcc13_O2
       fex fwc (fem t) (fwm t) (dc t),16)) [word_sub stackpointer (word
       4880),4944] /\ (~(a_ch t = word 0) ==> ALL (nonoverlapping (word_add
       (a_ch t) (word 8),8)) [word_sub stackpointer (word 4880),4944] /\
       (~(a_hd t = word 0) ==> ALL (nonoverlapping (a_hd t,68)) [word_sub
       stackpointer (word 4880),4944]))) /\
     ALL (nonoverlapping (sec,8)) [word_sub stackpointer (word 4880),4944] /\
     (~(psk = word 0) ==> nonoverlapping (word_add psk (word 56),4) (word_sub
       stackpointer (word 4880),4944)) /\
     (~(wire = word 0) ==> nonoverlapping (wire,(val ((word_subword csz
       (1,16):int16)) + 1) * 2) (word_sub stackpointer (word 4880),4944)) /\
     (33 < val av0 ==> ~(gp = word 0) ==> ALL (nonoverlapping (gp,16)) wins2 /\
       ALL (nonoverlapping (ids,2 * val cnt)) wins2 /\ ALL (nonoverlapping
       (p0,2)) wins2 /\ ALL (nonoverlapping (p1,2)) wins2 /\ ALL
       (nonoverlapping (p2,2)) wins2 /\ ALL (nonoverlapping (p3,2)) wins2 /\
       ALL (nonoverlapping (cc,2)) wins2) /\
     ~(ocs = word 0) /\
     ver ntab = word 0 /\
     (forall i. i < ntab ==> ~(ver i = word 0)) /\
     ntab <= 216 /\
     ~(pol = word 0) /\
     ~(word_add stackpointer (word 48) = word 0) /\
     cci = (if s2n_sps_supports_tls13_gcc13_O2 pol ntab ptab ftab cp ncs mrv
       then c0 else s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,(if val sv0 <= 33
       then val sv0 else 33) + 256 * (if val sv0 <= 33 then val sv0 else 33)])
     ==> ensures arm
          (\s.
               aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word (pc + s2n_process_client_hello) /\
               read SP s = word_add stackpointer (word 64) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\
               read X19 s = x19_init /\
               read X20 s = x20_init /\
               read X29 s = x29_init /\
               read (memory :> bytes (conn,s2n_connection_size)) s = c0 /\
               (read (memory :> bytes64 (word (pc + data_extension_lists))) s =
                 arr /\ read (memory :> bytes8 (word (pc + 1048896))) s = word
                 n) /\
               (forall j. j < n ==> read (memory :> bytes64 (word_add arr (word
                 (8 * j)))) s = tys j /\ read (memory :> bytes16 (tys j)) s =
                 iana j /\ read (memory :> bytes8 (word_add (tys j) (word 2)))
                 s = resp j /\ read (memory :> bytes16 (word_add (tys j) (word
                 4))) s = minv j /\ read (memory :> bytes64 (word_add (tys j)
                 (word 16))) s = recvf j /\ read (memory :> bytes64 (word_add
                 (tys j) (word 32))) s = mfn j /\ (MEM (iana j)
                 s2n_supported_extensions_gcc13_O2 ==> read (memory :> bytelist
                 (s2n_elp_pdata_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
                 (s2n_extension_id_gcc13_O2 (iana j)),val
                 (s2n_elp_psize_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
                 (s2n_extension_id_gcc13_O2 (iana j))))) s = ed j)) /\
               (forall i. i < 60 ==> read (memory :> bytes8 (word (pc +
                 data_s2n_extension_ianas_to_ids + i))) s = word
                 (s2n_extension_id_gcc13_O2 (word i))) /\
               read (memory :> bytes64 (word (pc + got_tls_get_addr))) s = tga
                 /\
               read (memory :> bytes64 (word (pc + got_memmove))) s = mmf /\
               read (memory :> bytes64 (word (pc + got_memset))) s = msf /\
               read (memory :> bytes8 (word (pc +
                 data_s_s2n_stack_traces_enabled))) s = word 0 /\
               read (memory :> bytes (ea,el)) s = ev /\
               read (memory :> bytes8 pol) s = minb /\
               read (memory :> bytes64 (word_add config (word 16))) s = map /\
               read (memory :> bytes (ma,ml)) s = mv /\
               read (memory :> bytes64 (word (pc + got_strlen))) s = slf /\
               read (memory :> bytes64 (word (pc + got_ctype_tolower_loc))) s =
                 tlf /\
               read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 8))) s =
                 word (pc + s2n_evp_hash_init) /\
               read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 16))) s
                 = word (pc + s2n_evp_hash_update) /\
               read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 24))) s
                 = word (pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 48))) s
                 = word (pc + s2n_evp_hash_free) /\
               read (memory :> bytes (word (pc + data_s2n_evp_mds),72)) s =
                 s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64 (word (pc + got_memcmp))) s = mcf /\
               read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_new))) s =
                 nwf /\
               read (memory :> bytes64 (word (pc + got_EVP_DigestInit_ex))) s =
                 dif /\
               read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_md))) s = mdf
                 /\
               read (memory :> bytes64 (word (pc + got_EVP_DigestUpdate))) s =
                 duf /\
               read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_size))) s =
                 szf /\
               read (memory :> bytes64 (word (pc + got_EVP_DigestFinal_ex))) s
                 = fnf /\
               read (memory :> bytes64 (word (pc + got_EVP_DigestFinalXOF))) s
                 = xff /\
               read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_free))) s =
                 fcf /\
               read (memory :> bytes (ka,kl)) s = m /\
               read (memory :> bytes64 sec) s = ocs /\
               read (memory :> bytelist (word_add ocs (word 24),2)) s = la /\
               read (memory :> bytes64 (word (pc + got_s2n_chacha20_poly1305)))
                 s = word (pc + data_s2n_chacha20_poly1305) /\
               read (memory :> bytes64 (word_add config (word 96))) s = cpolicy
                 /\
               s2n_sca_wire_gcc13_O2 wire (word_zx ((word_subword csz
                 (1,16):int16))) (word 2) e s /\
               (~(wire = word 0) ==> read (memory :> bytelist (wire,2)) s =
                 tls_u16 v) /\
               read (memory :> bytes64 (word_add pol (word 8))) s = cp /\
               read (memory :> bytes16 cp) s = ncs /\
               read (memory :> bytes64 (word_add cp (word 8))) s = suites /\
               read (memory :> bytes8 (word_add cp (word 16))) s = boost /\
               (~(psk = word 0) ==> read (memory :> bytes32 (word_add psk (word
                 56))) s = hm) /\
               read (memory :> bytes (xa,0)) s = xv /\
               (forall t. t < 3 ==> read (memory :> bytes64 (word_add config
                 (word (24 + 8 * t)))) s = dc t) /\
               s2n_sca_data_gcc13_O2 pc (val ncs) suites vact cs csv svv fs fc
                 ciph rafn cifn s /\
               read (memory :> bytes8 config) s = fflags /\
               (forall t. t < 4 ==> read (memory :> bytes64 (word_add config
                 (word (24 + 8 * t)))) s = dc t) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> read (memory :>
                 bytes64 (word_add pol (word 24))) s = a_prefs) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> read (memory :> bytes8 a_prefs) s = word a_count) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> read (memory :> bytes64 (word_add a_prefs (word 8))) s
                 = a_sarr) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> read (memory :> bytes64
                 (word_add a_sarr (word (8 * i)))) s = a_sch i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes16 (a_sch i)) s = a_iana i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes32 (word_add (a_sch i) (word 16))) s = a_hash
                 i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes32 (word_add (a_sch i) (word 20))) s = a_alg
                 i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes8 (word_add (a_sch i) (word 24))) s = a_minv
                 i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes8 (word_add (a_sch i) (word 25))) s = a_maxv
                 i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes16 (word_add (a_sch i) (word 26))) s = a_lnid
                 i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes64 (word_add (a_sch i) (word 32))) s = a_curve
                 i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
                 0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
                 (memory :> bytes32 (word_add (a_curve i) (word 4))) s = a_cnid
                 i)) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t) = word 0) ==> read (memory :> bytes64
                 (s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t)))
                 s = a_ch t) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t) = word 0) ==> read (memory :> bytes64
                 (word_add (s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm
                 t) (dc t)) (word 8))) s = a_pk t) /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t) = word 0) ==> ~(a_ch t = word 0) ==> read
                 (memory :> bytes64 (word_add (a_ch t) (word 8))) s = a_hd t)
                 /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t) = word 0) ==> ~(a_ch t = word 0) ==> ~(a_hd
                 t = word 0) ==> read (memory :> bytes32 (a_hd t)) s = a_hpt t)
                 /\
               (forall t. t < 4 /\ ~(s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t) = word 0) ==> ~(a_ch t = word 0) ==> ~(a_hd
                 t = word 0) ==> read (memory :> bytes32 (word_add (a_hd t)
                 (word 64))) s = a_hnid t) /\
               read (memory :> bytes64 (word (pc + got_s2n_rsa))) s = word (pc
                 + data_s2n_rsa) /\
               read (memory :> bytes64 (word (pc + got_s2n_null_sig_scheme))) s
                 = word (pc + data_s2n_null_sig_scheme) /\
               read (memory :> bytes64 (word (pc +
                 got_s2n_rsa_pkcs1_md5_sha1))) s = word (pc +
                 data_s2n_rsa_pkcs1_md5_sha1) /\
               read (memory :> bytes64 (word (pc + got_s2n_ecdsa_sha1))) s =
                 word (pc + data_s2n_ecdsa_sha1) /\
               read (memory :> bytes64 (word (pc + got_s2n_rsa_pkcs1_sha1))) s
                 = word (pc + data_s2n_rsa_pkcs1_sha1) /\
               (forall j. j < val ncs ==> read (memory :> bytes
                 (s2n_sca_eff_gcc13_O2 vact cs csv j,104)) s =
                 s2n_sca_effv_gcc13_O2 vact csv svv j) /\
               (forall j. j < val ncs /\ ~(s2n_sca_kex_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 vact csv svv j) = word 0) ==> read
                 (memory :> bytes8 (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
                 vact csv svv j))) s = eph j) /\
               (33 < val av0 ==> read (memory :> bytes64 (word_add pol (word
                 48))) s = gp) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes8 gp)
                 s = cnt) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes64
                 (word_add gp (word 8))) s = ids) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes
                 (ids,2 * val cnt)) s = idv) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes16 p0)
                 s = d0) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes16 p1)
                 s = d1) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes16 p2)
                 s = d2) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes16 p3)
                 s = d3) /\
               (33 < val av0 ==> ~(gp = word 0) ==> read (memory :> bytes16 cc)
                 s = cid) /\
               (~(eccp = word 0) ==> read (memory :> bytes8 eccp) s = ecnt /\
                 read (memory :> bytes64 (word_add eccp (word 8))) s = ecurves
                 /\ (forall i. i < val ecnt ==> read (memory :> bytes64
                 (word_add ecurves (word (8 * i)))) s = ecv i /\ read (memory
                 :> bytes16 (ecv i)) s = eids i)) /\
               read (memory :> bytes64 (word (pc +
                 got_s2n_ecc_curve_secp256r1))) s = word (pc +
                 data_s2n_ecc_curve_secp256r1) /\
               read (memory :> bytes64 (word_add pol (word 40))) s = eccp /\
               (forall i. i <= ntab ==> read (memory :> bytes64 (word (pc +
                 data_security_policy_selection + 24 * i))) s = ver i) /\
               (forall i. i < ntab ==> read (memory :> bytes64 (word (pc +
                 data_security_policy_selection + 24 * i + 8))) s = ptab i /\
                 read (memory :> bytes8 (word (pc +
                 data_security_policy_selection + 24 * i + 16))) s = ftab i) /\
               (forall j. j < val ncs ==> read (memory :> bytes64 (word_add
                 suites (word (8 * j)))) s = cs j /\ read (memory :> bytes8
                 (word_add (cs j) (word 100))) s = mrv j) /\
               read (memory :> bytes64 (word_add conn (word 8))) s = config /\
               read (memory :> bytes64 (word_add conn (word 16))) s = override
                 /\
               read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
               read (memory :> bytes8 (word_add conn (word 162))) s = sv0)
          (\s.
               if eccp = word 0 then read PC s = returnaddress /\ read SP s =
                 word_add stackpointer (word 64) /\ read X30 s = returnaddress
                 /\ read X19 s = x19_init /\ read X20 s = x20_init /\ read X29
                 s = x29_init /\ read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_NULL else if s2n_elp_error_gcc13_O2 true iana resp
                 minv recvf mfn wo wl eb cw' eerr mb mw' merr ccx
                 (s2n_elp_bytes_gcc13_O2 ccx 2808 704) n = NONE then if val av0
                 <= 33 then if val cv1 < val minb then read PC s =
                 returnaddress /\ read SP s = word_add stackpointer (word 64)
                 /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
                 X20 s = x20_init /\ read X29 s = x29_init /\ read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 tls_s2n_errno))) s = word S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED
                 else if s2n_prch_quic_gcc13_O2 flg config fflags /\ val vmin
                 <= 33 then read PC s = returnaddress /\ read SP s = word_add
                 stackpointer (word 64) /\ read X30 s = returnaddress /\ read
                 X19 s = x19_init /\ read X20 s = x20_init /\ read X29 s =
                 x29_init /\ read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED else (read PC s =
                 returnaddress /\ read SP s = word_add stackpointer (word 64)
                 /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
                 X20 s = x20_init /\ read X29 s = x29_init) /\
                 s2n_prch_pieces_gcc13_O2 conn (s2n_prch_splice_gcc13_O2 c1 0
                 900 [159,1,val vmin]) c2 s /\ (if val cv1 <
                 val sv1 /\ s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 22016) then read X0 s = word 4294967295
                 /\ read (memory :> bytes32 (word_add tlsb (word
                 tls_s2n_errno))) s = word S2N_ERR_FALLBACK_DETECTED else if
                 s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 255) /\ bit 3 rf then read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 tls_s2n_errno))) s = word S2N_ERR_BAD_MESSAGE else if FST
                 res_v = 1 then read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_NULL else if FST res_v = 2 then read X0 s = word
                 4294967295 else if FST res_v = 0 then exists j. j < val ncs /\
                 SND res_v = s2n_sca_eff_gcc13_O2 vmin cs csv j /\ read (memory
                 :> bytes64 sec) s = SND res_v /\ read (memory :> bytes32 conn)
                 s = flg1 /\ (if (33 < val
                 (s2n_connection_protocol_version_gcc13_O2 vmin mode cv1 sv1)
                 /\ bit 4 htype2) /\ (0 < val mn /\ val mn < 2 EXP 31) /\ ~(la
                 = tls_u16 (s2n_sca_iana_gcc13_O2 (s2n_sca_effv_gcc13_O2 vmin
                 csv svv j))) then read X0 s = word 4294967295 /\ read (memory
                 :> bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_BAD_MESSAGE else if ~(psk = word 0) then read X0 s =
                 word 0 else if ~(s2n_prch_sa_err_gcc13_O2 pc vmin mode a_ptype
                 config override cpolicy a_prefs a_count a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 vmin (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 vmin csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 vmin csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch i)
                 (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i) (a_cnid
                 i)) a_ss = NONE) then read X0 s = word 4294967295 /\ read
                 (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
                 word (s2n_prch_code_gcc13_O2 (s2n_prch_sa_err_gcc13_O2 pc vmin
                 mode a_ptype config override cpolicy a_prefs a_count a_iana
                 (\i. s2n_sig_scheme_ok_gcc13_O2 vmin (bit 2 ((word_subword
                 flg1 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode
                 (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 vmin csv
                 svv j) 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
                 vmin csv svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex
                 fwc (fem t) (fwm t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch
                 i) (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i)
                 (a_cnid i)) a_ss)) else s2n_prch_sa_stored_gcc13_O2 pc vmin
                 (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 vmin csv
                 svv j) 40 4)) mode a_ptype a_count a_sch a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 vmin (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 vmin csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 vmin csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch i)
                 (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i) (a_cnid
                 i)) a_ss (read (memory :> bytes64 (word_add conn (word 1416)))
                 s) /\ s2n_prch_sc_post_gcc13_O2 pc conn (read (memory :>
                 bytes64 (word_add conn (word 1416))) s) (read (memory :>
                 bytes32 (word_add (read (memory :> bytes64 (word_add conn
                 (word 1416))) s) (word 20))) s) fex fwc fem fwm dc tlsb s)
                 else read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_CIPHER_NOT_SUPPORTED) else if s2n_prch_sel_ok_gcc13_O2
                 sc skg kd sm then if val cv1 < val minb then read PC s =
                 returnaddress /\ read SP s = word_add stackpointer (word 64)
                 /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
                 X20 s = x20_init /\ read X29 s = x29_init /\ read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 tls_s2n_errno))) s = word S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED
                 else if s2n_prch_quic_gcc13_O2 flg config fflags /\ val av0 <=
                 33 then read PC s = returnaddress /\ read SP s = word_add
                 stackpointer (word 64) /\ read X30 s = returnaddress /\ read
                 X19 s = x19_init /\ read X20 s = x20_init /\ read X29 s =
                 x29_init /\ read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED else (read PC s =
                 returnaddress /\ read SP s = word_add stackpointer (word 64)
                 /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
                 X20 s = x20_init /\ read X29 s = x29_init) /\
                 s2n_prch_pieces_gcc13_O2 conn (s2n_prch_splice_gcc13_O2 c1 0
                 900 [596,8,val (if kd = 1 \/ kd = 2 then word 0 else if kd = 3
                 then cc else if kd = 4 then x2 else sc); 660,16,val (if kd = 1
                 then ckg else if kd = 3 \/ kd = 4 then word 0 else skg) + 2
                 EXP 64 * val (if kd = 1 then ckm else if kd = 3 then word 0
                 else skm); 748,8,val (if kd = 1 then ckc else if kd = 3 then
                 word 0 else scv)]) (s2n_prch_splice_gcc13_O2 c2 0 3368
                 [1116,4,val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word_or
                 htype2 (word 16) else htype2); 1148,4,val (if ~(kd = 0 \/ kd
                 = 1 \/ kd = 3) then word 2 else sm); 3208,4,val (if ~(kd = 0
                 \/ kd = 1 \/ kd = 3) then if eds = word 1 then word 4 else
                 eds else eds)]) s /\ (if val cv1 <
                 val sv1 /\ s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 22016) then read X0 s = word 4294967295
                 /\ read (memory :> bytes32 (word_add tlsb (word
                 tls_s2n_errno))) s = word S2N_ERR_FALLBACK_DETECTED else if
                 s2n_sca_listed_gcc13_O2 e (val ((word_subword csz
                 (1,16):int16))) (word 255) /\ bit 3 rf then read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 tls_s2n_errno))) s = word S2N_ERR_BAD_MESSAGE else if FST
                 res_a = 1 then read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_NULL else if FST res_a = 2 then read X0 s = word
                 4294967295 else if FST res_a = 0 then exists j. j < val ncs /\
                 SND res_a = s2n_sca_eff_gcc13_O2 av0 cs csv j /\ read (memory
                 :> bytes64 sec) s = SND res_a /\ read (memory :> bytes32 conn)
                 s = flg1 /\ (if (33 < val
                 (s2n_connection_protocol_version_gcc13_O2 av0 mode cv1 sv1) /\
                 bit 4 (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word_or htype2
                 (word 16) else htype2)) /\ (0 < val mn /\ val mn < 2 EXP 31)
                 /\ ~(la = tls_u16 (s2n_sca_iana_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 av0 csv svv j))) then read X0 s = word
                 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
                 tls_s2n_errno))) s = word S2N_ERR_BAD_MESSAGE else if ~(psk =
                 word 0) then read X0 s = word 0 else if
                 ~(s2n_prch_sa_err_gcc13_O2 pc av0 mode a_ptype config override
                 cpolicy a_prefs a_count a_iana (\i. s2n_sig_scheme_ok_gcc13_O2
                 av0 (bit 2 ((word_subword flg1 (0,8):byte)) \/ ~(config = word
                 0) /\ bit 1 fflags) mode (word (s2n_sca_field_gcc13_O2
                 (s2n_sca_effv_gcc13_O2 av0 csv svv j) 40 4))
                 (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j))
                 (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm
                 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch i) (a_minv i)
                 (a_maxv i) (a_hash i) (a_alg i) (a_lnid i) (a_cnid i)) a_ss =
                 NONE) then read X0 s = word 4294967295 /\ read (memory :>
                 bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
                 (s2n_prch_code_gcc13_O2 (s2n_prch_sa_err_gcc13_O2 pc av0 mode
                 a_ptype config override cpolicy a_prefs a_count a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch i)
                 (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i) (a_cnid
                 i)) a_ss)) else s2n_prch_sa_stored_gcc13_O2 pc av0 (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) mode a_ptype a_count a_sch a_iana (\i.
                 s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1
                 (0,8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
                 (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)
                 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv
                 svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex fwc (fem
                 t) (fwm t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch i)
                 (a_minv i) (a_maxv i) (a_hash i) (a_alg i) (a_lnid i) (a_cnid
                 i)) a_ss (read (memory :> bytes64 (word_add conn (word 1416)))
                 s) /\ s2n_prch_sc_post_gcc13_O2 pc conn (read (memory :>
                 bytes64 (word_add conn (word 1416))) s) (read (memory :>
                 bytes32 (word_add (read (memory :> bytes64 (word_add conn
                 (word 1416))) s) (word 20))) s) fex fwc fem fwm dc tlsb s)
                 else read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word tls_s2n_errno))) s = word
                 S2N_ERR_CIPHER_NOT_SUPPORTED) else read PC s = returnaddress
                 /\ read SP s = word_add stackpointer (word 64) /\ read X30 s =
                 returnaddress /\ read X19 s = x19_init /\ read X20 s =
                 x20_init /\ read X29 s = x29_init /\ read X0 s = word
                 4294967295 /\ (if sc = word 0 <=> skg = word 0 then read
                 (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
                 word S2N_ERR_INVALID_SUPPORTED_GROUP_STATE else if kd = 0 then
                 read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno)))
                 s = word S2N_ERR_NULL else read (memory :> bytes32 (word_add
                 tlsb (word tls_s2n_errno))) s = word S2N_ERR_SAFETY) else read
                 PC s = returnaddress /\ read SP s = word_add stackpointer
                 (word 64) /\ read X30 s = returnaddress /\ read X19 s =
                 x19_init /\ read X20 s = x20_init /\ read X29 s = x29_init /\
                 read X0 s = word 4294967295 /\ read (memory :> bytes32
                 (word_add tlsb (word tls_s2n_errno))) s = word
                 (s2n_elp_code_gcc13_O2 (s2n_elp_error_gcc13_O2 true iana resp
                 minv recvf mfn wo wl eb cw' eerr mb mw' merr ccx
                 (s2n_elp_bytes_gcc13_O2 ccx 2808 704) n)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
          MAYCHANGE [X18; X19; X20; X29; X30; SP] ,,
          MAYCHANGE
          [memory :> bytes (word_sub stackpointer (word 4880),4880);
           memory :> bytes (stackpointer,64);
           memory :> bytes (conn,s2n_connection_size); memory :> bytes (sec,8);
           memory :> bytes (tlsb,libs2n_tls_size)])`;;

let S2N_PROCESS_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_PROCESS_CLIENT_HELLO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
