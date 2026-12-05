(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_wipe(conn) in the image. The statement that the proof      *)
(* file proves, S2N_CN_WIPE_FRESH_STMT, is in s2n_connection_new_spec.ml     *)
(* (it describes the call on the connection as s2n_connection_new has made   *)
(* it); this file has the statements of the callees that the proof uses.     *)
(*                                                                           *)
(* The function resets the connection to its initial state: for a NULL      *)
(* connection it reports the error S2N_ERR_NULL and returns -1; otherwise it *)
(* saves the mode, the configuration and the six stuffers that it keeps      *)
(* (alert_in, client_ticket_to_decrypt, handshake.io, header_in, buffer_in   *)
(* and out), wipes the handshake hashes and the PRF working space, creates   *)
(* the initial and the secure crypto parameters if they are absent (and      *)
(* wipes them otherwise), wipes the keys of the connection, wipes the        *)
(* stuffers and the raw ClientHello blob, frees the stuffers in and          *)
(* post_handshake.in, wipes the PSK parameters and the async offload         *)
(* operation, restores or frees the managed I/O, releases the blobs of the   *)
(* connection with s2n_free, resizes handshake.io to the large record size   *)
(* (17413 bytes) and buffer_in and out to 0, saves the six stuffers on the   *)
(* stack, zeroes the whole connection (4280 bytes), restores the mode, two   *)
(* initial fields and the configuration (s2n_connection_set_config, whose    *)
(* result is not tested), restores the stuffers, makes post_handshake.in an  *)
(* empty growable stuffer, puts back the crypto parameters, the PRF space    *)
(* and the handshake hashes, sets up the PSK parameters again, requires all  *)
(* the hashes of the handshake and sets the default protocol version bytes.  *)
(* The result is that of s2n_psk_parameters_init (0), or -1 as soon as a     *)
(* step fails.                                                               *)
(*                                                                           *)
(* The two calls of s2n_crypto_parameters_new use the keeping variant of its *)
(* statement (s2n_crypto_parameters_new_keep_spec.ml), which also says that  *)
(* the X.509 objects of AWS-LC's region are kept. The statement of the       *)
(* function has the relocation fact for the slot of the GOT of               *)
(* s2n_null_cipher_suite, which that callee needs.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_prf_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_new_keep_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_wipe_keys_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_parameters_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_async_offload_op_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_resize_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_growable_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_parameters_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_require_all_hashes_spec.ml";;
