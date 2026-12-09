(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Static facts that the lift of s2n_finish_read needs and that the          *)
(* invariant of the drivers does not give yet (ASSUMED, to be proved from    *)
(* the invariant when it has them: the items of D1b-xiv of the main session, *)
(* or, for the transcript bound, a pure lemma about the legal traces).       *)
(*                                                                           *)
(*  S2N_HFR_LABELS: the TLS 1.3 labels that s2n_tls13_secrets_update (the    *)
(*    eight labels of the secrets) and the key schedule (the labels of the   *)
(*    traffic keys and IVs) read from the data of the library: for each, the *)
(*    slot of the GOT, the data pointer of its blob (relocated slots, in the *)
(*    environment), the bytes of the string (read-only data, from the image) *)
(*    and the size field of the blob, a 4-byte initialiser of the writable   *)
(*    data that is neither relocated nor among the static facts of the       *)
(*    invariant (s2n_lib_static). The statement is the form that the lift    *)
(*    uses; with the sizes added to s2n_lib_static it follows from the       *)
(*    environment and the bytes of the image.                                *)
(*  S2N_HFR_KMS: the key size (the byte s2n_cipher__key_material_size) of    *)
(*    the three ciphers of TLS 1.3 (AES-128-GCM 16, AES-256-GCM 32,          *)
(*    ChaCha20-Poly1305 32), with which the contracts of the set-key         *)
(*    callbacks of the ciphers are instantiated (s2n_tls13_set_key_cb_       *)
(*    instances.ml); the pointers record algorithm -> cipher -> callbacks    *)
(*    are relocated slots and the record algorithm of the three suites is    *)
(*    in s2n_lib_init.                                                       *)
(*  S2N_HFR_TRANSCRIPT_BOUND: the transcript of the messages of a legal      *)
(*    trace is shorter than 2^40 bytes (a trace has a bounded number of      *)
(*    messages, each shorter than 2^24 + 4 bytes), so that the transcript    *)
(*    update (which asks for LENGTH(bss a) + n < 2^64) has no overflow.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_glue_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["got_s2n_tls13_label_client_early_traffic_secret";
   "got_s2n_tls13_label_client_handshake_traffic_secret";
   "got_s2n_tls13_label_server_handshake_traffic_secret";
   "got_s2n_tls13_label_client_application_traffic_secret";
   "got_s2n_tls13_label_server_application_traffic_secret";
   "got_s2n_tls13_label_finished";
   "got_s2n_tls13_label_exporter_master_secret";
   "got_s2n_tls13_label_resumption_master_secret";
   "got_s2n_tls13_label_traffic_secret_key";
   "got_s2n_tls13_label_traffic_secret_iv";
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
   "data_s2n_tls13_aes128_gcm";
   "data_s2n_tls13_aes256_gcm";
   "data_s2n_chacha20_poly1305";
   "s2n_cipher__key_material_size"];;

let S2N_HFR_LABELS_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
    aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
    s2n_srv_env pc imp hs12 sm12 s
    ==> s2n_tls13_label_gcc13_O2 pc
          got_s2n_tls13_label_client_early_traffic_secret
          data_s2n_tls13_label_client_early_traffic_secret
          data_s2n_tls13_label_client_early_traffic_secret_data
          "c e traffic" s /\
        s2n_tls13_label_gcc13_O2 pc
          got_s2n_tls13_label_client_handshake_traffic_secret
          data_s2n_tls13_label_client_handshake_traffic_secret
          data_s2n_tls13_label_client_handshake_traffic_secret_data
          "c hs traffic" s /\
        s2n_tls13_label_gcc13_O2 pc
          got_s2n_tls13_label_server_handshake_traffic_secret
          data_s2n_tls13_label_server_handshake_traffic_secret
          data_s2n_tls13_label_server_handshake_traffic_secret_data
          "s hs traffic" s /\
        s2n_tls13_label_gcc13_O2 pc
          got_s2n_tls13_label_client_application_traffic_secret
          data_s2n_tls13_label_client_application_traffic_secret
          data_s2n_tls13_label_client_application_traffic_secret_data
          "c ap traffic" s /\
        s2n_tls13_label_gcc13_O2 pc
          got_s2n_tls13_label_server_application_traffic_secret
          data_s2n_tls13_label_server_application_traffic_secret
          data_s2n_tls13_label_server_application_traffic_secret_data
          "s ap traffic" s /\
        s2n_tls13_label_gcc13_O2 pc
          got_s2n_tls13_label_finished
          data_s2n_tls13_label_finished
          data_s2n_tls13_label_finished_data
          "finished" s /\
        s2n_tls13_label_gcc13_O2 pc
          got_s2n_tls13_label_exporter_master_secret
          data_s2n_tls13_label_exporter_master_secret
          data_s2n_tls13_label_exporter_master_secret_data
          "exp master" s /\
        s2n_tls13_label_gcc13_O2 pc
          got_s2n_tls13_label_resumption_master_secret
          data_s2n_tls13_label_resumption_master_secret
          data_s2n_tls13_label_resumption_master_secret_data
          "res master" s /\
        s2n_tls13_label_gcc13_O2 pc
          got_s2n_tls13_label_traffic_secret_key
          data_s2n_tls13_label_traffic_secret_key
          data_s2n_tls13_label_traffic_secret_key_data
          "key" s /\
        s2n_tls13_label_gcc13_O2 pc
          got_s2n_tls13_label_traffic_secret_iv
          data_s2n_tls13_label_traffic_secret_iv
          data_s2n_tls13_label_traffic_secret_iv_data
          "iv" s`;;

let S2N_HFR_LABELS = assume_spec S2N_HFR_LABELS_STMT;;

let S2N_HFR_KMS_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num) (s:armstate).
    s2n_srv_env pc imp hs12 sm12 s
    ==> read (memory :> bytes8 (word (pc + data_s2n_tls13_aes128_gcm +
          s2n_cipher__key_material_size))) s = word 16 /\
        read (memory :> bytes8 (word (pc + data_s2n_tls13_aes256_gcm +
          s2n_cipher__key_material_size))) s = word 32 /\
        read (memory :> bytes8 (word (pc + data_s2n_chacha20_poly1305 +
          s2n_cipher__key_material_size))) s = word 32`;;

let S2N_HFR_KMS = assume_spec S2N_HFR_KMS_STMT;;

let S2N_HFR_TRANSCRIPT_BOUND_STMT =
 `!P cfg (ss:byte list) (tr:tls_ev list) st (H:byte list->byte list)
   (hl:num).
    tls_srv_trace P cfg ss tr st /\ (!x. LENGTH (H x) = hl) /\ hl < 256
    ==> LENGTH (tls_transcript H (tls_ev_msgs tr)) < 2 EXP 40`;;

let S2N_HFR_TRANSCRIPT_BOUND = assume_spec S2N_HFR_TRANSCRIPT_BOUND_STMT;;

let () = if exists (fun t -> frees t <> [])
    [S2N_HFR_LABELS_STMT; S2N_HFR_KMS_STMT; S2N_HFR_TRANSCRIPT_BOUND_STMT]
    then failwith "s2n_hsl_finish_read_static_spec: free variables";;
