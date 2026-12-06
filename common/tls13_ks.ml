(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The cipher suites of TLS 1.3 (RFC 8446, B.4) and the key schedule of      *)
(* section 7.1 for a negotiated suite, over a hash function H of the crypto  *)
(* contracts of the library (indexed by s2n's number of the hash algorithm:  *)
(* 4 SHA-256, 5 SHA-384) and the shared secret of the (EC)DHE; no PSK. These *)
(* are the definitions of the top-level theorem (TOPLEVEL_DESIGN.md, part 1  *)
(* of the definitions); the known answers are in                             *)
(* tls13_server_policy_kats.ml.                                              *)
(* ========================================================================= *)

needs "common/tls13_hkdf.ml";;

(* ------------------------------------------------------------------------- *)
(* PART 1. The cipher suites of TLS 1.3 (RFC 8446, B.4) and the key         *)
(* schedule of section 7.1 for a negotiated suite c, a hash function H of   *)
(* the crypto contracts (indexed by s2n's number of the hash algorithm: 4   *)
(* SHA-256, 5 SHA-384), the shared secret ss of the (EC)DHE, no PSK.         *)
(* ------------------------------------------------------------------------- *)

let tls_suite_known = new_definition
 `tls_suite_known (c:int16) <=>
    c = word 0x1301 \/ c = word 0x1302 \/ c = word 0x1303`;;

let tls_suite_prf = new_definition
 `tls_suite_prf (c:int16) = if c = word 0x1302 then 5 else 4`;;

let tls_suite_hl = new_definition
 `tls_suite_hl (c:int16) = if tls_suite_prf c = 5 then 48 else 32`;;

let tls_suite_block = new_definition
 `tls_suite_block (c:int16) = if tls_suite_prf c = 5 then 128 else 64`;;

let tls_suite_klen = new_definition
 `tls_suite_klen (c:int16) = if c = word 0x1301 then 16 else 32`;;

let tls_suite_aead = new_definition
 `tls_suite_aead (c:int16) =
    if c = word 0x1301 then 5 else if c = word 0x1302 then 6 else 7`;;

let tls_zeros = new_definition
 `tls_zeros n = REPLICATE n (word 0:byte)`;;

(* Early Secret = HKDF-Extract(0, 0) (no PSK, so the IKM is HashLen zeros).  *)

let tls_early_secret = new_definition
 `tls_early_secret (H:num->byte list->byte list) (c:int16) =
    tls_hkdf_extract (H(tls_suite_prf c)) (tls_suite_block c)
      (tls_zeros(tls_suite_hl c)) (tls_zeros(tls_suite_hl c))`;;

(* Derive-Secret(secret, "derived", "") (the messages are the empty list).   *)

let tls_derived = new_definition
 `tls_derived (H:num->byte list->byte list) (c:int16) (secret:byte list) =
    tls_derive_secret (H(tls_suite_prf c)) (tls_suite_block c)
      (tls_suite_hl c) secret (tls_ascii "derived") []`;;

let tls_handshake_secret = new_definition
 `tls_handshake_secret H (c:int16) (ss:byte list) =
    tls_hkdf_extract (H(tls_suite_prf c)) (tls_suite_block c)
      (tls_derived H c (tls_early_secret H c)) ss`;;

let tls_master_secret = new_definition
 `tls_master_secret H (c:int16) (ss:byte list) =
    tls_hkdf_extract (H(tls_suite_prf c)) (tls_suite_block c)
      (tls_derived H c (tls_handshake_secret H c ss))
      (tls_zeros(tls_suite_hl c))`;;

(* Derive-Secret(secret, label, ms) for the suite c.                         *)

let tls_ds = new_definition
 `tls_ds (H:num->byte list->byte list) (c:int16) (secret:byte list)
         (label:string) (ms:(byte list)list) =
    tls_derive_secret (H(tls_suite_prf c)) (tls_suite_block c)
      (tls_suite_hl c) secret (tls_ascii label) ms`;;

(* The traffic secrets: ms is CH..SH for the handshake secrets, CH..server   *)
(* Finished for the application ones, CH..client Finished for res master.    *)

let tls_c_hs_secret = new_definition
 `tls_c_hs_secret H c ss ms =
    tls_ds H c (tls_handshake_secret H c ss) "c hs traffic" ms`;;
let tls_s_hs_secret = new_definition
 `tls_s_hs_secret H c ss ms =
    tls_ds H c (tls_handshake_secret H c ss) "s hs traffic" ms`;;
let tls_c_ap_secret = new_definition
 `tls_c_ap_secret H c ss ms =
    tls_ds H c (tls_master_secret H c ss) "c ap traffic" ms`;;
let tls_s_ap_secret = new_definition
 `tls_s_ap_secret H c ss ms =
    tls_ds H c (tls_master_secret H c ss) "s ap traffic" ms`;;
let tls_exp_master = new_definition
 `tls_exp_master H c ss ms =
    tls_ds H c (tls_master_secret H c ss) "exp master" ms`;;
let tls_res_master = new_definition
 `tls_res_master H c ss ms =
    tls_ds H c (tls_master_secret H c ss) "res master" ms`;;

(* The traffic keys and IVs (7.3) and the Finished keys (4.4.4).             *)

let tls_traffic_key = new_definition
 `tls_traffic_key (H:num->byte list->byte list) (c:int16) (secret:byte list) =
    tls_hkdf_expand_label (H(tls_suite_prf c)) (tls_suite_block c)
      (tls_suite_hl c) secret (tls_ascii "key") [] (tls_suite_klen c)`;;

let tls_traffic_iv = new_definition
 `tls_traffic_iv (H:num->byte list->byte list) (c:int16) (secret:byte list) =
    tls_hkdf_expand_label (H(tls_suite_prf c)) (tls_suite_block c)
      (tls_suite_hl c) secret (tls_ascii "iv") [] 12`;;

let tls_finished_key = new_definition
 `tls_finished_key (H:num->byte list->byte list) (c:int16) (base:byte list) =
    tls_hkdf_expand_label (H(tls_suite_prf c)) (tls_suite_block c)
      (tls_suite_hl c) base (tls_ascii "finished") [] (tls_suite_hl c)`;;

(* verify_data = HMAC(finished_key, Transcript-Hash(ms)): ms is CH..CV for   *)
(* the server's Finished and CH..server Finished for the client's.           *)

let tls_verify_data = new_definition
 `tls_verify_data (H:num->byte list->byte list) (c:int16) (base:byte list)
                  (ms:(byte list)list) =
    tls_hmac (H(tls_suite_prf c)) (tls_suite_block c)
      (tls_finished_key H c base)
      (tls_transcript_hash (H(tls_suite_prf c)) ms)`;;

(* The content signed in CertificateVerify (4.4.3): 64 spaces, the context   *)
(* string, a zero byte and the transcript hash up to the Certificate.        *)

let tls_cv_content = new_definition
 `tls_cv_content (H:num->byte list->byte list) (c:int16)
                 (ms:(byte list)list) =
    ITLIST APPEND
     [REPLICATE 64 (word 32:byte);
      tls_ascii "TLS 1.3, server CertificateVerify"; [word 0];
      tls_transcript_hash (H(tls_suite_prf c)) ms] []`;;
