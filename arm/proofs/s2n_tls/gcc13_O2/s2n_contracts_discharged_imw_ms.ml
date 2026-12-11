(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The copies of four discharge lemmas that the spec file of the message     *)
(* send of the write pass (s2n_imw_ms_spec.ml) assumes, proved from the      *)
(* lemmas themselves:                                                        *)
(*                                                                           *)
(*  - S2N_IMS_RWD3_DISCH_STMT, the discharge of contract3 of s2n_record_     *)
(*    writev (the contract with the high water mark of out on success) from  *)
(*    the theorem of the function: S2N_RECORD_WRITEV_CONTRACT3_DISCHARGED of *)
(*    s2n_record_write_hwm_proof.ml                                          *)
(*  - S2N_IMS_IOWA_STMT, the same for the contract of s2n_iow_writev with    *)
(*    the allocator (the first record of a handshake, when out has no buffer *)
(*    yet), with the clause that the AEAD object of AWS-LC's region is kept  *)
(*    for the null cipher: S2N_IOW_WRITEV_CONTRACT3_AEAD_DISCHARGED of       *)
(*    s2n_iow_writev_alloc_aead_proof.ml                                     *)
(*  - S2N_IMS_ENC_AES_GCM_STMT and S2N_IMS_ENC_CHACHA_STMT, the encrypt      *)
(*    functions of the two AEAD ciphers of TLS 1.3 meet the contract of the  *)
(*    encrypt function of the record writer for a stack window of 3568       *)
(*    bytes: S2N_RECORD_WRITEV_ENCRYPT_AES_GCM and                           *)
(*    S2N_RECORD_WRITEV_ENCRYPT_CHACHA20_POLY1305 of                         *)
(*    s2n_record_writev_proof.ml.                                            *)
(*                                                                           *)
(* The four statements are the statements of those lemmas (the same terms,   *)
(* with the same type variables). The lemmas are proved in files that the    *)
(* link loads long before s2n_imw_ms_spec.ml, so the proofs run when the     *)
(* contracts of the copies were not stated yet and were not recorded for     *)
(* them: this file proves each statement again, from the lemma (no tactic    *)
(* work, the hypotheses of the lemma are the contracts of its callees).      *)
(*                                                                           *)
(* In the link: after the entry of s2n_imw_ms_proof.ml (or anywhere after    *)
(* s2n_imw_ms_spec.ml has been loaded).                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_hwm_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_writev_alloc_aead_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_writev_proof.ml";;

let S2N_IMS_RWD3_DISCH_DISCHARGED = prove
 (S2N_IMS_RWD3_DISCH_STMT,
  ACCEPT_TAC S2N_RECORD_WRITEV_CONTRACT3_DISCHARGED);;

let S2N_IMS_IOWA_DISCHARGED = prove
 (S2N_IMS_IOWA_STMT,
  ACCEPT_TAC S2N_IOW_WRITEV_CONTRACT3_AEAD_DISCHARGED);;

let S2N_IMS_ENC_AES_GCM_DISCHARGED = prove
 (S2N_IMS_ENC_AES_GCM_STMT,
  ACCEPT_TAC S2N_RECORD_WRITEV_ENCRYPT_AES_GCM);;

let S2N_IMS_ENC_CHACHA_DISCHARGED = prove
 (S2N_IMS_ENC_CHACHA_STMT,
  ACCEPT_TAC S2N_RECORD_WRITEV_ENCRYPT_CHACHA20_POLY1305);;

(* each contract has a recorded proof (fails loudly, in the log of the link) *)
let () = List.iter (fun (n,t) ->
  match relative_find_contract t with
    Some(s,p,_) when aconv s t && !p <> [] -> ()
  | _ -> failwith (n ^ ": the proof is not recorded"))
  ["S2N_IMS_RWD3_DISCH_STMT",S2N_IMS_RWD3_DISCH_STMT;
   "S2N_IMS_IOWA_STMT",S2N_IMS_IOWA_STMT;
   "S2N_IMS_ENC_AES_GCM_STMT",S2N_IMS_ENC_AES_GCM_STMT;
   "S2N_IMS_ENC_CHACHA_STMT",S2N_IMS_ENC_CHACHA_STMT];;
