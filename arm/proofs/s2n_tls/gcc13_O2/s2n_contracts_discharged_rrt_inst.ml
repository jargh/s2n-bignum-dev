(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The three statements of s2n_rrt_assumed_spec.ml that are instances of     *)
(* proved lemmas at other types, discharged from the lemmas:                 *)
(*                                                                           *)
(*  - S2N_RRT_BLINDING_EK_STMT: the contract of the error blinding for the   *)
(*    decoder type R of the region of the random number generator of AWS-LC  *)
(*    is S2N_BLINDING_CONTRACT_EK_DISCHARGE                                  *)
(*    (s2n_contracts_discharged_blinding_ek.ml), proved for the type K, with *)
(*    K replaced by R;                                                       *)
(*  - S2N_RRT_AEAD_AESGCM_STMT and S2N_RRT_AEAD_CHACHA_STMT: the decrypt     *)
(*    functions of the AEAD ciphers meet the contract of the decrypt         *)
(*    function of the record parser for the decoder type K+L of the read     *)
(*    (the sum of the decoders of the digest group and of the AEAD group):   *)
(*    S2N_RECORD_PARSE_AEAD_DECRYPT_AES_GCM and                              *)
(*    S2N_RECORD_PARSE_AEAD_DECRYPT_CHACHA20_POLY1305                        *)
(*    (s2n_record_parse_aead_proof.ml), proved for the type K, with K        *)
(*    replaced by K+L.                                                       *)
(* A contract is recorded as proved only by a proof of the same term, type   *)
(* variables included: the lemmas at K do not discharge the statements at R  *)
(* and at K+L. The statements are the instances of the lemmas (checked by    *)
(* aconv when the file is loaded: the proof fails if they were not); the     *)
(* hypotheses of the instances are the contracts of the callees at the new   *)
(* types.                                                                    *)
(*                                                                           *)
(* In the link: after the entry of s2n_rrt_ant_proof.ml (which loads         *)
(* s2n_rrt_assumed_spec.ml), or anywhere after the spec.                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_assumed_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_blinding_ek.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_aead_proof.ml";;

let S2N_RRT_BLINDING_EK_DISCHARGED = prove
 (S2N_RRT_BLINDING_EK_STMT,
  ACCEPT_TAC(INST_TYPE [`:R`,`:K`] S2N_BLINDING_CONTRACT_EK_DISCHARGE));;

let S2N_RRT_AEAD_AESGCM_DISCHARGED = prove
 (S2N_RRT_AEAD_AESGCM_STMT,
  ACCEPT_TAC(INST_TYPE [`:K+L`,`:K`] S2N_RECORD_PARSE_AEAD_DECRYPT_AES_GCM));;

let S2N_RRT_AEAD_CHACHA_DISCHARGED = prove
 (S2N_RRT_AEAD_CHACHA_STMT,
  ACCEPT_TAC
   (INST_TYPE [`:K+L`,`:K`] S2N_RECORD_PARSE_AEAD_DECRYPT_CHACHA20_POLY1305));;

(* each contract has a recorded proof (fails loudly, in the log of the link) *)
let () = List.iter (fun (n,t) ->
  match relative_find_contract t with
    Some(s,p,_) when aconv s t && !p <> [] -> ()
  | _ -> failwith (n ^ ": the proof is not recorded"))
  ["S2N_RRT_BLINDING_EK_STMT",S2N_RRT_BLINDING_EK_STMT;
   "S2N_RRT_AEAD_AESGCM_STMT",S2N_RRT_AEAD_AESGCM_STMT;
   "S2N_RRT_AEAD_CHACHA_STMT",S2N_RRT_AEAD_CHACHA_STMT];;
