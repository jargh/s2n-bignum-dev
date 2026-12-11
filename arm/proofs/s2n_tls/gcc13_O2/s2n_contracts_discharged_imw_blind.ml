(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The two blindness lemmas of the write pass that are instances of          *)
(* S2N_IKC_BLIND (s2n_imw_kblind_ccs_proof.ml): the part of the invariant    *)
(* that a handler does not describe holds at every state that agrees with a  *)
(* state of the invariant outside the stack window, the thread-local block   *)
(* and the first m bytes of the blob of handshake.io (with the cursors):     *)
(*                                                                           *)
(*  - S2N_IMW_KBLIND_CCS_STMT (s2n_negotiate_impl_write_spec.ml), m = 1: the *)
(*    record of the change_cipher_spec message;                              *)
(*  - S2N_IWH_BLIND_STMT (s2n_imw_wh_lift_spec.ml), m = 4: the header of a   *)
(*    handshake message.                                                     *)
(*                                                                           *)
(* The two proof files build the instances by rules (GENL of an instance of  *)
(* S2N_IKC_BLIND, checked with aconv against the statement) and rebind the   *)
(* names of the assumed statements to them, with no call of prove on the     *)
(* statements: the contracts were assumed and never recorded as proved. This *)
(* file proves each statement from its instance, so that the link records    *)
(* the proof; the hypotheses are those of S2N_IKC_BLIND (the contracts of    *)
(* its callees).                                                             *)
(*                                                                           *)
(* In the link: after the entry of s2n_imw_wh_blind_proof.ml (which loads    *)
(* s2n_imw_kblind_ccs_proof.ml first).                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_wh_lift_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_kblind_ccs_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_wh_blind_proof.ml";;

let S2N_IMW_KBLIND_CCS_DISCHARGED = prove
 (S2N_IMW_KBLIND_CCS_STMT,
  ACCEPT_TAC S2N_IMW_KBLIND_CCS_PROVED);;

let S2N_IWH_BLIND_DISCHARGED = prove
 (S2N_IWH_BLIND_STMT,
  ACCEPT_TAC S2N_IWH_BLIND_PROVED);;

(* each contract has a recorded proof (fails loudly, in the log of the link) *)
let () = List.iter (fun (n,t) ->
  match relative_find_contract t with
    Some(s,p,_) when aconv s t && !p <> [] -> ()
  | _ -> failwith (n ^ ": the proof is not recorded"))
  ["S2N_IMW_KBLIND_CCS_STMT",S2N_IMW_KBLIND_CCS_STMT;
   "S2N_IWH_BLIND_STMT",S2N_IWH_BLIND_STMT];;
