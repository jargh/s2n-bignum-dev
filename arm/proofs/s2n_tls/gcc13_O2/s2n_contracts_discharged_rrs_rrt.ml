(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Two statements of the calls of s2n_read_full_record in the read driver    *)
(* that are proved in their files without a call of prove on the statement,  *)
(* discharged from those proofs:                                             *)
(*                                                                           *)
(*  - S2N_RRS_FRAME_STMT (s2n_rrs_call_stmts_spec.ml): the frame of the      *)
(*    callee is inside the frame of the driver. The proof file               *)
(*    s2n_rrs_call_proof.ml proves it with its own goal-stack function       *)
(*    (rrs_prove: the theorem rrs_frame_th, not recorded for the contract). *)
(*  - S2N_RRT_RDF_CFAIL_STMT (s2n_rrt_outcomes_spec.ml): the outcome of the  *)
(*    call when the record is complete and the call fails (the record does   *)
(*    not parse, or the open succeeds and the plaintext is rejected): the    *)
(*    case split of its two lemmas S2N_RRT_RDF_CFAIL_D1 and _D2 by rules in  *)
(*    s2n_rrt_rdf_cfail_proof.ml, which rebinds S2N_RRT_RDF_CFAIL.           *)
(* This file proves each statement from its theorem (no tactic work), and    *)
(* the link records it. The hypotheses are those of the theorems: the        *)
(* statements of the callees.                                                *)
(*                                                                           *)
(* In the link: after the entry of s2n_rrt_rdf_cfail_proof.ml.               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_call_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_outcomes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_call_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_rdf_cfail_proof.ml";;

let S2N_RRS_FRAME_DISCHARGED = prove
 (S2N_RRS_FRAME_STMT,
  ACCEPT_TAC rrs_frame_th);;

let S2N_RRT_RDF_CFAIL_DISCHARGED = prove
 (S2N_RRT_RDF_CFAIL_STMT,
  ACCEPT_TAC S2N_RRT_RDF_CFAIL);;

(* each contract has a recorded proof (fails loudly, in the log of the link) *)
let () = List.iter (fun (n,t) ->
  match relative_find_contract t with
    Some(s,p,_) when aconv s t && !p <> [] -> ()
  | _ -> failwith (n ^ ": the proof is not recorded"))
  ["S2N_RRS_FRAME_STMT",S2N_RRS_FRAME_STMT;
   "S2N_RRT_RDF_CFAIL_STMT",S2N_RRT_RDF_CFAIL_STMT];;
