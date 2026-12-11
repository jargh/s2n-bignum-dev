(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The callback lemma of the ghost extraction of the handler of the          *)
(* ClientHello for the summary RS2, S2N_HSL_CH_CB_RS2_STMT of                *)
(* s2n_hsl_ch_ghosts_rs2_spec.ml (the 14 leaves of the callbacks of the      *)
(* extensions, with the witnesses of the summaries), is the same term as     *)
(* the interface of the lift S2N_HSL_CH_CB2_STMT of                          *)
(* s2n_chv2_cbl_rs2_spec.ml, which s2n_chv2_cbl_rs2_proof.ml proves (the     *)
(* leaves 0, 1 and 13 for RS2, the leaves 2 to 4 and the K/T lemma of the    *)
(* instance). The ghosts file assumed the statement before that proof        *)
(* existed; this file proves it from S2N_HSL_CH_CB2 (the hypotheses are      *)
(* those of that theorem).                                                   *)
(*                                                                           *)
(* In the link: after the entry of s2n_chv2_cbl_rs2_proof.ml.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_rs2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_cbl_rs2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_cbl_rs2_proof.ml";;

let S2N_HSL_CH_CB_RS2_DISCHARGED = prove
 (S2N_HSL_CH_CB_RS2_STMT,
  ACCEPT_TAC(S2N_HSL_CH_CB2 ()));;

(* the contract has a recorded proof (fails loudly, in the log of the link) *)
let () = List.iter (fun (n,t) ->
  match relative_find_contract t with
    Some(s,p,_) when aconv s t && !p <> [] -> ()
  | _ -> failwith (n ^ ": the proof is not recorded"))
  ["S2N_HSL_CH_CB_RS2_STMT",S2N_HSL_CH_CB_RS2_STMT];;
