(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The theorem of the secrets update with the workspace of the tail L972 of  *)
(* the write pass for the ServerHello with the decoders of the environment   *)
(* of the drivers: the statement S2N_L972SH_WS_ENV_STMT of                   *)
(* s2n_l972_sh_ws_spec.ml.                                                   *)
(*                                                                           *)
(* The proof file (s2n_l972_sh_ws_proof.ml) derives it by rules from the     *)
(* theorem of s2n_tls13_secrets_update_ws (an instance at the type of the    *)
(* triples of decoders, with the monotonicity of the antecedent) and rebinds *)
(* the name of the assumed statement to the result, with no call of prove on *)
(* the statement: the contract was assumed and never recorded as proved.     *)
(* This file proves the statement from that theorem, so that the link        *)
(* records the proof; its hypotheses are the contracts of the callees of the *)
(* secrets update.                                                           *)
(*                                                                           *)
(* In the link: after the entry of s2n_l972_sh_proof.ml (which loads the     *)
(* spec and the proof of the workspace).                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_sh_ws_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_sh_ws_proof.ml";;

let S2N_L972SH_WS_ENV_DISCHARGED = prove
 (S2N_L972SH_WS_ENV_STMT,
  ACCEPT_TAC S2N_L972SH_WS_ENV);;

(* the contract has a recorded proof (fails loudly, in the log of the link) *)
let () = List.iter (fun (n,t) ->
  match relative_find_contract t with
    Some(s,p,_) when aconv s t && !p <> [] -> ()
  | _ -> failwith (n ^ ": the proof is not recorded"))
  ["S2N_L972SH_WS_ENV_STMT",S2N_L972SH_WS_ENV_STMT];;
