(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* S2N_L972_KBLIND1_CFG: THE CONFIGURATION RELATION (s2n_cfg_rel) HOLDS AT   *)
(* EVERY STATE THAT AGREES WITH THE ENTRY STATE OUTSIDE THE 25 REGIONS THAT  *)
(* THE TAIL L972 WRITES ON THE BYTES THAT ARE IN A LIVE BLOCK OR APART FROM  *)
(* THE REGIONS OF THE ALLOCATOR, AND WHOSE REGION OF AWS-LC HAS THE SAME     *)
(* OBSERVATION OF THE KEYS (s2n_l972k_blind1_spec.ml).                       *)
(*                                                                           *)
(* The proof of S2N_L972_KBLIND0_CFG (s2n_l972_kept_cfg_proof.ml) with the   *)
(* transfer lemma of the kind of the read driver (s2n_l972_blind1_proof.ml): *)
(* the same facts about the entry state, and one transfer.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_blind1_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_kept_cfg_proof.ml";;

(* the transfer lemma of the configuration relation for the zone of the tail *)
let l972k_cfg_xf1 : thm =
  let tpl = find (fun (n,_,_) -> n = "CFG_REL") hfrk_templates in
  s2n_l972k_xf_build_rio S2N_HFRK_AGREE_CFG_REL
    (ikh_prove_one l972k_cp hfrk_k l972k_sel tpl);;

let S2N_L972_KBLIND1_CFG_PROVED = prove(S2N_L972_KBLIND1_CFG_STMT,
  l972k1_prep_tac THEN S2N_XFER_TAC l972k_cfg_xf1);;
