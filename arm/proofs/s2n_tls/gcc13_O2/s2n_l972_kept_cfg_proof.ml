(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* S2N_L972_KBLIND0_CFG: THE CONFIGURATION RELATION (s2n_cfg_rel) HOLDS AT   *)
(* EVERY STATE THAT AGREES WITH THE ENTRY STATE OUTSIDE THE 25 REGIONS THAT  *)
(* THE TAIL L972 OF THE WRITE PASS WRITES (s2n_l972_W) AND WHOSE REGION OF   *)
(* AWS-LC HAS THE SAME OBSERVATION OF THE KEYS (s2n_l972_kept_spec.ml: the   *)
(* statement as committed, it does not need the clause of the flags byte of  *)
(* out).                                                                     *)
(*                                                                           *)
(* The relation reads the configuration, the policy, the cipher preferences, *)
(* the curves, the signature schemes and the default certificates with their *)
(* chains (outside the written regions: the zone of s2n_l972_zone.ml and the *)
(* package of facts about the blocks) and the keys of the certificates in    *)
(* AWS-LC's region (ka,kl), which the tail writes, through the decoder pkv:  *)
(* the agreement lemma S2N_HFRK_AGREE_CFG_REL of s2n_hsl_finish_read_kept_   *)
(* cfg_proof.ml has the equation of the decoder at the two contents as a     *)
(* hypothesis. The rest of the proof is that of S2N_L972K_BLIND0             *)
(* (s2n_l972_kept_proof.ml): the same facts about the entry state, and one   *)
(* transfer.                                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_kept_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_kept_cfg_proof.ml";;

(* the transfer lemma of the configuration relation for the zone of the tail *)
let l972k_cfg_xf : thm =
  let tpl = find (fun (n,_,_) -> n = "CFG_REL") hfrk_templates in
  s2n_hfrk_xf_build S2N_HFRK_AGREE_CFG_REL
    (ikh_prove_one l972k_cp hfrk_k l972k_sel tpl);;

let S2N_L972_KBLIND0_CFG_PROVED = prove(S2N_L972_KBLIND0_CFG_STMT,
  l972k_prep_tac THEN S2N_XFER_TAC l972k_cfg_xf);;
