(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* S2N_HFR_KBLIND_CFG: THE CONFIGURATION RELATION (s2n_cfg_rel) HOLDS AT     *)
(* EVERY STATE THAT AGREES WITH THE ENTRY STATE OUTSIDE THE REGIONS THAT     *)
(* THE CALL OF s2n_finish_read WRITES AND WHOSE REGION OF AWS-LC HAS THE     *)
(* SAME OBSERVATION OF THE KEYS (s2n_hsl_finish_read_kept_spec.ml).          *)
(*                                                                           *)
(* The relation reads the pointers of the connection to the configuration    *)
(* and the policy override, the policy, the cipher preferences, the          *)
(* curves, the signature schemes and the default certificates with their     *)
(* chains (all outside the written regions: the zone of s2n_hfrk_zone.ml     *)
(* and the package of facts about the blocks), and the keys of the           *)
(* certificates in AWS-LC's region (ka,kl), which the call writes, through   *)
(* the decoder pkv: the agreement lemmas below are copies of the ones of     *)
(* s2n_inv_foot.ml with the region (ka,kl) replaced by the equation of the   *)
(* decoder at the two contents (the read set has the empty region (ka,0)),   *)
(* and the transfer lemma has that equation as an extra hypothesis. The      *)
(* rest of the proof is that of S2N_HFR_KBLIND (s2n_hsl_finish_read_kept_    *)
(* proof.ml): the same facts about the entry state, and one transfer.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_kept_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The certificates and the configuration: the agreement lemmas with the     *)
(* equation of the decoder of the keys.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_HFRK_CERT_AGREE = prove
 (`!(s:armstate) (s':armstate) pkv ka kl schemes t (chk:int64) cert.
     pkv (read (memory :> bytes(ka,kl)) s') =
     pkv (read (memory :> bytes(ka,kl)) s)
     ==> s2n_agree (s2n_fp_cert chk cert s) s s'
     ==> (s2n_cert_rel pkv ka kl schemes t chk cert s' <=>
          s2n_cert_rel pkv ka kl schemes t chk cert s) /\
         s2n_fp_cert chk cert s' = s2n_fp_cert chk cert s`,
  S2N_AGREE_LEAF_TAC [s2n_fp_cert] [s2n_cert_rel; s2n_fp_cert]
    [S2N_CHAIN_AGREE]);;

let S2N_HFRK_CERTS_AGREE = prove
 (`!(s:armstate) (s':armstate) pkv ka kl schemes ps (cs:tls_cert list).
     pkv (read (memory :> bytes(ka,kl)) s') =
     pkv (read (memory :> bytes(ka,kl)) s)
     ==> s2n_agree (s2n_fp_certs ps cs s) s s'
     ==> (s2n_certs_rel pkv ka kl schemes ps cs s' <=>
          s2n_certs_rel pkv ka kl schemes ps cs s) /\
         s2n_fp_certs ps cs s' = s2n_fp_certs ps cs s`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THEN
    REWRITE_TAC[s2n_certs_rel; s2n_fp_certs];
    GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `cs:tls_cert list` list_CASES) THENL
     [REWRITE_TAC[s2n_certs_rel; s2n_fp_certs];
      REWRITE_TAC[s2n_certs_rel; s2n_fp_certs] THEN
      S2N_AGREE_BODY_TAC [] []
       [S2N_HFRK_CERT_AGREE]]]);;

let S2N_HFRK_AGREE_CFG_REL = prove
 (`!pkv ka kl (conn:int64) cfg (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_cfg_rel ka 0 cfg conn s) s s' /\
     pkv (read (memory :> bytes(ka,kl)) s') =
     pkv (read (memory :> bytes(ka,kl)) s)
     ==> (s2n_cfg_rel pkv ka kl conn cfg s' <=>
          s2n_cfg_rel pkv ka kl conn cfg s)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_cfg_rel; s2n_fpl_cfg_rel_c; s2n_fp_cfg_rel]
   [s2n_cfg_rel]
   [S2N_SUITES_AGREE;
    S2N_CODES_AGREE;
    S2N_READ_CODES_AGREE;
    S2N_HFRK_CERTS_AGREE;
    S2N_AGREE_DEFAULT_CERTS]);;

(* the template of the classification of the read set without (ka,kl) *)
let hfrk_cfg_xf : thm =
  let tpl = find (fun (n,_,_) -> n = "CFG_REL") hfrk_templates in
  s2n_hfrk_xf_build S2N_HFRK_AGREE_CFG_REL
    (ikh_prove_one hfrk_cp hfrk_k hfrk_sel tpl);;

let S2N_HFR_KBLIND_CFG_PROVED = prove(S2N_HFR_KBLIND_CFG_STMT,
  hfrk_prep_tac THEN S2N_XFER_TAC hfrk_cfg_xf);;
