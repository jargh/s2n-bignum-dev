(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_HSL_CH_ESD2 of s2n_hsl_ch_esd2_spec.ml: the proof of         *)
(* S2N_HSL_CH_ESD of s2n_hsl_ch_ghosts_proof.ml (the witnesses of the map    *)
(* from S2N_HSL_CH_CHR_ANTPRE, the thirteen hypotheses of the discharge and  *)
(* its predicate P from the conjuncts of the antecedent of the chain at      *)
(* those witnesses) with the three more facts, which are conjuncts of that   *)
(* antecedent too: the pointers of the values of the map (group B09, the     *)
(* conjunct 56) and of the matches of the server name (group B20, the        *)
(* conjunct 55) are NULL or default certificates, and the values of the map  *)
(* have 32 bytes (a part of the conjunct 43 of the group B09).               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_esd2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_proof.ml";;

(* the length of the values from the conjunct of B09 that has it with the    *)
(* separation of the values from the connection                              *)
let S2N_HSL_CH_ESD2_LEN = prove
 (mk_imp(s2n_hsl_ch_ca 43,s2n_hsl_ch_esd2_len),
  MESON_TAC[]);;

let s2n_hsl_ch_esd2_tac antpre dhx pfa stmt =
  MAP_EVERY X_GEN_TAC (fst(strip_forall stmt)) THEN
  DISCH_THEN(fun th ->
    let inv_th = CONJUNCT1 th and gh_th = CONJUNCT1(CONJUNCT2 th)
    and esgh_th = CONJUNCT2(CONJUNCT2 th) in
    let ant = MP (SPEC_ALL antpre) (CONJ inv_th gh_th) in
    s2n_hsl_ch_choose_all (s2n_hsl_ch_chosen @ s2n_hsl_ch_map_vars)
      (fun cth ->
        let facts = CONJUNCTS cth in
        let get c = find (fun f -> aconv (concl f) c) facts in
        let dhx_facts =
          CONJUNCTS(MP (SPEC_ALL dhx) (CONJ inv_th (CONJ gh_th esgh_th))) in
        let pfa_th = MP (SPEC_ALL pfa) cth in
        let leaves = map get s2n_hsl_ch_a79_leaves in
        let dh10 = s2n_hsl_ch_a79join leaves in
        let len_th = MP S2N_HSL_CH_ESD2_LEN (get (s2n_hsl_ch_ca 43)) in
        MAP_EVERY ASSUME_TAC
          (len_th :: get s2n_hsl_ch_esd2_ptr :: get s2n_hsl_ch_esd2_fem ::
           dh10 :: pfa_th :: dhx_facts)) ant) THEN
  MAP_EVERY EXISTS_TAC (s2n_hsl_ch_chosen @ s2n_hsl_ch_map_vars) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_HSL_CH_ESD2 =
  let th = prove(S2N_HSL_CH_ESD2_STMT,
             s2n_hsl_ch_esd2_tac (S2N_HSL_CH_CHR_ANTPRE ())
               (S2N_HSL_CH_DHX ()) (S2N_HSL_CH_PFA ())
               S2N_HSL_CH_ESD2_STMT) in
  fun () -> th;;
