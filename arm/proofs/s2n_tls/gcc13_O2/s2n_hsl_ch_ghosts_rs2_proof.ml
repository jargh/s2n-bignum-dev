(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the lemmas of s2n_hsl_ch_ghosts_rs2_spec.ml but the callback    *)
(* lemma (S2N_HSL_CH_CB_RS2, the K/T lemma of the instance, stays assumed):  *)
(* the assembled antecedent of the chain (CHR_ANTPRE_RS2), the discharge of  *)
(* s2n_establish_session at the entry (ESD_RS2) and its variant with the     *)
(* three facts about the map witnesses (ESD2_RS2). They are the proofs of    *)
(* s2n_hsl_ch_ghosts_proof.ml and s2n_hsl_ch_esd2_proof.ml with the leaves   *)
(* of the callbacks of the variant RS2: the groups, the lemma of the map     *)
(* (MAPEX), the lemma DHX and the predicate P are those of the proved file.  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_rs2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_esd2_proof.ml";;

(* the antecedent of the chain, from the groups and the callback lemma *)
let S2N_HSL_CH_CHR_ANTPRE_RS2 =
  let th = prove(S2N_HSL_CH_CHR_ANTPRE_RS2_STMT,
             s2n_hsl_ch_chr_antpre_tac (s2n_hsl_ch_chr_groups ())
               (S2N_HSL_CH_CB_RS2 ()) (S2N_HSL_CH_MAPEX ())
               S2N_HSL_CH_CHR_ANTPRE_RS2_STMT) in
  fun () -> th;;

(* the predicate P of the discharge from the whole antecedent of the chain *)
let S2N_HSL_CH_PFA_RS2_STMT =
  s2n_hsl_ch_close_stmt
    (mk_imp(list_mk_conj s2n_hsl_ch_asm_concl_rs2, s2n_hsl_ch_esd_p_s));;

let S2N_HSL_CH_PFA_RS2 =
  let th = prove(S2N_HSL_CH_PFA_RS2_STMT, S2N_HSL_CH_PFA_TAC) in
  fun () -> th;;

(* the 10th hypothesis of the discharge (A79 at the stack pointer of the     *)
(* call) from the theorems of the leaves of A79                              *)
let s2n_hsl_ch_a79join_rs2 (leaf_ths:thm list) : thm =
  let dh10 = el 9 s2n_hsl_ch_esd_hyps_sub_rs2 in
  let conv = REWRITE_CONV[S2N_HSL_CH_SPSUB] dh10 in
  let dh10' = rand(concl conv) in
  EQ_MP (SYM conv) (s2n_hsl_ch_join dh10' leaf_ths);;

(* the proof of S2N_HSL_CH_ESD of s2n_hsl_ch_ghosts_proof.ml and of          *)
(* S2N_HSL_CH_ESD2 of s2n_hsl_ch_esd2_proof.ml for the leaves of RS2; the    *)
(* flag says whether the three facts about the witnesses are in the goal     *)
let s2n_hsl_ch_esd_rs2_tac with_extra antpre dhx pfa stmt =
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
        let leaves = map get s2n_hsl_ch_a79_leaves_rs2 in
        let dh10 = s2n_hsl_ch_a79join_rs2 leaves in
        let extra =
          if with_extra then
            [MP S2N_HSL_CH_ESD2_LEN (get (s2n_hsl_ch_ca 43));
             get s2n_hsl_ch_esd2_ptr; get s2n_hsl_ch_esd2_fem]
          else [] in
        MAP_EVERY ASSUME_TAC (extra @ dh10 :: pfa_th :: dhx_facts)) ant) THEN
  MAP_EVERY EXISTS_TAC (s2n_hsl_ch_chosen @ s2n_hsl_ch_map_vars) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_HSL_CH_ESD_RS2 =
  let th = prove(S2N_HSL_CH_ESD_RS2_STMT,
             s2n_hsl_ch_esd_rs2_tac false (S2N_HSL_CH_CHR_ANTPRE_RS2 ())
               (S2N_HSL_CH_DHX ()) (S2N_HSL_CH_PFA_RS2 ())
               S2N_HSL_CH_ESD_RS2_STMT) in
  fun () -> th;;

let S2N_HSL_CH_ESD2_RS2 =
  let th = prove(S2N_HSL_CH_ESD2_RS2_STMT,
             s2n_hsl_ch_esd_rs2_tac true (S2N_HSL_CH_CHR_ANTPRE_RS2 ())
               (S2N_HSL_CH_DHX ()) (S2N_HSL_CH_PFA_RS2 ())
               S2N_HSL_CH_ESD2_RS2_STMT) in
  fun () -> th;;
