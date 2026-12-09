(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE FLUSH OF AN EMPTY OUT IN THE READ ITERATION OF s2n_negotiate_impl:    *)
(* the lift S2N_IMR_FLUSH0 of s2n_negotiate_impl_read_spec.ml (the call of   *)
(* s2n_flush at the top of the pass).                                        *)
(*                                                                           *)
(* The statement is that of the lift S2N_IMW_FLUSH of the write pass with    *)
(* the premise that the bytes sent are all the bytes written (tls_g_S g =    *)
(* tls_g_wire P g: the invariant of the heads of the loop), and with the     *)
(* success outcome only, for the ghost state itself. It is not a corollary   *)
(* of S2N_IMW_FLUSH (its failed outcome does not exclude a failure of the    *)
(* flush): the proof is that of the lift with two changes. With everything   *)
(* sent the bytes pending in out are the empty list, so the failed outcome   *)
(* of the callee (some m of them sent, m < LENGTH p) is refuted at the       *)
(* callee, and the flushed ghost state is the ghost state (the bytes sent    *)
(* are already the whole wire), so the invariant after the call is the       *)
(* invariant at the ghost state g itself: the keep part by                   *)
(* S2N_IWF_KEEP_SUCC, the rest by the blindness lemma.                       *)
(*                                                                           *)
(* The tactics and lemmas are those of s2n_imw_flush_lift_proof.ml. The      *)
(* hypotheses left are those of that lift: the callee statement              *)
(* S2N_IWF_FLUSH_FAIR_WB and the blindness lemma S2N_IWF_BLIND.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_flush_lift_proof.ml";;

(* with everything sent, the flushed ghost state is the ghost state *)
let S2N_IWF0_WITH_S_ID = prove
 (`!g. s2n_imw_with_S g (tls_g_S g) = g`,
  GEN_TAC THEN
  MP_TAC(SPEC `g:tls_ghost` TLS_GHOST_EX) THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list`
   (X_CHOOSE_THEN `tr:tls_ev list`
   (X_CHOOSE_THEN `fl:tls_ev list`
   (X_CHOOSE_THEN `ri:tls_rec list`
   (X_CHOOSE_THEN `ro:tls_rec list`
   (X_CHOOSE_THEN `R:byte list`
   (X_CHOOSE_THEN `rest:byte list`
   (X_CHOOSE_THEN `S0:byte list`
   (X_CHOOSE_THEN `inp:byte list` SUBST_ALL_TAC))))))))) THEN
  REWRITE_TAC[s2n_imw_with_S; tls_g_S; tls_g_ss; tls_g_tr; tls_g_fl;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_inp]);;

let S2N_IWF0_FLUSHED_ID = prove
 (`!P g. tls_g_S g = tls_g_wire P g ==> s2n_imw_flushed P g = g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_imw_flushed] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[S2N_IWF0_WITH_S_ID]);;

(* with everything sent, the flushed ghost state is the ghost state *)
let S2N_IWF0_ID_TAC =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && lhand c = `tls_g_S g` &&
       has_const_named "tls_g_wire" (rand c)
    then ASSUME_TAC(MATCH_MP S2N_IWF0_FLUSHED_ID th) else NO_TAC);;

(* the invariant after the flush, for the ghost state itself *)
let S2N_IWF0_SUCC_INV_TAC =
  REWRITE_TAC[S2N_IWF_INV_SPLIT] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(fun bth -> if hsl_is_app "s2n_hsl_blind" bth then
      hsl_with_asm hsl_is_agree (fun ag ->
        MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
          (MP (SPEC `s':armstate` (REWRITE_RULE[s2n_hsl_blind] bth)) ag)))
      else NO_TAC) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(s2n_imw_spec S2N_IWF_KEEP_SUCC ["P",imwP]) THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(fun th ->
        FIRST_ASSUM(fun id ->
          if is_eq(concl id) &&
             has_const_named "s2n_imw_flushed" (lhand(concl id))
          then ACCEPT_TAC(REWRITE_RULE[id] th) else NO_TAC))]];;

(* the success outcome *)
let S2N_IWF0_SUCC_TAC =
  S2N_IWF_KEEP_FACTS_TAC THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    S2N_IWF0_SUCC_INV_TAC];;

(* the failure is impossible: the bytes pending are the empty list *)
let S2N_IWF0_REFUTE_TAC =
  FIRST_ASSUM(fun th -> if hsl_is_app "tls_inv_abs" th then
    ASSUME_TAC(MATCH_MP S2N_IWF_WIRE_SPLIT th) else NO_TAC) THEN
  SUBGOAL_THEN `F` (fun th -> CONTR_TAC th) THEN
  W(fun (asl,_) ->
    let ths = map snd asl in
    let fs = find (fun th -> let c = concl th in
      is_eq c && lhand c = `tls_g_S g` &&
      has_const_named "tls_g_wire" (rand c)) ths in
    let fw = find (fun th -> let c = concl th in
      is_eq c && has_const_named "tls_g_wire" (rand c) &&
      not (has_const_named "SUB_LIST" c) &&
      (try fst(dest_const(rator(rator(lhand c)))) = "APPEND"
       with _ -> false)) ths in
    let fm = find (fun th -> let c = concl th in
      try lhand c = `m:num` && fst(dest_const(rator(rator c))) = "<"
      with _ -> false) ths in
    let th3 = TRANS fw (SYM fs) in
    let th4 = REWRITE_RULE[LENGTH_APPEND]
                (AP_TERM `LENGTH:byte list->num` th3) in
    MP_TAC th4 THEN MP_TAC fm THEN ARITH_TAC);;

let S2N_IWF0_AFTER_TAC =
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IWF_BLIND_TAC THEN S2N_IWF_PRE_FACTS_TAC THEN
  S2N_IWF_OB1 THEN S2N_IWF_OB2 THEN S2N_IWF_OB3 THEN S2N_IWF_OB4 THEN
  S2N_IWF_OB5 THEN S2N_IWF_ARITH_TAC THEN S2N_IWF_NOV_FACTS_TAC THEN
  S2N_IWF_STACK_FACTS_TAC THEN S2N_IWF_FRAME_AGREE_TAC THEN
  S2N_IWF_PIECES_TAC THEN S2N_IWF_COMMON_TAC THEN S2N_IWF_KEEP_SAVE_TAC THEN
  S2N_IWF0_ID_TAC THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      S2N_IWF_CASES_TAC THENL [S2N_IWF0_SUCC_TAC; S2N_IWF0_REFUTE_TAC]];
    S2N_IWF_FRAME_TAC];;

let S2N_IWF0_TAC =
  S2N_IWF_INTRO_TAC THEN HSL_LIFT_TAC s2n_iwf_thm THEN
  CONJ_TAC THENL [S2N_IWF_ANT_TAC; S2N_IWF0_AFTER_TAC];;

let S2N_IMR_FLUSH0 = prove(S2N_IMR_FLUSH0_STMT, S2N_IWF0_TAC);;
