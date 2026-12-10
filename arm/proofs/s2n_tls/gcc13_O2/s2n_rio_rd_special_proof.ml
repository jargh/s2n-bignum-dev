(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PIECE S2N_RIO_RD_SPECIAL OF THE READ DRIVER s2n_handshake_read_io:    *)
(* the call of s2n_read_full_record when the stream starts with a byte of    *)
(* 128 or more (an SSLv2 record) or its record header has a length above     *)
(* 16384, or the ghost state is in the class X14 (the cases of the           *)
(* statement of s2n_rio_stmts_spec.ml).                                      *)
(*                                                                           *)
(* The proof is in two cases. When the connection already holds the first    *)
(* byte of the special stream (rest not empty, the first byte of an SSLv2    *)
(* record) or the five bytes of a header with a long length, or the ghost    *)
(* state is in X14, the escape of the driver holds at the entry              *)
(* (S2N_RRS_ESCAPE_E0 of s2n_rrs_pure.ml: no code runs; the ghost state g    *)
(* itself is the witness: the abstract machine leaves by the exit class X0,  *)
(* X11 or X14 when the bytes are read). Otherwise fewer than five            *)
(* bytes are pending and the code runs: the four instructions that set the   *)
(* arguments and call (S2N_RRS_ENTRY, s2n_rrs_entry_proof.ml) and the call   *)
(* (S2N_RRS_CALL, s2n_rrs_call_spec.ml: assumed there), joined by the        *)
(* sequencing at the entry of the callee. The theorem has as hypotheses the  *)
(* blindness lemma of the head invariant of the entry segment and the        *)
(* statement of the call.                                                    *)
(*                                                                           *)
(* The lemmas about the ghost states that the cases need (the exits X0 and   *)
(* X11, the escape) are in s2n_rrs_pure.ml.                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_call_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_pure.ml";;

(* ------------------------------------------------------------------------- *)
(* The cases of the piece: the escape already holds at the entry (E0), or    *)
(* fewer than five bytes are pending.                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_rrs_e0_t =
  `s2n_rio_cond_ssl2 g /\ ~(tls_g_rest g = []) \/
   s2n_rio_cond_x11 g /\ 5 <= LENGTH (tls_g_rest g) \/
   tls_x14 P cfg (tls_g_R g) (tls_g_S g)`;;

let S2N_RRS_NOT_E0 = prove
 (`!a b c (rest:byte list).
     (a \/ b \/ c) /\
     ~(a /\ ~(rest = []) \/ b /\ 5 <= LENGTH rest \/ c)
     ==> LENGTH rest < 5`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `rest:byte list = []` THEN
  ASM_REWRITE_TAC[LENGTH] THEN
  TRY ARITH_TAC THEN MESON_TAC[NOT_LE]);;

(* the call is under the special class (the stream is a special one) when  *)
(* the escape does not hold at the entry                                     *)

let S2N_RRS_NOT_E0A = prove
 (`!a b c (rest:byte list).
     (a \/ b \/ c) /\
     ~(a /\ ~(rest = []) \/ b /\ 5 <= LENGTH rest \/ c)
     ==> a \/ b`,
  MESON_TAC[]);;

let S2N_RRS_SPLIT_TAC =
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (s2n_rrs_flat th));;

let S2N_RRS_FOLD_RULE =
  CONV_RULE(DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_ADD_CONV);;

(* from a statement ensures P Q C (the instance of a lemma of a segment at   *)
(* the hypotheses) to the goal whose precondition and postcondition imply    *)
(* those of the instance                                                     *)

let S2N_RRS_LIFT_TAC (mk_th: (string*thm) list -> thm) : tactic =
  W(fun (asl,w) ->
    let th = S2N_RRS_FOLD_RULE (mk_th asl) in
    let args = snd(strip_comb(concl th)) in
    let ps = el 1 args and qs = el 2 args in
    let fold = CONV_TAC(DEPTH_CONV BETA_CONV THENC
                        DEPTH_CONV NUM_ADD_CONV) in
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
    EXISTS_TAC ps THEN EXISTS_TAC qs THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN fold THEN CONV_TAC TAUT;
      GEN_TAC THEN fold THEN CONV_TAC TAUT;
      ACCEPT_TAC th]);;

let s2n_rrs_newpre =
  list_mk_conj (conjuncts s2n_rio_rd_pre_t @ [s2n_rrs_case_t]);;

let s2n_rrs_fold t = rand(concl(DEPTH_CONV NUM_ADD_CONV t));;

(* the state at the entry of the callee without its first two conjuncts      *)
(* (the program and the pc), with the case                                   *)

let s2n_rrs_q_body =
  s2n_rrs_fold (list_mk_conj (tl (tl (conjuncts s2n_rrs_mid_t)) @
                              [s2n_rrs_case_t]));;

(* ------------------------------------------------------------------------- *)
(* The piece.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_RD_SPECIAL = prove(S2N_RIO_RD_SPECIAL_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_RIO_ENSURES_CASES THEN
  EXISTS_TAC (mk_abs(`s:armstate`,s2n_rrs_e0_t)) THEN CONJ_TAC THENL
   [(* the escape holds at the entry *)
    MATCH_MP_TAC ENSURES_ALREADY THEN CONJ_TAC THENL
     [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN S2N_RRS_SPLIT_TAC THEN
      DISJ1_TAC THEN MATCH_MP_TAC S2N_RRS_ESCAPE_E0 THEN
      FIRST_ASSUM(fun th ->
        if has_const_named "s2n_drv_head" (concl th) then
          STRIP_ASSUME_TAC(MATCH_MP S2N_RRS_HEAD_TIES th) else NO_TAC) THEN
      ASM_REWRITE_TAC[];
      CONV_TAC(RAND_CONV ALLOC_FRAME_CANON_CONV) THEN
      ALLOC_SUBSUMED_ID_TAC];
    (* the call *)
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC (mk_abs(`s:armstate`,s2n_rrs_newpre)) THEN CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN S2N_RRS_SPLIT_TAC THEN
      REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      FIRST
       [MATCH_MP_TAC S2N_RRS_NOT_E0 THEN
        EXISTS_TAC `s2n_rio_cond_ssl2 g` THEN
        EXISTS_TAC `s2n_rio_cond_x11 g` THEN
        EXISTS_TAC `tls_x14 P cfg (tls_g_R g) (tls_g_S g)` THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC S2N_RRS_NOT_E0A THEN
        EXISTS_TAC `tls_x14 P cfg (tls_g_R g) (tls_g_S g)` THEN
        EXISTS_TAC `tls_g_rest g` THEN ASM_REWRITE_TAC[]];
      CONV_TAC(DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_ADD_CONV) THEN
      S2N_RRS_SEQ_TAC `pc + 513616` (mk_abs(`s:armstate`,s2n_rrs_q_body)) THEN
      CONJ_TAC THENL
       [S2N_RRS_LIFT_TAC
          (fun asl -> S2N_RRS_INST S2N_RRS_ENTRY [s2n_rrs_case_t] asl);
        S2N_RRS_LIFT_TAC
          (fun asl -> S2N_RRS_INST S2N_RRS_CALL [] asl)]]]);;
