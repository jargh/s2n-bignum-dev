(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN THE SPECIAL CASES OF THE READ DRIVER: *)
(* the proof of S2N_RRS_CALL (s2n_rrs_call_spec.ml) by the lift of the       *)
(* statement of the callee (s2n_read_full_record_prefix_spec.ml) at the      *)
(* instance of its variables in the terms of the state at its entry, with    *)
(* the three premises S2N_RRS_ANT, S2N_RRS_FRAME and S2N_RRS_POSTQ of        *)
(* s2n_rrs_call_stmts_spec.ml, in the manner of the proof of the other       *)
(* piece of the call (s2n_rio_rd_tls_proof.ml): the lift lemma takes a       *)
(* function from the witnesses and the state at the entry to the instance of *)
(* the callee; every ghost of the callee is the term of its definition in    *)
(* the reads of the state, the seven witnesses are the components of one     *)
(* variable w. The premise on the frame is proved here from the lemma on     *)
(* the frame of the callee (s2n_rrs_call_lemmas.ml); the other two are       *)
(* hypotheses of the theorem.                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_call_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_call_lemmas.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_pure.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_lift.ml";;

(* ------------------------------------------------------------------------- *)
(* The lift lemma (the lemma of the other piece of the call).                *)
(* ------------------------------------------------------------------------- *)

let rrs_has_const n tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = n)) tm;;

(* prove a goal with assumptions by a tactic, as prove does for a goal       *)
(* without (usable when a theorem is assumed: no VALID check)                *)

let rrs_prove (asl:(string*thm) list) (c:term) (tac:tactic) : thm =
  let gs = mk_goalstate (asl,c) in
  let (_,sgs,just) = by tac gs in
  if sgs = [] then just null_inst []
  else failwith "rrs_prove: unsolved goals";;

let S2N_RRS_LIFTX = prove
 (`!step (P:A->bool) (W:B->A->bool) (P':B->A->A->bool) Q (Q':B->A->A->bool)
    (C:A->A->bool) (C':B->A->A->A->bool).
     (!s. P s ==> ?w. W w s /\ P' w s s) /\
     (!w s0. W w s0 ==> ensures step (P' w s0) (Q' w s0) (C' w s0)) /\
     (!w s s'. P s /\ W w s /\ Q' w s s' /\ C' w s s s' ==> Q s' /\ C s s')
     ==> ensures step P Q C`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "H1")
    (CONJUNCTS_THEN2 (LABEL_TAC "H2") (LABEL_TAC "H3"))) THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?w:B. (W:B->A->bool) w s /\ (P':B->A->A->bool) w s s`
    (X_CHOOSE_THEN `w:B` STRIP_ASSUME_TAC) THENL
   [USE_THEN "H1" (fun th -> MATCH_MP_TAC th THEN FIRST_ASSUM ACCEPT_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `eventually step (\s':A. (Q':B->A->A->bool) w s s' /\
                           (C':B->A->A->A->bool) w s s s') s`
  MP_TAC THENL
   [USE_THEN "H2" (MP_TAC o SPECL [`w:B`; `s:A`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:A`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  X_GEN_TAC `s':A` THEN BETA_TAC THEN STRIP_TAC THEN
  USE_THEN "H3" (MP_TAC o SPECL [`w:B`; `s:A`; `s':A`]) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The definitions of the ghosts as terms in the reads of s, fully expanded  *)
(* (the definitions refer to each other).                                    *)
(* ------------------------------------------------------------------------- *)

let rrs_defined = map fst rrs_tbl_terms;;

let rrs_expand (t:term) : term =
  let rec go n t =
    if n = 0 then failwith "rrs_expand: no fixpoint" else
    let sub = mapfilter (fun v ->
      let nm = fst(dest_var v) in
      if List.mem nm rrs_defined && v = rrs_t2v nm
      then (List.assoc nm rrs_tbl_terms,v) else failwith "no") (frees t) in
    if sub = [] then t else go (n-1) (vsubst sub t) in
  go 40 t;;

let rrs_exp_tbl = map (fun (n,t) -> (n,rrs_expand t)) rrs_tbl_terms;;

(* ------------------------------------------------------------------------- *)
(* The witnesses: one variable w of the product of their types, and the      *)
(* term for each variable of the statements at the state s0.                 *)
(* ------------------------------------------------------------------------- *)

let rrs_s0 = `s0:armstate`;;
let rrs_wty = end_itlist (fun a b -> mk_type("prod",[a;b]))
                         (map type_of rrs_ws);;
let rrs_w = mk_var("w",rrs_wty);;
let rrs_projs (w:term) : term list =
  let rec go n t =
    if n = 6 then [t]
    else (mk_icomb(`FST`,t)) :: go (n+1) (mk_icomb(`SND`,t)) in
  go 0 w;;
let rrs_wtuple = end_itlist (curry mk_pair) rrs_ws;;

let rrs_inst_term (v:term) (w:term) (s0:term) : term =
  let nm = fst(dest_var v) in
  if List.mem_assoc nm rrs_exp_tbl
  then vsubst [s0,`s:armstate`] (List.assoc nm rrs_exp_tbl)
  else
    try let i = index nm rrs_ws_names in
        if mem v rrs_ws then el i (rrs_projs w) else v
    with Failure _ -> v;;

(* a term of the statements at the instance: its free variables replaced     *)

let rrs_inst_at (t:term) (w:term) (s0:term) : term =
  vsubst (map (fun v -> (rrs_inst_term v w s0,v)) (frees t)) t;;

(* ------------------------------------------------------------------------- *)
(* The callee at the instance, and the instance of the lift lemma.           *)
(* ------------------------------------------------------------------------- *)

let rrs_t2th =
  INST_TYPE rrs_tyinst
    S2N_READ_FULL_RECORD_PREFIX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let rrs_t2args w s0 =
  map (fun v0 -> rrs_inst_term (rrs_rename_var v0) w s0) rrs_t2vars0;;
let rrs_t2inst =
  CONV_RULE (DEPTH_CONV BETA_CONV) (SPECL (rrs_t2args rrs_w rrs_s0) rrs_t2th);;

let (rrs_i_hyp,rrs_i_ens) = dest_imp (concl rrs_t2inst);;
let (rrs_i_c,rrs_i_args) = strip_comb rrs_i_ens;;
let rrs_i_pre = el 1 rrs_i_args and rrs_i_post = el 2 rrs_i_args
and rrs_i_frame = el 3 rrs_i_args;;
let rrs_i_side = rrs_inst_at rrs_side_tm rrs_w rrs_s0;;

let rrs_abs2 w s0 b = mk_abs(w,mk_abs(s0,b));;
let rrs_lx_P = mk_abs(rrs_s,rrs_mid_tm);;
let rrs_lx_W = rrs_abs2 rrs_w rrs_s0 (mk_conj(rrs_i_hyp,rrs_i_side));;
let rrs_lx_P' = rrs_abs2 rrs_w rrs_s0 rrs_i_pre;;
let rrs_lx_Q' = rrs_abs2 rrs_w rrs_s0 rrs_i_post;;
let rrs_lx_C' = rrs_abs2 rrs_w rrs_s0 rrs_i_frame;;

let rrs_liftx_inst =
  SPECL [rrs_t2step; rrs_lx_P; rrs_lx_W; rrs_lx_P'; rrs_cl_post; rrs_lx_Q';
         rrs_cl_frame; rrs_lx_C']
   (INST_TYPE [`:armstate`,`:A`; rrs_wty,`:B`] S2N_RRS_LIFTX);;
let [rrs_lx_p1; rrs_lx_p2; rrs_lx_p3] =
  conjuncts (fst(dest_imp(concl rrs_liftx_inst)));;

(* the arguments of the three statements (their variables in order) *)

let rrs_stmt_args (stmt:term) (w:term) (s0:term) =
  map (fun v -> rrs_inst_term v w s0) (fst(strip_forall stmt));;

let rrs_h0_tm = s2n_rio_hyps;;

(* ------------------------------------------------------------------------- *)
(* Premise 2: the callee at the instance.                                    *)
(* ------------------------------------------------------------------------- *)

let rrs_prem2 =
  rrs_prove [] rrs_lx_p2
    (CONV_TAC(DEPTH_CONV BETA_CONV) THEN GEN_TAC THEN GEN_TAC THEN
     DISCH_THEN(fun th -> ACCEPT_TAC (MP rrs_t2inst (CONJUNCT1 th))));;

(* ------------------------------------------------------------------------- *)
(* Premise 1: from S2N_RRS_ANT.                                              *)
(* ------------------------------------------------------------------------- *)

let rrs_ant_inst =
  CONV_RULE (DEPTH_CONV BETA_CONV)
    (SPECL (rrs_stmt_args S2N_RRS_ANT_STMT rrs_w rrs_s) S2N_RRS_ANT);;

let rrs_prem1 =
  rrs_prove [("h0",ASSUME rrs_h0_tm)] rrs_lx_p1
    (CONV_TAC(DEPTH_CONV BETA_CONV) THEN X_GEN_TAC `s:armstate` THEN
     DISCH_TAC THEN MP_TAC rrs_ant_inst THEN
     ANTS_TAC THENL
      [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
       CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]];
       ALL_TAC] THEN
     DISCH_THEN(fun th ->
       let rec choose th vs = match vs with
           [] -> ASSUME_TAC th
         | v::rest -> X_CHOOSE_THEN v (fun th' -> choose th' rest) th in
       choose th rrs_ws) THEN
     EXISTS_TAC rrs_wtuple THEN
     PURE_REWRITE_TAC[FST; SND] THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The premise on the frame, S2N_RRS_FRAME_STMT, from the lemma on the frame *)
(* of the callee: the callee is called with the status of the record 0 (the  *)
(* head invariant), so that its frame is that of the other branch.           *)
(* ------------------------------------------------------------------------- *)

let rrs_def_of (defs:thm) (n:string) : thm =
  find (fun th -> let l = lhs(concl th) in is_var l && fst(dest_var l) = n)
       (s2n_rrs_flat defs);;

let rrs_frame_th = rrs_prove [] S2N_RRS_FRAME_STMT
  (REPEAT GEN_TAC THEN
   DISCH_THEN(fun th ->
     let hy = CONJUNCT1 th in
     let r1 = CONJUNCT2 th in
     let mid = CONJUNCT1 r1 in
     let r2 = CONJUNCT2 r1 in
     let defs = CONJUNCT1 r2 in
     let r3 = CONJUNCT2 r2 in
     let r4 = CONJUNCT2 r3 in
     let side = s2n_rrs_flat (CONJUNCT1 r4) in
     let fr = CONJUNCT2 r4 in
     let envf = s2n_rrs_flat (MATCH_MP S2N_RRS_ENVF (CONJUNCT1 hy)) in
     let sk_le = el 2 envf in
     let zero = MATCH_MP S2N_RRS_ZERO_APART (el 1 envf) in
     let cbw_le =
       (fun l -> CONJ (find (fun th -> concl th = `256 <= cbw`) l)
                         (find (fun th -> concl th = `cbw <= 120000`) l))
         (s2n_rrs_flat hy) in
     let isv0 =
       MP (MP (SPECL (s2n_rio_vars @ [`s:armstate`]) S2N_RRS_ISV0) hy) mid in
     let isv_is0 = TRANS (rrs_def_of defs "isv") isv0 in
     let n1 = rrs_prove [("a",isv_is0)] `~(isv = word 1:int32)`
       (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV) in
     let fr' = REWRITE_RULE [n1; rrs_def_of defs "regions2";
                             rrs_def_of defs "sp2"; rrs_def_of defs "skh";
                             rrs_def_of defs "ssl2"] fr in
     let ok = el 0 side and exconn = el 1 side and exp = el 2 side
     and seqp_c = el 3 side and mac_c = el 4 side in
     let bl = rand(concl ok) in
     let inside = REWRITE_RULE [MAP] (
       MP (SPECL [`sk:num`; `cbw:num`; `stackpointer:int64`; `tlsb:int64`;
                  `ka:int64`; `kl:num`; `io:int64`; `iol:num`; `eloc:int64`;
                  `regions:(int64#num)list`; bl; `conn:int64`; rrs_t2v "p";
                  rrs_t2v "seqp"; rrs_t2v "mac"] S2N_RRS_FRAME_INSIDE)
          (end_itlist CONJ [sk_le; cbw_le; zero; exconn; exp; seqp_c; mac_c;
                            ok])) in
     ACCEPT_TAC (MP (SPECL [`s:armstate`; `s':armstate`] inside) fr')));;

(* ------------------------------------------------------------------------- *)
(* Premise 3: from S2N_RRS_POSTQ (the postcondition) and the frame           *)
(* (S2N_RRS_FRAME).                                                          *)
(* ------------------------------------------------------------------------- *)

let rrs_postq_inst =
  CONV_RULE (DEPTH_CONV BETA_CONV)
    (SPECL (rrs_stmt_args S2N_RRS_POSTQ_STMT rrs_w rrs_s) S2N_RRS_POSTQ);;
let rrs_frame_inst =
  CONV_RULE (DEPTH_CONV BETA_CONV)
    (SPECL (rrs_stmt_args S2N_RRS_FRAME_STMT rrs_w rrs_s) rrs_frame_th);;

let rrs_prem3 =
  rrs_prove [("h0",ASSUME rrs_h0_tm)] rrs_lx_p3
    (CONV_TAC(DEPTH_CONV BETA_CONV) THEN
     MAP_EVERY X_GEN_TAC [rrs_w; rrs_s; rrs_s'] THEN
     DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mid")
       (CONJUNCTS_THEN2 (LABEL_TAC "hyp")
         (CONJUNCTS_THEN2 (LABEL_TAC "post") (LABEL_TAC "frame")))) THEN
     CONJ_TAC THENL
      [MP_TAC rrs_postq_inst THEN ANTS_TAC THENL
        [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
         CONJ_TAC THENL [USE_THEN "mid" ACCEPT_TAC; ALL_TAC] THEN
         CONJ_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
         CONJ_TAC THENL [USE_THEN "hyp" (ACCEPT_TAC o CONJUNCT1); ALL_TAC] THEN
         CONJ_TAC THENL [USE_THEN "hyp" (ACCEPT_TAC o CONJUNCT2); ALL_TAC] THEN
         CONJ_TAC THENL [USE_THEN "post" ACCEPT_TAC;
                         USE_THEN "frame" ACCEPT_TAC];
         DISCH_THEN ACCEPT_TAC];
       MP_TAC rrs_frame_inst THEN ANTS_TAC THENL
        [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
         CONJ_TAC THENL [USE_THEN "mid" ACCEPT_TAC; ALL_TAC] THEN
         CONJ_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
         CONJ_TAC THENL [USE_THEN "hyp" (ACCEPT_TAC o CONJUNCT1); ALL_TAC] THEN
         CONJ_TAC THENL [USE_THEN "hyp" (ACCEPT_TAC o CONJUNCT2); ALL_TAC] THEN
         USE_THEN "frame" ACCEPT_TAC;
         DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The statement of the call.                                                *)
(* ------------------------------------------------------------------------- *)

let rrs_call_th =
  MP rrs_liftx_inst (end_itlist CONJ [rrs_prem1; rrs_prem2; rrs_prem3]);;

let S2N_RRS_CALL = prove(S2N_RRS_CALL_STMT,
  MAP_EVERY X_GEN_TAC s2n_rio_vars THEN DISCH_TAC THEN
  ACCEPT_TAC rrs_call_th);;
