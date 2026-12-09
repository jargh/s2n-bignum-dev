(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The call of s2n_read_full_record of s2n_handshake_read_io (RD_TLS) for    *)
(* the streams that are not of the special classes: the segment that sets    *)
(* the arguments of the call and calls (S2N_RRS_ENTRY, shared with           *)
(* RD_SPECIAL), then the callee (T2) at the instance of its variables in the *)
(* terms of the state at its entry, by the lift lemma S2N_RRT_LIFTX of       *)
(* s2n_rrt_lemmas.ml. The three premises of the lift (the hypotheses and     *)
(* the precondition of T2 at the instance, the frame, the postcondition:     *)
(* S2N_RRT_ANT, S2N_RRT_FRAME and S2N_RRT_POSTQ of s2n_rrt_stmts_spec.ml)    *)
(* are stated with the variables of T2 as variables with their definitions   *)
(* as hypotheses; here they are instantiated with the definitions (every     *)
(* ghost a term in the reads of the state s at the entry, the seven          *)
(* witnesses the components of one variable w of a product type).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* The witnesses: one variable w of the product of their types, and the      *)
(* term for each variable of the statements at the state s0.                 *)
(* ------------------------------------------------------------------------- *)

let rrt_s0 = `s0:armstate`;;
let rrt_wty = end_itlist (fun a b -> mk_type("prod",[a;b]))
                         (map type_of rrt_ws);;
let rrt_w = mk_var("w",rrt_wty);;
let rrt_projs (w:term) : term list =
  let rec go n t =
    if n = 6 then [t]
    else (mk_icomb(`FST`,t)) :: go (n+1) (mk_icomb(`SND`,t)) in
  go 0 w;;
let rrt_wtuple = end_itlist (curry mk_pair) rrt_ws;;

let rrt_inst_term (v:term) (w:term) (s0:term) : term =
  let nm = fst(dest_var v) in
  if List.mem_assoc nm rrt_exp_tbl
  then vsubst [s0,`s:armstate`] (List.assoc nm rrt_exp_tbl)
  else
    try let i = index nm rrt_ws_names in
        if mem v rrt_ws then el i (rrt_projs w) else v
    with Failure _ -> v;;

(* a term of the statements at the instance: its free variables replaced    *)

let rrt_inst_at (t:term) (w:term) (s0:term) : term =
  vsubst (map (fun v -> (rrt_inst_term v w s0,v)) (frees t)) t;;

(* ------------------------------------------------------------------------- *)
(* T2 at the instance, and the instance of the lift lemma.                   *)
(* ------------------------------------------------------------------------- *)

let rrt_t2th =
  INST_TYPE rrt_tyinst
    S2N_READ_FULL_RECORD_HEAP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let rrt_t2args w s0 =
  map (fun v0 -> rrt_inst_term (rrt_rename_var v0) w s0) rrt_t2vars0;;
let rrt_t2inst =
  CONV_RULE (DEPTH_CONV BETA_CONV) (SPECL (rrt_t2args rrt_w rrt_s0) rrt_t2th);;

let (rrt_i_hyp,rrt_i_ens) = dest_imp (concl rrt_t2inst);;
let (rrt_i_c,rrt_i_args) = strip_comb rrt_i_ens;;
let rrt_i_pre = el 1 rrt_i_args and rrt_i_post = el 2 rrt_i_args
and rrt_i_frame = el 3 rrt_i_args;;

let rrt_abs2 w s0 b = mk_abs(w,mk_abs(s0,b));;
let rrt_i_side = vsubst [rrt_s0,`s:armstate`]
                        (rrt_inst_at rrt_side_tm rrt_w rrt_s0);;
let rrt_lx_P = mk_abs(rrt_s,rrt_mid_tm);;
let rrt_lx_W = rrt_abs2 rrt_w rrt_s0 (mk_conj(rrt_i_hyp,rrt_i_side));;
let rrt_lx_P' = rrt_abs2 rrt_w rrt_s0 rrt_i_pre;;
let rrt_lx_Q' = rrt_abs2 rrt_w rrt_s0 rrt_i_post;;
let rrt_lx_C' = rrt_abs2 rrt_w rrt_s0 rrt_i_frame;;

let rrt_liftx_inst =
  SPECL [rrt_t2step; rrt_lx_P; rrt_lx_W; rrt_lx_P'; rrt_rd_post; rrt_lx_Q';
         rrt_rd_frame; rrt_lx_C']
   (INST_TYPE [`:armstate`,`:A`; rrt_wty,`:B`] S2N_RRT_LIFTX);;
let [rrt_lx_p1; rrt_lx_p2; rrt_lx_p3] =
  conjuncts (fst(dest_imp(concl rrt_liftx_inst)));;

(* the arguments of the three statements (their variables in order) *)

let rrt_stmt_args (stmt:term) (w:term) (s0:term) =
  map (fun v -> rrt_inst_term v w s0) (fst(strip_forall stmt));;

let rrt_h0_tm = s2n_rio_hyps;;

(* ------------------------------------------------------------------------- *)
(* Premise 2: T2 at the instance.                                            *)
(* ------------------------------------------------------------------------- *)

let rrt_prem2 =
  rrt_prove [] rrt_lx_p2
    (CONV_TAC(DEPTH_CONV BETA_CONV) THEN GEN_TAC THEN GEN_TAC THEN
     DISCH_THEN(fun th -> ACCEPT_TAC (MP rrt_t2inst (CONJUNCT1 th))));;

(* ------------------------------------------------------------------------- *)
(* Premise 1: from S2N_RRT_ANT.                                              *)
(* ------------------------------------------------------------------------- *)

let rrt_ant_inst =
  CONV_RULE (DEPTH_CONV BETA_CONV)
    (SPECL (rrt_stmt_args S2N_RRT_ANT_STMT rrt_w rrt_s) S2N_RRT_ANT);;

let rrt_prem1 =
  rrt_prove [("h0",ASSUME rrt_h0_tm)] rrt_lx_p1
    (CONV_TAC(DEPTH_CONV BETA_CONV) THEN X_GEN_TAC `s:armstate` THEN
     DISCH_TAC THEN MP_TAC rrt_ant_inst THEN
     ANTS_TAC THENL
      [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
       CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]];
       ALL_TAC] THEN
     DISCH_THEN(fun th ->
       let rec choose th vs = match vs with
           [] -> ASSUME_TAC th
         | v::rest -> X_CHOOSE_THEN v (fun th' -> choose th' rest) th in
       choose th rrt_ws) THEN
     EXISTS_TAC rrt_wtuple THEN
     PURE_REWRITE_TAC[FST; SND] THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* Premise 3: from S2N_RRT_POSTQ (the postcondition) and S2N_RRT_FRAME.      *)
(* ------------------------------------------------------------------------- *)

let rrt_postq_inst =
  CONV_RULE (DEPTH_CONV BETA_CONV)
    (SPECL (rrt_stmt_args S2N_RRT_POSTQ_STMT rrt_w rrt_s) S2N_RRT_POSTQ);;
let rrt_frame_inst =
  CONV_RULE (DEPTH_CONV BETA_CONV)
    (SPECL (rrt_stmt_args S2N_RRT_FRAME_STMT rrt_w rrt_s) S2N_RRT_FRAME);;

let rrt_prem3 =
  rrt_prove [("h0",ASSUME rrt_h0_tm)] rrt_lx_p3
    (CONV_TAC(DEPTH_CONV BETA_CONV) THEN
     MAP_EVERY X_GEN_TAC [rrt_w; rrt_s; rrt_s'] THEN
     DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "mid")
       (CONJUNCTS_THEN2 (LABEL_TAC "hyp")
         (CONJUNCTS_THEN2 (LABEL_TAC "post") (LABEL_TAC "frame")))) THEN
     CONJ_TAC THENL
      [MP_TAC rrt_postq_inst THEN ANTS_TAC THENL
        [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
         CONJ_TAC THENL [USE_THEN "mid" ACCEPT_TAC; ALL_TAC] THEN
         CONJ_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
         CONJ_TAC THENL [USE_THEN "hyp" (ACCEPT_TAC o CONJUNCT1); ALL_TAC] THEN
         CONJ_TAC THENL [USE_THEN "hyp" (ACCEPT_TAC o CONJUNCT2); ALL_TAC] THEN
         CONJ_TAC THENL [USE_THEN "post" ACCEPT_TAC;
                         USE_THEN "frame" ACCEPT_TAC];
         DISCH_THEN ACCEPT_TAC];
       MP_TAC rrt_frame_inst THEN ANTS_TAC THENL
        [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
         CONJ_TAC THENL [USE_THEN "mid" ACCEPT_TAC; ALL_TAC] THEN
         CONJ_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
         CONJ_TAC THENL [USE_THEN "hyp" (ACCEPT_TAC o CONJUNCT1); ALL_TAC] THEN
         CONJ_TAC THENL [USE_THEN "hyp" (ACCEPT_TAC o CONJUNCT2); ALL_TAC] THEN
         USE_THEN "frame" ACCEPT_TAC;
         DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The piece: the entry segment, then the call.                              *)
(* ------------------------------------------------------------------------- *)

let rrt_call_th =
  MP rrt_liftx_inst (end_itlist CONJ [rrt_prem1; rrt_prem2; rrt_prem3]);;

let S2N_RIO_RD_TLS = prove(S2N_RIO_RD_TLS_STMT,
  MAP_EVERY X_GEN_TAC s2n_rio_vars THEN DISCH_TAC THEN
  MATCH_MP_TAC ENSURES_TRANS_SIMPLE THEN EXISTS_TAC rrt_lx_P THEN
  CONJ_TAC THENL
   [W(fun (asl,w) -> ACCEPT_TAC (S2N_HSL_FRAME_IDEMPOT_RULE (rand w)));
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ACCEPT_TAC (MP (SPECL (s2n_rio_vars @ [rrt_extra_tm]) S2N_RRS_ENTRY)
                   (ASSUME s2n_rio_hyps));
    ACCEPT_TAC rrt_call_th]);;
