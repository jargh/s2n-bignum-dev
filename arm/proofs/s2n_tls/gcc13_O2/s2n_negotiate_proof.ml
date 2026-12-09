(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_negotiate(conn, blocked) in the image: the proof of its statement     *)
(* (s2n_negotiate_spec.ml) from the code of the wrapper (the lemmas of       *)
(* s2n_negw_narrow_proof.ml: its prefix, the piece after the call, the two   *)
(* ends), the statement of s2n_negotiate_impl (s2n_negotiate_impl_spec.ml)   *)
(* as a hypothesis, and the obligations of s2n_negw_glue.ml. The stages:     *)
(* the lifts of the pieces to the statement, and the chain of the stages.    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_narrow_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negw_glue.ml";;


(* ------------------------------------------------------------------------- *)
(* Stage 1: the prefix, up to the call of s2n_negotiate_impl (the flag       *)
(* set, the first reading of the clock and the first checkpoint). The        *)
(* lemma of the code of the wrapper (s2n_negw_narrow_proof.ml) is lifted     *)
(* to the invariant of the statement.                                        *)
(* ------------------------------------------------------------------------- *)

(* stage 1: the prefix of s2n_negotiate up to the call of s2n_negotiate_impl *)


(* premise 2 of stage 1: the tactic *)
let negw_stage1_prem2 =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THEN
  negw_inv_parts_tac THEN negw_env_tac THEN negw_geom_tac `s:armstate` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
    `ea:int64`; `el:num`; `ev:num`; `s:armstate`] S2N_NEGW_KEPT_OF_ENV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[s2n_negw_kept] THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_srv_mem" th then
      ASSUME_TAC(MATCH_MP S2N_NEGW_MEM_FLAG0 th) else NO_TAC) THEN
  FIRST_ASSUM(fun th -> if negw_has_head "s2n_cfg_ok" th then
      STRIP_ASSUME_TAC(MATCH_MP S2N_NEGW_CFG_OK_EXT th) else NO_TAC) THEN
  MP_TAC S2N_NEGW_OBL_CFGSEP THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]
    THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  EXISTS_TAC `read (memory :> bytes64 (word_add conn (word 4256))) s` THEN
  EXISTS_TAC `read (memory :> bytes8 (word_add conn (word 92))) s` THEN
  EXISTS_TAC `read (memory :> bytes64 (word_add conn (word 8))) s` THEN
  EXISTS_TAC `read (memory :> bytes64 (word_add (read (memory :> bytes64
    (word_add conn (word 8))) s) (word 464))) s` THEN
  ASM_REWRITE_TAC[];;

let narrow1 = SPECL [`pc:num`; `returnaddress:int64`; `stackpointer:int64`;
  `conn:int64`; `blocked:int64`; `imp "__tls_get_addr":int64`; `imp
  "clock_gettime":int64`; `tlsb:int64`; `eloc:int64`; `ea:int64`; `el:num`;
  `ev:num`; `x19_0:int64`; `x20_0:int64`; `x21_0:int64`; `x22_0:int64`;
  `x29_0:int64`] S2N_NEGW_PREFIX;;

let negw_flip_P_tac =
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhs(concl th) = `P:tls_prims` then ASSUME_TAC(SYM th)
    else NO_TAC);;

let negw_common_tac =
  negw_inv_parts_tac THEN negw_env_tac THEN negw_static_tac `s:armstate` THEN
  (SUBGOAL_THEN `s2n_negw_agree (s2n_negw_win stackpointer conn tlsb eloc) s
    s'` ASSUME_TAC THENL [negw_agree_tac; ALL_TAC]) THEN
  negw_heap_keep_tac `h:H` `s:armstate` `s':armstate` THEN
  (MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
    `ea:int64`; `el:num`; `ev:num`; `s:armstate`] S2N_NEGW_KEPT_OF_ENV) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
  (MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `ea:int64`; `el:num`; `ev:num`;
    `s2n_negw_win stackpointer conn tlsb eloc`; `s:armstate`; `s':armstate`]
    S2N_NEGW_KEPT_AGREE) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
  (SUBGOAL_THEN `read (memory :> bytes(io,iol)) s' = read (memory :>
    bytes(io,iol)) s` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_AGREE_BYTES THEN
      EXISTS_TAC `s2n_negw_win stackpointer conn tlsb eloc` THEN
        ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  negw_narrow_regs_tac `s:armstate` `s':armstate`;;

let negw_stage1_caseA =
  (MP_TAC S2N_NEGW_OBL_FL1 THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC])
    THEN
  CONJ_TAC THENL [DISJ1_TAC THEN REWRITE_TAC[s2n_negw_mid1] THEN
    ASM_REWRITE_TAC[]; negw_frame_tac NEGW_CC_IDEM];;

let negw_stage1_caseB =
  (SUBGOAL_THEN `tls_step P cfg fair_r fair_w g g OcFailed` ASSUME_TAC THENL
     [MATCH_MP_TAC TLS_STEP_FAILED_REFL THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  CONJ_TAC THENL
     [DISJ2_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `h:H` THEN EXISTS_TAC `g:tls_ghost` THEN EXISTS_TAC `OcFailed`
        THEN
      REWRITE_TAC[s2n_neg_post; TLS_OC_DISTINCT] THEN ASM_REWRITE_TAC[];
      negw_frame_tac NEGW_CC_IDEM];;

let negw_stage1_prem3 =
  REPEAT GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN negw_common_tac THENL
   [negw_stage1_caseA; negw_stage1_caseB];;

let S2N_NEGW_STAGE1 = prove(S2N_NEGW_STAGE1_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN negw_flip_P_tac THEN
  negw_lift_tac narrow1 THEN
  CONJ_TAC THENL [negw_stage1_prem2; negw_stage1_prem3]);;


(* ------------------------------------------------------------------------- *)
(* Stage 2: the call of s2n_negotiate_impl (its statement as a               *)
(* hypothesis); the outcomes failed, exit and the unclaimed states           *)
(* are the postcondition of the wrapper, done and blocked go on.             *)
(* ------------------------------------------------------------------------- *)

(* stage 2: the call of s2n_negotiate_impl *)



(* the statement of s2n_negotiate_impl at the call: the stack pointer is 112
   below, it returns 88 bytes into s2n_negotiate, and the saved registers
   are those that the prologue of s2n_negotiate has set *)
let negw_impl_inst =
  let subst_names =
   [("stackpointer", `word_sub (stackpointer:int64) (word 112)`);
    ("returnaddress", `word(pc + s2n_negotiate + 88):int64`);
    ("x29_0", `word_sub (stackpointer:int64) (word 112)`);
    ("x19_0", `conn:int64`); ("x20_0", `blocked:int64`);
    ("x22_0", `word_add (conn:int64) (word 4096)`)] in
  let args = map (fun v ->
      try assoc (fst(dest_var v)) subst_names
      with Failure _ -> negw_V (fst(dest_var v))) im_vs in
  SPECL args S2N_NEGOTIATE_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let negw_stage2_prem2 =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  REWRITE_TAC[s2n_negw_mid1; s2n_negw_kept] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL wr_vs S2N_NEGW_ENV_SHRINK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]];;

(* the connection is a live block (from the invariant of the driver) *)
let negw_drvinv_parts_tac =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_drv_inv" th then
      let ths = CONJUNCTS (REWRITE_RULE[s2n_drv_inv; s2n_drv_core] th) in
      let heap_th = find (negw_has_head "s2n_srv_heap") ths in
      let memb_th = hd (CONJUNCTS (REWRITE_RULE[s2n_srv_heap] heap_th)) in
      ASSUME_TAC memb_th
    else NO_TAC);;

let negw_pick_esc = DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC;;

let negw_pick_wfail = DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC;;

let negw_pick_wfail2 =
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC;;

let negw_pick_ufail =
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC;;

let negw_pick_ret = DISJ2_TAC THEN DISJ1_TAC;;

let negw_find_frame s =
  fun (asl,w) ->
    snd(find (fun (_,th) -> negw_has_head "s2n_negw_frame" th &&
                            rand(concl th) = s) asl);;

(* what the call changes: the facts of the window of the callee *)
let negw_stage2_common =
  negw_drvinv_parts_tac THEN negw_env_tac THEN negw_static_tac `s:armstate`
    THEN
  (MP_TAC(SPECL wr_vs S2N_NEGW_ISTATIC_OF_ENV) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[s2n_negw_istatic] THEN
                                      STRIP_TAC]) THEN
  (FIRST_ASSUM(fun th ->
     if is_frame_between `s:armstate` `s':armstate` th
     then ASSUME_TAC(MATCH_MP S2N_NEGW_IMPL_FRAME th) else NO_TAC)) THEN
  (MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `ea:int64`; `el:num`;
                 `ev:num`; negw_wimpl; `s:armstate`; `s':armstate`]
                S2N_NEGW_KEPT_AGREE) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
  (MP_TAC(SPECL [negw_wimpl; `word_sub (stackpointer:int64) (word 112)`;
                 `x29_0:int64`; `returnaddress:int64`; `x19_0:int64`;
                 `x20_0:int64`; `x21_0:int64`; `x22_0:int64`;
                 `s:armstate`; `s':armstate`] S2N_NEGW_FRAME_KEEP) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
  W(fun (asl,w) ->
    let iff = snd(find (fun (_,th) -> is_iff(concl th) &&
      negw_has_head "s2n_negw_frame" (ASSUME(lhs(concl th)))) asl) in
    let fr = negw_find_frame `s:armstate` (asl,w) in
    ASSUME_TAC(EQ_MP iff fr));;

let negw_stage2_caseA =
  MP_TAC(SPEC `oc:tls_oc` (cases "tls_oc")) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  (FIRST_ASSUM(fun th ->
     if negw_has_head "s2n_drv_post" th then
       STRIP_ASSUME_TAC(REWRITE_RULE[s2n_drv_post; TLS_OC_DISTINCT] th)
     else NO_TAC)) THEN
  W(fun (asl,w) ->
    let dp = snd(find (fun (_,th) -> negw_has_head "s2n_drv_post" th) asl) in
    let oc = fst(dest_const(rand(rator(concl dp)))) in
    match oc with
      "OcDone" ->
        CONJ_TAC THENL
         [DISJ1_TAC THEN DISJ1_TAC THEN REWRITE_TAC[s2n_negw_mid2d] THEN
          REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
          EXISTS_TAC `h':H` THEN EXISTS_TAC `g':tls_ghost` THEN
          REWRITE_TAC[s2n_negw_dpost; TLS_OC_DISTINCT] THEN ASM_REWRITE_TAC[];
          negw_impl_frame_tac NEGW_CC_IDEM]
    | "OcBlockedRead" | "OcBlockedWrite" ->
        CONJ_TAC THENL
         [DISJ1_TAC THEN DISJ2_TAC THEN REWRITE_TAC[s2n_negw_mid2b] THEN
          REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
          EXISTS_TAC `h':H` THEN EXISTS_TAC `g':tls_ghost` THEN
          EXISTS_TAC (rand(rator(concl dp))) THEN
          REWRITE_TAC[s2n_negw_dpost; TLS_OC_DISTINCT] THEN ASM_REWRITE_TAC[];
          negw_impl_frame_tac NEGW_CC_IDEM]
    | "OcFailed" ->
        CONJ_TAC THENL
         [negw_pick_wfail2 THEN REWRITE_TAC[s2n_drv_wfail2] THEN
          REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
          EXISTS_TAC `g':tls_ghost` THEN ASM_REWRITE_TAC[];
          negw_impl_frame_tac NEGW_CC_IDEM]
    | _ ->
        CONJ_TAC THENL
         [negw_pick_esc THEN REWRITE_TAC[s2n_drv_escape] THEN
          EXISTS_TAC `g':tls_ghost` THEN ASM_REWRITE_TAC[];
          negw_impl_frame_tac NEGW_CC_IDEM]);;

let negw_stage2_caseEsc =
  CONJ_TAC THENL
   [negw_pick_esc THEN FIRST_ASSUM ACCEPT_TAC;
    negw_impl_frame_tac NEGW_CC_IDEM];;

let negw_stage2_caseWfail =
  CONJ_TAC THENL
   [negw_pick_wfail THEN FIRST_ASSUM ACCEPT_TAC;
    negw_impl_frame_tac NEGW_CC_IDEM];;

let negw_stage2_caseUfail =
  CONJ_TAC THENL
   [negw_pick_ufail THEN FIRST_ASSUM ACCEPT_TAC;
    negw_impl_frame_tac NEGW_CC_IDEM];;

let negw_stage2_prem3 =
  REPEAT GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
  (FIRST_ASSUM(fun th ->
     if negw_has_head "s2n_negw_mid1" th then
       STRIP_ASSUME_TAC(REWRITE_RULE[s2n_negw_mid1] th)
     else NO_TAC)) THEN
  negw_stage2_common THENL
   [negw_stage2_caseA; negw_stage2_caseEsc; negw_stage2_caseWfail;
    negw_stage2_caseUfail];;

let S2N_NEGW_STAGE2 = prove(S2N_NEGW_STAGE2_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN negw_flip_P_tac THEN
  negw_lift_tac negw_impl_inst THEN
  CONJ_TAC THENL [negw_stage2_prem2; negw_stage2_prem3]);;


(* ------------------------------------------------------------------------- *)
(* Stage 3: after the call: the dynamic buffers (not dynamic), the           *)
(* second reading of the clock and the total time.                           *)
(* ------------------------------------------------------------------------- *)

(* stage 3: the end of the call of s2n_negotiate_impl up to the total time *)



(* the narrow agreement as an assumption: the regions written by the piece *)
let negw_agree_narrow_tac s s' =
  W(fun (asl,w) ->
    let cth = snd(find (is_frame_between s s' o snd) asl) in
    let c' = rator(rator(concl cth)) in
    let ml = negw_last_leaf c' in
    let comps = dest_list (rand ml) in
    let ws = map (fun c -> rand(rand c)) comps in
    let wlist = mk_list(ws, `:int64#num`) in
    let ag = ISPECL [wlist; s; s'] S2N_NEGW_FRAME_AGREE in
    let ag' = REWRITE_RULE[MAP] ag in
    ASSUME_TAC(MP ag' cth));;

(* the clause of the bytes sent in the postconditions (D1 of D1b-xi: when
   nothing is in flight the bytes sent are the wire) is an implication among
   the assumptions once the outcome is known: as a conditional rewrite it
   would only rewrite its conclusion, so it is also added as a rewrite of
   itself to T (for the goals that have the same implication) *)
let negw_clause_tac : tactic =
  fun (asl,w) ->
    let cl = filter (fun (_,th) ->
      can (term_match []
        `tls_g_fl (g:tls_ghost) = [] ==>
         tls_g_S g = tls_g_wire (P:tls_prims) g`) (concl th)) asl in
    MAP_EVERY (fun (_,th) -> ASSUME_TAC(EQT_INTRO th)) cl (asl,w);;

(* the outcome of the driver is the constructor in the assumption about the
   state after the call (the postcondition and the tail of the driver have
   it as the last argument but one) *)
let negw_subst_oc_tac =
  TRY(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhs(concl th) = `oc:tls_oc` then SUBST_ALL_TAC th
    else NO_TAC));;

let negw_find_oc asl =
  let th = snd(find (fun (_,th) ->
    negw_has_head "s2n_negw_dpost" th || negw_has_head "s2n_negw_tail" th) asl)
      in
  rand(rator(concl th));;

let negw_static_tac_h hh s =
  let args = map (fun v -> if fst(dest_var v) = "h" then hh else v) wr_vs in
  MP_TAC(SPECL (args @ [s]) S2N_NEGW_STATIC_OF_ENV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[s2n_negw_static] THEN STRIP_TAC];;

(* the facts of the state after the call, from the postcondition of the driver
   (the unfolded s2n_negw_dpost with the outcome known) *)
let negw_dpost_facts_tac =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_negw_dpost" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_negw_dpost; TLS_OC_DISTINCT] th)
    else NO_TAC) THEN
  negw_clause_tac;;

(* bit 15 and the flag from the memory part of the driver *)
let negw_dmem_facts_tac =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_drv_mem" th then
      let flag_th = MATCH_MP S2N_NEGW_DMEM_FLAG1 th in
      let cfgok = find (negw_has_head "s2n_cfg_ok")
        (CONJUNCTS (REWRITE_RULE[s2n_drv_mem] th)) in
      MAP_EVERY STRIP_ASSUME_TAC
        [flag_th; MATCH_MP S2N_NEGW_CFG_OK_EXT cfgok]
    else NO_TAC);;

let negw_stage3_prem2 =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  REWRITE_TAC[s2n_negw_mid2d; s2n_negw_mid2b; s2n_negw_kept] THEN
  STRIP_TAC THEN negw_subst_oc_tac THEN negw_dpost_facts_tac THEN
  negw_env_tac THEN
  negw_static_tac_h `h':H` `s:armstate` THEN negw_dmem_facts_tac THEN
  (CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  EXISTS_TAC `read (memory :> bytes32 conn) s` THEN
  EXISTS_TAC `read (memory :> bytes64 (word_add conn (word 4248))) s` THEN
  EXISTS_TAC `read (memory :> bytes64 (word_add (word_sub stackpointer (word
    112)) (word 96))) s` THEN
  ASM_REWRITE_TAC[];;

let negw_def_of name =
  match name with
    "s2n_negw_mid2d" -> s2n_negw_mid2d | "s2n_negw_mid2b" -> s2n_negw_mid2b
  | "s2n_negw_mid3d" -> s2n_negw_mid3d | "s2n_negw_mid3b" -> s2n_negw_mid3b
  | _ -> failwith "negw_def_of";;

(* the facts that the wide agreement gives about the state after the piece *)
let negw_after_tac =
  (FIRST_ASSUM(fun th ->
     if negw_has_head "s2n_negw_geom" th then
       STRIP_ASSUME_TAC(REWRITE_RULE[s2n_negw_geom; ALL] th)
     else NO_TAC)) THEN
  (SUBGOAL_THEN `s2n_negw_agree (s2n_negw_win stackpointer conn tlsb eloc) s
    s'`
     ASSUME_TAC THENL [negw_agree_tac; ALL_TAC]) THEN
  (MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `ea:int64`; `el:num`; `ev:num`;
                 `s2n_negw_win stackpointer conn tlsb eloc`; `s:armstate`;
                 `s':armstate`] S2N_NEGW_KEPT_AGREE) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC]) THEN
  negw_heap_keep_tac `h':H` `s:armstate` `s':armstate` THEN
  (SUBGOAL_THEN `read (memory :> bytes(io,iol)) s' = read (memory :>
    bytes(io,iol)) s` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_AGREE_BYTES THEN
      EXISTS_TAC `s2n_negw_win stackpointer conn tlsb eloc` THEN
        ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  (SUBGOAL_THEN `read (memory :> bytes32 blocked) s' = read (memory :> bytes32
    blocked) s` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_AGREE_READ32 THEN
      EXISTS_TAC `s2n_negw_win stackpointer conn tlsb eloc` THEN
        ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  negw_narrow_regs_tac `s:armstate` `s':armstate` THEN
  negw_agree_narrow_tac `s:armstate` `s':armstate`;;

let negw_stage3_common =
  negw_dpost_facts_tac THEN negw_env_tac THEN
  negw_static_tac_h `h':H` `s:armstate` THEN negw_after_tac;;

(* errno is kept by a piece whose frame does not have the thread-local block *)
let negw_errno_tac =
  W(fun (asl,_) ->
    let ag = snd(find (fun (_,th) ->
      negw_has_head "s2n_negw_agree" th &&
      not(rand(rator(rator(concl th))) =
          `s2n_negw_win stackpointer conn tlsb eloc`)) asl) in
    let wn = rand(rator(rator(concl ag))) in
    SUBGOAL_THEN
     `read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s' =
      read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s`
     ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_NEGW_AGREE_READ32 THEN EXISTS_TAC wn THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
      ONCE_REWRITE_TAC[S2N_NEGW_NONOV_SYM] THEN
      MATCH_MP_TAC S2N_NEGW_ERRNO_NONOV THEN
      FIRST [negw_acc_tac;
             MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
             EXISTS_TAC `(conn:int64,s2n_connection_size)` THEN
             CONJ_TAC THENL [negw_contained_tac; negw_acc_tac]];
      ALL_TAC]);;

(* the bytes of the image at the state s' (the first conjunct of the facts
   that the pieces keep) as an assumption, for the obligation EV_R *)
let negw_loaded_tac =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_negw_kept" th && rand(concl th) = `s':armstate` then
      ASSUME_TAC(CONJUNCT1(REWRITE_RULE[s2n_negw_kept] th))
    else NO_TAC);;

(* the first disjunct of the post of SUFA: the piece continues at +156 *)
let negw_stage3_caseA mid3 is_done =
  (if is_done then ALL_TAC else negw_errno_tac) THEN
  W(fun (asl,_) ->
    let ocv = negw_find_oc asl in
    (SUBGOAL_THEN (negw_parts "s2n_negw_dparts" ocv `s:armstate`)
      ASSUME_TAC THENL
      [REWRITE_TAC[s2n_negw_dparts; TLS_OC_DISTINCT] THEN ASM_REWRITE_TAC[];
        ALL_TAC])) THEN
  CONJ_TAC THENL
   [DISJ1_TAC THEN REWRITE_TAC[mid3] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN
    TRY(negw_loaded_tac THEN MP_TAC S2N_NEGW_OBL_EV_R THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC] THEN NO_TAC) THEN
    (EXISTS_TAC `h':H` THEN EXISTS_TAC `g':tls_ghost` THEN
     (if is_done then ALL_TAC else
      W(fun (asl,_) -> EXISTS_TAC (negw_find_oc asl) THEN
         CONJ_TAC THENL [REWRITE_TAC[]; ALL_TAC])) THEN
     REWRITE_TAC[s2n_negw_tail; TLS_OC_DISTINCT] THEN
     ASM_REWRITE_TAC[] THEN
     X_GEN_TAC `s'':armstate` THEN STRIP_TAC THEN
     W(fun (asl,_) ->
       let ocv = negw_find_oc asl in
       MP_TAC(INST [`s'':armstate`,`s':armstate`; ocv,`oc:tls_oc`]
                S2N_NEGW_OBL_FL2)) THEN
     ANTS_TAC THENL
      [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_NEGW_AGREE_TRANS THEN
       EXISTS_TAC `s':armstate` THEN ASM_REWRITE_TAC[];
       DISCH_THEN ACCEPT_TAC]);
    negw_frame_tac NEGW_CC_IDEM];;

(* the second disjunct: the second reading of the clock failed, the call
   returns -1 with the flag still set *)
let negw_stage3_caseB =
  W(fun (asl,_) ->
    let ocv = negw_find_oc asl in
    SUBGOAL_THEN `tls_step P cfg fair_r fair_w g g' OcFailed` ASSUME_TAC THENL
    [MATCH_MP_TAC TLS_WRAP_STEP THEN EXISTS_TAC ocv THEN
     REWRITE_TAC[tls_wrap_oc; TLS_OC_DISTINCT] THEN ASM_REWRITE_TAC[];
     ALL_TAC]) THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `h':H` THEN EXISTS_TAC `g':tls_ghost` THEN
    EXISTS_TAC `OcFailed` THEN
    REWRITE_TAC[s2n_neg_post; TLS_OC_DISTINCT] THEN ASM_REWRITE_TAC[];
    negw_frame_tac NEGW_CC_IDEM];;

let negw_stage3_prem3 mid2 mid3 is_done =
  REPEAT GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
  (FIRST_ASSUM(fun th ->
     if negw_has_head mid2 th then
       STRIP_ASSUME_TAC(REWRITE_RULE[negw_def_of mid2] th)
     else NO_TAC)) THEN
  negw_subst_oc_tac THEN
  negw_stage3_common THEN
  W(fun (asl,_) ->
    if exists (fun (_,th) -> concl th = `read PC s' = returnaddress`) asl
    then negw_stage3_caseB
    else negw_stage3_caseA (negw_def_of mid3) is_done);;

let negw_sufa_inst rx =
  SPECL [`pc:num`; `returnaddress:int64`; `stackpointer:int64`; `conn:int64`;
         `blocked:int64`; rx; `imp "clock_gettime":int64`; `tlsb:int64`;
         `eloc:int64`; `ea:int64`; `el:num`; `ev:num`; `x19_0:int64`;
         `x20_0:int64`; `x21_0:int64`; `x22_0:int64`; `x29_0:int64`]
        S2N_NEGW_SUFA;;

let S2N_NEGW_STAGE3D = prove(S2N_NEGW_STAGE3D_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN negw_flip_P_tac THEN
  negw_lift_tac (negw_sufa_inst `word 0:int64`) THEN
  CONJ_TAC THENL
   [negw_stage3_prem2;
    negw_stage3_prem3 "s2n_negw_mid2d" "s2n_negw_mid3d" true]);;

let S2N_NEGW_STAGE3B = prove(S2N_NEGW_STAGE3B_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN negw_flip_P_tac THEN
  negw_lift_tac (negw_sufa_inst `word 0xffffffff:int64`) THEN
  CONJ_TAC THENL
   [negw_stage3_prem2;
    negw_stage3_prem3 "s2n_negw_mid2b" "s2n_negw_mid3b" false]);;


(* ------------------------------------------------------------------------- *)
(* Stage 4: the end: the events and the flag cleared (done), or the          *)
(* flag cleared (blocked).                                                   *)
(* ------------------------------------------------------------------------- *)

(* stage 4: the end of s2n_negotiate: the events and the flag cleared (done),
   or the flag cleared (blocked) *)



(* the facts of the state before the piece, from the intermediate assertion:
   the tail of the driver and its unfolding *)
let negw_tail_facts_tac =
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_negw_tail" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_negw_tail; TLS_OC_DISTINCT] th)
    else NO_TAC) THEN
  negw_clause_tac;;

let negw_stage4_prem2 =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  REWRITE_TAC[s2n_negw_mid3d; s2n_negw_mid3b; s2n_negw_kept] THEN
  STRIP_TAC THEN negw_subst_oc_tac THEN negw_tail_facts_tac THEN
  negw_env_tac THEN
  negw_static_tac_h `h':H` `s:armstate` THEN
  (CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  EXISTS_TAC `read (memory :> bytes8 (word_add conn (word
    s2n_connection__mode))) s` THEN
  EXISTS_TAC `read (memory :> bytes64 (word_add conn (word 4256))) s` THEN
  ASM_REWRITE_TAC[];;

let negw_stage4_common =
  negw_tail_facts_tac THEN negw_env_tac THEN
  negw_static_tac_h `h':H` `s:armstate` THEN negw_after_tac;;

(* the parts of the invariant from the guard of the tail *)
let negw_guard_tac =
  FIRST_ASSUM(fun g ->
    if is_forall(concl g) &&
       can (find_term (fun t -> is_const t && fst(dest_const t) =
         "s2n_negw_sparts"))
           (concl g)
    then
      MP_TAC(SPEC `s':armstate` g) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[];
        REWRITE_TAC[s2n_negw_sparts; TLS_OC_DISTINCT] THEN STRIP_TAC]
    else NO_TAC);;

(* the return of the wrapper after the end of the piece *)
let negw_stage4_ret =
  CONJ_TAC THENL
   [DISJ1_TAC THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    W(fun (asl,_) ->
      let ocv = negw_find_oc asl in
      EXISTS_TAC `h':H` THEN EXISTS_TAC `g':tls_ghost` THEN EXISTS_TAC ocv)
        THEN
    REWRITE_TAC[s2n_neg_post; TLS_OC_DISTINCT] THEN negw_guard_tac THEN
    ASM_REWRITE_TAC[];
    negw_frame_tac NEGW_CC_IDEM];;

let negw_stage4_prem3 mid3 =
  REPEAT GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
  (FIRST_ASSUM(fun th ->
     if negw_has_head mid3 th then
       STRIP_ASSUME_TAC(REWRITE_RULE[negw_def_of mid3] th)
     else NO_TAC)) THEN
  negw_subst_oc_tac THEN
  negw_stage4_common THEN negw_stage4_ret;;

let negw_sufd_inst =
  SPECL [`pc:num`; `returnaddress:int64`; `stackpointer:int64`; `conn:int64`;
         `blocked:int64`; `imp "__tls_get_addr":int64`;
         `imp "strcmp":int64`; `imp "clock_gettime":int64`; `tlsb:int64`;
         `eloc:int64`; `ea:int64`; `el:num`; `ev:num`; `x19_0:int64`;
         `x20_0:int64`; `x21_0:int64`; `x22_0:int64`; `x29_0:int64`]
        S2N_NEGW_SUFD;;

let negw_sufb_inst =
  SPECL [`pc:num`; `returnaddress:int64`; `stackpointer:int64`; `conn:int64`;
         `blocked:int64`; `imp "__tls_get_addr":int64`; `tlsb:int64`;
         `eloc:int64`; `ea:int64`; `el:num`; `ev:num`; `x19_0:int64`;
         `x20_0:int64`; `x21_0:int64`; `x22_0:int64`; `x29_0:int64`]
        S2N_NEGW_SUFB;;

let S2N_NEGW_STAGE4D = prove(S2N_NEGW_STAGE4D_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN negw_flip_P_tac THEN
  negw_lift_tac negw_sufd_inst THEN
  CONJ_TAC THENL
   [negw_stage4_prem2; negw_stage4_prem3 "s2n_negw_mid3d"]);;

let negw_stage4b_prem2 =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  REWRITE_TAC[s2n_negw_mid3b; s2n_negw_kept] THEN
  STRIP_TAC THEN negw_subst_oc_tac THEN negw_tail_facts_tac THEN
  negw_env_tac THEN
  negw_static_tac_h `h':H` `s:armstate` THEN
  (CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]);;

let negw_stage4b_prem3 =
  REPEAT GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
  (FIRST_ASSUM(fun th ->
     if negw_has_head "s2n_negw_mid3b" th then
       STRIP_ASSUME_TAC(REWRITE_RULE[s2n_negw_mid3b] th)
     else NO_TAC)) THEN
  negw_subst_oc_tac THEN
  negw_stage4_common THEN negw_errno_tac THEN
  negw_stage4_ret;;

let S2N_NEGW_STAGE4B = prove(S2N_NEGW_STAGE4B_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN negw_flip_P_tac THEN
  negw_lift_tac negw_sufb_inst THEN
  CONJ_TAC THENL [negw_stage4b_prem2; negw_stage4b_prem3]);;


(* ------------------------------------------------------------------------- *)
(* The chain of the stages.                                                  *)
(* ------------------------------------------------------------------------- *)

(* the chain of the stages: the proof of the statement of s2n_negotiate *)



(* a case split on the precondition *)
let S2N_NEGW_ENSURES_DISJ = prove
 (`!(step:A->A->bool) P Q (R:A->bool) (C:A->A->bool).
     ensures step P R C /\ ensures step Q R C
     ==> ensures step (\s. P s \/ Q s) R C`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let negw_chain_inst pre aa q =
  CONV_RULE(DEPTH_CONV BETA_CONV)
    (ISPECL [negw_arm; pre; aa; q; negw_Cc] S2N_NEGW_CHAIN1);;

let negw_disj_inst p q r =
  CONV_RULE(DEPTH_CONV BETA_CONV)
    (ISPECL [negw_arm; p; q; r; negw_Cc] S2N_NEGW_ENSURES_DISJ);;

let S2N_NEGOTIATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove(S2N_NEGOTIATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  let ant = ASSUME wr_ant in
  let st th = MP (SPECL wr_vs th) ant in
  let idem = NEGW_CC_IDEM in
  let e34d = MP (negw_chain_inst negw_mid2d negw_mid3d negw_Qc)
                (CONJ idem (CONJ (st S2N_NEGW_STAGE3D) (st S2N_NEGW_STAGE4D)))
                  in
  let e34b = MP (negw_chain_inst negw_mid2b negw_mid3b negw_Qc)
                (CONJ idem (CONJ (st S2N_NEGW_STAGE3B) (st S2N_NEGW_STAGE4B)))
                  in
  let e234 = MP (negw_disj_inst negw_mid2d negw_mid2b negw_Qc) (CONJ e34d e34b)
    in
  let e1 = MP (negw_chain_inst negw_mid1 negw_mid2 negw_Qc)
              (CONJ idem (CONJ (st S2N_NEGW_STAGE2) e234)) in
  let e0 = MP (negw_chain_inst negw_Pc negw_mid1 negw_Qc)
              (CONJ idem (CONJ (st S2N_NEGW_STAGE1) e1)) in
  ACCEPT_TAC e0);;
