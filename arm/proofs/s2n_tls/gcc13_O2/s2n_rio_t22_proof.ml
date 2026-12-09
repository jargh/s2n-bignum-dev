(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PIECE T22 OF s2n_handshake_read_io (S2N_RIO_T22_STMT of               *)
(* s2n_rio_stmts_spec.ml): a handshake record (type 22) is in `in`, read by  *)
(* s2n_rio_rdok; at the offset 776 the code compares the write cursor of     *)
(* `in` with its read cursor (0). The record has data when they differ (its  *)
(* fragment d is not empty) and the function calls                           *)
(* s2n_handshake_message_process and returns -1 if its result is negative   *)
(* and 0 otherwise; with no data it reports S2N_ERR_BAD_MESSAGE and returns  *)
(* -1.                                                                       *)
(*                                                                           *)
(*  - T22E, the error report of the empty record (the tools of the pieces    *)
(*    that end in an error report: s2n_rio_rt_lib.ml);                       *)
(*  - T22A, the steps to the entry of mp (the invariant of the record is     *)
(*    carried by BLIND_REC);                                                 *)
(*  - T22B, the theorem of mp for its stack window (the window of the        *)
(*    function below its frame), with the code, the event region and the    *)
(*    saved registers kept by its frame;                                     *)
(*  - T22C, the return: the outcomes of mp (the postcondition of mp for the *)
(*    ghost state after the read is that of the function for the ghost      *)
(*    state before it, the lemmas of s2n_rio_pure_proof.ml) and the epilogue *)
(*    (the head invariant carried by BLIND_HEAD, or the heap and the         *)
(*    callbacks' region for a failure).                                      *)
(* The proofs of the parts that use assumed statements are sequences of     *)
(* steps on the goal stack (refine(by tac)); the hypotheses of S2N_RIO_T22   *)
(* are BLIND_REC, BLIND_HEAD, the statement of mp, that of                   *)
(* s2n_calculate_stacktrace, S2N_RT_CFGOK_KEEP (the error report keeps the   *)
(* configuration) and S2N_RIO_T22_CFG_REGS (the epilogue, which writes       *)
(* registers only, keeps s2n_cfg_ok).                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t22_lib.ml";;

(* ------------------------------------------------------------------------- *)
(* T22E: the record has no data. The error report is that of the piece TX   *)
(* (s2n_rio_tx_proof.ml) with other strings: the facts of the record are    *)
(* those of rdok and the cursors.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_T22E_FACTS =
  let rt = SPEC_ALL S2N_RT_RDOK_FAIL_FACTS
  and cur = SPEC_ALL S2N_RIO_T22_CURSORS in
  let a = lhand(concl rt) in
  GENL (frees a)
    (DISCH a (CONJ (MP rt (ASSUME a)) (CONJUNCT1 (MP cur (ASSUME a)))));;

let S2N_RIO_T22E_STMT = s2n_rio_tail_stmt 776
  "ty = word 22 /\\ \
   read (memory :> bytes32 (word_add conn (word 1740))) s = word 0";;

let S2N_RIO_T22E_CORE =
  let cs = S2N_CALCULATE_STACKTRACE_TAC S2N_RT_EXEC in
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  S2N_RT_STACK_DENORM_TAC THEN
  S2N_RUN_TAC (S2N_RT_EXEC,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k)]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [CONV_TAC WORD_RULE;
    REWRITE_TAC[s2n_drv_blocked_type; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV];;

let S2N_RIO_T22E =
  prove(S2N_RIO_T22E_STMT,
        S2N_RT_FAIL_TAC
          [`read (memory :> bytes32 (word_add conn (word 1736))) s = word 0`;
           `read (memory :> bytes32 (word_add conn (word 1740))) s = word 0`]
          S2N_RIO_T22E_FACTS S2N_RIO_T22E_CORE);;

(* ------------------------------------------------------------------------- *)
(* T22A: the two loads of the cursors, the comparison (the cursors differ),  *)
(* the move of the connection to X0 and the call. The write cursor is read  *)
(* into a ghost (its value is not known: only that it is not 0).             *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_t22_rdok_of_pre () =
  let (asl,w) = s2n_rio_top_gl () in
  let pre = el 1 (snd(strip_comb w)) in
  hd (filter (fun t -> has_const_named "s2n_rio_rdok" t)
        (conjuncts (snd(dest_abs pre))));;

let s2n_rio_t22_dtac =
  let rdok_th f = FIRST_ASSUM(fun th ->
      if has_const_named "s2n_rio_rdok" (concl th) && not(is_conj(concl th))
      then f th else NO_TAC) in
  FIRST
   [rdok_th (fun th -> ACCEPT_TAC(CONJUNCT1(MATCH_MP S2N_RIO_T22_CURSORS th)));
    rdok_th (fun th ->
      FIRST_ASSUM(fun ne ->
        if concl ne = `~(d = []:byte list)` then
          ACCEPT_TAC(MATCH_MP S2N_RIO_T22_CURSOR_NE
            (CONJ (CONJUNCT2(MATCH_MP S2N_RIO_T22_CURSORS th)) ne))
        else NO_TAC));
    FIRST_ASSUM ACCEPT_TAC; ACCEPT_TAC TRUTH];;

let S2N_RIO_T22A =
  let ee = s2n_rio_ee in
  g S2N_RIO_T22A_STMT;
  ee (REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
        MAP_EVERY ASSUME_TAC (CONJUNCTS th)));
  ee S2N_RIO_ENV1_TAC;
  ee S2N_RIO_DISPATCH_START_TAC;
  ee (S2N_RIO_INV_TAC [`read (memory :> bytes(ea,el)) s = ev`;
        s2n_rio_t22_rdok_of_pre ()]
       [`read (memory :> bytes32 (word_add conn (word 1736))) s = word 0`;
        `~(read (memory :> bytes32 (word_add conn (word 1740))) s = word 0)`]
       blind_rec22 s2n_rio_t22_dtac);
  ee (GHOST_INTRO_TAC `wc:int32`
        `read (memory :> bytes32 (word_add conn (word 1740)))`);
  ee (ENSURES_INIT_TAC "s0");
  ee S2N_RIO_NORM_ASSUMS_TAC;
  ee (ARM_STEPS_TAC S2N_RIO_EXEC (1--4));
  ee (S2N_PC_TAC pcrules);
  ee (ARM_STEPS_TAC S2N_RIO_EXEC (5--6));
  ee (ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64]);
  ee S2N_RIO_DISPATCH_FIN_TAC;
  top_thm ();;

(* ------------------------------------------------------------------------- *)
(* T22B: the theorem of mp, from the instance made of the hypotheses of the  *)
(* statement. The code, the event region and the four saved registers on    *)
(* the stack are kept by its frame (S2N_RIO_MP_KEEP: the regions of the      *)
(* frame are apart from them by the environment).                            *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_t22_keep_tac (a:term) (k:term) =
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; `tlsb:int64`; `ka:int64`;
                `kl:num`; `eloc:int64`; `regions:(int64#num)list`; a; k;
                `s:armstate`; `s':armstate`] S2N_RIO_MP_KEEP) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [S2N_RIO_T22_ALL_TAC; FIRST_ASSUM ACCEPT_TAC];;

let s2n_rio_t22_slot_tac (k:int) =
  let a = subst [mk_small_numeral k,`112`]
            `word_sub stackpointer (word 112):int64` in
  SUBGOAL_THEN
   (subst [a,`word_sub stackpointer (word 112):int64`]
     `read (memory :> bytes64 (word_sub stackpointer (word 112))) s' =
      read (memory :> bytes64 (word_sub stackpointer (word 112))) s`)
   ASSUME_TAC THENL
   [REWRITE_TAC[S2N_HSL_READ_BYTES64] THEN AP_TERM_TAC THEN
    s2n_rio_t22_keep_tac a `8`;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[];;

let S2N_RIO_T22B =
  let ee = s2n_rio_ee in
  g S2N_RIO_T22B_STMT;
  ee (REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
        MAP_EVERY ASSUME_TAC (CONJUNCTS th)));
  ee S2N_RIO_ENV1_TAC;
  ee (ASM_CASES_TAC `s2n_rio_pf22 P cfg g d p k hb` THENL
   [ALL_TAC;
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC `\s:armstate. F` THEN CONJ_TAC THENL
     [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN S2N_RIO_CONTRA_TAC;
      MATCH_ACCEPT_TAC S2N_RIO_ENSURES_FALSE_PRE]]);
  ee (MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
      EXISTS_TAC (mk_abs(`s:armstate`,
                    mk_conj(s2n_rio_t22_qmp,s2n_rio_t22_jb))) THEN
      CONJ_TAC THENL
       [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
        DISCH_THEN(fun th -> CONJ_TAC THENL [ACCEPT_TAC(CONJUNCT1 th);
          CONJ_TAC THENL [ACCEPT_TAC(CONJUNCT2 th); FIRST_ASSUM ACCEPT_TAC]]);
        ALL_TAC]);
  ee (W(fun (asl,w) ->
       let mpi = s2n_rio_t22_mp_inst asl in
       let c_mp = el 3 (snd (strip_comb (concl mpi))) in
       MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC c_mp THEN
       CONJ_TAC THENL [S2N_RIO_SUBSUMED_TAC; ALL_TAC]));
  ee (W(fun (asl,w) ->
       let mpi = s2n_rio_t22_mp_inst asl in
       let mp_pre_body = snd(dest_abs (el 1 (snd (strip_comb (concl mpi))))) in
       let pre2 = mk_abs(`s:armstate`, mk_conj(mp_pre_body,s2n_rio_t22_jb)) in
       MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC pre2 THEN
       CONJ_TAC THENL
        [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
         DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
         FIRST_ASSUM(fun rd ->
           if has_const_named "s2n_rio_rdok" (concl rd) &&
              not(is_conj (concl rd)) then
             FIRST_ASSUM(fun pf ->
               if has_const_named "s2n_rio_pf22" (concl pf) &&
                  not(is_neg (concl pf)) then
                 STRIP_ASSUME_TAC(MATCH_MP S2N_RIO_T22_MIDPRE (CONJ rd pf))
               else NO_TAC)
           else NO_TAC) THEN
         REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; NO_TAC];
         ALL_TAC]));
  ee (MATCH_MP_TAC ENSURES_FRAME_INVARIANT THEN CONJ_TAC);
  ee (MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN STRIP_TAC);
  ee (REPEAT CONJ_TAC);
  ee (MATCH_MP_TAC S2N_RIO_LOADED_KEEP THEN EXISTS_TAC `s:armstate` THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
        s2n_rio_t22_keep_tac `word pc:int64` `846976`]);
  ee (SUBGOAL_THEN
        `read (memory :> bytes(ea,el)) s' = read (memory :> bytes(ea,el)) s`
        ASSUME_TAC THENL [s2n_rio_t22_keep_tac `ea:int64` `el:num`; ALL_TAC]
      THEN ASM_REWRITE_TAC[]);
  ee (s2n_rio_t22_slot_tac 112);
  ee (s2n_rio_t22_slot_tac 104);
  ee (s2n_rio_t22_slot_tac 96);
  ee (s2n_rio_t22_slot_tac 88);
  ee (W(fun (asl,w) -> ACCEPT_TAC (s2n_rio_t22_mp_inst asl)));
  top_thm ();;

(* ------------------------------------------------------------------------- *)
(* T22C: the return. The outcomes of mp: success (the head invariant at the  *)
(* new ghost state, carried by BLIND_HEAD), failure (the heap and the        *)
(* callbacks' region, carried by S2N_RT_J_FRAME), the escape and the         *)
(* unclaimed failure (they are already the outcomes of the function, by the  *)
(* abstract lemmas). The epilogue sets the result to -1 or 0 from that of    *)
(* mp and restores the saved registers.                                      *)
(* ------------------------------------------------------------------------- *)

(* the postcondition of the function from the intermediate postcondition of *)
(* an outcome of mp: its registers and the facts of the outcome              *)
let s2n_rio_t22_post_tac =
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MATCH_MP_TAC (SPECL (s2n_rio_vars @ [`g'':tls_ghost`; `s:armstate`])
                      S2N_RIO_T22_POST_RD) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC S2N_RIO_T22_RD_OF_MP THEN
         MAP_EVERY EXISTS_TAC [`d:byte list`; `p:bool`; `k:num`] THEN
         REPEAT CONJ_TAC THEN
         FIRST [FIRST_ASSUM ACCEPT_TAC;
                REWRITE_TAC[s2n_drv_mp_post] THEN EXISTS_TAC `h'':H` THEN
                ASM_REWRITE_TAC[]]];;

let S2N_RIO_T22C =
  let ee = s2n_rio_ee in
  g S2N_RIO_T22C_STMT;
  ee (REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
        MAP_EVERY ASSUME_TAC (CONJUNCTS th)));
  ee S2N_RIO_ENV1_TAC;
  ee (ASM_CASES_TAC `s2n_rio_pf22 P cfg g d p k hb` THENL
   [ALL_TAC;
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC `\s:armstate. F` THEN CONJ_TAC THENL
     [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN S2N_RIO_CONTRA_TAC;
      MATCH_ACCEPT_TAC S2N_RIO_ENSURES_FALSE_PRE]]);
  ee (FIRST_ASSUM(fun th ->
        if has_const_named "s2n_rio_pf22" (concl th) && not(is_neg(concl th))
        then STRIP_ASSUME_TAC(MATCH_MP S2N_RIO_T22_PURE3 th) else NO_TAC));
  ee (FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        lhand(concl th) = `hb:byte list` then SUBST_ALL_TAC th else NO_TAC));
  (* the three outcomes of mp *)
  ee (W(fun (asl,w) ->
    let pre = el 1 (snd(strip_comb w)) in
    let (sv,body) = dest_abs pre in
    let (q,r) = dest_conj body in
    let (q1,q23) = dest_disj q in
    let (q2,q3) = dest_disj q23 in
    let mk x = mk_conj(x,r) in
    let pre3 = mk_abs(sv, mk_disj(mk q1, mk_disj(mk q2, mk q3))) in
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC pre3 THEN
    CONJ_TAC THENL [GEN_TAC THEN BETA_TAC THEN CONV_TAC TAUT; ALL_TAC]));
  ee (MATCH_MP_TAC S2N_RIO_ENSURES_OR THEN CONJ_TAC);
  (* mp returns: the existentials out, then success and failure *)
  ee (s2n_rio_pre_conv
        (REWRITE_CONV[RIGHT_AND_EXISTS_THM; LEFT_AND_EXISTS_THM]));
  ee (MATCH_MP_TAC S2N_RIO_ENSURES_EXISTS THEN X_GEN_TAC `g'':tls_ghost` THEN
      CONV_TAC(DEPTH_CONV BETA_CONV));
  ee (s2n_rio_pre_conv
        (REWRITE_CONV[s2n_drv_mp_post; RIGHT_AND_EXISTS_THM;
                      LEFT_AND_EXISTS_THM]));
  ee (MATCH_MP_TAC S2N_RIO_ENSURES_EXISTS THEN X_GEN_TAC `h'':H` THEN
      CONV_TAC(DEPTH_CONV BETA_CONV));
  ee (W(fun (asl,w) ->
    let pre = el 1 (snd(strip_comb w)) in
    let (sv,body) = dest_abs pre in
    let d = find_term is_disj body in
    let (su,fa) = dest_disj d in
    let b1 = subst [su,d] body and b2 = subst [fa,d] body in
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC (mk_abs(sv, mk_disj(b1,b2))) THEN
    CONJ_TAC THENL [GEN_TAC THEN BETA_TAC THEN CONV_TAC TAUT; ALL_TAC]));
  ee (MATCH_MP_TAC S2N_RIO_ENSURES_OR THEN CONJ_TAC);
  (* success *)
  ee (MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC s2n_rio_c_stk THEN
      CONJ_TAC THENL [S2N_RIO_SUBSUMED_TAC; ALL_TAC]);
  let (post_su,jcs_su) = s2n_rio_t22_su_post () in
  ee (MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
      EXISTS_TAC (mk_abs(`s:armstate`,post_su)) THEN
      CONJ_TAC THENL [s2n_rio_t22_post_tac; ALL_TAC]);
  ee (S2N_RIO_INV_TAC jcs_su [`T`] blind_head_gh S2N_RIO_NOEXTRA_DTAC);
  ee (ENSURES_INIT_TAC "s0");
  ee S2N_RIO_NORM_ASSUMS_TAC;
  ee S2N_RIO_STACK_DENORM_TAC;
  ee (S2N_RUN_TAC (S2N_RIO_EXEC, []));
  ee (ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);
  ee (CONJ_TAC THENL [CONV_TAC WORD_RULE; S2N_RIO_FRAME_TAC]);
  (* failure *)
  ee (MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
      EXISTS_TAC s2n_rio_t22_cregs THEN
      CONJ_TAC THENL [S2N_RIO_SUBSUMED_TAC; ALL_TAC]);
  let (post_fa,jcs_fa) = s2n_rio_t22_fa_post () in
  ee (MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
      EXISTS_TAC (mk_abs(`s:armstate`,post_fa)) THEN
      CONJ_TAC THENL [s2n_rio_t22_post_tac; ALL_TAC]);
  ee (S2N_RIO_INV_TAC2 jcs_fa [`T`] blind_fa S2N_RIO_NOEXTRA_DTAC
        (REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));
  ee (ENSURES_INIT_TAC "s0");
  ee S2N_RIO_NORM_ASSUMS_TAC;
  ee S2N_RIO_STACK_DENORM_TAC;
  ee (S2N_RUN_TAC (S2N_RIO_EXEC, []));
  ee (ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);
  ee (CONJ_TAC THENL
       [CONV_TAC WORD_RULE;
        REWRITE_TAC[GSYM MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        S2N_RIO_MONO_FRAME_TAC]);
  (* the escape and the unclaimed failure of mp are those of the function *)
  ee (MATCH_MP_TAC ENSURES_ALREADY THEN CONJ_TAC THENL
   [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN STRIP_TAC THENL
     [DISJ2_TAC THEN DISJ1_TAC THEN
      MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `fair_r:bool`;
         `fair_w:bool`; `io:int64`; `iol:num`; `inpf:num->byte list`;
         `outpf:num->byte list`; `g:tls_ghost`; `word 22:byte`;
         `d:byte list`; `p:bool`; `k:num`; `s:armstate`]
        S2N_RIO_PURE_ESCAPE) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
      DISJ2_TAC THEN DISJ2_TAC THEN
      MP_TAC(SPECL [`pc:num`; `P:tls_prims`; `cfg:tls_cfg`; `fair_r:bool`;
         `fair_w:bool`; `io:int64`; `iol:num`; `inpf:num->byte list`;
         `outpf:num->byte list`; `g:tls_ghost`; `word 22:byte`;
         `d:byte list`; `p:bool`; `k:num`; `s:armstate`]
        S2N_RIO_PURE_UFAIL) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]];
    CONV_TAC(RAND_CONV ALLOC_FRAME_CANON_CONV) THEN ALLOC_SUBSUMED_ID_TAC]);
  top_thm ();;

(* ------------------------------------------------------------------------- *)
(* T22: the record has type 22 (otherwise the precondition is false), and    *)
(* either no data (T22E) or data (A, B, C in sequence).                      *)
(* ------------------------------------------------------------------------- *)

let s2n_rio_t22_ex6 =
  [`word 22:byte`; `[]:byte list`; `p:bool`; `k:num`; `hb:byte list`;
   `h':H`];;
let s2n_rio_t22_ex5 =
  [`d:byte list`; `p:bool`; `k:num`; `hb:byte list`; `h':H`];;

let S2N_RIO_T22 =
  let ee = s2n_rio_ee in
  g S2N_RIO_T22_STMT;
  ee (REPEAT GEN_TAC THEN DISCH_THEN(fun th -> ASSUME_TAC th THEN
        MAP_EVERY ASSUME_TAC (CONJUNCTS th)));
  ee (ASM_CASES_TAC `ty = word 22:byte` THENL
   [ALL_TAC;
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC `\s:armstate. F` THEN CONJ_TAC THENL
     [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN S2N_RIO_CONTRA_TAC;
      MATCH_ACCEPT_TAC S2N_RIO_ENSURES_FALSE_PRE]]);
  ee (FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        lhand(concl th) = `ty:byte` then SUBST_ALL_TAC th else NO_TAC));
  ee (ASM_CASES_TAC `d = []:byte list`);
  (* no data *)
  ee (FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        lhand(concl th) = `d:byte list` then SUBST_ALL_TAC th else NO_TAC));
  ee (W(fun (asl,w) ->
   let th = S2N_RIO_INST S2N_RIO_T22E s2n_rio_t22_ex6 asl in
   let pre' = el 1 (snd(strip_comb(concl th))) in
   MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC pre' THEN
   CONJ_TAC THENL
    [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
     DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
     REPEAT CONJ_TAC THEN
     FIRST [FIRST_ASSUM ACCEPT_TAC;
            FIRST_ASSUM(fun rd ->
              if has_const_named "s2n_rio_rdok" (concl rd) &&
                 not(is_conj (concl rd))
              then MP_TAC(CONJUNCT2(MATCH_MP S2N_RIO_T22_CURSORS rd))
              else NO_TAC) THEN REWRITE_TAC[LENGTH; VAL_EQ_0]];
     ACCEPT_TAC th]));
  (* data *)
  ee (ASM_CASES_TAC `s2n_rio_pf22 P cfg g d p k hb` THENL
   [ALL_TAC;
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC `\s:armstate. F` THEN CONJ_TAC THENL
     [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
      SUBGOAL_THEN `s2n_rio_pf22 P cfg g d p k hb` ASSUME_TAC THENL
       [REWRITE_TAC[s2n_rio_pf22] THEN
        FIRST_ASSUM(fun rd ->
          if has_const_named "s2n_rio_rdok" (concl rd) &&
             not(is_conj (concl rd)) then
            MP_TAC(MATCH_MP S2N_RIO_T22_PURE
                     (CONJ rd (REFL `word 22:byte`)))
          else NO_TAC) THEN
        STRIP_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        S2N_RIO_CONTRA_TAC];
      MATCH_ACCEPT_TAC S2N_RIO_ENSURES_FALSE_PRE]]);
  ee (S2N_RIO_SEQ2_TAC (mk_abs(`s:armstate`,s2n_rio_t22_mid1)));
  ee CONJ_TAC;
  ee (W(fun (asl,w) ->
   let th = S2N_RIO_INST S2N_RIO_T22A s2n_rio_t22_ex5 asl in
   let pre' = el 1 (snd(strip_comb(concl th))) in
   MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC pre' THEN
   CONJ_TAC THENL
    [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
     DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
     REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
     ACCEPT_TAC th]));
  ee (S2N_RIO_SEQ2_TAC (mk_abs(`s:armstate`,s2n_rio_t22_mid2)));
  ee CONJ_TAC;
  ee (W(fun (asl,w) ->
        ACCEPT_TAC (S2N_RIO_INST S2N_RIO_T22B s2n_rio_t22_ex5 asl)));
  ee (W(fun (asl,w) ->
        ACCEPT_TAC (S2N_RIO_INST S2N_RIO_T22C s2n_rio_t22_ex5 asl)));
  top_thm ();;
