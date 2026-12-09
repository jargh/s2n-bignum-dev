(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE READ ITERATION OF s2n_negotiate_impl: the label lemmas of its parts   *)
(* (the statements are in s2n_negotiate_impl_read_spec.ml) and the           *)
(* iteration.                                                                *)
(*                                                                           *)
(* The lemmas go from a label of the code to the end of the iteration, with  *)
(* the postcondition of the statement of the iteration (s2n_imr_rpost); each *)
(* is proved from the ones after it:                                         *)
(*  - R1360: the closed connection: the report of the error S2N_ERR_CLOSED   *)
(*    through __tls_get_addr and s2n_calculate_stacktrace, and the return -1 *)
(*    (the outcome failed, for the ghost state unchanged: a failed step);    *)
(*  - R308: the loop test after a record was read and processed: the head    *)
(*    again (the loop body) or the tail, according to the result of          *)
(*    s2n_handshake_is_complete for the ghost state after the record;        *)
(*  - R1448: the error exit after a failed read: the error code is read and  *)
(*    its type asked of s2n_error_get_type; the type blocked goes to         *)
(*    s2n_set_blocked_error_from_errno (which changes nothing for the code   *)
(*    S2N_ERR_IO_BLOCKED) and the return -1 (the outcome blocked on read);   *)
(*    any other type removes the session from the cache (a no-op: the        *)
(*    session cache is off) if the session id is not empty, then             *)
(*    s2n_set_blocked_error_from_errno and the return -1 (failed);           *)
(*  - R304: the test of the sign of the result of s2n_handshake_read_io;     *)
(*  - R176: the state after s2n_flush: the check of the status, the entry of *)
(*    the tables and the call of s2n_handshake_read_io;                      *)
(*  - R288: the state at the store of *blocked = 1 and the call of the       *)
(*    read (the test of the writer of the entry is done);                    *)
(*  - R204: the state after the test of the paused flag: the entry of the    *)
(*    tables of the machine (TLS 1.3 or TLS 1.2) and its writer, the peer;   *)
(*  - R128: the state after the test of the end of the table at the loop     *)
(*    body (the registers X26 and X27 are not yet set: s2n_imr_regs0): the   *)
(*    errno, the flush of the pending output and the check of the status.    *)
(* The statement of the iteration is proved from R128 after the first 11     *)
(* instructions of the loop body (the entry is not the end of the messages). *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_lib2.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_lemmas.ml";;
needs "common/tls13_server_nfin.ml";;

(* ------------------------------------------------------------------------- *)
(* Shared tactics and facts.                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_T_SUB_TAC (execth,subth) ilist0 n =
  let sv' = mk_var("s"^string_of_int n,`:armstate`) in
  S2N_IMR_T_CONT_TAC (execth,subth) ilist0 n THEN
  S2N_IMW_G_FINAL_TAC sv' THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_imr_rpost" (concl th)
    then (ACCEPT_TAC th ORELSE ACCEPT_TAC(REWRITE_RULE[S2N_IMR_RPOST] th))
    else NO_TAC);;

(* the weak form of the secrets is the strict one at a trace without both    *)
(* Finished messages: the invariant of a head is the state of a blocked call *)
let S2N_IMR_INV_BPOST = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)
     ==> s2n_imw_bpost pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
           P cfg conn recvf sendf rctx sctx live h g s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_inv; s2n_drv_core; s2n_drv_int_core; s2n_drv_secrets;
              s2n_imw_bpost; s2n_srv_int2; s2n_srv_int_core] THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* R1360: the closed connection.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_R1360_TAC =
  S2N_IMW_LAB_START_TAC THEN
  ARM_STEPS_TAC ex [1] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (2--3) THEN
  S2N_PLT_TAC ex 3 THEN S2N_CALL_TAC "tls_dbg" ex [`read X30 s`] 8 THEN
  ARM_STEPS_TAC ex [9;10] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex [11] THEN
  S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (12--17) THEN
  S2N_CALCULATE_STACKTRACE_TAC ex [`pc:num`; `read X30 s`] 18 THEN
  ARM_STEPS_TAC ex (19--28) THEN
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL [ALL_TAC; S2N_IMW_FRAME_TAC] THEN
  REWRITE_TAC[S2N_IMR_RPOST] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h:H`; `g:tls_ghost`; `OcFailed`] THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REWRITE_TAC[s2n_drv_post; distinctness "tls_oc"] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TLS_STEP_FAILED_REFL THEN ASM_REWRITE_TAC[];
    S2N_IMW_HR_TAC `[(tlsb:int64),libs2n_tls_size]`;
    CONV_TAC WORD_REDUCE_CONV];;

let S2N_IMR_R1360 = prove(S2N_IMR_R1360_STMT, S2N_IMR_R1360_TAC);;

(* ------------------------------------------------------------------------- *)
(* R308: the loop test after the record.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_GHOSTS3 =
  GHOST_INTRO_TAC `mn32:int32`
    `read (memory :> bytes32 (word_add conn (word 2032)))` THEN
  GHOST_INTRO_TAC `ht32:int32`
    `read (memory :> bytes32 (word_add conn (word 2028)))` THEN
  GHOST_INTRO_TAC `sm32:int32`
    `read (memory :> bytes32 (word_add conn (word 2060)))`;;

(* the facts of the position at the head g1: the numbers, the handshake type *)
(* with the TLS 1.2 machine                                                  *)
let S2N_IMR_R308_FACTS_TAC =
  SUBGOAL_THEN `LENGTH(tls_g_inp g1) < LENGTH(tls_g_inp g)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `tls_rd_shape g g1`
                          then MP_TAC(REWRITE_RULE[tls_rd_shape] th)
                          else NO_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `32 * LENGTH(tls_g_inp g1) + (32 - val(mn32:int32)) < n`
    ASSUME_TAC THENL
   [S2N_IMW_ARITH_FROM [`LENGTH(tls_g_inp g1) < LENGTH(tls_g_inp g)`;
      `32 * LENGTH(tls_g_inp g) + (32 - m0) = n`; `m0 < 30`;
      `val(mn32:int32) < 30`];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(mn32:int32) < 32` ASSUME_TAC THENL
   [S2N_IMW_ARITH_FROM [`val(mn32:int32) < 30`]; ALL_TAC] THEN
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) -> has_const_named "s2n_drv_inv" (concl th))
                       asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv) in
    let fth = el 5 parts in
    ASSUME_TAC(REWRITE_RULE (S2N_IMW_ghost_eqs asl)
                 (MATCH_MP S2N_IMR_FIELDS_T0 fth)));;

let S2N_IMR_R308_FACTS2_TAC =
  SUBGOAL_THEN `~(sm32 = word 2:int32)
                ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12
                      (val(ht32:int32)) (val(mn32:int32)) <= APPLICATION_DATA`
    ASSUME_TAC THENL
   [REWRITE_TAC[GSYM S2N_IMR_VAL2] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`val(sm32:int32)`; `val(ht32:int32)`; `val(mn32:int32)`;
                  `tls_g_tr g1`] S2N_IMR_PROGRESS_NOT2B) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `~(val(sm32:int32) = 2)`
      then MP_TAC(MP th (ASSUME `~(val(sm32:int32) = 2)`)) else NO_TAC) THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`hs12:num`; `sm12:num`] S2N_IMR_TLS12_ENTRY0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    ALL_TAC];;

let S2N_IMR_IMPCONJ = TAUT `(p ==> q) /\ (p ==> r /\ s) ==> (p ==> q /\ s)`;;

(* the result of s2n_handshake_is_complete is tls_in_done of the ghost state *)
let S2N_IMR_COMPLETE_PRE_TAC =
  W(fun (asl,w) ->
    let a19 = snd(find (fun (_,th) -> concl th =
      `val(sm32:int32) = 2 ==> val(ht32:int32) = 35 \/ val ht32 = 51`) asl)
    and a20 = snd(find (fun (_,th) ->
      let c = concl th in
      is_imp c && lhand c = `val(sm32:int32) = 2` && is_conj(rand c) &&
      has_const_named "LENGTH" c) asl) in
    ASSUME_TAC(MATCH_MP S2N_IMR_IMPCONJ (CONJ a19 a20))) THEN
  MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `g1:tls_ghost`; `sm32:int32`;
                `ht32:int32`; `mn32:int32`; `hs12:num`; `sm12:num`]
               S2N_IMR_COMPLETE_IFF) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_TAC];;

let S2N_IMR_BIT1 = prove
 (`bit 0 (word_zx (word 1:int64):int32)`, CONV_TAC WORD_REDUCE_CONV);;

let S2N_IMR_BIT0 = prove
 (`~bit 0 (word_zx (word 0:int64):int32)`, CONV_TAC WORD_REDUCE_CONV);;

let s2n_imr_at (s:string) (tm:term) =
  vsubst [mk_var(s,`:armstate`),`s:armstate`] tm;;

(* the end: the head again (the case that the handshake is not complete) or  *)
(* the tail (complete), at the state s6                                      *)
let S2N_IMR_R308_FIN_TAC (donep:bool) =
  let at = s2n_imr_at "s6" in
  let ht_eq = at `read (memory :> bytes32 (word_add conn (word 2028))) s =
                  ht32`
  and mn_eq = at `read (memory :> bytes32 (word_add conn (word 2032))) s =
                  mn32`
  and sm_eq = at `read (memory :> bytes32 (word_add conn (word 2060))) s =
                  sm32` in
  let done_tm =
    `tls_in_done (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg g1` in
  let case_tm = if donep then done_tm else mk_neg done_tm in
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `read PC s6` then MP_TAC th
    else NO_TAC) THEN
  FIRST_ASSUM(fun c ->
    if is_iff(concl c) &&
       has_const_named "s2n_handshake_is_complete_gcc13_O2" (concl c)
    then REWRITE_TAC[c] else NO_TAC) THEN
  FIRST_ASSUM(fun c ->
    if concl c = case_tm then REWRITE_TAC[c] else NO_TAC) THEN
  REWRITE_TAC[S2N_IMR_BIT1; S2N_IMR_BIT0] THEN DISCH_TAC THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s6:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h1:H) (s6:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_drv_measure conn g1 (s6:armstate) < n` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_drv_measure] THEN
    FIRST_ASSUM(fun e -> if concl e = mn_eq then REWRITE_TAC[e] else NO_TAC)
    THEN
    FIRST_ASSUM(fun th ->
      if concl th = `32 * LENGTH(tls_g_inp g1) + (32 - val(mn32:int32)) < n`
      then ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL [ALL_TAC; S2N_IMW_FRAME_TAC] THEN
  REWRITE_TAC[S2N_IMR_RPOST] THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`h1:H`; `g1:tls_ghost`] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN REWRITE_TAC[s2n_drv_head] THEN
  REPEAT CONJ_TAC THEN (FIRST [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  (if donep then DISJ2_TAC else DISJ1_TAC) THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(fun e -> if concl e = ht_eq then REWRITE_TAC[e] else NO_TAC)
    THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(fun e -> if concl e = sm_eq then REWRITE_TAC[e] else NO_TAC)
    THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[WORD_ZX_ZX_32_64];
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `read X0 s6`
      then REWRITE_TAC[th] else NO_TAC) THEN
    FIRST_ASSUM(fun c ->
      if is_iff(concl c) &&
         has_const_named "s2n_handshake_is_complete_gcc13_O2" (concl c)
      then REWRITE_TAC[c] else NO_TAC) THEN
    FIRST_ASSUM(fun c -> if concl c = case_tm then REWRITE_TAC[c] else NO_TAC)
      THEN
    CONV_TAC WORD_REDUCE_CONV;
    FIRST_ASSUM ACCEPT_TAC];;

let S2N_IMR_R308_TAC =
  S2N_IMR_LAB_START_TAC S2N_IMR_GHOSTS3 THEN S2N_IMR_HEAD_TAC THEN
  S2N_IMW_FACTS_TAC THEN S2N_IMW_ENV12_TAC THEN S2N_IMW_FLAG20_TAC THEN
  S2N_IMR_R308_FACTS_TAC THEN S2N_IMR_R308_FACTS2_TAC THEN
  S2N_IMR_BLIND_INV_TAC `h1:H` `g1:tls_ghost` THEN
  ARM_STEPS_TAC ex (1--4) THEN
  S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
     S2N_HANDSHAKE_IS_COMPLETE_X67_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`conn:int64`; `read (memory :> bytes32 conn) s`;
     `read (memory :> bytes32 (word_add conn (word 2060))) s`;
     `read (memory :> bytes32 (word_add conn (word 2028))) s`;
     `read (memory :> bytes32 (word_add conn (word 2032))) s`;
     `hs12:num`; `sm12:num`; `pc:num`; `read X30 s`;
     `read X6 s`; `read X7 s`] 5 THEN
  S2N_IMR_COMPLETE_PRE_TAC THEN
  ASM_CASES_TAC
    `tls_in_done (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg g1`
  THENL
   [ARM_STEPS_TAC ex [6] THEN S2N_IMR_R308_FIN_TAC true;
    ARM_STEPS_TAC ex [6] THEN S2N_IMR_R308_FIN_TAC false];;

let S2N_IMR_R308 = prove(S2N_IMR_R308_STMT, S2N_IMR_R308_TAC);;

(* ------------------------------------------------------------------------- *)
(* R1448: the error exit after a failed read.                                *)
(* ------------------------------------------------------------------------- *)

(* the byte of the length of the session id is not 0: the test of the code  *)
let S2N_IMR_SID_NZ = prove
 (`!b:byte. ~(b = word 0)
            ==> ~(val(word_zx(word_zx(word_zx b:int32):int64):int32) = 0)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[VAL_EQ_0] THEN
  POP_ASSUM MP_TAC THEN BITBLAST_TAC);;

(* the branch on the type of the code (b.eq at offset 1476) resolved for a  *)
(* code that is not of the type blocked                                     *)
let S2N_IMR_NOTBLK_PC_TAC (sn:string) =
  let pcs = mk_comb(`read PC`,mk_var(sn,`:armstate`)) in
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = pcs then
      ASSUME_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0;
                              S2N_IMW_ERRT32] th)
    else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = pcs then MP_TAC th
    else NO_TAC) THEN
  FIRST_ASSUM(fun c ->
    if concl c = `~s2n_drv_blocked_type e32` then REWRITE_TAC[c]
    else NO_TAC) THEN
  DISCH_TAC;;

(* the start, with the two cases of the precondition: a blocked error (the   *)
(* invariant of the end of a blocked call) and an error of another type      *)
let S2N_IMR_R1448_START_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN
  GHOST_INTRO_TAC `e32:int32`
    `read (memory :> bytes32 (word_add tlsb (word 32)))` THEN
  GHOST_INTRO_TAC `sid8:byte`
    `read (memory :> bytes8 (word_add conn (word 160)))` THEN
  REWRITE_TAC[s2n_imw_regs] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_IMW_NORM_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_IMW_SLOTS_TAC THEN S2N_IMW_CONTRACTS_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && has_const_named "s2n_imw_bpost" (concl th)
    then DISJ_CASES_TAC th else NO_TAC);;

(* the blocked case: the type of the code is blocked, the return -1 *)
let S2N_IMR_R1448_B_TAC =
  S2N_IMW_APART_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
    is_conj(concl th) && has_const_named "s2n_imw_bpost" (concl th))) THEN
  MP_TAC(s2n_imw_spec S2N_IMW_ENV_BLIND_BPOST
          ["n",`130960`; "P",imwP; "s",`s0:armstate`; "g",`g1:tls_ghost`;
           "h",`h1:H`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "blind_bp")] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `e32:int32`)) THEN
  S2N_IMR_ERRNO_TAC THEN
  MAP_EVERY ASSUME_TAC [S2N_IMR_ZX1; S2N_IMR_ZX2] THEN
  S2N_IMR_W0_TAC "s11" `word 201326592:int32` THEN
  S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
     S2N_ERROR_GET_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`word 201326592:int32`; `pc:num`; `read X30 s`] 12 THEN
  ARM_STEPS_TAC ex (13--17) THEN
  S2N_IMR_PAUSED_TAC THEN
  MAP_EVERY ASSUME_TAC [S2N_IMR_NE1; S2N_IMR_NE2] THEN
  S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
     S2N_SET_BLOCKED_ERROR_FROM_ERRNO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`conn:int64`; `blocked:int64`; `word 201326592:int32`;
     `read (memory :> bytes8 (word_add conn (word 2056))) s`; `pc:num`;
     `read X30 s`; `read SP s`; `imp "__tls_get_addr":int64`; `tlsb:int64`;
     `ea:int64`; `el:num`; `ev:num`] 18 THEN
  S2N_IMW_SLOTS_TAC THEN ARM_STEPS_TAC ex (19--27) THEN
  S2N_IMW_NEST_NORM_TAC THEN
  S2N_IMW_UNBLIND_TAC "blind_bp" S2N_IMW_WENV `s27:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h1:H) (s27:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL [ALL_TAC; S2N_IMW_FRAME_TAC] THEN
  REWRITE_TAC[S2N_IMR_RPOST] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h1:H`; `g1:tls_ghost`; `OcBlockedRead`] THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_imw_bpost" (concl th) &&
       rand(concl th) = `s27:armstate`
    then MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_imw_bpost] th))
    else NO_TAC) THEN
  REWRITE_TAC[s2n_drv_post; distinctness "tls_oc"] THEN ASM_REWRITE_TAC[];;

(* the failed case: the end of the iteration after the call of              *)
(* s2n_set_blocked_error_from_errno (the step k is the bl to it): the        *)
(* epilogue and the failed outcome                                           *)
let S2N_IMR_R1448_FTAIL_TAC (k:int) =
  S2N_IMR_PAUSED_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = `~s2n_drv_blocked_type e32`
    then MP_TAC(MATCH_MP S2N_IMR_NOT_BLOCKED_NE th) THEN
         DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS)
    else NO_TAC) THEN
  S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
     S2N_SET_BLOCKED_ERROR_FROM_ERRNO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`conn:int64`; `blocked:int64`; `e32:int32`;
     `read (memory :> bytes8 (word_add conn (word 2056))) s`; `pc:num`;
     `read X30 s`; `read SP s`; `imp "__tls_get_addr":int64`; `tlsb:int64`;
     `ea:int64`; `el:num`; `ev:num`] (k+1) THEN
  S2N_IMW_SLOTS_TAC THEN ARM_STEPS_TAC ex ((k+2)--(k+10)) THEN
  S2N_IMW_NEST_NORM_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL [ALL_TAC; S2N_IMW_FRAME_TAC] THEN
  REWRITE_TAC[S2N_IMR_RPOST] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h1:H`; `g1:tls_ghost`; `OcFailed`] THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REWRITE_TAC[s2n_drv_post; distinctness "tls_oc"] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [S2N_IMW_HR_TAC S2N_IMW_WENV;
    FIRST_ASSUM(fun th ->
      if concl th = `~s2n_drv_blocked_type e32`
      then ACCEPT_TAC(MATCH_MP S2N_IMR_NOT_BLOCKED_NEIO th) else NO_TAC)];;

let S2N_IMR_R1448_F_TAC =
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
    is_conj(concl th) &&
    has_const_named "s2n_drv_blocked_type" (concl th))) THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_imr_cfg" (concl th)
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS(REWRITE_RULE[s2n_imr_cfg; LET_DEF; LET_END_DEF] th))
    else NO_TAC) THEN
  ABBREV_TAC
    `cfgp:int64 = read (memory :> bytes64 (word_add conn (word 8))) s0` THEN
  ABBREV_TAC
    `fl8:byte = read (memory :> bytes8 (word_add cfgp (word 0))) s0` THEN
  S2N_IMW_APART_TAC THEN
  S2N_IMR_ERRNO_TAC THEN S2N_IMR_W0_TAC "s11" `e32:int32` THEN
  S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
     S2N_ERROR_GET_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`e32:int32`; `pc:num`; `read X30 s`] 12 THEN
  ARM_STEPS_TAC ex (13--14) THEN S2N_IMR_NOTBLK_PC_TAC "s14" THEN
  ARM_STEPS_TAC ex [15] THEN
  ASM_CASES_TAC `sid8 = word 0:byte` THENL
   [(* the session id is empty: nothing to remove from the cache *)
    ARM_STEPS_TAC ex [16] THEN ARM_STEPS_TAC ex (17--19) THEN
    S2N_IMR_R1448_FTAIL_TAC 19;
    (* the session is removed from the cache (a no-op: the cache is off) *)
    ARM_STEPS_TAC ex [16] THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `read PC s16` then
        MP_TAC th THEN
        REWRITE_TAC[MATCH_MP S2N_IMR_SID_NZ
                      (ASSUME `~(sid8 = word 0:byte)`)] THEN
        DISCH_TAC
      else NO_TAC) THEN
    ARM_STEPS_TAC ex (17--18) THEN
    SUBGOAL_THEN
     `nonoverlapping (conn:int64,4280)
        (word_sub (word_sub stackpointer (word 128)) (word 112):int64,112)`
     ASSUME_TAC THENL [S2N_IMW_WIN_APART_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `nonoverlapping (cfgp:int64,552)
        (word_sub (word_sub stackpointer (word 128)) (word 112):int64,112)`
     ASSUME_TAC THENL [S2N_IMW_WIN_APART_TAC; ALL_TAC] THEN
    S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
       S2N_TRY_DELETE_SESSION_CACHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
      [`conn:int64`; `cfgp:int64`; `fl8:byte`; `112`; `pc:num`;
       `read X30 s`; `read SP s`; `imp "__tls_get_addr":int64`; `tlsb:int64`;
       `ea:int64`; `el:num`; `ev:num`] 19 THEN
    ARM_STEPS_TAC ex (20--23) THEN S2N_IMR_R1448_FTAIL_TAC 23];;

let S2N_IMR_R1448_TAC =
  S2N_IMR_R1448_START_TAC THENL
   [S2N_IMR_R1448_B_TAC; S2N_IMR_R1448_F_TAC];;

let S2N_IMR_R1448 = prove(S2N_IMR_R1448_STMT, S2N_IMR_R1448_TAC);;

(* ------------------------------------------------------------------------- *)
(* R304: the test of the sign of the result of s2n_handshake_read_io.        *)
(* ------------------------------------------------------------------------- *)

let s2n_imr_r304_r308_il = s2n_imw_ilist S2N_IMR_R308 ["P",imwP];;

let s2n_imr_r304_r1448_il = s2n_imw_ilist S2N_IMR_R1448 ["P",imwP];;

(* the start: the environment, the GOT facts, and the postcondition of the   *)
(* call unfolded (with its heap h1)                                          *)
let S2N_IMR_R304_START_TAC =
  S2N_IMR_LAB_START_TAC ALL_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_drv_rd_post" (concl th)
    then MP_TAC(REWRITE_RULE[s2n_drv_rd_post] th) else NO_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:H` (MAP_EVERY ASSUME_TAC o CONJUNCTS));;

(* the result is 0: the head after the record, the test of the loop *)
let S2N_IMR_R304_A_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && has_const_named "tls_rd_shape" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
  S2N_IMR_HEAD_TAC THEN
  S2N_IMR_BLIND_INV_TAC `h1:H` `g1:tls_ghost` THEN
  ARM_STEPS_TAC ex [1] THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s1:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h1:H) (s1:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_HEAD_AT2_TAC "s1" `g1:tls_ghost` THEN
  S2N_IMR_T_SUB_TAC (ex,S2N_IMR_R308) s2n_imr_r304_r308_il 2;;

(* the result is -1 and the call blocked: the exit with the head after the   *)
(* call (the weak secrets are the strict ones: the server waits)             *)
let S2N_IMR_R304_B_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && has_const_named "s2n_drv_head" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
  S2N_IMR_HEAD_TAC THEN
  S2N_IMR_BLIND_INV_TAC `h1:H` `g1:tls_ghost` THEN
  ARM_STEPS_TAC ex [1] THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s1:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h1:H) (s1:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  SUBGOAL_THEN `~(tls_nfin (tls_ev_msgs (tls_g_tr g1)) = 2)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `tls_g_tr g1 = tls_g_tr g` then REWRITE_TAC[th]
      else NO_TAC) THEN
    MATCH_MP_TAC (SPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`]
                        TLS_SRV_READS_NFIN) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th) &&
      rand(concl th) = `s1:armstate`) asl) in
    let nf = snd(find (fun (_,th) ->
      concl th = `~(tls_nfin (tls_ev_msgs (tls_g_tr g1)) = 2)`) asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv) in
    MAP_EVERY ASSUME_TAC
      [MATCH_MP S2N_IMR_INV_BPOST (CONJ inv nf); el 1 parts;
       MATCH_MP S2N_IMR_INV_WIRE inv]) THEN
  S2N_IMR_T_SUB_TAC (ex,S2N_IMR_R1448) s2n_imr_r304_r1448_il 2;;

(* what the error exit reads of the configuration, from the failed outcome  *)
(* of the call: the flag use_session_cache is clear (s2n_cfg_ok) *)
let S2N_IMR_CFG_BIT = prove
 (`!pc conn (s:armstate).
     s2n_cfg_ok pc conn s
     ==> ~bit 3 (read (memory :> bytes8
                  (word_add (read (memory :> bytes64
                              (word_add conn (word 8))) s) (word 0))) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the result is -1 and the call failed: the exit with the facts that the   *)
(* error exit reads of the configuration: the block is live and not NULL    *)
(* (it is apart from the first page), the flag is clear                      *)
let S2N_IMR_R304_C_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) && has_const_named "s2n_cfg_ok" (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_cfg_ok" (concl th)
    then ASSUME_TAC(MATCH_MP S2N_IMR_CFG_BIT th) else NO_TAC) THEN
  S2N_IMW_APART_TAC THEN
  SUBGOAL_THEN
   `~(read (memory :> bytes64 (word_add conn (word 8))) s0 = word 0:int64)`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`read (memory :> bytes64 (word_add conn (word 8))) s0`;
                  `s2n_config_size:num`] S2N_IMR_NONNULL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
    `cfgp:int64 = read (memory :> bytes64 (word_add conn (word 8))) s0` THEN
  ABBREV_TAC
    `fl8:byte = read (memory :> bytes8 (word_add cfgp (word 0))) s0` THEN
  ARM_STEPS_TAC ex [1] THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h1:H) (s1:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_imr_cfg conn (live:H->(int64#num)list) (h1:H) (s1:armstate)`
   ASSUME_TAC THENL
   [REWRITE_TAC[s2n_imr_cfg; LET_DEF; LET_END_DEF] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if has_const_named "s2n_drv_blocked_type" (concl th)
    then ASSUME_TAC(MATCH_MP S2N_IMR_NOT_BLOCKED_NEIO th) else NO_TAC) THEN
  S2N_IMR_T_SUB_TAC (ex,S2N_IMR_R1448) s2n_imr_r304_r1448_il 2;;

let S2N_IMR_R304_TAC =
  S2N_IMR_R304_START_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) && has_const_named "tls_rd_shape" (concl th)
    then DISJ_CASES_TAC th else NO_TAC) THENL
   [S2N_IMR_R304_A_TAC;
    FIRST_X_ASSUM(fun th ->
      if is_conj(concl th) && has_const_named "s2n_cfg_ok" (concl th)
      then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if is_disj(concl th) && has_const_named "s2n_cfg_ok" (concl th)
      then DISJ_CASES_TAC th else NO_TAC) THENL
     [S2N_IMR_R304_B_TAC; S2N_IMR_R304_C_TAC]];;

let S2N_IMR_R304 = prove(S2N_IMR_R304_STMT, S2N_IMR_R304_TAC);;

(* ------------------------------------------------------------------------- *)
(* R288: *blocked := 1 and the call of s2n_handshake_read_io.                *)
(* ------------------------------------------------------------------------- *)

(* the bundle of the hypotheses of s2n_handshake_read_io from the bundle of  *)
(* the iteration (the same conjuncts: the handlers of the ClientHello and    *)
(* of the Finished message, and the change_cipher_spec handler)              *)
let S2N_IMR_HYPS_RIO_TAC =
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_hyps_impl" (concl th)) asl) in
    let (_,args) = strip_comb (concl th) in
    let n = length args in
    let rio_args = fst(chop_list (n - 6) args) in
    let target = list_mk_icomb "s2n_drv_hyps_rio" rio_args in
    SUBGOAL_THEN target ASSUME_TAC THENL
     [REWRITE_TAC[s2n_drv_hyps_rio] THEN
      MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_drv_hyps_impl] th)) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC]);;

let s2n_imr_rio_il =
  s2n_imw_ilist S2N_IMR_RIO
   ["stackpointer",`read SP s`; "returnaddress",`read X30 s`; "P",imwP;
    "x29_0",`read X29 s`; "x19_0",`read X19 s`; "x20_0",`read X20 s`;
    "x21_0",`read X21 s`; "x22_0",`read X22 s`; "x23_0",`read X23 s`;
    "x24_0",`read X24 s`; "x25_0",`read X25 s`; "x26_0",`read X26 s`;
    "x27_0",`read X27 s`; "x28_0",`read X28 s`];;

let s2n_imr_r288_r304_il =
  s2n_imw_ilist S2N_IMR_R304 ["P",imwP; "g1",`g':tls_ghost`];;

(* the outcomes of the call that leave through the continuations of the      *)
(* postcondition (the escape and the failures at the sites of the callees)   *)
let S2N_IMR_R288_EXIT_TAC (k:int) =
  S2N_IMW_G_FINAL_TAC `s5:armstate` THEN REWRITE_TAC[S2N_IMR_RPOST] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN
  (if k = 0 then DISJ1_TAC else DISJ2_TAC) THEN FIRST_ASSUM ACCEPT_TAC;;

let S2N_IMR_R288_TAC =
  S2N_IMR_LAB_START_TAC ALL_TAC THEN S2N_IMR_HEAD_TAC THEN
  S2N_IMW_FACTS_TAC THEN S2N_IMW_HEAP_TAC THEN
  S2N_IMR_BLIND_INV_TAC `h:H` `g:tls_ghost` THEN
  ARM_STEPS_TAC ex (1--4) THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s4:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s4:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_HEAD_AT2_TAC "s4" `g:tls_ghost` THEN
  S2N_IMR_HYPS_RIO_TAC THEN S2N_IMR_ENV_AT 130832 128 THEN
  SUBGOAL_THEN `128 + cbw <= 130832` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  S2N_IMW_SLOT_FACTS_TAC s2n_imr_lits THEN
  S2N_IMW_G_SUB_TAC (ex,S2N_IMR_RIO) s2n_imr_rio_il 5 THEN
  S2N_IMW_SLOT_FACTS_DROP THENL
   [S2N_IMR_T_SUB_TAC (ex,S2N_IMR_R304) s2n_imr_r288_r304_il 6;
    S2N_IMR_R288_EXIT_TAC 0;
    S2N_IMR_R288_EXIT_TAC 1];;

let S2N_IMR_R288 = prove(S2N_IMR_R288_STMT, S2N_IMR_R288_TAC);;

(* ------------------------------------------------------------------------- *)
(* R204: the position in the tables, the writer of the entry and the read.   *)
(* ------------------------------------------------------------------------- *)

(* the state machine table of TLS 1.3: the address of the entry and the     *)
(* fields of the entry i (copies of lemmas of the proof of the write pass)  *)
let S2N_IMR_SMADDR = prove
 (`!(b:int64) i k. i < 4294967296
     ==> word_add (word_add b
           (word_shl (word_add (word_zx (word i:int32):int64)
                      (word_shl (word_zx (word i:int32):int64) 1)) 3))
         (word k) = word_add b (word(24 * i + k))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_zx (word i:int32):int64 = word i` SUBST1_TAC THENL
   [REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32] THEN
    SUBGOAL_THEN `i MOD 2 EXP 32 = i` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC[]; REFL_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[WORD_SHL_WORD; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `2 EXP 3 * (i + 2 EXP 1 * i) = 24 * i` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]);;

let S2N_IMR_SMADDR0 = prove
 (`!(b:int64) i. i < 4294967296
     ==> word_add b
           (word_shl (word_add (word_zx (word i:int32):int64)
                      (word_shl (word_zx (word i:int32):int64) 1)) 3) =
         word_add b (word(24 * i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `i:num`; `0`] S2N_IMR_SMADDR) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]);;

(* the facts of the entry i of the table of the state machine, in the forms  *)
(* that the loads of the code have: base b, and the zero-extended index      *)
let S2N_IMR_SM_FACTS = prove
 (`!(s:armstate) (b:int64) pc i.
     read (memory :> bytes(b,504)) s =
     num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\ i < 21
     ==> read (memory :> bytes8 (word_add b
           (word_shl (word_add (word_zx (word i:int32):int64)
                      (word_shl (word_zx (word i:int32):int64) 1)) 3))) s =
         word(tls13_sm_record_type_gcc13_O2 i) /\
         read (memory :> bytes8 (word_add (word_add b
           (word_shl (word_add (word_zx (word i:int32):int64)
                      (word_shl (word_zx (word i:int32):int64) 1)) 3))
           (word 1))) s = word(tls13_sm_message_type_gcc13_O2 i) /\
         read (memory :> bytes8 (word_add (word_add b
           (word_shl (word_add (word_zx (word i:int32):int64)
                      (word_shl (word_zx (word i:int32):int64) 1)) 3))
           (word 2))) s = word(tls13_sm_writer_gcc13_O2 i) /\
         read (memory :> bytes64 (word_add (word_add b
           (word_shl (word_add (word_zx (word i:int32):int64)
                      (word_shl (word_zx (word i:int32):int64) 1)) 3))
           (word 8))) s = tls13_sm_handler_gcc13_O2 pc i 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`; `s:armstate`;
                 `b:int64`; `pc:num`; `i:num`]
         TLS13_STATE_MACHINE_READ_GCC13_O2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `i < 4294967296` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th = `i < 21` then MP_TAC th else NO_TAC)
    THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_IMR_SMADDR; S2N_IMR_SMADDR0] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SIMP_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;


(* the tables of TLS 1.2: the entry of the table of handshakes and the      *)
(* writer of the entry of the table of message types (copies of lemmas of   *)
(* the proof of s2n_handshake_is_complete)                                   *)
let S2N_IMR_HIC_SX = prove
 (`!x:int32. val x < 2 EXP 31 ==> word_sx x:int64 = word(val x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_sx] THEN
  MP_TAC(ISPEC `x:int32` IVAL_EQ_VAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 - 1 = 31`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM WORD_IWORD]);;

let S2N_IMR_HIC_ADDR = prove
 (`!b:int64 mn:int32 t:int32.
     val mn < 32
     ==> word_add (word_add b (word_shl (word_sx mn) 2))
                  (word_shl (word_zx t) 7) =
         word_add b (word(128 * val t + 4 * val mn))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(mn:int32) < 2 EXP 31` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[S2N_IMR_HIC_SX]] THEN
  REWRITE_TAC[word_zx; WORD_SHL_WORD; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_IMR_HIC_TLS12_READ = prove
 (`!(m:(S,int64->byte)component) s b hs t k.
     read (m :> bytes(b,32768)) s = hs /\ t < 256 /\ k < 32
     ==> read (m :> bytes32(word_add b (word(128 * t + 4 * k)))) s =
         word(s2n_conn_tls12_handshake_entry_gcc13_O2 hs t k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BYTES32_WBYTES; s2n_conn_tls12_handshake_entry_gcc13_O2] THEN
  MP_TAC(ISPECL [`m:(S,int64->byte)component`; `b:int64`; `32768`; `hs:num`;
                 `128 * t + 4 * k`; `s:S`]
          (INST_TYPE [`:32`,`:N`] TLS13_TABLES_READ_WBYTES)) THEN
  ASM_REWRITE_TAC[TLS13_TABLES_DIMINDEX_DIV8] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN REFL_TAC);;

let S2N_IMR_HIC_SM_ADDR = prove
 (`!b:int64 e.
     e < 2 EXP 32
     ==> word_add
          (word_add b (word_shl (word_add (word_zx (word e:int32))
                                  (word_shl (word_zx (word e:int32)) 1)) 3))
          (word 2) =
         word_add b (word(24 * e + 2))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_zx (word e:int32):int64 = word e` SUBST1_TAC THENL
   [REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  REWRITE_TAC[WORD_SHL_WORD; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_IMR_HIC_TLS12_SM_READ = prove
 (`!(m:(S,int64->byte)component) s b sm12 i.
     read (m :> bytes(b,504)) s = sm12 /\ i < 21
     ==> read (m :> bytes8(word_add b (word(24 * i + 2)))) s =
         word(s2n_handshake_is_complete_tls12_writer_gcc13_O2 sm12 i)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BYTES8_WBYTES;
              s2n_handshake_is_complete_tls12_writer_gcc13_O2] THEN
  MP_TAC(ISPECL [`m:(S,int64->byte)component`; `b:int64`; `504`;
                 `sm12:num`; `24 * i + 2`; `s:S`]
          (INST_TYPE [`:8`,`:N`] TLS13_TABLES_READ_WBYTES)) THEN
  ASM_REWRITE_TAC[TLS13_TABLES_DIMINDEX_DIV8] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN REFL_TAC);;


(* the entry of the TLS 1.2 table of handshakes at the position (ht, mn) in  *)
(* the form of the loads of the code, from the bytes of the table            *)
let S2N_IMR_TLS12_ENTRY_FACT = prove
 (`!(s:armstate) (b:int64) hs (ht:int32) (mn:int32).
     read (memory :> bytes(b,32768)) s = hs /\ val ht < 256 /\ val mn < 32
     ==> read (memory :> bytes32 (word_add (word_add b
           (word_shl (word_sx mn) 2)) (word_shl (word_zx ht) 7))) s =
         word(s2n_conn_tls12_handshake_entry_gcc13_O2 hs (val ht) (val mn))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_IMR_HIC_ADDR] THEN
  MATCH_MP_TAC S2N_IMR_HIC_TLS12_READ THEN ASM_REWRITE_TAC[]);;

(* the writer of the entry e of the TLS 1.2 table of message types, in the   *)
(* form of the load of the code                                              *)
let S2N_IMR_TLS12_WRITER_FACT = prove
 (`!(s:armstate) (b:int64) sm12 e.
     read (memory :> bytes(b,504)) s = sm12 /\ e < 21
     ==> read (memory :> bytes8 (word_add (word_add b
           (word_shl (word_add (word_zx (word e:int32):int64)
                      (word_shl (word_zx (word e:int32):int64) 1)) 3))
           (word 2))) s =
         word(s2n_handshake_is_complete_tls12_writer_gcc13_O2 sm12 e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `e < 2 EXP 32` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[S2N_IMR_HIC_SM_ADDR]] THEN
  MATCH_MP_TAC S2N_IMR_HIC_TLS12_SM_READ THEN ASM_REWRITE_TAC[]);;

(* the writer of the first message of the TLS 1.2 tables is the client's     *)
let S2N_IMR_TLS12_W0 = prove
 (`!hs12 sm12. s2n_drv_t12 hs12 sm12
     ==> s2n_handshake_is_complete_tls12_writer_gcc13_O2 sm12 0 = 67`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_t12] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_handshake_is_complete_tls12_writer_gcc13_O2; DIV_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the table entries in the forms of the loads of the code, the facts of     *)
(* the position, the test of the state machine                               *)
let S2N_IMR_ENTRY_AT (mnt:term) (htt:term) (sv:term) =
  MP_TAC(SPECL [`pc:num`; mnt; htt; sv] S2N_IMW_ENTRY) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      S2N_IMW_ARITH_FROM [`val(mn:int32) < 30`]];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC th THEN ASSUME_TAC(REWRITE_RULE[WORD_ADD] th));;

let S2N_IMR_SM_AT (sv:term) =
  MP_TAC(ISPECL [sv; `word(pc + 1140240):int64`; `pc:num`; `i:num`]
         S2N_IMR_SM_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MAP_EVERY ASSUME_TAC o
    CONJUNCTS)];;

(* the server reads at a position where the writer of the table is the peer  *)
(* (TLS 1.3 machine): tls_srv_reads from the entry of the table; the names   *)
(* of the ghosts of the position are given by the substitution ren           *)
let S2N_IMR_READS_GEN (ren:(term*term) list) =
  let sub = vsubst ren in
  W(fun (asl,w) ->
    let find f = snd(find (fun (_,th) -> f (concl th)) asl) in
    let sm = find (fun c -> c = sub `val(sm:int32) = 2`) in
    let absth = find (fun c ->
      c = `tls_inv_abs
             (s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps) cfg g`)
    and flnil = find (fun c -> c = `tls_g_fl g = []`)
    and tdisj = MP (find (fun c ->
      c = sub `val(sm:int32) = 2
               ==> val(ht:int32) = 35 \/ val ht = 51`)) sm
    and lenth = CONJUNCT2 (MP (find (fun c ->
      c = sub `val(sm:int32) = 2
               ==> ~(tls13_handshake_gcc13_O2 (val(ht:int32)) = []) /\
                   val(mn:int32) <
                   LENGTH(tls13_handshake_gcc13_O2 (val ht))`)) sm)
    and relp = REWRITE_RULE[sm] (find (fun c ->
      c = sub `s2n_rel_progress (val(sm:int32)) (val(ht:int32))
                 (val(mn:int32)) (tls_g_tr g)`))
    and wr = find (fun c -> c = `tls13_sm_writer_gcc13_O2 i = 67`)
    and ieq = find (fun c ->
      c = sub `EL (val(mn:int32))
                 (tls13_handshake_row_gcc13_O2 (val(ht:int32))) = i`) in
    let wr' = REWRITE_RULE[SYM ieq] wr in
    let th = MP (SPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`;
                        sub `val(ht:int32)`; sub `val(mn:int32)`]
                       S2N_ENT_READS)
                (end_itlist CONJ [absth; flnil; tdisj; lenth; relp; wr']) in
    ASSUME_TAC th);;

let S2N_IMR_READS_TAC = S2N_IMR_READS_GEN [];;

(* the handshake type is 0 with the TLS 1.2 machine (from the invariant)     *)
let S2N_IMR_T0_TAC =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th) &&
      rand(concl th) = `s0:armstate`) asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv) in
    let fth = el 5 parts in
    ASSUME_TAC(REWRITE_RULE (S2N_IMW_ghost_eqs asl)
                 (MATCH_MP S2N_IMR_FIELDS_T0 fth)));;

(* the PC fact of the state sn, a conditional on the comparison of a 32-bit  *)
(* register (zero extended twice) with a constant, resolved by the           *)
(* assumptions (the case facts about the register)                           *)
let S2N_IMR_PCCMP_TAC (sn:string) =
  let pcs = mk_comb(`read PC`,mk_var(sn,`:armstate`)) in
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = pcs then MP_TAC th
    else NO_TAC) THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

let S2N_IMR_SRV_READS_NIL = prove
 (`!P cfg (g:tls_ghost). tls_g_fl g = [] /\ tls_g_tr g = []
                         ==> tls_srv_reads P cfg g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_srv_reads; tls_in_wait; tls_hrr_ccs_owed] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `S_START` THEN REWRITE_TAC[S2N_IMR_TRACE_NIL; tls_srv_waits];
    REWRITE_TAC[tls_ev_msgs; LENGTH; ARITH_RULE `~(0 = 2)`]]);;

let s2n_imr_r204_r288_il =
  s2n_imw_ilist S2N_IMR_R288 ["P",imwP; "m0",`val(mn:int32)`];;

let S2N_IMR_R204_START_TAC =
  S2N_IMR_LAB_START_TAC ALL_TAC THEN S2N_IMR_HEAD_TAC THEN
  S2N_IMW_FACTS_TAC THEN S2N_IMW_HEAP_TAC THEN S2N_IMW_ENV12_TAC THEN
  S2N_IMR_T0_TAC THEN
  S2N_IMR_BLIND_INV_TAC `h:H` `g:tls_ghost` THEN
  ARM_STEPS_TAC ex (1--3) THEN
  ASM_CASES_TAC `sm = word 2:int32`;;

(* the state machine of TLS 1.3: the entry of the table of handshakes and    *)
(* the writer of its entry in the table of the state machine                 *)
let S2N_IMR_R204_SM2_TAC =
  ARM_STEPS_TAC ex [4] THEN
  SUBGOAL_THEN `val(sm:int32) = 2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_IMR_VAL2]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `val(sm:int32) = 2` &&
       has_const_named "tls13_sm_writer_gcc13_O2" (concl th)
    then ASSUME_TAC(MP th (ASSUME `val(sm:int32) = 2`)) else NO_TAC) THEN
  ARM_STEPS_TAC ex (5--15) THEN
  S2N_IMR_ENTRY_AT `mn:int32` `ht:int32` `s15:armstate` THEN
  ABBREV_TAC `i = EL (val(mn:int32)) (tls13_handshake_row_gcc13_O2
                                       (val(ht:int32)))` THEN
  SUBGOAL_THEN `i < 21` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN MATCH_MP_TAC S2N_IMW_ROW_BOUND THEN
    FIRST_ASSUM(fun th -> if concl th = `val(mn:int32) < 30` then MP_TAC th
                          else NO_TAC) THEN ARITH_TAC;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (16--18) THEN S2N_IMR_SM_AT `s18:armstate` THEN
  ARM_STEPS_TAC ex [19] THEN ARM_STEPS_TAC ex (20--21) THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s21:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s21:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_HEAD_AT2_TAC "s21" `g:tls_ghost` THEN
  S2N_IMR_READS_TAC THEN
  S2N_IMR_T_SUB_TAC (ex,S2N_IMR_R288) s2n_imr_r204_r288_il 22;;

(* the state machine of TLS 1.2: the first message, the entries of its      *)
(* tables from the facts of the environment                                  *)
let S2N_IMR_R204_NE2_TAC =
  SUBGOAL_THEN `~(val(sm:int32) = 2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_IMR_VAL2]; ALL_TAC] THEN
  MP_TAC(SPECL [`val(sm:int32)`; `val(ht:int32)`; `val(mn:int32)`;
                `tls_g_tr g`] S2N_IMR_PROGRESS_NOT2B) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ARM_STEPS_TAC ex [4] THEN S2N_IMR_PCCMP_TAC "s4" THEN
  ARM_STEPS_TAC ex (5--13) THEN
  SUBGOAL_THEN `val(ht:int32) = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `~(val(sm:int32) = 2)` &&
         rand(concl th) = `val(ht:int32) = 0` then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s13:armstate`; `word(pc + 1107472):int64`; `hs12:num`;
                 `ht:int32`; `mn:int32`] S2N_IMR_TLS12_ENTRY_FACT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(REWRITE_RULE
      [ASSUME `val(ht:int32) = 0`; ASSUME `val(mn:int32) = 0`;
       MATCH_MP S2N_IMR_TLS12_ENTRY0 (ASSUME `s2n_drv_t12 hs12 sm12`)]
      th)) THEN
  ARM_STEPS_TAC ex (14--16) THEN
  SUBGOAL_THEN
   `read (memory :> bytes8 (word_add (word (pc + 1140744)) (word 2))) s16 =
    word 67` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s16:armstate`; `word(pc + 1140744):int64`; `sm12:num`;
                   `0`] S2N_IMR_TLS12_WRITER_FACT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `word_shl (word_add (word_zx (word 0:int32):int64)
                         (word_shl (word_zx (word 0:int32):int64) 1)) 3 =
      word 0` (fun th -> REWRITE_TAC[th]) THENL
     [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[WORD_ADD_0;
                MATCH_MP S2N_IMR_TLS12_W0 (ASSUME `s2n_drv_t12 hs12 sm12`)];
    ALL_TAC] THEN
  ARM_STEPS_TAC ex [17] THEN ARM_STEPS_TAC ex (18--19) THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s19:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s19:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_HEAD_AT2_TAC "s19" `g:tls_ghost` THEN
  MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`] S2N_IMR_SRV_READS_NIL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  S2N_IMR_T_SUB_TAC (ex,S2N_IMR_R288) s2n_imr_r204_r288_il 20;;

let S2N_IMR_R204_TAC =
  S2N_IMR_R204_START_TAC THENL
   [S2N_IMR_R204_SM2_TAC; S2N_IMR_R204_NE2_TAC];;

let S2N_IMR_R204 = prove(S2N_IMR_R204_STMT, S2N_IMR_R204_TAC);;

(* ------------------------------------------------------------------------- *)
(* R176: the status of the connection, then the lemma at offset 204.         *)
(* ------------------------------------------------------------------------- *)

(* the result of s2n_connection_check_io_status is a conditional: split on   *)
(* its condition                                                             *)
let S2N_IMR_IO_SPLIT_TAC (sv:term) =
  W(fun (asl,w) ->
    let x0 = mk_comb(`read X0`,sv) in
    let x0th = snd(find (fun (_,th) ->
      let c = concl th in
      is_eq c && lhand c = x0 && is_cond(rand c)) asl) in
    let (c,_) = dest_cond(rand(concl x0th)) in
    let resolve cc =
      FIRST_ASSUM(fun cth ->
        if concl cth = cc then
          FIRST_X_ASSUM(fun th ->
            if concl th = concl x0th then ASSUME_TAC(REWRITE_RULE[cth] th)
            else NO_TAC)
        else NO_TAC) in
    ASM_CASES_TAC c THENL [resolve c; resolve (mk_neg c)]);;

let S2N_IMR_R176_START_TAC =
  S2N_IMR_LAB_START_TAC
    (GHOST_INTRO_TAC `pause8:byte`
       `read (memory :> bytes8 (word_add conn (word 2056)))`) THEN
  S2N_IMR_HEAD_TAC THEN S2N_IMW_FACTS_TAC THEN S2N_IMW_HEAP_TAC THEN
  S2N_IMR_BLIND_INV_TAC `h:H` `g:tls_ghost` THEN
  ARM_STEPS_TAC ex (1--3) THEN
  SUBGOAL_THEN
   `nonoverlapping (conn:int64,4280)
      (word_sub (word_sub stackpointer (word 128)) (word 48):int64,48)`
   ASSUME_TAC THENL [S2N_IMW_WIN_APART_TAC; ALL_TAC] THEN
  ARM_STEPS_TAC ex [4] THEN
  SUBGOAL_THEN `read W1 s4 = word 2:int32` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
     S2N_CONNECTION_CHECK_IO_STATUS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`conn:int64`; `word 2:int32`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__read_closed))) s`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__write_closed))) s`;
     `read (memory :> bytes8 (word_add conn
        (word s2n_connection__actual_protocol_version))) s`;
     `read (memory :> bytes32 (word_add conn
        (word s2n_connection__mode))) s`;
     `read (memory :> bytes8 (word_add conn
        (word s2n_connection__client_protocol_version))) s`;
     `read (memory :> bytes8 (word_add conn
        (word s2n_connection__server_protocol_version))) s`;
     `pc:num`; `read X30 s`; `read SP s`] 5 THEN
  S2N_IMW_NEST_NORM_TAC THEN S2N_IMR_IO_SPLIT_TAC `s5:armstate`;;

let s2n_imr_r176_r204_il = s2n_imw_ilist S2N_IMR_R204 ["P",imwP];;

(* the connection is open: the flag of a paused handshake is clear (the     *)
(* invariant), the table lookups are the lemma at offset 204                *)
let S2N_IMR_R176_OPEN_TAC =
  ARM_STEPS_TAC ex (6--8) THEN
  S2N_PC_TAC [BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64;
              ARITH] THEN
  S2N_IMW_NEST_NORM_TAC THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s8:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s8:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_HEAD_AT2_TAC "s8" `g:tls_ghost` THEN
  S2N_IMR_T_SUB_TAC (ex,S2N_IMR_R204) s2n_imr_r176_r204_il 9;;

(* the connection is closed: the report of the error (offset 1360) *)
let S2N_IMR_R176_CLOSED_TAC =
  ARM_STEPS_TAC ex [6] THEN S2N_IMW_NEST_NORM_TAC THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s6:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s6:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th) &&
      rand(concl th) = `s6:armstate`) asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv) in
    MAP_EVERY ASSUME_TAC [el 0 parts; el 2 parts; el 3 parts]) THEN
  S2N_IMR_T_SUB_TAC (ex,S2N_IMR_R1360)
    (s2n_imw_ilist S2N_IMR_R1360 ["P",imwP]) 7;;

let S2N_IMR_R176_TAC =
  S2N_IMR_R176_START_TAC THENL
   [S2N_IMR_R176_OPEN_TAC; S2N_IMR_R176_CLOSED_TAC];;

let S2N_IMR_R176 = prove(S2N_IMR_R176_STMT, S2N_IMR_R176_TAC);;

(* ------------------------------------------------------------------------- *)
(* R128: errno and s2n_errno are cleared, s2n_flush is called (it returns 0  *)
(* and leaves the state alone: the lemma S2N_IMR_FLUSH0), then offset 176.   *)
(* ------------------------------------------------------------------------- *)

let s2n_imr_flush0_il = s2n_imw_ilist S2N_IMR_FLUSH0
  ["n",`130832`; "stackpointer",`read SP s`; "returnaddress",`read X30 s`;
   "P",imwP;
   "ht",`read (memory :> bytes32 (word_add conn (word 2028))) s`;
   "mn",`read (memory :> bytes32 (word_add conn (word 2032))) s`;
   "sm",`read (memory :> bytes32 (word_add conn (word 2060))) s`];;

let s2n_imr_r128_r176_il = s2n_imw_ilist S2N_IMR_R176 ["P",imwP];;

let S2N_IMR_R128_TAC =
  S2N_IMR_LAB_START0_TAC ALL_TAC THEN S2N_IMR_HEAD_TAC THEN
  S2N_IMW_FACTS_TAC THEN S2N_PCREL_MEMORY_TAC THEN S2N_IMW_HEAP_TAC THEN
  S2N_IMR_BLIND_INV_TAC `h:H` `g:tls_ghost` THEN
  ARM_STEPS_TAC ex [1] THEN S2N_PLT_TAC ex 1 THEN
  S2N_CALL_TAC "errno" ex [`read X30 s`] 6 THEN
  ARM_STEPS_TAC ex (7--8) THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (9--11) THEN
  S2N_PLT_TAC ex 11 THEN S2N_CALL_TAC "tls_errno" ex [`read X30 s`] 16 THEN
  ARM_STEPS_TAC ex (17--21) THEN ARM_STEPS_TAC ex [22] THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s22:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s22:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_ENV_AT 130832 128 THEN
  SUBGOAL_THEN `128 + cbw <= 130832` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC (SPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`]
                        TLS_SRV_READS_NFIN) THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  S2N_IMW_SLOT_FACTS_TAC s2n_imr_lits THEN
  S2N_IMW_G_SUB_TAC (ex,S2N_IMR_FLUSH0) s2n_imr_flush0_il 23 THEN
  S2N_IMW_SLOT_FACTS_DROP THEN
  S2N_IMR_HEAD_AT2_TAC "s23" `g:tls_ghost` THEN
  S2N_IMR_T_SUB_TAC (ex,S2N_IMR_R176) s2n_imr_r128_r176_il 24;;

let S2N_IMR_R128 = prove(S2N_IMR_R128_STMT, S2N_IMR_R128_TAC);;

(* ------------------------------------------------------------------------- *)
(* THE READ ITERATION from the loop body (offset 84): the test of the end of *)
(* the table of handshakes at the position, then the lemma at offset 128.    *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_PCNORM_TAC (sv:term) (regs:term list) =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && mem (lhand c) (map (fun r -> list_mk_icomb "read" [r;sv])
      regs)
    then CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
           (REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC] th)
    else th);;

let S2N_IMR_NOT_EOM67 = prove
 (`!i. tls13_sm_writer_gcc13_O2 i = 67 ==> ~(i = 20)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM MP_TAC THEN REWRITE_TAC[S2N_IMW_WRITER_20] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the position at which the peer writes: from the entry of the table of the *)
(* state machine of TLS 1.3 (the writer 'C') *)
let S2N_IMR_PW_FACTS = prove
 (`!pc conn (s:armstate) mn32 ht32 sm32.
     s2n_drv_peer_writes pc conn s /\
     read (memory :> bytes(word(pc + 1074704),32768)) s =
     num_of_wordlist tls13_handshakes_gcc13_O2 /\
     read (memory :> bytes(word(pc + 1140240),504)) s =
     num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
     read (memory :> bytes32 (word_add conn (word 2032))) s = mn32 /\
     read (memory :> bytes32 (word_add conn (word 2028))) s = ht32 /\
     read (memory :> bytes32 (word_add conn (word 2060))) s = sm32 /\
     val mn32 < 30 /\ val ht32 < 256
     ==> (val sm32 = 2
          ==> tls13_sm_writer_gcc13_O2
                (EL (val mn32) (tls13_handshake_row_gcc13_O2 (val ht32))) =
              67)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_peer_writes; s2n_drv_entry_byte] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
  S2N_IMW_RW_GHOSTS_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `sm32 = word 2:int32` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_IMR_VAL2] THEN FIRST_ASSUM ACCEPT_TAC ORELSE
    (ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
     ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `sm32 = word 2:int32`
    then MP_TAC(MP th (ASSUME `sm32 = word 2:int32`)) else NO_TAC) THEN
  MP_TAC(SPECL [`pc:num`; `val(mn32:int32)`; `val(ht32:int32)`; `s:armstate`]
                S2N_IMW_ENTRY_PC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`pc:num`;
                `EL (val(mn32:int32)) (tls13_handshake_row_gcc13_O2
                  (val(ht32:int32)))`;
                `s:armstate`] S2N_IMW_SMBYTE_PC) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_IMW_ROW_BOUND THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `i = EL (val(mn32:int32)) (tls13_handshake_row_gcc13_O2
    (val(ht32:int32)))` THEN
  SUBGOAL_THEN `i < 21` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN MATCH_MP_TAC S2N_IMW_ROW_BOUND THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word i:int32) = i` SUBST1_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `i:num` TLS13_SM_BOUNDS_GCC13_O2) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `tls13_sm_writer_gcc13_O2 i MOD 256 = tls13_sm_writer_gcc13_O2
    i` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[]; ALL_TAC]
  THEN SIMP_TAC[]);;

let s2n_imr_rm_r128_il =
  s2n_imw_ilist S2N_IMR_R128
   ["P",imwP; "ht",`ht32:int32`; "mn",`mn32:int32`; "sm",`sm32:int32`];;

let S2N_IMR_READ_START_TAC =
  S2N_IMR_START_TAC THEN S2N_IMW_ENV12_TAC THEN S2N_IMR_T0_TAC THEN
  MP_TAC(SPECL [`pc:num`; `conn:int64`; `s0:armstate`; `mn32:int32`;
                `ht32:int32`; `sm32:int32`] S2N_IMR_PW_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; DISCH_TAC] THEN
  S2N_IMW_HEAP_TAC THEN S2N_IMW_MEAS_TAC THEN
  S2N_IMR_BLIND_INV_TAC `h:H` `g:tls_ghost` THEN
  ASM_CASES_TAC `sm32 = word 2:int32`;;

(* the state machine of TLS 1.3: the entry of the table of handshakes at     *)
(* the position is not the end of the messages (the writer of the entry is   *)
(* the peer)                                                                 *)
let S2N_IMR_READ_SM2_TAC =
  SUBGOAL_THEN `val(sm32:int32) = 2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_IMR_VAL2]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `val(sm32:int32) = 2` &&
       has_const_named "tls13_sm_writer_gcc13_O2" (concl th)
    then ASSUME_TAC(MP th (ASSUME `val(sm32:int32) = 2`)) else NO_TAC) THEN
  S2N_IMR_ENTRY_TAC THEN
  ABBREV_TAC `i = EL (val(mn32:int32)) (tls13_handshake_row_gcc13_O2
                                         (val(ht32:int32)))` THEN
  SUBGOAL_THEN `i < 21` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN MATCH_MP_TAC S2N_IMW_ROW_BOUND THEN
    S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(i = 20)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IMR_NOT_EOM67 THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(word i:int32 = word 20)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`i:num`; `20`] S2N_IMW_W32_EQ) THEN
    ANTS_TAC THENL [CONJ_TAC THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--3) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex [4] THEN S2N_IMR_PCNORM_TAC `s4:armstate` [`X20`] THEN
  ARM_STEPS_TAC ex (5--11) THEN
  S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s11:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s11:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_HEAD_AT2_TAC "s11" `g:tls_ghost` THEN
  S2N_IMR_READS_GEN [`sm32:int32`,`sm:int32`; `ht32:int32`,`ht:int32`;
                     `mn32:int32`,`mn:int32`] THEN
  S2N_IMR_T_SUB_TAC (ex,S2N_IMR_R128) s2n_imr_rm_r128_il 12;;

(* the state machine of TLS 1.2: the first message, the entry of its table   *)
(* of handshakes from the facts of the environment                           *)
let S2N_IMR_READ_NE2_TAC =
  SUBGOAL_THEN `~(val(sm32:int32) = 2)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_IMR_VAL2]; ALL_TAC] THEN
  MP_TAC(SPECL [`val(sm32:int32)`; `val(ht32:int32)`; `val(mn32:int32)`;
                `tls_g_tr g`] S2N_IMR_PROGRESS_NOT2B) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `val(ht32:int32) = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `~(val(sm32:int32) = 2)` &&
         rand(concl th) = `val(ht32:int32) = 0` then MP_TAC th
      else NO_TAC) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ARM_STEPS_TAC ex (1--3) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex [4] THEN S2N_IMR_PCNORM_TAC `s4:armstate` [`X20`] THEN
  ARM_STEPS_TAC ex (5--8) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `read X0 s8` then
      ASSUME_TAC(REWRITE_RULE[VAL_EQ_0; WORD_SUB_EQ_0;
                              ASSUME `~(sm32 = word 2:int32)`] th)
    else NO_TAC) THEN
  MP_TAC(ISPECL [`s8:armstate`; `word(pc + 1107472):int64`; `hs12:num`;
                 `ht32:int32`; `mn32:int32`] S2N_IMR_TLS12_ENTRY_FACT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    ASSUME_TAC(REWRITE_RULE
      [ASSUME `val(ht32:int32) = 0`; ASSUME `val(mn32:int32) = 0`;
       MATCH_MP S2N_IMR_TLS12_ENTRY0 (ASSUME `s2n_drv_t12 hs12 sm12`)]
      th)) THEN
  ARM_STEPS_TAC ex (9--11) THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV `s11:armstate` THEN
  SUBGOAL_THEN `(heap_repr:H->armstate->bool) (h:H) (s11:armstate)`
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC] THEN
  S2N_IMR_HEAD_AT2_TAC "s11" `g:tls_ghost` THEN
  MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `g:tls_ghost`] S2N_IMR_SRV_READS_NIL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  S2N_IMR_T_SUB_TAC (ex,S2N_IMR_R128) s2n_imr_rm_r128_il 12;;

let S2N_IMR_READ_TAC =
  S2N_IMR_READ_START_TAC THENL
   [S2N_IMR_READ_SM2_TAC; S2N_IMR_READ_NE2_TAC];;

let S2N_IMR_READ = prove(S2N_IMR_READ_STMT, S2N_IMR_READ_TAC);;

(* ------------------------------------------------------------------------- *)
(* The committed statement of the read pass: the premise that the bytes sent *)
(* are all the bytes written is a conjunct of the invariant of the head      *)
(* (S2N_IMR_INV_WIRE).                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_NEGOTIATE_IMPL_READ_GCC13_O2 =
  prove(S2N_NEGOTIATE_IMPL_READ_GCC13_O2_STMT,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    W(fun (asl,w) ->
      let th = SPEC_ALL S2N_IMR_READ in
      let hyp,e = dest_imp (concl th) in
      let pre = el 1 (snd(strip_comb e)) in
      MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN EXISTS_TAC pre THEN
      CONJ_TAC THENL
       [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
        DISCH_THEN(fun ath ->
          let rec split th =
            if is_conj(concl th) then CONJUNCT1 th :: split(CONJUNCT2 th)
            else [th] in
          let cs = split ath in
          let hd = find (fun c ->
            has_const_named "s2n_drv_head" (concl c)) cs in
          let hth = REWRITE_RULE[s2n_drv_head] hd in
          let fl = CONJUNCT1 hth and inv = CONJUNCT2 hth in
          let wire = MP (MATCH_MP S2N_IMR_INV_WIRE inv) fl in
          ACCEPT_TAC (end_itlist CONJ (cs @ [wire]))) ;
        FIRST_ASSUM(fun h -> ACCEPT_TAC(MP th h))]));;
