(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_negotiate_impl: the proof of                                          *)
(* S2N_NEGOTIATE_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT                *)
(* (s2n_negotiate_impl_spec.ml) from the entry of the function.              *)
(*                                                                           *)
(* The prologue (offsets 0 to 72: the registers are saved in the frame of    *)
(* 128 bytes, the constants of the loop are loaded: the tables of the        *)
(* handshakes and of the state machine, the handshake type and the state     *)
(* machine of the connection; conn and blocked are not NULL: the first is    *)
(* apart from the first page by the invariant, the second by the             *)
(* environment) is run, then s2n_handshake_is_complete is called (offset     *)
(* 76) and its result tested (offset 80):                                    *)
(*  - complete (the TLS 1.3 machine at the end of the messages: the writer   *)
(*    'B' of the table, APPLICATION_DATA; nothing is in flight and the       *)
(*    abstract handshake is done, S2N_IMR_LOOP_CASES): the tail from offset  *)
(*    328, S2N_IMR_TAILX;                                                    *)
(*  - not complete: the loop from its body (offset 84), the statement        *)
(*    S2N_NEGOTIATE_IMPL_LOOP_GCC13_O2 with the bound n the measure of the   *)
(*    state.                                                                 *)
(* The postcondition of the function is that of both (the same text).        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_loop_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* Pure facts.                                                               *)
(* ------------------------------------------------------------------------- *)

(* the result of s2n_handshake_is_complete is the end of the messages with   *)
(* the TLS 1.3 machine, and never with the TLS 1.2 machine at its first      *)
(* message                                                                   *)
let S2N_IMR_COMPLETE_ONLY_END = prove
 (`!(sm:int32) (ht:int32) (mn:int32) hs12 sm12 tr.
     s2n_drv_t12 hs12 sm12 /\
     s2n_rel_progress (val sm) (val ht) (val mn) tr /\
     (~(val sm = 2) ==> val ht = 0)
     ==> (s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12 (val ht) (val mn)
          <=> val sm = 2 /\
              EL (val mn) (tls13_handshake_row_gcc13_O2 (val ht)) = 20)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_handshake_is_complete_gcc13_O2; GSYM S2N_IMR_VAL2] THEN
  ASM_CASES_TAC `val(sm:int32) = 2` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`val(sm:int32)`; `val(ht:int32)`; `val(mn:int32)`;
                `tr:tls_ev list`] S2N_IMR_PROGRESS_NOT2B) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(val(sm:int32) = 2)`
    then MP_TAC(MP th (ASSUME `~(val(sm:int32) = 2)`)) else NO_TAC) THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`hs12:num`; `sm12:num`] S2N_IMR_TLS12_WRITER) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tactics.                                                              *)
(* ------------------------------------------------------------------------- *)

(* the start: the environment, the ghosts of the fields that the code reads  *)
(* (the first four of the loop and the flags word of the connection, which   *)
(* s2n_handshake_is_complete tests), the facts of the invariant              *)
let S2N_IMR_MAIN_START_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_IMW_ENV_TAC THEN
  GHOST_INTRO_TAC `mn32:int32`
    `read (memory :> bytes32 (word_add conn (word 2032)))` THEN
  GHOST_INTRO_TAC `ht32:int32`
    `read (memory :> bytes32 (word_add conn (word 2028)))` THEN
  GHOST_INTRO_TAC `sm32:int32`
    `read (memory :> bytes32 (word_add conn (word 2060)))` THEN
  GHOST_INTRO_TAC `eom32:int32`
    `read (memory :> bytes32 (word_add conn (word 2036)))` THEN
  GHOST_INTRO_TAC `fl32:int32` `read (memory :> bytes32 conn)` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_IMW_NORM_TAC THEN
  S2N_IMW_FACTS_TAC THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_IMW_ENV12_TAC THEN S2N_IMW_FLAG20_TAC THEN S2N_IMW_HEAP_TAC;;

(* the handshake type is 0 with the TLS 1.2 machine (from the invariant) *)
let S2N_IMR_MAIN_T0_TAC =
  W(fun (asl,w) ->
    let inv = snd(find (fun (_,th) ->
      has_const_named "s2n_drv_inv" (concl th) &&
      rand(concl th) = `s0:armstate`) asl) in
    let parts = CONJUNCTS(MATCH_MP S2N_IMW_INV_PARTS inv) in
    let fth = el 5 parts in
    ASSUME_TAC(REWRITE_RULE (S2N_IMW_ghost_eqs asl)
                 (MATCH_MP S2N_IMR_FIELDS_T0 fth)));;

(* conn and blocked are not NULL (in the form of the branches of the code) *)
let S2N_IMR_MAIN_NONNULL_TAC =
  SUBGOAL_THEN `~(conn = word 0:int64)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `4280`] S2N_IMR_NONNULL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(blocked:int64) = 0)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

(* the facts that the call of s2n_handshake_is_complete asks of the indices *)
let S2N_IMR_MAIN_FACTS_TAC =
  SUBGOAL_THEN `val(mn32:int32) < 32` ASSUME_TAC THENL
   [S2N_IMW_ARITH_FROM [`val(mn32:int32) < 30`]; ALL_TAC] THEN
  SUBGOAL_THEN `~(sm32 = word 2:int32)
                ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12
                      (val(ht32:int32)) (val(mn32:int32)) <= APPLICATION_DATA`
    ASSUME_TAC THENL
   [REWRITE_TAC[GSYM S2N_IMR_VAL2] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`val(sm32:int32)`; `val(ht32:int32)`; `val(mn32:int32)`;
                  `tls_g_tr g`] S2N_IMR_PROGRESS_NOT2B) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `~(val(sm32:int32) = 2)`
      then MP_TAC(MP th (ASSUME `~(val(sm32:int32) = 2)`)) else NO_TAC) THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`hs12:num`; `sm12:num`] S2N_IMR_TLS12_ENTRY0) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC;
    ALL_TAC];;

(* the first 20 instructions: the prologue and the branch to the call *)
let S2N_IMR_MAIN_PROLOGUE_TAC =
  ARM_STEPS_TAC ex (1--7) THEN ARM_STEPS_TAC ex [8] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex [9] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (10--20);;

(* the call of s2n_handshake_is_complete (the callee keeps X6 and X7) *)
let S2N_IMR_MAIN_CALL_TAC =
  S2N_SUBROUTINE_SIM_TAC
    (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,ex,
     S2N_HANDSHAKE_IS_COMPLETE_X67_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
    [`conn:int64`; `read (memory :> bytes32 conn) s`;
     `read (memory :> bytes32 (word_add conn (word 2060))) s`;
     `read (memory :> bytes32 (word_add conn (word 2028))) s`;
     `read (memory :> bytes32 (word_add conn (word 2032))) s`;
     `hs12:num`; `sm12:num`; `pc:num`; `read X30 s`;
     `read X6 s`; `read X7 s`] 21;;

(* the saved registers at the slots in the form that the statements use *)
let S2N_IMR_MAIN_SLOTS_BACK_TAC (sn:string) =
  W(fun (asl,w) ->
    let sv = mk_var(sn,`:armstate`) in
    let ths = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),
            Comb(Comb(Const(":>",_),Const("memory",_)),
              Comb(Const("bytes64",_),
                Comb(Comb(Const("word_add",_),
                  Comb(Comb(Const("word_sub",_),sp'),
                       Comb(Const("word",_),k128))),
                  Comb(Const("word",_),kd))))),s')),_)
        when sp' = `stackpointer:int64` && k128 = `128` &&
             is_numeral kd && s' = sv ->
          let d = Num.int_of_num(dest_numeral kd) in
          let eqt = vsubst [mk_small_numeral(128 - d),`ks:num`;
                            kd,`kd:num`]
            `word_add (word_sub stackpointer (word 128)) (word kd):int64 =
             word_sub stackpointer (word ks)` in
          REWRITE_RULE[WORD_RULE eqt] th
      | _ -> failwith "slot") asl in
    MAP_EVERY ASSUME_TAC ths);;

(* the facts at the loop body or the end of the loop after the prologue and  *)
(* the call: the registers of the statements of the passes, the invariant at *)
(* the state sn from the blindness fact                                      *)
let S2N_IMR_MAIN_REGS_TAC (sn:string) =
  let sv = mk_var(sn,`:armstate`) in
  S2N_IMR_MAIN_SLOTS_BACK_TAC sn THEN
  S2N_IMR_LP_PCNORM_TAC sv [`X22`; `X23`; `X24`; `X25`] THEN
  SUBGOAL_THEN (mk_eq(mk_comb(`read W7`,sv),`sm32:int32`)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[] THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH];
    ALL_TAC] THEN
  S2N_IMW_UNBLIND_TAC "blind_inv" S2N_IMW_WENV sv THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`heap_repr:H->armstate->bool`,`h:H`),sv))
    ASSUME_TAC THENL [S2N_IMW_HR_TAC S2N_IMW_WENV; ALL_TAC];;

(* the handshake is not complete: the loop from its body, with the bound n   *)
(* the measure of the state                                                  *)
let S2N_IMR_MAIN_N_TAC =
  ARM_STEPS_TAC ex [22] THEN
  S2N_IMR_MAIN_REGS_TAC "s22" THEN
  SUBGOAL_THEN `~bit 0 (read X0 s22)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `read X0 s22`
      then REWRITE_TAC[th] else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_drv_measure conn g s22 <= s2n_drv_measure conn g s22`
    ASSUME_TAC THENL [REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  S2N_IMR_T_CONT_TAC (ex,S2N_NEGOTIATE_IMPL_LOOP_GCC13_O2)
    (s2n_imw_ilist S2N_NEGOTIATE_IMPL_LOOP_GCC13_O2
       ["P",imwP; "n",`s2n_drv_measure conn g s`]) 23 THEN
  S2N_IMR_END_TAC None `s23:armstate`;;

(* a contradiction among the assumptions: a fact and its negation *)
let S2N_IMR_CONTRA_TAC =
  W(fun (asl,_) ->
    let th1 = snd(find (fun (_,th) -> is_neg(concl th) &&
      exists (fun (_,t2) -> concl t2 = dest_neg(concl th)) asl) asl) in
    let th2 = snd(find (fun (_,t2) -> concl t2 = dest_neg(concl th1)) asl) in
    CONTR_TAC(MP (NOT_ELIM th1) th2));;

(* the handshake is complete: the position is the end of the messages, in   *)
(* the classification of the loop the only case with the TLS 1.3 machine at *)
(* an entry that is the end: nothing is in flight and the handshake is done; *)
(* the tail from offset 328                                                  *)
let S2N_IMR_MAIN_C_TAC =
  MP_TAC(SPECL [`sm32:int32`; `ht32:int32`; `mn32:int32`; `hs12:num`;
                `sm12:num`; `tls_g_tr g`] S2N_IMR_COMPLETE_ONLY_END) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS(EQ_MP th (ASSUME
      `s2n_handshake_is_complete_gcc13_O2 sm32 hs12 sm12
         (val(ht32:int32)) (val(mn32:int32))`)))) THEN
  S2N_IMR_LOOP_CASES_ASM_TAC THENL
   [ARM_STEPS_TAC ex [22] THEN
    S2N_IMR_MAIN_REGS_TAC "s22" THEN
    SUBGOAL_THEN `bit 0 (read X0 s22)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = `read X0 s22`
        then REWRITE_TAC[th] else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] THEN
    S2N_IMR_HEAD_AT2_TAC "s22" `g:tls_ghost` THEN
    S2N_IMR_T_CONT_TAC (ex,S2N_IMR_TAILX)
      (s2n_imw_ilist S2N_IMR_TAILX ["P",imwP]) 23 THEN
    S2N_IMR_END_TAC None `s23:armstate`;
    S2N_IMR_CONTRA_TAC; S2N_IMR_CONTRA_TAC; S2N_IMR_CONTRA_TAC];;

let S2N_IMR_MAIN_TAC =
  S2N_IMR_MAIN_START_TAC THEN S2N_IMW_RW_GHOSTS_TAC THEN
  S2N_IMR_MAIN_T0_TAC THEN S2N_IMR_MAIN_NONNULL_TAC THEN
  S2N_IMR_MAIN_FACTS_TAC THEN
  S2N_IMR_BLIND_INV_TAC `h:H` `g:tls_ghost` THEN
  S2N_IMR_MAIN_PROLOGUE_TAC THEN S2N_IMR_MAIN_CALL_TAC THEN
  ASM_CASES_TAC `s2n_handshake_is_complete_gcc13_O2 sm32 hs12 sm12
                   (val(ht32:int32)) (val(mn32:int32))` THENL
   [S2N_IMR_MAIN_C_TAC; S2N_IMR_MAIN_N_TAC];;

let S2N_NEGOTIATE_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove(S2N_NEGOTIATE_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
        S2N_IMR_MAIN_TAC);;
