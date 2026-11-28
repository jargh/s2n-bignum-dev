(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_conn_choose_state_machine_spec.ml: split on   *)
(* the conditions of the conditional frame (a NULL conn, v = 0, v = 34 and   *)
(* the current state machine) before the preservation of the registers, and  *)
(* each path simulated with S2N_RUN_TAC (the error reports, one of which     *)
(* joins another's code, included).                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_choose_state_machine_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONN_CHOOSE_STATE_MACHINE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_conn_choose_state_machine"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The byte v of W1 as the low byte of the ghost x1 of X1, and the AND of    *)
(* W1 with 0xff, which the code tests, as v zero-extended.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CCSM_ARG = prove
 (`!x1:int64 v:byte s.
     read (W1 :> bottom_16 :> bottom_8) s = v /\ read X1 s = x1
     ==> word_and (word_zx x1:int32) (word 255) = word_zx v`,
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
              READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) SUBST1_TAC) THEN
  CONV_TAC WORD_BLAST);;

(* The tests of the zero extension of v that the branches make.              *)

let S2N_CCSM_ZX = prove
 (`!v:byte. (word_zx v:int32 = word 0 <=> v = word 0) /\
            (word_zx v:int32 = word 34 <=> v = word 34)`,
  CONV_TAC WORD_BLAST);;

(* A case split on tm that rewrites only the postcondition and the frame of  *)
(* the goal ensures arm P Q C with the case (not P, which keeps the facts    *)
(* about the arguments in the form of the statement).                        *)

let S2N_CCSM_CASE_TAC tm =
  ASM_CASES_TAC tm THEN
  POP_ASSUM(fun th ->
    CONV_TAC(RAND_CONV(REWRITE_CONV[th]) THENC
             RATOR_CONV(RAND_CONV(REWRITE_CONV[th]))) THEN
    ASSUME_TAC th);;

let S2N_CONN_CHOOSE_STATE_MACHINE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CONN_CHOOSE_STATE_MACHINE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONN_CHOOSE_STATE_MACHINE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let branch =
    S2N_PC_TAC[S2N_CCSM_ZX; WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] in
  let init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  let path =
    init THEN
    ASSUME_TAC(MATCH_MP S2N_CCSM_ARG
     (CONJ (ASSUME `read (W1 :> bottom_16 :> bottom_8) s0 = v`)
           (ASSUME `read X1 s0 = x1`))) THEN
    run THEN TRY(branch THEN run) THEN TRY(branch THEN run) THEN
    TRY(branch THEN run) THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `v:byte`; `sm:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [(* A NULL conn *)
    init THEN run THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  S2N_CCSM_CASE_TAC `v:byte = word 0` THENL [path; ALL_TAC] THEN
  S2N_CCSM_CASE_TAC `v:byte = word 34` THENL
   [S2N_CCSM_CASE_TAC `sm:int32 = word 1`;
    S2N_CCSM_CASE_TAC `sm:int32 = word 2`] THEN
  path);;
