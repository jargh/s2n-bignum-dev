(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_key_schedule_reset_spec.ml: the two     *)
(* NULL tests (error reports) and the three stores, split on the NULL tests  *)
(* before the frame (which is conditional) is used.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_key_schedule_reset_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_TLS13_KEY_SCHEDULE_RESET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_key_schedule_reset"; "plt_tls_get_addr"];;

let S2N_TKSR_RUN_TAC =
  let ex = S2N_TLS13_KEY_SCHEDULE_RESET_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k)]);;

let S2N_TKSR_PREP_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

let S2N_TKSR_END_TAC =
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

let S2N_TLS13_KEY_SCHEDULE_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_KEY_SCHEDULE_RESET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `init:int64`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MAP_EVERY ASSUME_TAC (CONJUNCTS rest))
  THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_TKSR_PREP_TAC THEN S2N_TKSR_RUN_TAC THEN S2N_TKSR_END_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `init:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_TKSR_PREP_TAC THEN S2N_TKSR_RUN_TAC THEN S2N_TKSR_END_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(init:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  S2N_TKSR_PREP_TAC THEN S2N_TKSR_RUN_TAC THEN S2N_TKSR_END_TAC);;
