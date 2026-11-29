(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_sub_overflow_spec.ml: the error report for a  *)
(* NULL out, the 32-bit comparison of a with b (whose carry flag is clear    *)
(* when b is larger) and the error report in that case, or the store of the  *)
(* difference.                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sub_overflow_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SUB_OVERFLOW_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_sub_overflow"; "plt_tls_get_addr"];;

let S2N_SUB_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SUB_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SUB_OVERFLOW_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  MAP_EVERY X_GEN_TAC [`a:int32`; `b:int32`; `out:int64`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x0:int64` `read X0` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THENL
   [(* A NULL out *)
    ARM_STEPS_TAC ex (1--3) THEN S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  (* out is not NULL; a and b are the low halves of X0 and X1 *)
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  S2N_WARG_TAC `a:int32` `x0:int64` THEN
  S2N_WARG_TAC `b:int32` `x1:int64` THEN
  ARM_STEPS_TAC ex (1--5) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOCARRY_WORD_SUB; NOT_LE]) THEN
  ASM_CASES_TAC
   `val(word_zx (x0:int64):int32) < val(word_zx (x1:int64):int32)`
  THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `read PC s5`)) THEN
  ASM_REWRITE_TAC[NOT_LT; NOT_LE] THEN DISCH_TAC THENL
   [(* b is larger than a *)
    S2N_ERROR_REPORT_TAC (ex,cs) 6 THEN ARM_STEPS_TAC ex (34--37) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    (* The store of the difference *)
    ARM_STEPS_TAC ex (6--10) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[WORD_ZX_ZX_32_64]; CONV_TAC WORD_RULE]]);;
