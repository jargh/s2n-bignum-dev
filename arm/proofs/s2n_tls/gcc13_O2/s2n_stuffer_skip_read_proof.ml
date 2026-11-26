(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_skip_read_spec.ml: the error report   *)
(* for a NULL stuffer, the call of s2n_blob_validate (whose error cannot     *)
(* happen), the comparison of n with the bytes left and its error report, or *)
(* the store of the read cursor. The stack pointer is rebased so that the    *)
(* frames of the function and of s2n_blob_validate are at offsets from one   *)
(* variable.                                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_SKIP_READ_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_skip_read"; "plt_tls_get_addr"];;

(* The condition CC after a 32-bit CMP a, b                                  *)

let S2N_STUFFER_SKIP_READ_CC = prove
 (`!a b:int32.
     ~(&(val a) - &(val b):int = &(val(word_sub a b))) <=> val a < val b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

let S2N_STUFFER_SKIP_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_SKIP_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_SKIP_READ_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let bv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  (* For a stuffer that is not NULL, the path up to the comparison of n   *)
  (* with the bytes left (resolved by the assumptions), with n the low    *)
  (* half of X1                                                          *)
  let prefix =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `n:int32` `x1:int64` THEN
    ARM_STEPS_TAC ex (1--7) THEN
    bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 8 THEN
    ARM_STEPS_TAC ex (9--13) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
    S2N_PC_TAC[S2N_STUFFER_SKIP_READ_CC] in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `n:int32`; `rc:int32`; `wc:int32`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL stuffer *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `val(word_sub wc rc:int32) = val wc - val rc` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES]; ALL_TAC] THEN
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + val(n:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* Fewer than n bytes left *)
    SUBGOAL_THEN `val(word_sub wc rc:int32) < val(n:int32)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    prefix THEN
    S2N_ERROR_REPORT_TAC (ex,cs) 14 THEN ARM_STEPS_TAC ex (42--46) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The store of the read cursor *)
  SUBGOAL_THEN `~(val(word_sub wc rc:int32) < val(n:int32))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  prefix THEN ARM_STEPS_TAC ex (14--18) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64]);;
