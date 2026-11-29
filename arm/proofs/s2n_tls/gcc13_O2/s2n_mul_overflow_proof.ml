(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_mul_overflow_spec.ml: the error report for a  *)
(* NULL out, the comparison of the 64-bit product (UMULL) with 2^32 - 1 and  *)
(* the error report when it is larger, or the store of the low 32 bits of    *)
(* the product.                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mul_overflow_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_MUL_OVERFLOW_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_mul_overflow"; "plt_tls_get_addr"];;

(* The condition of the "b.hi" after the comparison of the 64-bit product    *)
(* with 2^32 - 1                                                             *)

let S2N_MUL_OVERFLOW_CARRY = prove
 (`!(a:int32) (b:int32).
        4294967295 <= val(word(0 + val a * val b):int64) /\
        ~(val(word_sub (word(0 + val a * val b):int64)
                       (word 4294967295)) = 0) <=>
        2 EXP 32 <= val a * val b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
  SUBGOAL_THEN `val (a:int32) * val (b:int32) < 2 EXP 64` ASSUME_TAC THENL
   [MP_TAC(ISPEC `a:int32` VAL_BOUND) THEN
    MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC LT_MULT2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_MUL_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_MUL_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_MUL_OVERFLOW_GCC13_O2_EXEC in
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
  ARM_STEPS_TAC ex (1--7) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_MUL_OVERFLOW_CARRY]) THEN
  ASM_CASES_TAC
   `2 EXP 32 <= val(word_zx (x0:int64):int32) * val(word_zx (x1:int64):int32)`
  THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `read PC s7`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [(* The product does not fit in 32 bits *)
    S2N_ERROR_REPORT_TAC (ex,cs) 8 THEN ARM_STEPS_TAC ex (36--39) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    (* The store of the product *)
    ARM_STEPS_TAC ex (8--11) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD_MUL; VAL_WORD;
                  ADD_CLAUSES; DIMINDEX_32; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
      CONV_TAC NUM_REDUCE_CONV;
      CONV_TAC WORD_RULE]]);;
