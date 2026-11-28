(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_is_in_fips_mode_spec.ml: the three            *)
(* instructions (ADRP, LDRB and RET) and the zero extensions of the byte.    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_in_fips_mode_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_IS_IN_FIPS_MODE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_is_in_fips_mode"];;

let S2N_IIFM_ZX = prove
 (`!x:byte. word_zx(word_zx x:int32):int64 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

let S2N_IS_IN_FIPS_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_IS_IN_FIPS_MODE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`fips:byte`; `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_IS_IN_FIPS_MODE_GCC13_O2_EXEC [1] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_IS_IN_FIPS_MODE_GCC13_O2_EXEC (2--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[S2N_IIFM_ZX]);;
