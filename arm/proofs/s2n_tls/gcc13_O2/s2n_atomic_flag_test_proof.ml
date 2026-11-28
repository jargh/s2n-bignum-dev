(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_atomic_flag_test_spec.ml: the four            *)
(* instructions (LDR, CMP, CSET, RET), for the word zero or not.             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_test_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ATOMIC_FLAG_TEST_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_atomic_flag_test"];;

let S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ATOMIC_FLAG_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let run = S2N_RUN_TAC (S2N_ATOMIC_FLAG_TEST_GCC13_O2_EXEC,[]) in
  MAP_EVERY X_GEN_TAC [`flag:int64`; `v:int32`; `pc:num`;
    `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  ASM_CASES_TAC `v:int32 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN run THEN S2N_FINAL_TAC THEN
  ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_0] THEN
  CONV_TAC WORD_REDUCE_CONV);;
