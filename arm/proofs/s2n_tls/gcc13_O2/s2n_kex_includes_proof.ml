(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_kex_includes_spec.ml: the paths by the        *)
(* comparisons of the pointers (the CCMP tests both for NULL).               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kex_includes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_KEX_INCLUDES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_kex_includes"];;

let S2N_KEX_INCLUDES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_KEX_INCLUDES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_KEX_INCLUDES_GCC13_O2_EXEC in
  let run = S2N_RUN_TAC (ex,[])
  and branch = S2N_PC_TAC[WORD_SUB_0; VAL_EQ_0; WORD_SUB_EQ_0] in
  let path =
    ENSURES_INIT_TAC "s0" THEN run THEN
    REPEAT_N 4 (TRY(branch THEN run)) THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  MAP_EVERY X_GEN_TAC [`kex:int64`; `query:int64`; `h0:int64`; `h1:int64`;
    `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN STRIP_TAC THEN
  split `kex:int64 = query` THENL [path; ALL_TAC] THEN
  split `kex:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN path; ALL_TAC] THEN
  split `query:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN path; ALL_TAC] THEN
  split `h0:int64 = query` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN path; ALL_TAC] THEN
  split `h1:int64 = query` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN path; path]);;
