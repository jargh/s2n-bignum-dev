(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_cookie_should_send_spec.ml: the NULL   *)
(* test, the load of the size of the cookie and its test, and the tail call  *)
(* of s2n_in_unit_test.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_cookie_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SCSS_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_cookie_should_send"];;

let S2N_SERVER_COOKIE_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_COOKIE_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SCSS_EXEC in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_in_unit_test",
    S2N_SUBROUTINE_SIM_TAC
     (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
      S2N_IN_UNIT_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`u:byte`; `pc:num`; `read X30 s`]]) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `csize:int32`; `u:byte`; `pc:num`;
                       `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ENSURES_INIT_TAC "s0" THEN run THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `csize:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ENSURES_INIT_TAC "s0" THEN run THEN S2N_FINAL_TAC;
    ENSURES_INIT_TAC "s0" THEN run THEN
    SUBGOAL_THEN `word_zx(word_zx (csize:int32):int64):int32 = csize`
    ASSUME_TAC THENL
     [SIMP_TAC[WORD_ZX_ZX; WORD_ZX_TRIVIAL; DIMINDEX_32; DIMINDEX_64; ARITH];
      ALL_TAC] THEN
    S2N_PC_TAC[VAL_EQ_0] THEN run THEN S2N_FINAL_TAC]);;
