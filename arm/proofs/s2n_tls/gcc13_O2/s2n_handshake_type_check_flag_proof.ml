(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_type_check_flag_spec.ml: the test   *)
(* of conn, then the load of the handshake type and the test of the flags    *)
(* with TST and CSET (the flag set is the low half of the ghost of X1).      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_check_flag_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_type_check_flag"];;

let S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HANDSHAKE_TYPE_CHECK_FLAG_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `flag:int32`; `htype:int32`; `pc:num`;
    `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_WARG_TAC `flag:int32` `x1:int64` THENL
   [S2N_RUN_TAC (ex,[]) THEN S2N_FINAL_TAC;
    SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    S2N_RUN_TAC (ex,[]) THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV]);;
