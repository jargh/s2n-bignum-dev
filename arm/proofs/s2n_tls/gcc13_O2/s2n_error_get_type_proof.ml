(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_error_get_type_spec.ml: one ASR of the 32-bit *)
(* argument, with the argument the low half of the ghost of X0, and the      *)
(* return.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_error_get_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ERROR_GET_TYPE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_error_get_type"];;

let S2N_ERROR_GET_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ERROR_GET_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`error:int32`; `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN GHOST_INTRO_TAC `x0:int64` `read X0` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_WARG_TAC `error:int32` `x0:int64` THEN
  ARM_STEPS_TAC S2N_ERROR_GET_TYPE_GCC13_O2_EXEC (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
