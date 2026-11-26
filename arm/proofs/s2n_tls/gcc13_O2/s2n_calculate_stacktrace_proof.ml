(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_calculate_stacktrace_spec.ml: the flag is     *)
(* loaded with ADRP and LDRB and is zero, so the function returns at once.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let S2N_CALCULATE_STACKTRACE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_calculate_stacktrace"];;

let S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC S2N_CALCULATE_STACKTRACE_GCC13_O2_EXEC [1] THEN
  S2N_ADRP_TAC THEN
  ARM_STEPS_TAC S2N_CALCULATE_STACKTRACE_GCC13_O2_EXEC (2--5) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
