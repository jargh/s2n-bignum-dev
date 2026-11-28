(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_pq_hybrid_supported_spec.ml: the four   *)
(* instructions (LDR, CMP with 0, CSET and RET), by cases on the pointer.    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_pq_hybrid_supported_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_TLS13_PQ_HYBRID_SUPPORTED_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_pq_hybrid_supported"];;

let S2N_TLS13_PQ_HYBRID_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_TLS13_PQ_HYBRID_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `kg:int64`; `pc:num`;
    `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC S2N_TLS13_PQ_HYBRID_SUPPORTED_GCC13_O2_EXEC (1--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `kg:int64 = word 0` THEN
  ASM_REWRITE_TAC[WORD_SUB_0; VAL_EQ_0] THEN CONV_TAC WORD_REDUCE_CONV);;
