(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hmac_digest_verify_spec.ml: the frame, the    *)
(* call of s2n_constant_time_equals (with the theorem of                     *)
(* s2n_constant_time_equals_spec.ml) and the result, the low byte of its     *)
(* boolean result minus 1, for the two cases of the comparison.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_verify_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HMAC_DIGEST_VERIFY_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_hmac_digest_verify"; "s2n_constant_time_equals"];;

let S2N_HMAC_DIGEST_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HMAC_DIGEST_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HMAC_DIGEST_VERIFY_GCC13_O2_EXEC in
  let ce = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  MAP_EVERY X_GEN_TAC
   [`a:int64`; `b:int64`; `len:int32`; `la:byte list`; `lb:byte list`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC ex (1--3) THEN
  ce [`a:int64`; `b:int64`; `len:int32`; `la:byte list`; `lb:byte list`;
      `pc:num`; `read X30 s`] 4 THEN
  ARM_STEPS_TAC ex (5--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY(COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC WORD_REDUCE_CONV THEN NO_TAC) THEN
  CONV_TAC WORD_RULE);;
