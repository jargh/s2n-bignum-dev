(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stream_cipher_null_destroy_key_spec.ml: the   *)
(* two instructions (MOV and RET).                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stream_cipher_null_destroy_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STREAM_CIPHER_NULL_DESTROY_KEY_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stream_cipher_null_destroy_key"];;

let S2N_STREAM_CIPHER_NULL_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_STREAM_CIPHER_NULL_DESTROY_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC S2N_STREAM_CIPHER_NULL_DESTROY_KEY_GCC13_O2_EXEC (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
