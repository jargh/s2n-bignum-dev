(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_message_send_noop_spec.ml: the 15   *)
(* instructions from the entry of s2n_handshake_message_send to the return,  *)
(* when the cursors of handshake.io are equal: the saved registers are       *)
(* stored, the cursors are read, their difference is 0 and the registers are *)
(* loaded back.                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_send_noop_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HANDSHAKE_MESSAGE_SEND_NOOP_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_message_send"];;

let S2N_HANDSHAKE_MESSAGE_SEND_NOOP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_HANDSHAKE_MESSAGE_SEND_NOOP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`conn:int64`; `rc:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ARM_STEPS_TAC S2N_HANDSHAKE_MESSAGE_SEND_NOOP_GCC13_O2_EXEC (1--15) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_RULE);;
