(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_is_hello_retry_handshake_spec.ml: the MOV of  *)
(* the flag and the tail call (B) of s2n_handshake_type_check_tls13_flag,    *)
(* which returns to the caller's return address.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_hello_retry_handshake_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_is_hello_retry_handshake"];;

(* The flag HELLO_RETRY_REQUEST is bit 4.                                    *)

let S2N_IS_HELLO_RETRY_HANDSHAKE_BIT = prove
 (`!w:int32. ~(word_and (word 16) w = word 0) <=> bit 4 w`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_0; DIMINDEX_32] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `actual:byte`; `mode:int32`;
    `cv:byte`; `sv:byte`; `htype:int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--2) THEN
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_HANDSHAKE_TYPE_CHECK_TLS13_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`conn:int64`; `word 16:int32`; `actual:byte`; `mode:int32`; `cv:byte`;
    `sv:byte`; `htype:int32`; `pc:num`; `read X30 s`; `read SP s`] 3 THENL
   [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
    CONV_TAC WORD_REDUCE_CONV;
    S2N_FINAL_TAC THEN REWRITE_TAC[S2N_IS_HELLO_RETRY_HANDSHAKE_BIT]]);;
