(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_require_all_hashes_spec.ml: the six *)
(* instructions (MOVI of the 16 bytes 01 into v0, the two stores of its low  *)
(* 8 bytes and its low byte, MOV and RET), and the 9 bytes as the 8 bytes    *)
(* and the byte stored.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_require_all_hashes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HANDSHAKE_REQUIRE_ALL_HASHES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_require_all_hashes"];;

let S2N_HRAH_BYTES9 = prove
 (`!(h:int64) s.
     read (memory :> bytes(word_add h (word 48),9)) s =
     val(read (memory :> bytes64(word_add h (word 48))) s) +
     2 EXP 64 * val(read (memory :> bytes8(word_add h (word 56))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `9 = 8 + 1`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HANDSHAKE_REQUIRE_ALL_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_HANDSHAKE_REQUIRE_ALL_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`handshake:int64`; `pc:num`; `returnaddress:int64`]
  THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC S2N_HANDSHAKE_REQUIRE_ALL_HASHES_GCC13_O2_EXEC (1--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[S2N_HRAH_BYTES9] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;
