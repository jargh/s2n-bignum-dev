(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_is_hash_required_spec.ml: the       *)
(* address of the byte (ADD with UXTW, then LDRB with an offset) in the form *)
(* of the memory fact, and the zero extensions of the byte.                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_hash_required_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HANDSHAKE_IS_HASH_REQUIRED_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_is_hash_required"];;

let S2N_HIHR_ADDR = prove
 (`!(h:int64) (y:int32).
     word_add h (word(s2n_handshake__required_hash_algs + val y)) =
     word_add (word_add h (word_zx y))
              (word s2n_handshake__required_hash_algs)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[word_zx; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

let S2N_HIHR_ZX = prove
 (`!x:byte. word_zx(word_zx x:int32):int64 = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  ARITH_TAC);;

let S2N_HANDSHAKE_IS_HASH_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_HANDSHAKE_IS_HASH_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HANDSHAKE_IS_HASH_REQUIRED_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`handshake:int64`; `hash_alg:int32`; `b:byte`;
    `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_WARG_TAC `hash_alg:int32` `x1:int64` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_HIHR_ADDR]) THEN
  ARM_STEPS_TAC ex (1--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[S2N_HIHR_ZX]);;
