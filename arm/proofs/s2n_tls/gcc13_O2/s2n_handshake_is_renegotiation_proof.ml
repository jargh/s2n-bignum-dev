(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_is_renegotiation_spec.ml: two       *)
(* paths, by the test of conn; the bit is extracted by UBFX.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_renegotiation_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HANDSHAKE_IS_RENEGOTIATION_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_is_renegotiation"];;

(* The bit extracted by UBFX from the byte loaded by LDRB                    *)

let S2N_HANDSHAKE_IS_RENEGOTIATION_BIT = BITBLAST_RULE
 `!f:byte. word_subword (word_zx (word_zx f:int32):int64) (3,1) =
           if bit 3 f then word 1 else word 0:int64`;;

let S2N_HANDSHAKE_IS_RENEGOTIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HANDSHAKE_IS_RENEGOTIATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HANDSHAKE_IS_RENEGOTIATION_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `f:byte`; `pc:num`;
    `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THENL
   [S2N_RUN_TAC (ex,[]) THEN S2N_FINAL_TAC;
    SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    S2N_RUN_TAC (ex,[]) THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[S2N_HANDSHAKE_IS_RENEGOTIATION_BIT]]);;
