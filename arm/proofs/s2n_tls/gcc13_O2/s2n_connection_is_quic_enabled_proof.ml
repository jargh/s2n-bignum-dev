(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_is_quic_enabled_spec.ml: the code  *)
(* loads the flags as 32-bit words, whose low bytes are the bytes of the     *)
(* statement, and extracts the flag of the configuration with UBFX.          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_connection_is_quic_enabled"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the bits of a 32-bit word in memory below 8 are those of its      *)
(* first byte; the result of UBFX x0, x0, #1, #1 on a zero-extended word.    *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_IS_QUIC_ENABLED_BIT = prove
 (`!k (a:int64) s.
     k < 8
     ==> (bit k (read (memory :> bytes32 a) s) <=>
          bit k (read (memory :> bytes8 a) s))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[el 3 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[el 4 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[BIT_WORD_JOIN; DIMINDEX_32; DIMINDEX_16; DIMINDEX_8] THEN
  ASM_SIMP_TAC[ARITH_RULE `k < 8 ==> k < 16 /\ k < 32`]);;

let S2N_CONNECTION_IS_QUIC_ENABLED_UBFX = prove
 (`!w:int32. word_subword (word_zx w:int64) (1,1):int64 =
             if bit 1 w then word 1 else word 0`,
  GEN_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD_ZX;
              DIMINDEX_64; DIMINDEX_32] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[BIT_WORD_0; BIT_WORD_1] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `i < 1 <=> i = 0`] THEN
  ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The proof, with ghosts for the 32-bit words that the code loads.          *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_EXEC in
  let run = S2N_RUN_TAC (ex,[]) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `cflags:byte`; `config:int64`;
    `fflags:byte`; `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `cw:int32` `read (memory :> bytes32 conn)` THEN
  GHOST_INTRO_TAC `fw:int32` `read (memory :> bytes32 config)` THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ENSURES_INIT_TAC "s0" THEN run THEN S2N_FINAL_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN
  (SUBGOAL_THEN `bit 2 (cw:int32) <=> bit 2 (cflags:byte)` ASSUME_TAC THENL
    [ASM_MESON_TAC[S2N_CONNECTION_IS_QUIC_ENABLED_BIT; ARITH_RULE `2 < 8`];
     ALL_TAC]) THEN
  TRY(SUBGOAL_THEN `bit 1 (fw:int32) <=> bit 1 (fflags:byte)` ASSUME_TAC
      THENL [ASM_MESON_TAC[S2N_CONNECTION_IS_QUIC_ENABLED_BIT;
                           ARITH_RULE `1 < 8`];
             ALL_TAC]) THEN
  run THEN ASM_CASES_TAC `bit 2 (cflags:byte)` THEN
  S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN run THEN
  S2N_PC_TAC[VAL_EQ_0] THEN run THEN S2N_FINAL_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `bit 1 (fw:int32) <=> bit 1 (fflags:byte)`
    then SUBST1_TAC(SYM th) else failwith "no bit") THEN
  REWRITE_TAC[S2N_CONNECTION_IS_QUIC_ENABLED_UBFX]);;
