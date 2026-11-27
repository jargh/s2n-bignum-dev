(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_get_compatible_cert_chain_and_key_spec.ml:    *)
(* three paths, by the tests of the two flags. The index is the 32-bit       *)
(* argument sign-extended and shifted (ADD with SXTW #3), so the addresses   *)
(* of the precondition are put in that form first (S2N_GCCK_ADDR).           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_compatible_cert_chain_and_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_GET_COMPATIBLE_CERT_CHAIN_AND_KEY_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_get_compatible_cert_chain_and_key"];;

(* The sign extension of a small index, and the address of an entry.        *)

let S2N_GCCK_SX = prove
 (`!t:int32. val t < 4 ==> word_sx t:int64 = word(val t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~bit 31 (t:int32)` ASSUME_TAC THENL
   [REWRITE_TAC[BIT_VAL] THEN
    ASM_SIMP_TAC[DIV_LT; ARITH_RULE `x < 4 ==> x < 2 EXP 31`] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[WORD_SX_ZX_GEN; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; WORD_NEG_0; WORD_SHL_0; WORD_OR_0] THEN
  REWRITE_TAC[word_zx]);;

let S2N_GCCK_ADDR = prove
 (`!a (t:int32) k.
     val t < 4
     ==> word_add (word_add a (word_shl (word_sx t) 3)) (word k):int64 =
         word_add a (word(k + 8 * val t))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_GCCK_SX] THEN
  REWRITE_TAC[word_shl; VAL_WORD; DIMINDEX_64] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC MOD_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC);;

(* The test of a flag byte loaded by LDRB                                    *)

let S2N_GCCK_ZX = prove
 (`(!x:byte. word_zx x:int32 = word 0 <=> x = word 0) /\
   (!x:byte. word_zx(word_zx(word_zx x:int32):int64):int32 = word_zx x)`,
  CONJ_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_GET_COMPATIBLE_CERT_CHAIN_AND_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_GET_COMPATIBLE_CERT_CHAIN_AND_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_GET_COMPATIBLE_CERT_CHAIN_AND_KEY_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `t:int32`; `exf:byte`; `wcf:byte`;
    `em:int64`; `wm:int64`; `config:int64`; `dc:int64`; `pc:num`;
    `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              s2n_compatible_cert_gcc13_O2] THEN
  STRIP_TAC THEN GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ASM_CASES_TAC `exf:byte = word 0` THEN
  ASM_CASES_TAC `wcf:byte = word 0` THEN
  ASM_REWRITE_TAC[] THEN ENSURES_INIT_TAC "s0" THEN
  S2N_WARG_TAC `t:int32` `x1:int64` THEN
  RULE_ASSUM_TAC(fun th ->
    try REWRITE_RULE[GSYM(MATCH_MP S2N_GCCK_ADDR
          (ASSUME `val(word_zx (x1:int64):int32) < 4`))] th
    with Failure _ -> th) THEN
  S2N_RUN_TAC (ex,[]) THEN
  REPEAT_N 2 (TRY(S2N_PC_TAC[VAL_EQ_0; S2N_GCCK_ZX] THEN
                  S2N_RUN_TAC (ex,[]))) THEN
  S2N_FINAL_TAC);;
