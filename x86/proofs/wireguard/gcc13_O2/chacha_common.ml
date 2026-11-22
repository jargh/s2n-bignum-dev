(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tools for the x86-64 proofs of __crypto_xor and chacha_crypt: the         *)
(* condition of jbe after a 32-bit comparison with a small number, the       *)
(* 32-bit size as a 64-bit word, and a cleanup of the RIP fact after a       *)
(* branch has been decided by rewriting.                                     *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/wireguard.ml";;

(* The condition of jbe (CF or ZF) after a comparison of a 32-bit word with  *)
(* a number k, as the simulation gives it.                                   *)

let WG_VAL_BE_COND32 = prove
 (`!x:int32 k. k < 2 EXP 32
     ==> ((~(&(val x) - &k:int = &(val (word_sub x (word k)))) \/
           val (word_sub x (word k)) = 0) <=> val x <= k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT] THEN
  COND_CASES_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_SUB] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `val(x:int32) + 2 EXP 32 - k = val x + (2 EXP 32 - k) /\
                  k <= 2 EXP 32 /\ val x <= k`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_SUB] THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* A size below 2^32 (an unsigned int) from its low 32 bits.                *)

let WG_LEN_ZX = prove
 (`!len:int64. val len < 2 EXP 32
     ==> word_zx(word_subword len (0,32):int32):int64 = len`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_SUBWORD; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1] THEN
  UNDISCH_TAC `val(len:int64) < 2 EXP 32` THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_TAC THEN ASM_SIMP_TAC[MOD_LT] THEN MATCH_MP_TAC MOD_LT THEN
  ASM_ARITH_TAC);;

(* WG_RIP_REWRITE_TAC leaves the RIP fact of the current state as a theorem  *)
(* with the facts used to rewrite it as hypotheses. If one of them mentions  *)
(* a variable n, the next step fails (X86_THM matches the instruction length *)
(* to a variable n, which would then be fixed). WG_RIP_CLEAN_TAC replaces    *)
(* the RIP fact by a plain assumption of the same statement.                 *)

let WG_RIP_CLEAN_TAC : tactic = fun (asl,w as gl) ->
  let s = rand w in
  FIRST_X_ASSUM(fun th ->
    if wg_rip_fact s th then
      SUBGOAL_THEN (concl th) ASSUME_TAC THENL [ACCEPT_TAC th; ALL_TAC]
    else failwith "WG_RIP_CLEAN_TAC") gl;;

let WG_RIP_REWRITE_CLEAN_TAC ths =
  WG_RIP_REWRITE_TAC ths THEN WG_RIP_CLEAN_TAC;;
