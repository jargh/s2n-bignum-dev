(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Common machinery for the ARM inverses that interleave batches of scalar   *)
(* divsteps with NEON updates of f, g, u and v in signed radix 2^30.         *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

needs "common/mlkem_mldsa.ml";;

needs "Divstep/divstep_bounds.ml";;

(* ------------------------------------------------------------------------- *)
(* Some proofs, such as those of p384_montjadd and p384_montjdouble, add to  *)
(* extra_early_rewrite_rules a rule that splits each 128-bit memory read     *)
(* into two 64-bit ones, and leave it there. The proofs of the inverses need *)
(* their 128-bit reads of the stack whole, so each file of these proofs      *)
(* calls hinv_early_rewrites_begin() before its proofs, which saves the list *)
(* and takes that rule out of it, and hinv_early_rewrites_end() at its end,  *)
(* which puts the saved list back.                                           *)
(* ------------------------------------------------------------------------- *)

let hinv_saved_early_rewrites = ref ([]:thm list list);;

let hinv_early_rewrites_begin() =
  let th = el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT) in
  hinv_saved_early_rewrites :=
    !extra_early_rewrite_rules :: !hinv_saved_early_rewrites;
  extra_early_rewrite_rules :=
    filter (fun th' -> not(aconv (concl th') (concl th)))
           !extra_early_rewrite_rules;;

let hinv_early_rewrites_end() =
  match !hinv_saved_early_rewrites with
    l::t -> extra_early_rewrite_rules := l; hinv_saved_early_rewrites := t
  | [] -> failwith "hinv_early_rewrites_end";;

(* ------------------------------------------------------------------------- *)
(* The radix-2^30 representation in a list of 128-bit vectors: limb i of     *)
(* row r (0 for f or u, 1 for g or v) is element 2 * (i MOD 2) + r of        *)
(* vector i DIV 2. All limbs are in [0,2^30) except the top one, which is    *)
(* signed.                                                                   *)
(* ------------------------------------------------------------------------- *)

let hinv_limb = new_definition
 `hinv_limb (qs:int128 list) r i : int32 =
    word_subword (EL (i DIV 2) qs) (64 * (i MOD 2) + 32 * r,32)`;;

let hinv_val = new_definition
 `hinv_val L (qs:int128 list) r =
    isum (0..L-1) (\i. ival(hinv_limb qs r i) * &2 pow (30 * i))`;;

let hinv_norm = new_definition
 `hinv_norm L (qs:int128 list) <=>
    !r i. r < 2 /\ i < L - 1
          ==> &0 <= ival(hinv_limb qs r i) /\
              ival(hinv_limb qs r i) < &2 pow 30`;;

(* ------------------------------------------------------------------------- *)
(* The carry chain c_0 = x_0, c_i = x_i + floor(c_(i-1) / 2^30).             *)
(* ------------------------------------------------------------------------- *)

let HINV_CARRY = prove
 (`!n (x:num->int) (c:num->int).
     c 0 = x 0 /\
     (!i. 1 <= i /\ i <= n ==> c i = x i + c(i - 1) div &2 pow 30)
     ==> isum (0..n) (\i. x i * &2 pow (30 * i)) =
         isum (0..n) (\i. c i rem &2 pow 30 * &2 pow (30 * i)) +
         c n div &2 pow 30 * &2 pow (30 * (n + 1))`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [REWRITE_TAC[ISUM_SING_NUMSEG; MULT_CLAUSES; ADD_CLAUSES; INT_POW] THEN
    ASM_REWRITE_TAC[INT_MUL_RID] THEN
    MP_TAC(SPECL [`(x:num->int) 0`; `(&2:int) pow 30`] INT_DIVISION_SIMP) THEN
    INT_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:num->int`; `c:num->int`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN
    REWRITE_TAC[ARITH_RULE `1 <= SUC n /\ SUC n <= SUC n`; SUC_SUB1] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ADD1; LEFT_ADD_DISTRIB; INT_POW_ADD; MULT_CLAUSES] THEN
    MP_TAC(SPECL [`(x:num->int)(n + 1) + c n div &2 pow 30`; `(&2:int) pow 30`]
      INT_DIVISION_SIMP) THEN
    CONV_TAC INT_RING]);;

let HINV_DIV_MONO = prove
 (`!d l x:int. &0 < d /\ l <= x ==> l div d <= x div d`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[INT_LE_DIV_EQ] THEN
  TRANS_TAC INT_LE_TRANS `l:int` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`l:int`; `d:int`] INT_DIVISION) THEN
  ASM_SIMP_TAC[INT_LT_IMP_NE] THEN INT_ARITH_TAC);;

let HCB_WORD_ISHR = prove
 (`!(x:N word) x' l u n.
      (ival x == x') (mod &0) /\ l <= ival x /\ ival x <= u
      ==> (ival(word_ishr x n) == x' div &2 pow n) (mod &0) /\
          l div &2 pow n <= ival(word_ishr x n) /\
          ival(word_ishr x n) <= u div &2 pow n`,
  REWRITE_TAC[INT_CONG_MOD_0; IVAL_WORD_ISHR] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HINV_DIV_MONO THEN
  ASM_REWRITE_TAC[INT_LT_POW2] THEN ASM_MESON_TAC[]);;

let HINV_IVAL_NONNEG = prove
 (`!x:N word. &0 <= ival x ==> ival x = &(val x)`,
  GEN_TAC THEN REWRITE_TAC[IVAL_VAL] THEN
  MP_TAC(ISPEC `x:N word` VAL_BOUND) THEN
  REWRITE_TAC[bitval] THEN COND_CASES_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC);;

let HINV_IVAL_USHR_SHL = prove
 (`!(x:N word) k.
      0 < k /\ k < dimindex(:N)
      ==> ival(word_ushr (word_shl x k) k) =
          ival x rem &2 pow (dimindex(:N) - k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_ushr (word_shl (x:N word) k) k) =
                val x MOD 2 EXP (dimindex(:N) - k)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_SHL] THEN
    SUBGOAL_THEN `2 EXP dimindex(:N) = 2 EXP k * 2 EXP (dimindex(:N) - k)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[MOD_MULT2] THEN
      SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) IVAL_EQ_VAL o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    TRANS_TAC LTE_TRANS `2 EXP (dimindex(:N) - k)` THEN
    REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ; LE_EXP] THEN ASM_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_POW] THEN
  REWRITE_TAC[VAL_IVAL_REM; INT_REM_REM_POW_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let HCB_WORD_BIC = prove
 (`!(x:N word) x' p l u k.
      ((ival x == x') (mod p) /\ l <= ival x /\ ival x <= u) /\
      0 < k /\ k < dimindex(:N) /\ (&2 pow (dimindex(:N) - k)) divides p
      ==> (ival(word_ushr (word_shl x k) k) ==
           x' rem &2 pow (dimindex(:N) - k)) (mod &0) /\
          &0 <= ival(word_ushr (word_shl x k) k) /\
          ival(word_ushr (word_shl x k) k) <=
          &2 pow (dimindex(:N) - k) - &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_CONG_MOD_0] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HINV_IVAL_USHR_SHL] THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (INTEGER_RULE
     `(x:int == y) (mod p) ==> q divides p ==> (x == y) (mod q)`)) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`ival(x:N word)`; `(&2:int) pow (dimindex(:N) - k)`]
      INT_DIVISION) THEN
    REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_POW;
                INT_ABS_NUM] THEN INT_ARITH_TAC]);;

let HCB_WORD_USHR = prove
 (`!(x:N word) x' l u n.
      (ival x == x') (mod &0) /\ l <= ival x /\ ival x <= u
      ==> &0 <= l ==> (ival(word_ushr x n) == x' div &2 pow n) (mod &0) /\
          l div &2 pow n <= ival(word_ushr x n) /\
          ival(word_ushr x n) <= u div &2 pow n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_CONG_MOD_0] THEN STRIP_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= ival(x:N word)` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ival(word_ushr (x:N word) n) = ival x div &2 pow n`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) IVAL_EQ_VAL o lhand o snd) THEN
    REWRITE_TAC[VAL_WORD_USHR] THEN ANTS_TAC THENL
     [MP_TAC(ISPEC `x:N word` IVAL_BOUND) THEN
      FIRST_ASSUM(SUBST1_TAC o MATCH_MP HINV_IVAL_NONNEG) THEN
      REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN
      DISCH_THEN(MP_TAC o CONJUNCT2) THEN
      MATCH_MP_TAC(ARITH_RULE `y <= x ==> x < n ==> y < n`) THEN
      SIMP_TAC[DIV_LE; EXP_EQ_0; ARITH_EQ];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HINV_IVAL_NONNEG) THEN
    REWRITE_TAC[INT_OF_NUM_DIV; INT_OF_NUM_POW];
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC HINV_DIV_MONO THEN
    REWRITE_TAC[INT_LT_POW2] THEN ASM_INT_ARITH_TAC]);;

let HINV_WORD_SHL_IWORD = prove
 (`!(x:N word) k. word_shl x k = iword(ival x * &2 pow k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[word_shl; WORD_IWORD; IWORD_EQ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  MP_TAC(ISPEC `x:N word` IVAL_VAL_CONG) THEN
  SPEC_TAC(`(&2:int) pow dimindex(:N)`,`q:int`) THEN CONV_TAC INTEGER_RULE);;

let HCB_WORD_SHL_EXACT = prove
 (`!(x:N word) x' l u k.
      (ival x == x') (mod &0) /\ l <= ival x /\ ival x <= u
      ==> --(&2 pow (dimindex(:N) - 1)) <= l * &2 pow k /\
          u * &2 pow k <= &2 pow (dimindex(:N) - 1) - &1
          ==> (ival(word_shl x k) == x' * &2 pow k) (mod &0) /\
              l * &2 pow k <= ival(word_shl x k) /\
              ival(word_shl x k) <= u * &2 pow k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_CONG_MOD_0] THEN
  STRIP_TAC THEN STRIP_TAC THEN REWRITE_TAC[HINV_WORD_SHL_IWORD] THEN
  SUBGOAL_THEN `l * &2 pow k <= ival(x:N word) * &2 pow k /\
                ival(x:N word) * &2 pow k <= u * &2 pow k`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_LE_RMUL_EQ; INT_LT_POW2]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) IVAL_IWORD o lhand o lhand o snd) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

let HCB_WORD_SHL_WRAP = prove
 (`!(x:N word) x' p l u k q.
      ((ival x == x') (mod p) /\ l <= ival x /\ ival x <= u) /\
      q divides p /\ q divides &2 pow dimindex(:N)
      ==> (ival(word_shl x k) == x' * &2 pow k) (mod q) /\
          --(&2 pow (dimindex(:N) - 1)) <= ival(word_shl x k) /\
          ival(word_shl x k) <= &2 pow (dimindex(:N) - 1) - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `x:int <= y - &1 <=> x < y`; IVAL_BOUND] THEN
  REWRITE_TAC[HINV_WORD_SHL_IWORD] THEN
  MP_TAC(ISPEC `ival(x:N word) * &2 pow k` IVAL_IWORD_CONG) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SPEC_TAC(`(&2:int) pow dimindex(:N)`,`w:int`) THEN
  CONV_TAC INTEGER_RULE);;

let HINV_WORD_SUBWORD_IWORD = prove
 (`!x:int64. (word_subword x (0,32):int32) = iword(ival x)`,
  GEN_TAC THEN REWRITE_TAC[GSYM word_sx] THEN CONV_TAC WORD_BLAST);;

let HINV_IVAL_WORD_ZX_32 = prove
 (`!x:int32. ival(word_zx x:int64) = &(val x)`,
  GEN_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) IVAL_EQ_VAL o lhand o snd) THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT; ARITH_RULE
   `x < 4294967296 ==> x < 18446744073709551616`] THEN
  DISCH_TAC THEN ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

let HCB_WORD_SUBWORD_EXACT = prove
 (`!(x:int64) x' l u.
      (ival x == x') (mod &0) /\ l <= ival x /\ ival x <= u
      ==> --(&2 pow 31) <= l /\ u <= &2 pow 31 - &1
          ==> (ival(word_subword x (0,32):int32) == x') (mod &0) /\
              l <= ival(word_subword x (0,32):int32) /\
              ival(word_subword x (0,32):int32) <= u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_CONG_MOD_0] THEN
  STRIP_TAC THEN STRIP_TAC THEN REWRITE_TAC[HINV_WORD_SUBWORD_IWORD] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) IVAL_IWORD o lhand o lhand o snd) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[]);;

let HCB_WORD_SUBWORD_WRAP = prove
 (`!(x:int64) x' p l u q.
      ((ival x == x') (mod p) /\ l <= ival x /\ ival x <= u) /\
      q divides p /\ q divides &2 pow 32
      ==> (ival(word_subword x (0,32):int32) == x') (mod q) /\
          --(&2 pow 31) <= ival(word_subword x (0,32):int32) /\
          ival(word_subword x (0,32):int32) <= &2 pow 31 - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[INT_ARITH `x:int <= y - &1 <=> x < y`] THEN
  MP_TAC(ISPEC `word_subword (x:int64) (0,32):int32` IVAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[HINV_WORD_SUBWORD_IWORD] THEN
  MP_TAC(ISPEC `ival(x:int64)` (INST_TYPE [`:32`,`:N`] IVAL_IWORD_CONG)) THEN
  REWRITE_TAC[DIMINDEX_32] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SPEC_TAC(`(&2:int) pow 32`,`w:int`) THEN
  CONV_TAC INTEGER_RULE);;

let HCB_WORD_ZX = prove
 (`!(x:int32) x' p l u.
      ((ival x == x') (mod p) /\ l <= ival x /\ ival x <= u)
      ==> &0 <= l
          ==> (ival(word_zx x:int64) == x') (mod p) /\
              l <= ival(word_zx x:int64) /\ ival(word_zx x:int64) <= u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ival(word_zx (x:int32):int64) = ival x` SUBST1_TAC THENL
   [SUBGOAL_THEN `&0 <= ival(x:int32)` ASSUME_TAC THENL
     [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP HINV_IVAL_NONNEG) THEN
    REWRITE_TAC[HINV_IVAL_WORD_ZX_32];
    ASM_REWRITE_TAC[]]);;

let HCB_LTOP = prove
 (`!(x:int64) x' l u.
      (ival x == x') (mod &0) /\ l <= ival x /\ ival x <= u
      ==> (ival(word_sub x (word_shl (word_ishr x 30) 30)) ==
           x' rem &2 pow 30) (mod &0) /\
          &0 <= ival(word_sub x (word_shl (word_ishr x 30) 30)) /\
          ival(word_sub x (word_shl (word_ishr x 30) 30)) <= &2 pow 30 - &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `word_sub x (word_shl (word_ishr x 30) 30) =
                word_ushr (word_shl (x:int64) 34) 34` SUBST1_TAC THENL
   [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  MP_TAC(ISPECL [`x:int64`; `x':int`; `&0:int`; `l:int`; `u:int`; `34`]
    HCB_WORD_BIC) THEN
  ASM_REWRITE_TAC[DIMINDEX_64; INT_DIVIDES_0] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let HCB_BIC32 = prove
 (`!(x:int32) x' l u.
      (ival x == x') (mod &1073741824) /\ l <= ival x /\ ival x <= u
      ==> (ival(word_ushr (word_shl x 2) 2) == x' rem &2 pow 30) (mod &0) /\
          &0 <= ival(word_ushr (word_shl x 2) 2) /\
          ival(word_ushr (word_shl x 2) 2) <= &1073741823`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`x:int32`; `x':int`; `&1073741824:int`; `l:int`; `u:int`; `2`]
    HCB_WORD_BIC) THEN
  ASM_REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_DIVIDES_REFL]);;

let HCB_BIC64 = prove
 (`!(x:int64) x' l u.
      (ival x == x') (mod &1073741824) /\ l <= ival x /\ ival x <= u
      ==> (ival(word_ushr (word_shl x 34) 34) == x' rem &2 pow 30) (mod &0) /\
          &0 <= ival(word_ushr (word_shl x 34) 34) /\
          ival(word_ushr (word_shl x 34) 34) <= &1073741823`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`x:int64`; `x':int`; `&1073741824:int`; `l:int`; `u:int`; `34`]
    HCB_WORD_BIC) THEN
  ASM_REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_DIVIDES_REFL]);;

let HCB_SHL_WRAP32 = prove
 (`!(x:int32) x' l u k.
      (ival x == x') (mod &4294967296) /\ l <= ival x /\ ival x <= u
      ==> (ival(word_shl x k) == x' * &2 pow k) (mod &4294967296) /\
          --(&2147483648) <= ival(word_shl x k) /\
          ival(word_shl x k) <= &2147483647`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`x:int32`; `x':int`; `&4294967296:int`; `l:int`; `u:int`;
                 `k:num`; `&4294967296:int`] HCB_WORD_SHL_WRAP) THEN
  ASM_REWRITE_TAC[DIMINDEX_32; INT_DIVIDES_REFL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[INT_DIVIDES_REFL] THEN SIMP_TAC[]);;

let HCB_SUBWORD_WRAP32 = prove
 (`!(x:int64) x' l u.
      (ival x == x') (mod &4294967296) /\ l <= ival x /\ ival x <= u
      ==> (ival(word_subword x (0,32):int32) == x') (mod &4294967296) /\
          --(&2147483648) <= ival(word_subword x (0,32):int32) /\
          ival(word_subword x (0,32):int32) <= &2147483647`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`x:int64`; `x':int`; `&4294967296:int`; `l:int`; `u:int`;
                 `&4294967296:int`] HCB_WORD_SUBWORD_WRAP) THEN
  ASM_REWRITE_TAC[INT_DIVIDES_REFL] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_DIVIDES_REFL] THEN SIMP_TAC[]);;

let HCB_BOUNDS_RULE =
  let conv = DIMINDEX_INT_REDUCE_CONV in
  CONV_RULE (RAND_CONV (BINOP2_CONV (LAND_CONV conv) (RAND_CONV conv)));;

let HCB_SIDE_RULE th =
  MP th (EQT_ELIM(DIMINDEX_INT_REDUCE_CONV(lhand(concl th))));;

let HCB_RULE lfn =
  let cache = ref undefined in
  let rec rule tm =
    try apply lfn tm with Failure _ ->
    try apply !cache tm with Failure _ ->
    let th =
      try step tm with Failure _ -> HCB_BOUNDS_RULE(ISPEC tm CONGBOUND_ATOM) in
    (cache := (tm |-> th) !cache; th)
  and binop lem ltm rtm =
    let lth = rule ltm and rth = rule rtm in
    HCB_BOUNDS_RULE(HCB_SIDE_RULE(MATCH_MP lem (UNIFY_INTCONG_RULE lth rth)))
  and step tm =
    match tm with
      Comb(Comb(Const("word_ushr",_),
                Comb(Comb(Const("word_shl",_),x),k1)),k2) when k1 = k2 ->
        let th0 = rule x in
        let th1 = WEAKEN_INTCONG_RULE (num 1073741824) th0 in
        let lem = if type_of x = `:int32` then HCB_BIC32 else HCB_BIC64 in
        MATCH_MP lem th1
    | Comb(Comb(Const("word_sub",_),x),
           Comb(Comb(Const("word_shl",_),
                     Comb(Comb(Const("word_ishr",_),x'),n1)),n2))
      when x = x' && n1 = n2 && dest_numeral n1 = num 30 ->
        MATCH_MP HCB_LTOP (rule x)
    | Comb(Comb(Const("word_ishr",_),x),n) ->
        HCB_BOUNDS_RULE(SPEC n (MATCH_MP HCB_WORD_ISHR (rule x)))
    | Comb(Comb(Const("word_ushr",_),x),n) ->
        let th1 = SPEC n (MATCH_MP HCB_WORD_USHR (rule x)) in
        HCB_BOUNDS_RULE(MP th1 (EQT_ELIM(INT_REDUCE_CONV(lhand(concl th1)))))
    | Comb(Comb(Const("word_shl",_),x),k) ->
        let th0 = rule x in
        (try HCB_BOUNDS_RULE(HCB_SIDE_RULE(SPEC k
               (MATCH_MP HCB_WORD_SHL_EXACT th0)))
         with Failure _ ->
           let th1 = WEAKEN_INTCONG_RULE (num 4294967296) th0 in
           SPEC k (MATCH_MP HCB_SHL_WRAP32 th1))
    | Comb(Comb(Const("word_subword",_),x),pl)
        when pl = `(0,32)` && type_of x = `:int64` ->
        let th0 = rule x in
        (try HCB_BOUNDS_RULE(HCB_SIDE_RULE(MATCH_MP HCB_WORD_SUBWORD_EXACT th0))
         with Failure _ ->
           let th1 = WEAKEN_INTCONG_RULE (num 4294967296) th0 in
           MATCH_MP HCB_SUBWORD_WRAP32 th1)
    | Comb(Const("word_zx",_),x) when type_of x = `:int32` &&
                                      type_of tm = `:int64` ->
        HCB_SIDE_RULE(MATCH_MP HCB_WORD_ZX (rule x))
    | Comb(Const("word_sx",_),x) ->
        let th0 = rule x in
        let tyin = type_match
         (type_of(rator(rand(lhand(funpow 4 rand (snd(dest_forall
            (concl CONGBOUND_WORD_SX)))))))) (type_of(rator tm)) [] in
        HCB_BOUNDS_RULE(HCB_SIDE_RULE(MATCH_MP
          (INST_TYPE tyin CONGBOUND_WORD_SX) th0))
    | Comb(Comb(Const("word_add",_),ltm),rtm) ->
      binop CONGBOUND_WORD_ADD ltm rtm
    | Comb(Comb(Const("word_sub",_),ltm),rtm) ->
      binop CONGBOUND_WORD_SUB ltm rtm
    | Comb(Comb(Const("word_mul",_),ltm),rtm) ->
      binop CONGBOUND_WORD_MUL ltm rtm
    | Comb(Const("word",_),n) when is_numeral n ->
        let th1 = ISPEC tm CONGBOUND_CONST in
        let th2 = WORD_RED_CONV(lhand(lhand(snd(strip_forall(concl th1))))) in
        MATCH_MP th1 th2
    | _ -> HCB_BOUNDS_RULE(ISPEC tm CONGBOUND_ATOM) in
  rule;;

let HCB_LOCAL lfn defs =
  rev_itlist (fun th lfn ->
      let bod,var = dest_eq(concl th) in
      let th1 = HCB_RULE lfn bod in
      (var |-> SUBS[th] th1) lfn) defs lfn;;

let HNEON_SPLIT128 = prove
 (`!x:int128. x = word_join (word_subword x (64,64):int64)
                            (word_subword x (0,64):int64)`,
  CONV_TAC WORD_BLAST);;

let HNEON_LANE_CONV =
  TOP_DEPTH_CONV
   (REWR_CONV WORD_SUBWORD_AND ORELSEC WORD_SIMPLE_SUBWORD_CONV) THENC
  DEPTH_CONV WORD_NUM_RED_CONV;;

let HNEON_CANON_CONV t =
  match t with
    Comb(Comb(Const("word_join",_),_),l) when type_of l = `:int64` ->
      BINOP_CONV HNEON_LANE_CONV t
  | Comb(Const("word",_),n) when is_numeral n -> REFL t
  | _ -> (REWR_CONV HNEON_SPLIT128 THENC BINOP_CONV HNEON_LANE_CONV) t;;

let hneon_counter = ref 0;;

let HNEON_ABBREV_LEAF_TAC tm =
  hneon_counter := !hneon_counter + 1;
  let v = mk_var("hn"^string_of_int(!hneon_counter),type_of tm) in
  ABBREV_TAC(mk_eq(v,tm));;

let hneon_atom x = is_var x ||
  (is_comb x && is_numeral(rand x) &&
   (match rator x with Const("word",_) -> true | _ -> false));;

let hneon_noabbrev x =
  hneon_atom x ||
  (match x with
     Comb(Comb(Const(("word_shl"|"word_ishr"),_),_),_) -> true
   | _ -> false);;

let hneon_leaves t =
  let leaf x = if hneon_noabbrev x then [] else [x] in
  let lane l =
    match l with
      Comb(Comb(Const("word_join",_),a),b) when type_of a = `:int32` ->
        leaf a @ leaf b
    | _ -> leaf l in
  match t with
    Comb(Comb(Const("word_join",_),h),l) when type_of l = `:int64` ->
      lane h @ lane l
  | _ -> [];;

let hneon_is_canonical t =
  let lane l =
    match l with
      Comb(Comb(Const("word_join",_),a),b) when type_of a = `:int32` ->
        hneon_noabbrev a && hneon_noabbrev b
    | _ -> hneon_noabbrev l in
  match t with
    Comb(Comb(Const("word_join",_),h),l) when type_of l = `:int64` ->
      lane h && lane l
  | _ -> is_var t || hneon_atom t;;

let HNEON_ABBREV_TAC : tactic = fun (asl,w) ->
  let s = rand w in
  let target th =
    let c = concl th in
    is_eq c && type_of(rhs c) = `:int128` &&
    not(hneon_is_canonical(rhs c)) &&
    (match lhs c with
       Comb(Comb(Const("read",_),_),s') -> s' = s
     | _ -> false) in
  let ths = map snd (filter (fun (_,th) -> target th) asl) in
  let tac th =
    let th' = CONV_RULE(RAND_CONV HNEON_CANON_CONV) th in
    let tms = hneon_leaves(rand(concl th')) in
    UNDISCH_THEN (concl th) (K ALL_TAC) THEN MP_TAC th' THEN
    MAP_EVERY HNEON_ABBREV_LEAF_TAC tms THEN DISCH_TAC in
  MAP_EVERY tac ths (asl,w);;

let HNEON_STEP_TAC execth n =
  ARM_STEPS_TAC execth [n] THEN SIMD_SIMPLIFY_TAC [] THEN HNEON_ABBREV_TAC;;

let HINV_CONG32_EQ = prove
 (`!x y:int. (x == y) (mod &4294967296) /\
             --(&2147483648) <= x /\ x <= &2147483647 /\
             --(&2 pow 31) <= y /\ y < &2 pow 31 ==> x = y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
  EXISTS_TAC `&4294967296:int` THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let hneon_cb_value th = rand(rator(lhand(concl th)));;

let hneon_chain_terms l etop =
  let ecl = lhand etop in
  let rec walk i e acc =
    if i = 0 then (e,e)::acc
    else walk (i-1) (lhand(rand e)) ((lhand e,e)::acc) in
  walk l ecl [];;

let HINV_VAL_CONV =
  REWR_CONV hinv_val THENC
  ONCE_DEPTH_CONV NUM_SUB_CONV THENC
  EXPAND_ISUM_CONV THENC
  DEPTH_CONV BETA_CONV THENC
  REWRITE_CONV[hinv_limb] THENC
  DEPTH_CONV NUM_RED_CONV THENC
  DEPTH_CONV EL_CONV;;

let HINV_SUBWORD_CONV = TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV;;

let ipw k =
  mk_comb(mk_comb(`(pow):int->num->int`,`&2:int`),mk_small_numeral k);;

let isum_terms ts =
  end_itlist (fun a b -> mk_binop `(+):int->int->int` a b) ts;;

let xl m = subst [m,`m:int64`] `(ival(m:int64) * &2 pow 1) rem &2 pow 30`
and xh m = subst [m,`m:int64`] `ival(m:int64) div &2 pow 29`;;

let HINV_MONT_C0 = prove
 (`!a:int. (a - a rem &2 pow 30) rem &2 pow 30 = &0`,
  GEN_TAC THEN REWRITE_TAC[INT_REM_EQ_0] THEN
  MP_TAC(SPECL [`a:int`; `(&2:int) pow 30`] INT_DIVISION_SIMP) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM th]) THEN
  REWRITE_TAC[INT_ARITH `(q * n + r) - r:int = n * q`] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Expanding hinv_norm; the input limbs of a NEON update as read from the    *)
(* vector registers, with their norms and values; and HNEON_PREP_TAC, which  *)
(* expands the norms of the input rows and bounds the 64-bit matrix entries  *)
(* using the bounds on their row sums.                                       *)
(* ------------------------------------------------------------------------- *)

let HINV_NORM_EXPAND = prove
 (`hinv_norm L qs <=>
   !r. r < 2 ==> !i. i < L - 1 ==>
       &0 <= ival(hinv_limb qs r i) /\ ival(hinv_limb qs r i) < &2 pow 30`,
  REWRITE_TAC[hinv_norm] THEN MESON_TAC[]);;

let HINV_LT30 = prove
 (`!x:int. x < &2 pow 30 <=> x <= &1073741823`,
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let HINV_NORM_CONV =
  REWR_CONV HINV_NORM_EXPAND THENC
  ONCE_DEPTH_CONV NUM_SUB_CONV THENC
  EXPAND_CASES_CONV THENC
  DEPTH_CONV EXPAND_CASES_CONV THENC
  REWRITE_CONV[hinv_limb; GSYM CONJ_ASSOC] THENC
  DEPTH_CONV NUM_RED_CONV THENC
  DEPTH_CONV EL_CONV THENC
  HINV_SUBWORD_CONV THENC
  REWRITE_CONV[HINV_LT30];;

let hcb_atom_split ity tm l u =
  let iv = mk_comb(mk_const("ival",[ity,`:N`]),tm) in
  let th1 = ASSUME(mk_binop `(<=):int->int->bool` l iv)
  and th2 = ASSUME(mk_binop `(<=):int->int->bool` iv u) in
  CONJ (ISPEC iv (INTEGER_RULE `!x:int. (x == x) (mod &0)`)) (CONJ th1 th2);;

let hneon_find_read s cname asl =
  let ok th = match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),c),s')),_) ->
        s' = s && (match c with Const(n,_) -> n = cname | _ -> false)
    | _ -> false in
  snd(find (fun (_,th) -> ok th) asl);;

let hneon_inlimbs l qs =
  (* (term, is_top) for every input limb word_subword q (32k,32) *)
  List.concat (List.mapi (fun r q ->
     map (fun k -> let i = 2 * r + k / 2 in
                   mk_comb(mk_comb(`word_subword:int128->num#num->int32`, q),
                           mk_pair(mk_small_numeral(32*k), `32`)),
                           i = l - 1) (0--3))
   (dest_list qs));;

let hneon_lfn0 l qss ms =
  let lfn = ref undefined in
  List.iter (fun qs -> List.iter (fun (tm,top) ->
      let th = if top then HCB_BOUNDS_RULE(ISPEC tm CONGBOUND_ATOM)
               else hcb_atom_split `:32` tm `&0:int` `&1073741823:int` in
      lfn := (tm |-> th) !lfn) (hneon_inlimbs l qs)) qss;
  List.iter (fun m ->
     lfn := (m |-> hcb_atom_split `:64` m `--(&576460752303423488):int`
                                   `&576460752303423488:int`) !lfn) ms;
  !lfn;;

let hneon_val l qs r =
  mk_comb(mk_comb(mk_comb(`hinv_val`,mk_small_numeral l),qs),
          mk_small_numeral r);;

let HNEON_VALC = HINV_VAL_CONV THENC HINV_SUBWORD_CONV;;

let HNEON_NORM_THM l canon cbs =
  let nth =
    HINV_NORM_CONV (mk_comb(mk_comb(`hinv_norm`,mk_small_numeral l),canon)) in
  let facts = List.concat (map (fun th -> CONJUNCTS(CONJUNCT2 th)) cbs) in
  EQ_MP (SYM nth) (EQT_ELIM(REWRITE_CONV facts (rand(concl nth))));;

let hneon_defs asl =
  let num_of v = let n = fst(dest_var v) in
    int_of_string(String.sub n 2 (String.length n - 2)) in
  let defs = filter (fun th -> let c = concl th in is_eq c && is_var(rhs c) &&
                       let n = fst(dest_var(rhs c)) in
                       String.length n > 2 && String.sub n 0 2 = "hn" &&
                       can int_of_string (String.sub n 2 (String.length n - 2)))
                (map snd asl) in
  map snd (sort (fun (a,_) (b,_) -> a < b)
             (map (fun th -> num_of(rhs(concl th)),th) defs));;

let HNEON_PREP_TAC l qss mpairs =
  let mb = `&576460752303423488:int` and ile = `(<=):int->int->bool` in
  MAP_EVERY (fun qs ->
     let tm = mk_comb(mk_comb(`hinv_norm`,mk_small_numeral l),qs) in
     FIRST_X_ASSUM(MP_TAC o CONV_RULE HINV_NORM_CONV o
       check (fun th -> concl th = tm)) THEN STRIP_TAC) qss THEN
  MAP_EVERY (fun (ma,mb') ->
     let iv m = mk_comb(`ival:int64->int`,m) in
     let hyp = mk_binop ile
                 (mk_binop `(+):int->int->int`
                    (mk_comb(`abs:int->int`,iv ma))
                    (mk_comb(`abs:int->int`,iv mb')))
                 `(&2:int) pow 59` in
     SUBGOAL_THEN (list_mk_conj (List.concat (map (fun m ->
         [mk_binop ile (mk_comb(`(--):int->int`,mb)) (iv m);
          mk_binop ile (iv m) mb])
       [ma;mb'])))
     STRIP_ASSUME_TAC THENL
      [FIRST_ASSUM(MP_TAC o check (fun th -> concl th = hyp)) THEN
       CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
       ALL_TAC]) mpairs;;

(* ------------------------------------------------------------------------- *)
(* Facts about the word operations of a divstep, in iword form.              *)
(* ------------------------------------------------------------------------- *)

let INT_ODD_DIV2_SUB1 = prove
 (`!x:int. x rem &2 = &1 ==> x = &2 * (x - &1) div &2 + &1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x - &1) div &2 = x div &2` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&0:int` THEN
    MP_TAC(SPECL [`x:int`; `&2:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    MP_TAC(SPECL [`x:int`; `&2:int`] INT_DIVISION) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC]);;

let IVAL_IWORD_64 = prove
 (`!x. --(&2 pow 63) <= x /\ x < &2 pow 63 ==> ival(iword x:int64) = x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
  ASM_REWRITE_TAC[DIMINDEX_64; ARITH_RULE `64 - 1 = 63`]);;

let WORD_ISHR_1_IWORD = prove
 (`!x. --(&2 pow 63) <= x /\ x < &2 pow 63
       ==> word_ishr (iword x:int64) 1 = iword(x div &2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_ishr; INT_POW_1] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let WORD_ISHR_63_IWORD = prove
 (`!x. --(&2 pow 63) <= x /\ x < &2 pow 63
       ==> word_ishr (iword x:int64) 63 = iword(if x < &0 then -- &1 else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_ishr] THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN `ival(iword x:int64) = x` SUBST1_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN MATCH_MP_TAC INT_DIV_UNIQ THENL
   [EXISTS_TAC `x + (&2:int) pow 63`; EXISTS_TAC `x:int`] THEN
  ASM_INT_ARITH_TAC);;

let WORD_AND_1_IWORD = prove
 (`!x. val(word_and (iword x:int64) (word 1)) = 0 <=> ~(x rem &2 = &1)`,
  REWRITE_TAC[WORD_AND_1_BITVAL; VAL_WORD_BITVAL; BITVAL_EQ_0; BIT_LSB_IWORD]);;

let WORD_XOR_SIGNMASK_IWORD = prove
 (`!h b. word_xor (iword h:int64) (iword(if b then -- &1 else &0)) =
         iword(if b then --h - &1 else h)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[IWORD_INT_SUB; IWORD_INT_NEG; GSYM WORD_IWORD] THEN
  SPEC_TAC(`iword h:int64`,`x:int64`) THEN GEN_TAC THEN
  CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* Facts for the initialization: the 30-bit digits of the input as subwords, *)
(* the merging of memory reads, and the initial f and g rows in the vector   *)
(* registers; and facts for the final conversion to words.                   *)
(* ------------------------------------------------------------------------- *)

let HINV_INSERT_ZX = prove
 (`!(a:int64) (b:int64). (word_insert (word_zx a:int128) (64,64) b:int128) =
   word_join b a`,
  CONV_TAC WORD_BLAST);;

let HINV_IVAL_SUBWORD32 = prove
 (`!(x:N word) a l.
     l <= 31 ==>
     ival(word_subword x (a,l):int32) = &((val x DIV 2 EXP a) MOD 2 EXP l)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
    `val(word_subword (x:N word) (a,l):int32) = (val x DIV 2 EXP a) MOD 2 EXP l`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUBWORD; DIMINDEX_32] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC IVAL_EQ_VAL THEN
  REWRITE_TAC[DIMINDEX_32; ARITH_RULE `32 - 1 = 31`] THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; DIMINDEX_32] THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP (MIN l 32)` THEN
  REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ; LE_EXP] THEN ASM_ARITH_TAC);;

let HINV_DIGITSUM30 = prove
 (`!x n. nsum(0..n) (\k. ((x DIV 2 EXP (30 * k)) MOD 2 EXP 30) *
                         2 EXP (30 * k)) =
         x MOD 2 EXP (30 * (n + 1))`,
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[NSUM_CLAUSES_NUMSEG; ARITH_RULE `0 <= SUC n`] THENL
   [REWRITE_TAC[MULT_CLAUSES; EXP; DIV_1; ADD_CLAUSES]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ARITH_RULE `30 * (SUC n + 1) = 30 * (n + 1) + 30`] THEN
  REWRITE_TAC[EXP_ADD; MOD_MULT_MOD; ADD1] THEN ARITH_TAC);;

let HINV_IVAL_SUBWORD30 = prove
 (`!(x:N word) a. ival(word_subword x (a,30):int32) =
   &((val x DIV 2 EXP a) MOD 2 EXP 30)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC HINV_IVAL_SUBWORD32 THEN ARITH_TAC);;

let HINV_MOD30_LE = prove
 (`!x. x MOD 2 EXP 30 <= 1073741823`,
  GEN_TAC THEN MP_TAC(SPECL [`x:num`; `2 EXP 30`] MOD_LT_EQ) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let HINV_MEMORY_MERGE_CONV =
  GEN_REWRITE_CONV I [READ_MEMORY_BYTESIZED_SPLIT] THENC
  LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV
   (TRY_CONV(GEN_REWRITE_CONV I [GSYM WORD_ADD_ASSOC] THENC
             RAND_CONV WORD_ADD_CONV)))));;

(* The limbs of a constant c (row 0) and a bignum G (row 1), in L limbs *)
let hinv_two = num_of_string "2";;

let hinv_limbs_of c L =
  map (fun k ->
         mod_num (quo_num c (power_num hinv_two
                               (num_of_string (string_of_int (30*k)))))
                 (power_num hinv_two (num_of_string "30"))) (0--(L-1));;

let hinv_lane_tm q pos =
  mk_comb(mk_comb(`word_subword:int128->num#num->int32`, q),
          mk_pair(mk_small_numeral pos, `32`));;

let hinv_qval asl s q =
  rand(concl(snd(find (fun (_,th) -> let c = concl th in
     is_eq c && lhs c = list_mk_icomb "read" [q; s]) asl)));;

(* Given the vector register expressions, prove the lane equations, with
   target word c_k in row 0 and word_subword G (30k,30) in row 1 *)
let HINV_INIT_LANES qexprs climbs gtm =
  let gn = hd(snd(dest_type(type_of gtm))) in
  let sub = mk_const("word_subword",[gn,`:M`; `:32`,`:N`]) in
  List.concat (List.mapi (fun i q ->
     map (fun pos ->
       let k = 2 * i + pos / 64 and r = (pos mod 64) / 32 in
       let tgt =
         if r = 0 then mk_comb(`word:num->int32`, mk_numeral (el k climbs))
         else mk_comb(mk_comb(sub,gtm),
                      mk_pair(mk_small_numeral(30*k),`30`)) in
       prove(mk_eq(hinv_lane_tm q pos, tgt), CONV_TAC WORD_BLAST))
         [0;32;64;96]) qexprs);;

(* The three facts hinv_norm, value of row 0 (a numeral) and row 1 (val G) *)
let HINV_INIT_FG_FACTS L qexprs cnum gtm =
  let climbs = hinv_limbs_of cnum L in
  let lanes0 = HINV_INIT_LANES qexprs climbs gtm in
  let lanes = lanes0 @ map (CONV_RULE(LAND_CONV HINV_SUBWORD_CONV)) lanes0 in
  let qs = mk_list(qexprs,`:int128`) in
  let lt = mk_small_numeral L in
  let normtm = list_mk_comb(`hinv_norm`,[lt; qs]) in
  let normth = prove(normtm,
    CONV_TAC HINV_NORM_CONV THEN REWRITE_TAC lanes THEN
    REWRITE_TAC[HINV_IVAL_SUBWORD30; INT_POS; INT_OF_NUM_LE; HINV_MOD30_LE] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV) in
  let v0tm = mk_eq(list_mk_comb(`hinv_val`,[lt; qs; `0`]),
                   mk_comb(`(&):num->int`, mk_numeral cnum)) in
  let v0th = prove(v0tm,
    CONV_TAC(LAND_CONV HINV_VAL_CONV) THEN REWRITE_TAC lanes THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC INT_REDUCE_CONV) in
  let vg =
    mk_comb(mk_const("val",[hd(snd(dest_type(type_of gtm))),`:N`]),gtm) in
  let v1tm = mk_eq(list_mk_comb(`hinv_val`,[lt; qs; `1`]),
                   mk_comb(`(&):num->int`, vg)) in
  let v1th = prove(v1tm,
    CONV_TAC(LAND_CONV HINV_VAL_CONV) THEN REWRITE_TAC lanes THEN
    REWRITE_TAC[HINV_IVAL_SUBWORD30] THEN
    REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; INT_OF_NUM_ADD;
                INT_OF_NUM_EQ] THEN
    MP_TAC(SPECL [vg; mk_small_numeral(L-1)] HINV_DIGITSUM30) THEN
    CONV_TAC(LAND_CONV(LAND_CONV EXPAND_NSUM_CONV)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV(DEPTH_CONV BETA_CONV))) THEN
    SUBGOAL_THEN (mk_eq(mk_binop `(MOD)` vg (mk_comb(`(EXP) 2`,
                   mk_binop `( * ):num->num->num` `30`
                    (mk_binop `(+):num->num->num` (mk_small_numeral(L-1))
                     `1`))), vg))
     SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC gtm VAL_BOUND) THEN
      CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
      ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(fun th -> REWRITE_TAC[th])]) in
  CONJ normth (CONJ v0th v1th);;

let HINV_IWORD_BIGNUM_LOW = prove
 (`!w ws. iword(&(bignum_of_wordlist (CONS w ws))):int64 = w`,
  REWRITE_TAC[GSYM WORD_IWORD] THEN ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; BIGNUM_OF_WORDLIST_MOD; WORD_VAL]);;

let HINV_VAL_JOIN4 = prove
 (`!g0 g1 g2 g3:int64.
     val(word_join (word_join g3 g2:int128) (word_join g1 g0:int128):256 word) =
     bignum_of_wordlist [g0;g1;g2;g3]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bignum_of_wordlist] THEN
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_64; DIMINDEX_128; DIMINDEX_256;
           ARITH] THEN
  ARITH_TAC);;

let hinv_init_gtm =
  `word_join (word_join (g_3:int64) (g_2:int64):int128)
             (word_join (g_1:int64) (g_0:int64):int128) : (256)word`;;

(* The final conversion to words. *)
let HINV_BYTES128_W32 = prove
 (`!(a:int64) s q.
     read (memory :> bytes128 a) s = q
     ==> read (memory :> bytes32 a) s = word_subword q (0,32) /\
         read (memory :> bytes32 (word_add a (word 8))) s =
         word_subword q (64,32)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2 READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 READ_MEMORY_BYTESIZED_SPLIT))] THEN
  CONV_TAC WORD_BLAST);;

let HINV_ADDR_NORM_CONV t =
  match t with
    Comb(Comb(Const("word_add",_),Comb(Comb(Const("word_add",_),_),_)),_) ->
      (GEN_REWRITE_CONV I [GSYM WORD_ADD_ASSOC] THENC RAND_CONV WORD_ADD_CONV) t
  | _ -> failwith "HINV_ADDR_NORM_CONV";;

(* ------------------------------------------------------------------------- *)
(* Packing of the l signed radix-2^30 limbs of the final u into l/2 64-bit   *)
(* words as done by the final code: the limbs w0, ..., w(l-2) are unsigned   *)
(* 30-bit values and the top limb w(l-1) is signed.                          *)
(* ------------------------------------------------------------------------- *)

let hinv_pack_wvars l =
  map (fun i -> mk_var("w"^string_of_int i,`:int32`)) (0--(l-1));;

let hinv_pack_words l =
  let ws = hinv_pack_wvars l and nw = l / 2 and num = mk_small_numeral in
  let zx i = mk_comb(`word_zx:int32->int64`, el i ws) in
  let ushr t n = list_mk_comb(`word_ushr:int64->num->int64`,[t; num n])
  and shl t n = list_mk_comb(`word_shl:int64->num->int64`,[t; num n])
  and orr a b = list_mk_comb(`word_or:int64->int64->int64`,[a; b]) in
  let full j = orr (orr (ushr (zx(2*j)) (4*j)) (shl (zx(2*j+1)) (30-4*j)))
                   (shl (zx(2*j+2)) (60-4*j)) in
  let low = ushr (zx(l-2)) (4*(nw-1))
  and top = subst [el (l-1) ws,`w:int32`; num(30-4*(nw-1)),`n:num`]
   `word_shl
    (word_sxfrom 31 (word_subword (word_zx (w:int32):int64) (0,32):int64)) n` in
  map full (0--(nw-2)),low,top;;

let hinv_pack_hyps l =
  list_mk_conj (map (fun w -> mk_binop `(<):num->num->bool`
                        (mk_comb(`val:int32->num`,w)) `2 EXP 30`)
                    (butlast (hinv_pack_wvars l)));;

let HINV_VAL_JOIN_CONV tm =
  let th = PART_MATCH (lhand o rand) VAL_WORD_JOIN_SIMPLE tm in
  let ath = EQT_ELIM((DEPTH_CONV DIMINDEX_CONV THENC NUM_REDUCE_CONV)
                     (lhand(concl th))) in
  CONV_RULE(RAND_CONV(DEPTH_CONV DIMINDEX_CONV)) (MP th ath);;

let HINV_PACK_RULE l =
  let ws = hinv_pack_wvars l and nw = l / 2 and num = mk_small_numeral in
  let fty n = mk_finty(Num.num_of_int n) in
  let fulls,low,top = hinv_pack_words l in
  let join (a,m) b =
    list_mk_comb(mk_const("word_join",
                          [fty m,`:M`; fty 64,`:N`; fty(m+64),`:P`]),
                 [a; b]),m+64 in
  let j = fst(rev_itlist (fun b acc -> join acc b) (rev fulls) (low,64)) in
  let jn = fty(64 * nw) in
  let hyps = hinv_pack_hyps l in
  let lanes = map (fun k ->
    let sub = list_mk_comb(mk_const("word_subword",[jn,`:M`; `:32`,`:N`]),
                           [j; mk_pair(num(30*k),`30`)]) in
    BITBLAST_RULE(mk_imp(hyps, mk_eq(sub, el k ws)))) (0--(l-2)) in
  let topth = BITBLAST_RULE(mk_imp(hyps,
    mk_eq(list_mk_comb(mk_const("word_ushr",[jn,`:N`]),[j; num(30*(l-1))]),
          mk_comb(mk_const("word",[jn,`:N`]),`0`)))) in
  let vj = mk_comb(mk_const("val",[jn,`:N`]),j) in
  let vw k = mk_comb(`val:int32->num`, el k ws) in
  let vsum = end_itlist (fun a b -> mk_binop `(+):num->num->num` a b)
   (map (fun k -> if k = 0 then vw 0 else
           mk_binop `( * ):num->num->num`
            (mk_binop `(EXP):num->num->num` `2` (num(30*k))) (vw k))
        (0--(l-2))) in
  let valj = prove
   (mk_imp(hyps, mk_eq(vj, vsum)),
    DISCH_TAC THEN
    MP_TAC(MP topth (ASSUME hyps)) THEN
    DISCH_THEN(MP_TAC o AP_TERM (mk_const("val",[jn,`:N`]))) THEN
    REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_0] THEN
    SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [vj; num(l-2)] HINV_DIGITSUM30) THEN
    CONV_TAC(LAND_CONV(LAND_CONV EXPAND_NSUM_CONV)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV(DEPTH_CONV BETA_CONV))) THEN
    CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    MAP_EVERY (fun th ->
      let th' = CONV_RULE NUM_REDUCE_CONV
        (REWRITE_RULE[VAL_WORD_SUBWORD; DIMINDEX_32]
          (AP_TERM `val:int32->num` (MP th (ASSUME hyps)))) in
      REWRITE_TAC[th']) lanes THEN
    POP_ASSUM MP_TAC THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    SIMP_TAC[MOD_LT] THEN DISCH_TAC THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC) in
  let wt = el (l-1) ws and sh = 30 - 4 * (nw - 1) in
  let xtop = list_mk_comb(`word_add:int64->int64->int64`,[low; top]) in
  let ip k = mk_binop `(pow):int->num->int` `&2:int` (num k) in
  let ml a b = mk_binop `( * ):int->int->int` a b
  and ad a b = mk_binop `(+):int->int->int` a b in
  let topeq = prove
   (mk_eq(mk_comb(`ival:int64->int`, xtop),
          ad (mk_comb(`(&):num->int`, mk_comb(`val:int64->num`, low)))
             (ml (ip sh) (mk_comb(`ival:int32->int`, wt)))),
    REWRITE_TAC[BITBLAST_RULE(subst [wt,`w:int32`]
     `word_sxfrom 31 (word_subword (word_zx (w:int32):int64) (0,32):int64) =
      word_sx w:int64`)] THEN
    REWRITE_TAC[HINV_WORD_SHL_IWORD] THEN
    SIMP_TAC[IVAL_WORD_SX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV) [GSYM WORD_VAL] THEN
    REWRITE_TAC[WORD_IWORD; GSYM IWORD_INT_ADD] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) IVAL_IWORD o lhand o snd) THEN
    ANTS_TAC THENL
     [MP_TAC(BITBLAST_RULE(mk_binop `(<):num->num->bool`
              (mk_comb(`val:int64->num`, low)) `2 EXP 32`)) THEN
      MP_TAC(ISPEC wt IVAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32; DIMINDEX_64; GSYM INT_OF_NUM_LT;
                  GSYM INT_OF_NUM_POW] THEN
      CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]) in
  let iv w = mk_comb(`(&):num->int`, mk_comb(`val:int64->num`, w))
  and iw k = mk_comb(`(&):num->int`, vw k) in
  let lhs = end_itlist ad
   (map (fun j -> if j = 0 then iv (el 0 fulls)
                  else ml (ip(64*j)) (iv (el j fulls)))
        (0--(nw-2)) @
    [ml (ip(64*(nw-1))) (mk_comb(`ival:int64->int`, xtop))])
  and rhs = end_itlist ad
   (map (fun k -> if k = 0 then iw 0 else ml (ip(30*k)) (iw k)) (0--(l-2)) @
    [ml (ip(30*(l-1))) (mk_comb(`ival:int32->int`, wt))]) in
  prove
   (mk_imp(hyps, mk_eq(lhs, rhs)),
    DISCH_TAC THEN REWRITE_TAC[topeq] THEN
    MP_TAC(MP valj (ASSUME hyps)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV(TOP_DEPTH_CONV HINV_VAL_JOIN_CONV))) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC);;

(* The 32-bit limbs of the final u, given the list of its vector registers *)
let hinv_fr_limbs_of qs =
  List.concat (map (fun q ->
    map (fun pos -> list_mk_comb(`word_subword:int128->num#num->int32`,
                                 [q; mk_pair(mk_small_numeral pos,`32`)]))
        [0;64]) qs);;

let HINV_ABBREV_READ_TAC r s v : tactic = fun (asl,w) ->
  let th = snd(find (fun (_,th) -> let c = concl th in is_eq c &&
                       lhs c = list_mk_icomb "read" [r; s]) asl) in
  ABBREV_TAC (mk_eq(mk_var(v, type_of(rhs(concl th))), rhs(concl th))) (asl,w);;

let HINV_NOCARRY0 = prove
 (`!x:int64. (2 EXP 64 <= 0 + val x) <=> F`,
  REWRITE_TAC[ADD_CLAUSES; GSYM NOT_LT; VAL_BOUND_64]);;

(* The result of the final phase, from the congruence. *)
let HINV_RESULT_FROM_CONG = prove
 (`!p n v0 r. prime p /\ ~(p divides n) /\ r < p /\ (n * r == v0) (mod p)
              ==> r = (v0 * inverse_mod p n) MOD p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`p:num`; `n:num`] INVERSE_MOD_RMUL) THEN
  ASM_SIMP_TAC[PRIME_COPRIME_EQ] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `r MOD p` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[MOD_LT]; REWRITE_TAC[GSYM CONG]] THEN
  POP_ASSUM MP_TAC THEN UNDISCH_TAC `(n * r == v0) (mod p)` THEN
  CONV_TAC NUMBER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The conditional negation in the final phase.                              *)
(* ------------------------------------------------------------------------- *)

let HINV_CNEG_IWORD = prove
 (`!b x. word_sub (word_xor (iword x) (word_neg(word(bitval b))))
                  (word_neg(word(bitval b))):int64 =
         iword(if b then --x else x)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES; IWORD_INT_NEG] THEN
  SPEC_TAC(`iword x:int64`,`w:int64`) THEN CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* Support for a nonunit initial v and the constant register Q31.            *)
(* ------------------------------------------------------------------------- *)

let HINV_V0_CONG = prove
 (`!c n p:int. (c * n rem p == n * c) (mod p)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`n:int`; `p:int`] INT_REM_MOD_SELF) THEN
  SPEC_TAC(`n rem p`,`r:int`) THEN CONV_TAC INTEGER_RULE);;

(* Turn the result of a cset after an adds with carry c into word(bitval c),
   where the flag may have been expressed as a comparison of the summands. *)
let HINV_CARRY_LT = prove
 (`!c (s:int64) a b.
     &2 pow 64 * &(bitval c) + &(val s):real = &a + &b
     ==> (a + b < 2 EXP 64 <=> ~c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
  MP_TAC(ISPEC `s:int64` VAL_BOUND_64) THEN
  BOOL_CASES_TAC `c:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN ARITH_TAC);;

let HINV_CSET_CARRY_TAC c =
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_BITVAL]) THEN
  TRY(FIRST_ASSUM(fun th ->
        if can (find_term ((=) c)) (concl th)
        then RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP HINV_CARRY_LT th])
        else NO_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_BITVAL; COND_SWAP]);;

(* The initial g as a single word in the 6-word case *)
let HINV_VAL_JOIN6 = prove
 (`!g0 g1 g2 g3 g4 g5:int64.
     val(word_join (word_join g5 g4:int128)
                   (word_join (word_join g3 g2:int128)
                              (word_join g1 g0:int128):256 word):384 word) =
     bignum_of_wordlist [g0;g1;g2;g3;g4;g5]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV HINV_VAL_JOIN_CONV)) THEN
  ARITH_TAC);;

let hinv_init_gtm6 =
  `word_join (word_join (g_5:int64) (g_4:int64):int128)
             (word_join (word_join (g_3:int64) (g_2:int64):int128)
                        (word_join (g_1:int64) (g_0:int64):int128):256 word)
   : (384)word`;;

let HINV_UV_CONST_TAC s =
  let st = mk_var(s,`:armstate`) in
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c &&
       (match lhs c with
          Comb(Comb(Const("read",_),Const(q,_)),s') ->
            s' = st && mem q ["Q5";"Q6";"Q7";"Q16";"Q17";"Q18";"Q19";"Q20";
                              "Q21";"Q31"]
        | _ -> false)
    then CONV_RULE(RAND_CONV(REWRITE_CONV[HINV_INSERT_ZX] THENC
                             DEPTH_CONV WORD_RED_CONV)) th
    else th);;

(* ------------------------------------------------------------------------- *)
(* One-marker packed divsteps: 30-bit residues of f and g, with the marker   *)
(* 2^62 in the word for g, so that after n <= 30 steps the f word is         *)
(* f_n + 2^(62-n) * m12 and the g word is g_n + 2^(62-n) * m22, where        *)
(* f_n, g_n are the divstep results on the residues and m12, m22 the right   *)
(* column of the divstep matrix.                                             *)
(* ------------------------------------------------------------------------- *)

let divstep_dw = define
 `divstep_dw n (d,f,g) = divstep_d n (d,f rem &2 pow 30,g rem &2 pow 30)`;;

let divstep_fw = define
 `divstep_fw n (d,f,g) =
    divstep_f n (d,f rem &2 pow 30,g rem &2 pow 30) +
    &2 pow (62 - n) *
    (divstep_mat n (d,f rem &2 pow 30,g rem &2 pow 30))$1$2`;;

let divstep_gw = define
 `divstep_gw n (d,f,g) =
    divstep_g n (d,f rem &2 pow 30,g rem &2 pow 30) +
    &2 pow (62 - n) *
    (divstep_mat n (d,f rem &2 pow 30,g rem &2 pow 30))$2$2`;;

let DIVSTEP_DW_BOUND = prove
 (`!n d f g. abs(divstep_dw n (d,f,g)) <= abs(d) + &2 * &n`,
  REPLICATE_TAC 3 (GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC) THEN
  REWRITE_TAC[divstep_dw] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[DIVSTEP_D; GSYM INT_OF_NUM_SUC] THEN
  ASM_INT_ARITH_TAC);;

let DIVSTEP_FW_PARITY = prove
 (`!n d f g.
        n <= 30
        ==> divstep_fw n (d,f,g) rem &2 =
            divstep_f n (d,f rem &2 pow 30,g rem &2 pow 30) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divstep_fw; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p ==> (x + p * a:int == x) (mod n)`) THEN
  MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let DIVSTEP_GW_PARITY = prove
 (`!n d f g.
        n <= 30
        ==> divstep_gw n (d,f,g) rem &2 =
            divstep_g n (d,f rem &2 pow 30,g rem &2 pow 30) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divstep_gw; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p ==> (x + p * a:int == x) (mod n)`) THEN
  MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let DIVSTEP_DW = prove
 (`(!d f g. divstep_dw 0 (d,f,g) = d) /\
   (!n t. n <= 30
          ==> divstep_dw (SUC n) t =
              if divstep_dw n t >= &0 /\ divstep_gw n t rem &2 = &1
              then &2 - divstep_dw n t else &2 + divstep_dw n t)`,
  REWRITE_TAC[FORALL_PAIR_THM; divstep_dw; DIVSTEP_D] THEN
  SIMP_TAC[DIVSTEP_GW_PARITY]);;

let DIVSTEP_FW = prove
 (`(!d f g. divstep_fw 0 (d,f,g) = f rem &2 pow 30) /\
   (!n t. n <= 30
          ==> divstep_fw (SUC n) t =
              if divstep_dw n t >= &0 /\ divstep_gw n t rem &2 = &1
              then divstep_gw n t else divstep_fw n t)`,
  REWRITE_TAC[FORALL_PAIR_THM; divstep_fw; DIVSTEP_F; divstep_mat] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THENL [CONV_TAC INT_ARITH; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `d:int`; `f:int`; `g:int`] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[DIVSTEP_GW_PARITY] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[divstep_dw; divstep_gw] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 30 ==> 62 - n = (62 - SUC n) + 1`] THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
  SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  INT_ARITH_TAC);;

let DIVSTEP_GW = prove
 (`(!d f g. divstep_gw 0 (d,f,g) = g rem &2 pow 30 + &2 pow 62) /\
   (!n t. n <= 30
          ==> divstep_gw (SUC n) t =
              if divstep_dw n t >= &0 /\ divstep_gw n t rem &2 = &1
              then (divstep_gw n t - divstep_fw n t) div &2
              else (divstep_gw n t +
                    divstep_gw n t rem &2 * divstep_fw n t) div &2)`,
  REWRITE_TAC[FORALL_PAIR_THM; divstep_gw; DIVSTEP_G; divstep_mat] THEN
  REWRITE_TAC[GSYM divstep_gw] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THENL [CONV_TAC INT_ARITH; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `d:int`; `f:int`; `g:int`] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[DIVSTEP_GW_PARITY] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[divstep_dw; divstep_fw; divstep_gw] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 30 ==> 62 - n = 1 + (62 - SUC n)`] THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
  REWRITE_TAC[INT_ARITH
   `(x + &2 * z) - (x' + &2 * z'):int = (x - x') + &2 * (z - z')`] THEN
  REWRITE_TAC[INT_ARITH
   `(x + &2 * z) + b * (x' + &2 * z'):int =
    (x + b * x') + &2 * (b * z' + z)`] THEN
  SIMP_TAC[INT_DIV_MUL_ADD; INT_OF_NUM_EQ; ARITH_EQ] THEN
  SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  INT_ARITH_TAC);;

let DIVSTEP_FW_BOUNDS,DIVSTEP_GW_BOUNDS = (CONJ_PAIR o prove)
 (`(!n d f g.
        n <= 30
        ==> --(&2 pow 62 + &2 pow 30) <= divstep_fw n (d,f,g) /\
            divstep_fw n (d,f,g) < &2 pow 62 + &2 pow 30) /\
   (!n d f g.
        n <= 30
        ==> --(&2 pow 62 + &2 pow 30) <= divstep_gw n (d,f,g) /\
            divstep_gw n (d,f,g) < &2 pow 62 + &2 pow 30)`,
  REWRITE_TAC[AND_FORALL_THM; TAUT
   `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
  REPLICATE_TAC 3 (GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[DIVSTEP_FW; DIVSTEP_GW; ARITH] THEN
    MP_TAC(SPECL [`f:int`; `(&2:int) pow 30`] INT_DIVISION) THEN
    MP_TAC(SPECL [`g:int`; `(&2:int) pow 30`] INT_DIVISION) THEN
    INT_ARITH_TAC;
    DISCH_THEN(ASSUME_TAC o MATCH_MP
     (ARITH_RULE `SUC n <= 30 ==> n <= 30`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_SIMP_TAC[DIVSTEP_FW; DIVSTEP_GW] THEN STRIP_TAC] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_LE_DIV_EQ; INT_DIV_LT_EQ;  INT_ARITH `(&0:int) < &2`] THEN
  DISJ_CASES_THEN SUBST1_TAC
   (SPEC `divstep_gw n (d,f,g)` INT_REM_2_CASES) THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The code keeps c = (d - 1) / 2 instead of d and floor(F / 2) instead of   *)
(* the f word F: these are divstep_cw and divstep_hw.                        *)
(* ------------------------------------------------------------------------- *)

let divstep_cw = define
 `divstep_cw n (d,f,g) = (divstep_dw n (d,f,g) - &1) div &2`;;

let divstep_hw = define
 `divstep_hw n (d,f,g) = divstep_fw n (d,f,g) div &2`;;

let DIVSTEP_DW_ODD = prove
 (`!n d f g. d rem &2 = &1 ==> divstep_dw n (d,f,g) rem &2 = &1`,
  SIMP_TAC[divstep_dw; DIVSTEP_D_PARITY]);;

let DIVSTEP_FW_ODD = prove
 (`!n d f g. n <= 30 /\ f rem &2 = &1 ==> divstep_fw n (d,f,g) rem &2 = &1`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DIVSTEP_FW_PARITY] THEN
  MATCH_MP_TAC DIVSTEP_F_ODD THEN
  MP_TAC(SPECL [`f:int`; `&2:int`; `30`; `1`] INT_REM_REM_POW_MIN) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[INT_POW_1]);;

let DIVSTEP_DW_CW = prove
 (`!n d f g. d rem &2 = &1
             ==> divstep_dw n (d,f,g) = &2 * divstep_cw n (d,f,g) + &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divstep_cw] THEN
  MATCH_MP_TAC INT_ODD_DIV2_SUB1 THEN ASM_SIMP_TAC[DIVSTEP_DW_ODD]);;

let DIVSTEP_CW = prove
 (`(!d f g. divstep_cw 0 (d,f,g) = (d - &1) div &2) /\
   (!n d f g.
        n <= 30 /\ d rem &2 = &1
        ==> divstep_cw (SUC n) (d,f,g) =
            if divstep_cw n (d,f,g) >= &0 /\
               divstep_gw n (d,f,g) rem &2 = &1
            then --(divstep_cw n (d,f,g))
            else divstep_cw n (d,f,g) + &1)`,
  CONJ_TAC THENL
   [REWRITE_TAC[divstep_cw; divstep_dw; DIVSTEP_D]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`SUC n`; `d:int`; `f:int`; `g:int`] DIVSTEP_DW_CW) THEN
  ASM_SIMP_TAC[DIVSTEP_DW] THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DW_CW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ARITH `&2 * c + &1 >= &0 <=> c:int >= &0`] THEN
  COND_CASES_TAC THEN INT_ARITH_TAC);;

let DIVSTEP_HW = prove
 (`(!d f g. divstep_hw 0 (d,f,g) = (f rem &2 pow 30) div &2) /\
   (!n d f g.
        n <= 30 /\ d rem &2 = &1
        ==> divstep_hw (SUC n) (d,f,g) =
            if divstep_cw n (d,f,g) >= &0 /\
               divstep_gw n (d,f,g) rem &2 = &1
            then divstep_gw n (d,f,g) div &2
            else divstep_hw n (d,f,g))`,
  CONJ_TAC THENL [REWRITE_TAC[divstep_hw; DIVSTEP_FW]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[divstep_hw; DIVSTEP_FW] THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DW_CW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ARITH `&2 * c + &1 >= &0 <=> c:int >= &0`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let DIVSTEP_GW_H = prove
 (`!n d f g.
        n <= 30 /\ d rem &2 = &1 /\ f rem &2 = &1
        ==> divstep_gw (SUC n) (d,f,g) =
            divstep_gw n (d,f,g) div &2 -
            (if divstep_gw n (d,f,g) rem &2 = &1
             then if divstep_cw n (d,f,g) < &0
                  then --(divstep_hw n (d,f,g)) - &1
                  else divstep_hw n (d,f,g)
             else &0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DIVSTEP_GW; divstep_hw] THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DW_CW) THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_FW_ODD) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`divstep_cw n (d,f,g)`,`c:int`) THEN
  SPEC_TAC(`divstep_dw n (d,f,g)`,`e:int`) THEN
  SPEC_TAC(`divstep_fw n (d,f,g)`,`x:int`) THEN
  SPEC_TAC(`divstep_gw n (d,f,g)`,`y:int`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ARITH `&2 * c + &1 >= &0 <=> ~(c:int < &0)`] THEN
  MP_TAC(SPECL [`x:int`; `&2:int`] INT_DIVISION) THEN
  MP_TAC(SPECL [`y:int`; `&2:int`] INT_DIVISION) THEN
  MP_TAC(SPECL [`y - x:int`; `&2:int`] INT_DIVISION) THEN
  MP_TAC(SPECL [`y + x:int`; `&2:int`] INT_DIVISION) THEN
  DISJ_CASES_THEN SUBST1_TAC (SPEC `y:int` INT_REM_2_CASES) THEN
  ASM_CASES_TAC `c:int < &0` THEN
  ASM_REWRITE_TAC[INT_MUL_LZERO; INT_MUL_LID; INT_ADD_RID] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[] THEN INT_ARITH_TAC);;

let DIVSTEP_CW_BOUND = prove
 (`!n d f g. d rem &2 = &1
             ==> &2 * abs(divstep_cw n (d,f,g)) <= abs(d) + &2 * &n + &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DW_BOUND) THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DW_CW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Unpacking after n <= 30 steps: the column (v,r) scaled by 2^(30-n), and   *)
(* the low parts, are recovered by rounding shifts.                          *)
(* ------------------------------------------------------------------------- *)

let DIVSTEP_W_UNPACK = prove
 (`!n d f g.
        n <= 30 /\ f rem &2 = &1
        ==> let m = divstep_mat n (d,f rem &2 pow 30,g rem &2 pow 30) in
            (divstep_hw n (d,f,g) + &2 pow 30) div &2 pow 31 =
            &2 pow (30 - n) * m$1$2 /\
            (divstep_gw n (d,f,g) + &2 pow 31) div &2 pow 32 =
            &2 pow (30 - n) * m$2$2 /\
            (&2 * divstep_hw n (d,f,g) + &1) -
            &2 pow 32 * (&2 pow (30 - n) * m$1$2) =
            divstep_f n (d,f rem &2 pow 30,g rem &2 pow 30) /\
            divstep_gw n (d,f,g) - &2 pow 32 * (&2 pow (30 - n) * m$2$2) =
            divstep_g n (d,f rem &2 pow 30,g rem &2 pow 30)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `(&2:int) pow (62 - n) = &2 pow 32 * &2 pow (30 - n)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM INT_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * divstep_hw n (d,f,g) + &1 = divstep_fw n (d,f,g)`
  ASSUME_TAC THENL
   [REWRITE_TAC[divstep_hw] THEN
    MP_TAC(SPECL [`divstep_fw n (d,f,g)`; `&2:int`] INT_DIVISION) THEN
    ASM_SIMP_TAC[DIVSTEP_FW_ODD] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(--(&2 pow 30) <= divstep_f n (d,f rem &2 pow 30,g rem &2 pow 30) /\
     divstep_f n (d,f rem &2 pow 30,g rem &2 pow 30) < &2 pow 30) /\
    (--(&2 pow 30) <= divstep_g n (d,f rem &2 pow 30,g rem &2 pow 30) /\
     divstep_g n (d,f rem &2 pow 30,g rem &2 pow 30) < &2 pow 30)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC DIVSTEP_F_BOUNDS;
                    MATCH_MP_TAC DIVSTEP_G_BOUNDS] THEN
    MP_TAC(SPECL [`f:int`; `(&2:int) pow 30`] INT_DIVISION) THEN
    MP_TAC(SPECL [`g:int`; `(&2:int) pow 30`] INT_DIVISION) THEN
    REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_POW;
                INT_ABS_NUM] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `m = divstep_mat n (d,f rem &2 pow 30,g rem &2 pow 30)` THEN
  ABBREV_TAC `fl = divstep_f n (d,f rem &2 pow 30,g rem &2 pow 30)` THEN
  ABBREV_TAC `gl = divstep_g n (d,f rem &2 pow 30,g rem &2 pow 30)` THEN
  ABBREV_TAC `V = &2 pow (30 - n) * (m:int^2^2)$1$2` THEN
  ABBREV_TAC `R = &2 pow (30 - n) * (m:int^2^2)$2$2` THEN
  SUBGOAL_THEN
   `divstep_fw n (d,f,g) = fl + &2 pow 32 * V /\
    divstep_gw n (d,f,g) = gl + &2 pow 32 * R`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[divstep_fw; divstep_gw] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["V"; "R"] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INT_DIV_UNIQ THEN
    EXISTS_TAC `divstep_hw n (d,f,g) + &2 pow 30 - &2 pow 31 * V` THEN
    REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN ASM_INT_ARITH_TAC;
    MATCH_MP_TAC INT_DIV_UNIQ THEN
    EXISTS_TAC `(gl:int) + &2 pow 31` THEN
    REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The arithmetic of the hand-over between batches and of the other GPR      *)
(* computations in a batch.                                                  *)
(* With f = f0 + 2^30 * f1 (f0 = f mod 2^30), and likewise g, a matrix row   *)
(* (u,v) with u * f0 + v * g0 = 2^30 * fl gives u * f + v * g =              *)
(* 2^30 * (fl + u * f1 + v * g1), and modulo 2^30 the quotient is            *)
(* fl + v * gamma with gamma = g1 - g0 * (1/f0) * f1, which depends only on  *)
(* f and g.                                                                  *)
(* ------------------------------------------------------------------------- *)

let HINV_HANDOVER = prove
 (`!f g u v fl finv gam:int.
        u * f rem &2 pow 30 + v * g rem &2 pow 30 = &2 pow 30 * fl /\
        (f rem &2 pow 30 * finv == &1) (mod (&2 pow 30)) /\
        (gam == g div &2 pow 30 - g rem &2 pow 30 * finv * f div &2 pow 30)
        (mod (&2 pow 30))
        ==> u * f + v * g =
            &2 pow 30 * (fl + u * f div &2 pow 30 + v * g div &2 pow 30) /\
            (fl + u * f div &2 pow 30 + v * g div &2 pow 30 == fl + v * gam)
            (mod (&2 pow 30))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`f:int`; `(&2:int) pow 30`] INT_DIVISION_SIMP) THEN
    MP_TAC(SPECL [`g:int`; `(&2:int) pow 30`] INT_DIVISION_SIMP) THEN
    UNDISCH_TAC
     `u * f rem &2 pow 30 + v * g rem &2 pow 30 = &2 pow 30 * fl` THEN
    CONV_TAC INT_RING;
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    SPEC_TAC(`(&2:int) pow 30`,`n:int`) THEN
    SPEC_TAC(`f rem &2 pow 30`,`f0:int`) THEN
    SPEC_TAC(`g rem &2 pow 30`,`g0:int`) THEN
    SPEC_TAC(`f div &2 pow 30`,`f1:int`) THEN
    SPEC_TAC(`g div &2 pow 30`,`g1:int`) THEN
    CONV_TAC INTEGER_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Recovery of the left column of the matrix from the right one: u is        *)
(* determined modulo 2^32 by u * f0 = 2^30 * fl - v * g0, and |u| <= 2^30.   *)
(* ------------------------------------------------------------------------- *)

let HINV_CONG_INV_LEMMA = INTEGER_RULE
  `!n f0 finv u:int. (f0 * finv == &1) (mod n) ==>
   ((u * f0) * finv == u) (mod n)`;;

let HINV_RECOVER = prove
 (`!u v f0 g0 fl finv:int.
        u * f0 + v * g0 = &2 pow 30 * fl /\
        (f0 * finv == &1) (mod (&2 pow 32)) /\
        abs(u) <= &2 pow 30
        ==> iword((&2 pow 30 * fl - v * g0) * finv):int32 = iword u /\
            ival(iword u:int32) = u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[IWORD_EQ; DIMINDEX_32] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    REWRITE_TAC[INT_ARITH `(u * f0 + v * g0) - v * g0:int = u * f0`] THEN
    MATCH_MP_TAC HINV_CONG_INV_LEMMA THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Newton's iteration for 1/f mod 2^32 from x = f (f^2 == 1 mod 8): with     *)
(* e = 1 - f * x, the next x is x + x * e and the next e is e^2.             *)
(* ------------------------------------------------------------------------- *)

let HINV_NEWTON_STEP = prove
 (`!f x:int32.
      word_sub (word 1) (word_mul f (word_add x (word_mul x
                  (word_sub (word 1) (word_mul f x))))) =
      word_mul (word_sub (word 1) (word_mul f x))
               (word_sub (word 1) (word_mul f x))`,
  CONV_TAC WORD_RULE);;

let HINV_ODD_SQUARE_8 = prove
 (`!f:int. f rem &2 = &1 ==> &8 divides (&1 - f * f)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:int`; `&2:int`] INT_DIVISION) THEN
  MP_TAC(SPECL [`f div &2`; `&2:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_ARITH `~(&2:int = &0)`] THEN
  DISJ_CASES_THEN SUBST1_TAC (SPEC `f div &2` INT_REM_2_CASES) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[int_divides] THENL
   [EXISTS_TAC `--(&2 * (f div &2 div &2) pow 2 + f div &2 div &2)`;
    EXISTS_TAC `--(&2 * (f div &2 div &2) pow 2 +
                   &3 * (f div &2 div &2) + &1)`] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let HINV_NEWTON = prove
 (`!f:int32.
        bit 0 f
        ==> let e0 = word_sub (word 1) (word_mul f f) in
            let x1 = word_add f (word_mul f e0) in
            let e1 = word_sub (word 1) (word_mul f x1) in
            let x2 = word_add x1 (word_mul x1 e1) in
            let e2 = word_sub (word 1) (word_mul f x2) in
            let x3 = word_add x2 (word_mul x2 e2) in
            let e3 = word_sub (word 1) (word_mul f x3) in
            let x4 = word_add x3 (word_mul x3 e3) in
            word_mul f x4 = word 1`,
  GEN_TAC THEN DISCH_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MATCH_MP_TAC(MESON[WORD_SUB_EQ_0]
   `word_sub (word 1) x = word 0 ==> (x:int32) = word 1`) THEN
  REWRITE_TAC[HINV_NEWTON_STEP] THEN
  SUBGOAL_THEN `ival(f:int32) rem &2 = &1` ASSUME_TAC THENL
   [MP_TAC(SPEC `ival(f:int32)` (INST_TYPE [`:32`,`:N`] BIT_LSB_IWORD)) THEN
    ASM_REWRITE_TAC[IWORD_IVAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `word_sub (word 1) (word_mul f f):int32 = iword(&1 - ival f * ival f)`
  SUBST1_TAC THENL
   [REWRITE_TAC[IWORD_INT_SUB; IWORD_INT_MUL; IWORD_IVAL] THEN
    REWRITE_TAC[WORD_IWORD];
    ALL_TAC] THEN
  MP_TAC(SPEC `ival(f:int32)` HINV_ODD_SQUARE_8) THEN
  ASM_REWRITE_TAC[int_divides] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:int` SUBST1_TAC) THEN
  REWRITE_TAC[GSYM IWORD_INT_MUL] THEN
  REWRITE_TAC[WORD_IWORD; IWORD_EQ; DIMINDEX_32; int_congruent] THEN
  EXISTS_TAC `(&2 pow 16 * m pow 16):int` THEN CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* The low 60 bits of the next f from limbs 1 and 2 of the current f, g:     *)
(* with f = f0 + 2^30 * f1 + 2^60 * f2 + 2^90 * fr (likewise g) the next f,  *)
(* (u * f + v * g) / 2^30, is congruent modulo 2^60 to                       *)
(* fl + u * f1 + v * g1 + 2^30 * (u * f2 + v * g2).                          *)
(* ------------------------------------------------------------------------- *)

let HINV_LOW60 = prove
 (`!u v f0 f1 f2 fr g0 g1 g2 gr fl y:int.
        u * f0 + v * g0 = &2 pow 30 * fl /\
        &2 pow 30 * y =
        u * (f0 + &2 pow 30 * f1 + &2 pow 60 * f2 + &2 pow 90 * fr) +
        v * (g0 + &2 pow 30 * g1 + &2 pow 60 * g2 + &2 pow 90 * gr)
        ==> (y == fl + u * f1 + v * g1 + &2 pow 30 * (u * f2 + v * g2))
            (mod (&2 pow 60))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `u * fr + v * gr:int` THEN
  MATCH_MP_TAC(MESON[INT_EQ_MUL_LCANCEL; INT_ARITH `~((&2:int) pow 30 = &0)`]
   `!x y:int. &2 pow 30 * x = &2 pow 30 * y ==> x = y`) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
  CONV_TAC INT_RING);;

let HINV_DIV30_CONG = prove
 (`!x y:int. (x == y) (mod (&2 pow 60))
             ==> (x div &2 pow 30 == y div &2 pow 30) (mod (&2 pow 30))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN EXISTS_TAC `k:int` THEN
  SUBGOAL_THEN `x:int = (&2 pow 30 * k) * &2 pow 30 + y` SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INT_RING; ALL_TAC] THEN
  SIMP_TAC[INT_DIV_MUL_ADD; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Word-level facts for the hand-over and the other GPR computations, in     *)
(* iword form.                                                               *)
(* ------------------------------------------------------------------------- *)

let HINV_IWORD_SHL = prove
 (`!a k. word_shl (iword a:N word) k = iword(a * &2 pow k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HINV_WORD_SHL_IWORD; IWORD_EQ] THEN
  MP_TAC(ISPEC `a:int` (INST_TYPE [`:N`,`:N`] IVAL_IWORD_CONG)) THEN
  SPEC_TAC(`(&2:int) pow dimindex(:N)`,`q:int`) THEN
  SPEC_TAC(`ival(iword a:N word)`,`b:int`) THEN CONV_TAC INTEGER_RULE);;

let HINV_WORD_MADD = prove
 (`!a b c:N word. word(val a + val b * val c) = word_add a (word_mul b c)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; VAL_WORD_ADD; VAL_WORD_MUL] THEN
  CONV_TAC MOD_DOWN_CONV THEN REFL_TAC);;

let HINV_ISHR_IWORD = prove
 (`!x k. --(&2 pow 63) <= x /\ x < &2 pow 63
         ==> word_ishr (iword x:int64) k = iword(x div &2 pow k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_ishr] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC);;

let HINV_IWORD_REM_POW = prove
 (`!x k. k <= dimindex(:N)
         ==> &(val(iword x:N word)) rem &2 pow k = x rem &2 pow k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
  MP_TAC(ISPEC `x:int` (INST_TYPE [`:N`,`:N`] VAL_IWORD_CONG)) THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(n:int) divides m ==> (a == x) (mod m) ==> (a == x) (mod n)`) THEN
  ASM_SIMP_TAC[INT_DIVIDES_POW_LE_IMP; LE_REFL]);;

let HINV_AND_MASK_IWORD = prove
 (`!x k. k <= dimindex(:N)
         ==> word_and (iword x:N word) (word(2 EXP k - 1)) =
             iword(x rem &2 pow k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_AND_MASK_WORD; GSYM INT_OF_NUM_EQ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_POW] THEN
  ASM_SIMP_TAC[HINV_IWORD_REM_POW] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC INT_VAL_IWORD THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
  TRANS_TAC INT_LTE_TRANS `(&2:int) pow k` THEN
  ASM_SIMP_TAC[INT_LT_REM_EQ; INT_LT_POW2; INT_POW_MONO; INT_OF_NUM_LE;
               ARITH_RULE `1 <= 2`]);;

let HINV_AND_M30_64 = prove
 (`!x. word_and (iword x:int64) (word 1073741823) = iword(x rem &2 pow 30)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`x:int`;
                 `30`] (INST_TYPE [`:64`,`:N`] HINV_AND_MASK_IWORD)) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let HINV_AND_M30_32 = prove
 (`!x. word_and (iword x:int32) (word 1073741823) = iword(x rem &2 pow 30)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`x:int`;
                 `30`] (INST_TYPE [`:32`,`:N`] HINV_AND_MASK_IWORD)) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]);;

let HINV_UBFX_1_29 = prove
 (`!x. word_subword (iword x:int64) (1,29):int64 =
       iword((x rem &2 pow 30) div &2)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `word_subword (iword x:int64) (1,29):int64 =
    word_ushr (word_and (iword x) (word 1073741823)) 1`
  SUBST1_TAC THENL
   [SPEC_TAC(`iword x:int64`,`y:int64`) THEN CONV_TAC WORD_BLAST;
    REWRITE_TAC[HINV_AND_M30_64]] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_USHR; GSYM INT_OF_NUM_EQ] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_DIV; EXP_1] THEN
  MP_TAC(SPECL [`x:int`; `(&2:int) pow 30`] INT_DIVISION) THEN
  REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_POW;
              INT_ABS_NUM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&(val(iword(x rem &2 pow 30):int64)) = x rem &2 pow 30`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INT_VAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_VAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  ASM_SIMP_TAC[INT_LE_DIV_EQ; INT_DIV_LT_EQ; INT_ARITH `(&0:int) < &2`] THEN
  ASM_INT_ARITH_TAC);;

let HINV_ORR_2E62 = prove
 (`!x. word_or (iword(x rem &2 pow 30):int64) (word 4611686018427387904) =
       iword(x rem &2 pow 30 + &2 pow 62)`,
  GEN_TAC THEN REWRITE_TAC[GSYM HINV_AND_M30_64] THEN
  REWRITE_TAC[IWORD_INT_ADD; HINV_AND_M30_64] THEN
  REWRITE_TAC[GSYM HINV_AND_M30_64] THEN
  CONV_TAC(RAND_CONV(RAND_CONV(RAND_CONV INT_REDUCE_CONV))) THEN
  REWRITE_TAC[GSYM WORD_IWORD] THEN
  SPEC_TAC(`iword x:int64`,`y:int64`) THEN CONV_TAC WORD_BLAST);;

let HINV_ORR_1_32 = prove
 (`!e. e rem &2 = &0 ==> word_or (iword e:int32) (word 1) = iword(e + &1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IWORD_INT_ADD; GSYM WORD_IWORD] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC WORD_ADD_OR THEN
  ASM_REWRITE_TAC[WORD_AND_1_BITVAL; BIT_LSB_IWORD] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES]);;

let HINV_ZX_IWORD_64_32 = prove
 (`!a. word_zx (iword a:int64):int32 = iword a`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; GSYM INT_OF_NUM_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; GSYM INT_OF_NUM_REM;
              GSYM INT_OF_NUM_POW] THEN
  MP_TAC(ISPECL [`a:int`;
                 `32`] (INST_TYPE [`:64`,`:N`] HINV_IWORD_REM_POW)) THEN
  REWRITE_TAC[DIMINDEX_64; ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`a:int`;
                 `32`] (INST_TYPE [`:32`,`:N`] HINV_IWORD_REM_POW)) THEN
  REWRITE_TAC[DIMINDEX_32; LE_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC INT_REM_LT THEN REWRITE_TAC[INT_POS] THEN
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LT] THEN
  MP_TAC(ISPEC `iword a:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32]);;

let HINV_ZX_IWORD_32_64 = prove
 (`!a. word_zx (iword a:int32):int64 = iword(a rem &2 pow 32)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; GSYM INT_OF_NUM_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64; GSYM INT_OF_NUM_REM;
              GSYM INT_OF_NUM_POW] THEN
  MP_TAC(ISPEC `iword a:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&(val(iword a:int32)) rem &2 pow 64 = &(val(iword a:int32))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INT_REM_LT THEN REWRITE_TAC[INT_POS] THEN
    REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LT] THEN
    UNDISCH_TAC `val(iword a:int32) < 2 EXP 32` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`a:int`;
                 `32`] (INST_TYPE [`:32`,`:N`] HINV_IWORD_REM_POW)) THEN
  REWRITE_TAC[DIMINDEX_32; LE_REFL] THEN
  SUBGOAL_THEN `&(val(iword a:int32)) rem &2 pow 32 = &(val(iword a:int32))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INT_REM_LT THEN REWRITE_TAC[INT_POS] THEN
    REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_VAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64; INT_REM_POS_EQ] THEN
  REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
  TRANS_TAC INT_LTE_TRANS `(&2:int) pow 32` THEN
  SIMP_TAC[INT_LT_REM_EQ; INT_LT_POW2] THEN INT_ARITH_TAC);;

let HINV_USHR30_ZX = prove
 (`!y. word_zx (word_ushr (iword y:int64) 30):int32 = iword(y div &2 pow 30)`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; GSYM INT_OF_NUM_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD_USHR; DIMINDEX_32] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_DIV;
              GSYM INT_OF_NUM_POW] THEN
  SUBGOAL_THEN
   `&(val(iword(y div &2 pow 30):int32)) = (y div &2 pow 30) rem &2 pow 32`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`y div &2 pow 30`; `32`]
      (INST_TYPE [`:32`,`:N`] HINV_IWORD_REM_POW)) THEN
    REWRITE_TAC[DIMINDEX_32; LE_REFL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SPEC_TAC(`iword(y div &2 pow 30):int32`,`z:int32`) THEN GEN_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
    MP_TAC(ISPEC `z:int32` VAL_BOUND) THEN
    REWRITE_TAC[INT_POS; INT_OF_NUM_POW; INT_OF_NUM_LT; DIMINDEX_32];
    ALL_TAC] THEN
  REWRITE_TAC[INT_REM_EQ] THEN
  MP_TAC(ISPEC `y:int` (INST_TYPE [`:64`,`:N`] VAL_IWORD_CONG)) THEN
  REWRITE_TAC[DIMINDEX_64; int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
  EXISTS_TAC `&2 pow 2 * k:int` THEN
  SUBGOAL_THEN `&(val(iword y:int64)) = (&2 pow 34 * k) * &2 pow 30 + y`
  SUBST1_TAC THENL
   [POP_ASSUM MP_TAC THEN CONV_TAC INT_RING; ALL_TAC] THEN
  SIMP_TAC[INT_DIV_MUL_ADD; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
  INT_ARITH_TAC);;

let HINV_MUL_WORD = prove
 (`!b c. word_mul (iword b:N word) (word c) = iword(b * &c)`,
  REWRITE_TAC[WORD_IWORD; IWORD_INT_MUL]);;

let HINV_ADD_WORD = prove
 (`!a c. word_add (iword a:N word) (word c) = iword(a + &c)`,
  REWRITE_TAC[WORD_IWORD; IWORD_INT_ADD]);;

let HINV_SUB_WORD = prove
 (`!a c. word_sub (iword a:N word) (word c) = iword(a - &c)`,
  REWRITE_TAC[WORD_IWORD; IWORD_INT_SUB]);;

let HINV_EVEN_PRED = prove
 (`!e y:int. e + &1 = y /\ y rem &2 = &1 ==> e rem &2 = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_REM_UNIQ THEN
  EXISTS_TAC `y div &2` THEN
  MP_TAC(SPECL [`y:int`; `&2:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let HINV_MIN_RULES = ARITH_RULE
  `MIN 30 32 = 30 /\ MIN 32 30 = 30 /\ MIN 30 30 = 30 /\ MIN 32 32 = 32`;;

let HINV_ZX_ZX_32 = prove
 (`!x:int32. word_zx (word_zx x:int64):int32 = x`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let HINV_WORD_MSUB = prove
 (`!a b c:N word. iword(ival a - ival b * ival c) = word_sub a (word_mul b c)`,
  REWRITE_TAC[IWORD_INT_SUB; IWORD_INT_MUL; IWORD_IVAL]);;

let HINV_WORD_MSUB1 = prove
 (`!b c:N word. iword(&1 - ival b * ival c) = word_sub (word 1) (word_mul b c)`,
  REWRITE_TAC[IWORD_INT_SUB; IWORD_INT_MUL; IWORD_IVAL; GSYM WORD_IWORD]);;

let HINV_NEWTON_RULES =
  [HINV_ZX_ZX_32; HINV_WORD_MSUB; HINV_WORD_MSUB1; HINV_WORD_MADD;
   HINV_ZX_IWORD_64_32];;

let HINV_WORD_MUL0 = prove
 (`!a b:N word. word(0 + val a * val b) = word_mul a b`,
  REWRITE_TAC[ADD_CLAUSES; WORD_MUL; WORD_VAL]);;

let HINV_ZX_WORD_64_32 = prove
 (`!n. word_zx (word n:int64):int32 = iword(&n)`,
  REWRITE_TAC[WORD_IWORD; HINV_ZX_IWORD_64_32]);;

let HINV_REC_RULES =
  [HINV_WORD_MUL0; HINV_ZX_WORD_64_32; HINV_IWORD_SHL; HINV_ZX_ZX_32;
   HINV_WORD_MSUB;
   HINV_WORD_MSUB1; HINV_WORD_MADD; HINV_ZX_IWORD_64_32];;

let HINV_PACK_JOIN1 = prove
 (`!(a:int32) (b:int32).
     word_or (word_zx a) (word_shl (word_zx b:int64) 32) =
     (word_join b a:int64)`,
  CONV_TAC WORD_BLAST);;

let HINV_PACK_JOIN2 = prove
 (`!(a:int32) (b:int64). word_or (word_zx a) (word_shl b 32) =
                         (word_join (word_zx b:int32) a:int64)`,
  CONV_TAC WORD_BLAST);;

let HINV_IVAL_IWORD_32 = prove
 (`!x. abs(x) <= &2 pow 30 ==> ival(iword x:int32) = x`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_INT_ARITH_TAC);;

let HINV_SXTW_ZX = prove
 (`!x:int32. word_sxfrom 31 (word_subword (word_zx x:int64) (0,32):int64) =
             word_sx x`,
  CONV_TAC WORD_BLAST);;

let HINV_SX_IVAL = prove
 (`!x:int32 a. ival x = a ==> (word_sx x:int64) = iword a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_sx] THEN ASM_REWRITE_TAC[]);;

let HINV_LDR_ZX = prove
 (`!(q:int128) k. word_zx (word_subword q (k,32):int32):int64 =
                  iword(&(val(word_subword q (k,32):int32)))`,
  REWRITE_TAC[word_zx; WORD_IWORD]);;

let HINV_LOW60_RULES =
  [HINV_LDR_ZX; HINV_WORD_MADD; HINV_WORD_MUL0; HINV_IWORD_SHL];;

let HINV_MOVW_WORD = prove
 (`!n. n < 2 EXP 32 ==> word_zx (word_zx (word n:int64):int32):int64 = word n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 2 EXP 32 ==> n < 2 EXP 64`]);;

(* ------------------------------------------------------------------------- *)
(* The hand-over between batches: the scaled matrix equations, the new       *)
(* packed f and g words, and the low parts fl and gl.                        *)
(* ------------------------------------------------------------------------- *)

let HINV_REM30_ODD = prove
 (`!f. f rem &2 = &1 ==> (f rem &2 pow 30) rem &2 = &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:int`; `&2:int`; `30`; `1`] INT_REM_REM_POW_MIN) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[INT_POW_1]);;

(* ------------------------------------------------------------------------- *)
(* With the matrix scaled by 2^(30 - nb), both the full values and the       *)
(* residues are divided by exactly 2^30.                                     *)
(* ------------------------------------------------------------------------- *)

let HINV_SCALED_MAT = prove
 (`!nb d f g.
     nb <= 30 /\ f rem &2 = &1
     ==> (&2 pow (30 - nb) * divstep_mat nb (d,f,g)$1$1) * f +
         (&2 pow (30 - nb) * divstep_mat nb (d,f,g)$1$2) * g =
         &2 pow 30 * divstep_f nb (d,f,g) /\
         (&2 pow (30 - nb) * divstep_mat nb (d,f,g)$2$1) * f +
         (&2 pow (30 - nb) * divstep_mat nb (d,f,g)$2$2) * g =
         &2 pow 30 * divstep_g nb (d,f,g) /\
         (&2 pow (30 - nb) * divstep_mat nb (d,f,g)$1$1) * f rem &2 pow 30 +
         (&2 pow (30 - nb) * divstep_mat nb (d,f,g)$1$2) * g rem &2 pow 30 =
         &2 pow 30 * divstep_f nb (d,f rem &2 pow 30,g rem &2 pow 30) /\
         (&2 pow (30 - nb) * divstep_mat nb (d,f,g)$2$1) * f rem &2 pow 30 +
         (&2 pow (30 - nb) * divstep_mat nb (d,f,g)$2$2) * g rem &2 pow 30 =
         &2 pow 30 * divstep_g nb (d,f rem &2 pow 30,g rem &2 pow 30)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HINV_REM30_ODD) THEN
  MP_TAC(SPECL [`d:int`; `f:int`; `g:int`; `nb:num`] DIVSTEP_MAT) THEN
  MP_TAC(SPECL [`d:int`; `f rem &2 pow 30`; `g rem &2 pow 30`; `nb:num`]
    DIVSTEP_MAT) THEN
  ASM_SIMP_TAC[DIVSTEP_MAT_MOD] THEN
  SIMP_TAC[CART_EQ; FORALL_2; VECTOR_2; imat_vmul; DIMINDEX_2; LAMBDA_BETA;
           ISUM_2] THEN
  SUBGOAL_THEN `(&2:int) pow 30 = &2 pow (30 - nb) * &2 pow nb`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `m = divstep_mat nb (d,f,g)` THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[INT_ARITH
   `(a * x) * f + (a * y) * g:int = a * (x * f + y * g)`] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The asr results in the hand-over: the scaled right column.                *)
(* ------------------------------------------------------------------------- *)

let HINV_HO_ASR = prove
 (`!nb d f g.
     nb <= 30 /\ f rem &2 = &1
     ==> word_ishr (word_add (iword(divstep_hw nb (d,f,g))) (word 1073741824))
                   31:int64 =
         iword(&2 pow (30 - nb) * divstep_mat nb (d,f,g)$1$2) /\
         word_ishr (word_add (iword(divstep_gw nb (d,f,g))) (word 2147483648))
                   32:int64 =
         iword(&2 pow (30 - nb) * divstep_mat nb (d,f,g)$2$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`nb:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_W_UNPACK) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[DIVSTEP_MAT_MOD] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
    (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC))) THEN
  MP_TAC(SPECL [`nb:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_FW_BOUNDS) THEN
  MP_TAC(SPECL [`nb:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_GW_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[WORD_IWORD; GSYM IWORD_INT_ADD] THEN
  REWRITE_TAC[INT_ARITH `&1073741824:int = &2 pow 30`;
              INT_ARITH `&2147483648:int = &2 pow 31`] THEN
  CONJ_TAC THEN MATCH_MP_TAC HINV_ISHR_IWORD THEN
  REWRITE_TAC[divstep_hw] THEN
  MP_TAC(SPECL [`divstep_fw nb (d,f,g)`; `&2:int`] INT_DIVISION) THEN
  ASM_INT_ARITH_TAC);;
let HINV_HO_CONG = prove
 (`!nb d f g finv gm.
     nb <= 30 /\ f rem &2 = &1 /\
     (f rem &2 pow 30 * &finv == &1) (mod (&2 pow 32)) /\
     (&gm == g div &2 pow 30 - g rem &2 pow 30 * &finv * f div &2 pow 30)
     (mod (&2 pow 30))
     ==> (&2 * divstep_hw nb (d,f,g) +
          (&2 pow (30 - nb) * divstep_mat nb (d,f,g)$1$2) * &gm ==
          divstep_f nb (d,f,g) - &1) (mod (&2 pow 30)) /\
         (divstep_gw nb (d,f,g) +
          (&2 pow (30 - nb) * divstep_mat nb (d,f,g)$2$2) * &gm ==
          divstep_g nb (d,f,g)) (mod (&2 pow 30))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f rem &2 pow 30 * &finv == &1) (mod (&2 pow 30))`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(f rem &2 pow 30 * &finv == &1) (mod (&2 pow 32))` THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(n:int) divides m ==> (a == b) (mod m) ==> (a == b) (mod n)`) THEN
    MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`nb:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_W_UNPACK) THEN
  MP_TAC(SPECL [`nb:num`; `d:int`; `f:int`; `g:int`] HINV_SCALED_MAT) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[DIVSTEP_MAT_MOD] THEN
  ABBREV_TAC `m = divstep_mat nb (d,f,g)` THEN
  ABBREV_TAC `e:int = &2 pow (30 - nb)` THEN
  ABBREV_TAC `fl = divstep_f nb (d,f rem &2 pow 30,g rem &2 pow 30)` THEN
  ABBREV_TAC `gl = divstep_g nb (d,f rem &2 pow 30,g rem &2 pow 30)` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:int`; `g:int`; `e * (m:int^2^2)$1$1`; `e * (m:int^2^2)$1$2`;
                `fl:int`; `&finv:int`; `&gm:int`] HINV_HANDOVER) THEN
  MP_TAC(SPECL [`f:int`; `g:int`; `e * (m:int^2^2)$2$1`; `e * (m:int^2^2)$2$2`;
                `gl:int`; `&finv:int`; `&gm:int`] HINV_HANDOVER) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_EQ_MUL_LCANCEL; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o filter (fun th ->
     let c = concl th in
     is_eq c && (can (find_term ((=) `fl:int`)) c ||
                 can (find_term ((=) `gl:int`)) c) &&
     can (find_term (fun t -> is_const t && fst(dest_const t) = "divstep_hw" ||
                              is_const t && fst(dest_const t) =
                                "divstep_gw")) c)) THEN
  SPEC_TAC(`divstep_f nb (d,f,g)`,`ff:int`) THEN
  SPEC_TAC(`divstep_g nb (d,f,g)`,`gg:int`) THEN
  SPEC_TAC(`divstep_hw nb (d,f,g)`,`h:int`) THEN
  SPEC_TAC(`divstep_gw nb (d,f,g)`,`w:int`) THEN
  SPEC_TAC(`(e:int) * (m:int^2^2)$2$2`,`r:int`) THEN
  SPEC_TAC(`(e:int) * (m:int^2^2)$2$1`,`q:int`) THEN
  SPEC_TAC(`(e:int) * (m:int^2^2)$1$2`,`v:int`) THEN
  SPEC_TAC(`(e:int) * (m:int^2^2)$1$1`,`u:int`) THEN
  SPEC_TAC(`f div &2 pow 30`,`f1:int`) THEN
  SPEC_TAC(`g div &2 pow 30`,`g1:int`) THEN
  REWRITE_TAC[INT_ARITH `(&2:int) pow 32 = &4 * &2 pow 30`] THEN
  SPEC_TAC(`(&2:int) pow 30`,`n:int`) THEN CONV_TAC INTEGER_RULE);;

let HINV_HO_REM_PRED = prove
 (`!x y. (x == y - &1) (mod (&2 pow 30)) /\ y rem &2 = &1
         ==> x rem &2 pow 30 = y rem &2 pow 30 - &1`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HINV_REM30_ODD) THEN
  TRANS_TAC EQ_TRANS `(y - &1) rem &2 pow 30` THEN
  ASM_REWRITE_TAC[INT_REM_EQ] THEN MATCH_MP_TAC INT_REM_UNIQ THEN
  EXISTS_TAC `y div &2 pow 30` THEN
  MP_TAC(SPECL [`y:int`; `(&2:int) pow 30`] INT_DIVISION) THEN
  REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_POW;
              INT_ABS_NUM] THEN
  SUBGOAL_THEN `~(y rem &2 pow 30 = &0)` MP_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `(y rem &2 pow 30) rem &2 = &1` THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    INT_ARITH_TAC]);;

(* (y - 1) div 2 = y div 2 for odd y, in the form needed for X4. *)
let HINV_HO_X4 = prove
 (`!x y. (x == y - &1) (mod (&2 pow 30)) /\ y rem &2 = &1
         ==> (x rem &2 pow 30) div &2 = (y rem &2 pow 30) div &2`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP HINV_REM30_ODD) THEN
  ASM_SIMP_TAC[HINV_HO_REM_PRED] THEN
  MATCH_MP_TAC INT_DIV_UNIQ THEN
  EXISTS_TAC `&0:int` THEN
  MP_TAC(SPECL [`y rem &2 pow 30`; `&2:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_POW_EQ_0] THEN CONV_TAC INT_REDUCE_CONV THEN
  INT_ARITH_TAC);;
let HINV_HO_STATE = prove
 (`!nb d f g finv gm.
     nb <= 30 /\ f rem &2 = &1 /\
     (f rem &2 pow 30 * &finv == &1) (mod (&2 pow 32)) /\
     (&gm == g div &2 pow 30 - g rem &2 pow 30 * &finv * f div &2 pow 30)
     (mod (&2 pow 30))
     ==> let dn = divstep_d nb (d,f,g)
         and fn = divstep_f nb (d,f,g)
         and gn = divstep_g nb (d,f,g)
         and V = &2 pow (30 - nb) * divstep_mat nb (d,f,g)$1$2
         and R = &2 pow (30 - nb) * divstep_mat nb (d,f,g)$2$2 in
         (divstep_hw nb (d,f,g) * &2 pow 1 + V * &gm) rem &2 pow 30 + &1 =
         fn rem &2 pow 30 /\
         ((divstep_hw nb (d,f,g) * &2 pow 1 + V * &gm) rem &2 pow 30) div &2 =
         divstep_hw 0 (dn,fn,gn) /\
         (divstep_gw nb (d,f,g) + R * &gm) rem &2 pow 30 = gn rem &2 pow 30 /\
         (divstep_gw nb (d,f,g) + R * &gm) rem &2 pow 30 + &2 pow 62 =
         divstep_gw 0 (dn,fn,gn) /\
         divstep_cw nb (d,f,g) = divstep_cw 0 (dn,fn,gn) /\
         (divstep_hw nb (d,f,g) * &2 pow 1 + &1) - V * &2 pow 32 =
         divstep_f nb (d,f rem &2 pow 30,g rem &2 pow 30) /\
         divstep_gw nb (d,f,g) - R * &2 pow 32 =
         divstep_g nb (d,f rem &2 pow 30,g rem &2 pow 30)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPECL [`nb:num`; `d:int`; `f:int`; `g:int`; `finv:num`; `gm:num`]
    HINV_HO_CONG) THEN
  MP_TAC(SPECL [`nb:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_W_UNPACK) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[DIVSTEP_MAT_MOD] THEN
  REWRITE_TAC[CONJUNCT1 DIVSTEP_HW; CONJUNCT1 DIVSTEP_GW;
              CONJUNCT1 DIVSTEP_CW; divstep_cw; divstep_dw] THEN
  ASM_SIMP_TAC[DIVSTEP_D_MOD] THEN
  SUBGOAL_THEN `divstep_f nb (d,f,g) rem &2 = &1` MP_TAC THENL
   [ASM_SIMP_TAC[DIVSTEP_F_ODD]; ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `(h:int) * &2 pow 1 = &2 * h`] THEN
  SPEC_TAC(`divstep_f nb (d,f,g)`,`fn:int`) THEN
  SPEC_TAC(`divstep_g nb (d,f,g)`,`gn:int`) THEN
  SPEC_TAC(`divstep_hw nb (d,f,g)`,`hw:int`) THEN
  SPEC_TAC(`divstep_gw nb (d,f,g)`,`gw:int`) THEN
  SPEC_TAC(`&2 pow (30 - nb) * divstep_mat nb (d,f,g)$1$2`,`v:int`) THEN
  SPEC_TAC(`&2 pow (30 - nb) * divstep_mat nb (d,f,g)$2$2`,`r:int`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THENL
   [MP_TAC(SPECL [`&2 * hw + v * &gm:int`; `fn:int`] HINV_HO_REM_PRED) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    MATCH_MP_TAC HINV_HO_X4 THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[INT_REM_EQ];
    AP_THM_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[INT_REM_EQ];
    ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC]);;

let hinv_newton_x4 f =
  let ws = `word_sub:int32->int32->int32`
  and wm = `word_mul:int32->int32->int32`
  and wa = `word_add:int32->int32->int32` and one = `word 1:int32` in
  let e x = mk_binop ws one (mk_binop wm f x) in
  let nx x = mk_binop wa x (mk_binop wm x (e x)) in
  nx(nx(nx(nx f)));;

(* The Newton result for f = y rem 2^30 as a 32-bit word, as left in X12     *)
(* by the code.                                                              *)
let HINV_NEWTON_X12 = prove
 (mk_forall(`y:int`,
   subst [hinv_newton_x4 `iword(y rem &1073741824):int32`,`x:int32`]
    `y rem &2 = &1
     ==> ?fi. word_zx (x:int32):int64 = word fi /\ fi < 2 EXP 32 /\
              (y rem &2 pow 30 * &fi == &1) (mod (&2 pow 32))`),
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `iword(y rem &1073741824):int32` HINV_NEWTON) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[BIT_LSB_IWORD; INT_ARITH `&1073741824:int = &2 pow 30`] THEN
    ASM_SIMP_TAC[HINV_REM30_ODD];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  W(fun (_,w) -> SPEC_TAC(rand(lhand(lhand w)),`x:int32`)) THEN
  GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o RAND_CONV)
    [GSYM(ISPEC `x:int32` IWORD_IVAL)] THEN
  REWRITE_TAC[GSYM IWORD_INT_MUL] THEN
  REWRITE_TAC[WORD_IWORD; IWORD_EQ; DIMINDEX_32] THEN
  DISCH_TAC THEN EXISTS_TAC `val(x:int32)` THEN
  REWRITE_TAC[word_zx; GSYM WORD_IWORD] THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPEC `x:int32` IVAL_VAL_CONG) THEN
  REWRITE_TAC[DIMINDEX_32] THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[INT_ARITH `&1073741824:int = &2 pow 30`] THEN
  SPEC_TAC(`(&2:int) pow 32`,`n:int`) THEN
  SPEC_TAC(`y rem (&2:int) pow 30`,`a:int`) THEN
  SPEC_TAC(`ival(x:int32)`,`b:int`) THEN
  SPEC_TAC(`&(val(x:int32)):int`,`c:int`) THEN
  CONV_TAC INTEGER_RULE);;
let HINV_GAMMA = prove
 (`!zf zg fn gn fi.
     (zf == fn) (mod (&2 pow 60)) /\ (zg == gn) (mod (&2 pow 60))
     ==> ?gm'. word_zx (word_sub (word_zx (word_ushr (iword zg:int64) 30):int32)
                  (word_mul
                   (word_mul (iword (gn rem &1073741824)) (iword (&fi)))
                            (word_zx
                             (word_ushr (iword zf:int64) 30):int32))):int64 =
               word gm' /\ gm' < 2 EXP 32 /\
               (&gm' ==
                gn div &2 pow 30 - gn rem &2 pow 30 * &fi * fn div &2 pow 30)
               (mod (&2 pow 30))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[HINV_USHR30_ZX] THEN
  REWRITE_TAC[GSYM IWORD_INT_MUL; GSYM IWORD_INT_SUB] THEN
  ABBREV_TAC `w:int32 = iword(zg div &2 pow 30 -
                              (gn rem &1073741824 * &fi) * zf div &2
                                pow 30)` THEN
  EXISTS_TAC `val(w:int32)` THEN
  REWRITE_TAC[word_zx] THEN
  MP_TAC(ISPEC `w:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPEC
         `zg div &2 pow 30 - (gn rem &1073741824 * &fi) * zf div &2 pow 30`
    (INST_TYPE [`:32`,`:N`] VAL_IWORD_CONG)) THEN
  ASM_REWRITE_TAC[DIMINDEX_32] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP HINV_DIV30_CONG) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP HINV_DIV30_CONG) THEN
  REWRITE_TAC[INT_ARITH `&1073741824:int = &2 pow 30`] THEN
  REWRITE_TAC[INT_ARITH `(&2:int) pow 32 = &4 * &2 pow 30`] THEN
  SPEC_TAC(`(&2:int) pow 30`,`n:int`) THEN
  SPEC_TAC(`&(val(w:int32)):int`,`x:int`) THEN
  SPEC_TAC(`gn rem n`,`r:int`) THEN
  SPEC_TAC(`zf div n`,`a:int`) THEN
  SPEC_TAC(`zg div n`,`b:int`) THEN
  SPEC_TAC(`fn div n`,`a':int`) THEN
  SPEC_TAC(`gn div n`,`b':int`) THEN
  CONV_TAC INTEGER_RULE);;
(* The first three limbs of the f and g rows give them modulo 2^90: for      *)
(* the list qs of the registers holding the rows (two limbs in each).        *)
let hinv_hv_cong90 =
  let memo = ref [] in
  let ip = `(+):int->int->int` and im = `( * ):int->int->int` in
  let pw k = mk_comb(mk_comb(`(pow):int->num->int`,`&2:int`),
                     mk_small_numeral k) in
  fun qs ->
  let h = length qs in
  let th =
    try assoc h !memo with Failure _ ->
    let vs = map (fun i -> mk_var("q"^string_of_int i,`:int128`)) (0--(h-1)) in
    let l = 2 * h in
    let limb r i =
      mk_comb(`ival:int32->int`,
        mk_comb(mk_comb(`word_subword:int128->num#num->int32`,el (i / 2) vs),
                mk_pair(mk_small_numeral(64 * (i mod 2) + 32 * r),`32`))) in
    let low r = mk_binop ip (limb r 0)
      (mk_binop ip (mk_binop im (pw 30) (limb r 1))
                   (mk_binop im (pw 60) (limb r 2))) in
    let rest r = end_itlist (mk_binop ip)
      (map (fun i -> if i = 3 then limb r 3
                     else mk_binop im (pw(30 * (i - 3))) (limb r i))
                       (3--(l-1))) in
    let hv r = list_mk_comb(`hinv_val`,
      [mk_small_numeral l; mk_list(vs,`:int128`); mk_small_numeral r]) in
    let cong r = subst [hv r,`x:int`; low r,`y:int`]
                   `(x:int == y) (mod (&2 pow 90))` in
    let th = prove(list_mk_forall(vs,mk_conj(cong 0,cong 1)),
      REPEAT GEN_TAC THEN CONV_TAC(ONCE_DEPTH_CONV HNEON_VALC) THEN
      REWRITE_TAC[int_congruent] THEN CONJ_TAC THENL
       [EXISTS_TAC (rest 0); EXISTS_TAC (rest 1)] THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC) in
    memo := (h,th) :: !memo; th in
  SPECL qs th;;

let HINV_LOW60_LIMBS = prove
 (`!u v fl y f g f0 f1 f2 g0 g1 g2.
     (f == f0 + &2 pow 30 * f1 + &2 pow 60 * f2) (mod (&2 pow 90)) /\
     (g == g0 + &2 pow 30 * g1 + &2 pow 60 * g2) (mod (&2 pow 90)) /\
     &0 <= f0 /\ f0 < &2 pow 30 /\ &0 <= g0 /\ g0 < &2 pow 30 /\
     u * f rem &2 pow 30 + v * g rem &2 pow 30 = &2 pow 30 * fl /\
     u * f + v * g = &2 pow 30 * y
     ==> (((fl + u * f1) + v * g1) + (u * f2 + v * g2) * &1073741824 == y)
         (mod (&2 pow 60))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `kf:int`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `kg:int`) STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `f rem &2 pow 30 = f0 /\ g rem &2 pow 30 = g0`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_REM_UNIQ THENL
     [EXISTS_TAC `f1 + &2 pow 30 * f2 + &2 pow 60 * kf:int`;
      EXISTS_TAC `g1 + &2 pow 30 * g2 + &2 pow 60 * kg:int`] THEN
    REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`u:int`; `v:int`; `f0:int`; `f1:int`; `f2:int`; `kf:int`;
                `g0:int`; `g1:int`; `g2:int`; `kg:int`; `fl:int`; `y:int`]
    HINV_LOW60) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let c = concl th in is_eq c && (lhand(lhand c) = `f:int` ||
                                      lhand(lhand c) = `g:int`)))) THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[int_congruent] THEN
    DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN EXISTS_TAC `--k:int` THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The packed divstep tactic for the one-marker packing: steps the nine      *)
(* instructions of divstep number n (1-based within the batch) starting at   *)
(* instruction c, from a state where X1, X4, X5 hold divstep_cw, divstep_hw, *)
(* divstep_gw (n - 1) (d,f,g), and replaces them by the values for n. The    *)
(* triple (d,f,g) is given as terms; the assumptions must include d odd, f   *)
(* odd and a bound abs(d) < 2^62 for it.                                     *)
(* ------------------------------------------------------------------------- *)

let HINV_PACKED_DIVSTEP_GEN_TAC execth (dv,fv,gv) n c =
  let s' = c + 8 in
  let k = mk_small_numeral(n-1) in
  let dfg = mk_pair(dv,mk_pair(fv,gv)) in
  let tm_c = subst [k,`k:num`; dfg,`t:int#int#int`] `divstep_cw k t`
  and tm_g = subst [k,`k:num`; dfg,`t:int#int#int`] `divstep_gw k t` in
  ARM_STEPS_TAC execth (c--s') THEN
  SUBGOAL_THEN
   (subst [k,`n:num`; dfg,`t:int#int#int`;
           mk_var("s"^string_of_int s',`:armstate`),`s:armstate`]
     `read X1 s = iword(divstep_cw (SUC n) t) /\
      read X4 s = iword(divstep_hw (SUC n) t) /\
      read X5 s = iword(divstep_gw (SUC n) t)`)
  MP_TAC THENL
   [ASM_SIMP_TAC(ARITH::DIVSTEP_GW_H::
                 map CONJUNCT2 [DIVSTEP_CW; DIVSTEP_HW]) THEN
    REWRITE_TAC[WORD_SUB_0; INT_SUB_RZERO; WORD_AND_1_IWORD] THEN
    REWRITE_TAC[COND_ID; NOT_CLAUSES] THEN
    REWRITE_TAC[TAUT `(if p then x else T) <=> p ==> x`] THEN
    MP_TAC(SPECL [k; dv; fv; gv] DIVSTEP_CW_BOUND) THEN
    MP_TAC(SPECL [k; dv; fv; gv] DIVSTEP_GW_BOUNDS) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN
     (subst [tm_c,`c:int`; tm_g,`y:int`]
       `ival(iword c:int64) = c /\
        word_ishr (iword c:int64) 63 = iword(if c < &0 then -- &1 else &0) /\
        word_ishr (iword y:int64) 1 = iword(y div &2)`)
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN
      FIRST (map MATCH_MP_TAC
        [IVAL_IWORD_64; WORD_ISHR_63_IWORD; WORD_ISHR_1_IWORD]) THEN
      ASM_INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[WORD_XOR_SIGNMASK_IWORD] THEN
    ASM_CASES_TAC (subst [tm_g,`y:int`] `y rem &2 = &1`) THEN
    ASM_CASES_TAC (subst [tm_c,`c:int`] `c:int < &0`) THEN
    ASM_REWRITE_TAC[INT_ARITH `x:int >= &0 <=> ~(x < &0)`] THEN
    REWRITE_TAC[IWORD_INT_ADD; IWORD_INT_SUB; IWORD_INT_NEG;
                GSYM WORD_IWORD; WORD_SUB_0];
    FIRST_X_ASSUM(K ALL_TAC o
     check (can (term_match [] `read X5 s = x`) o concl)) THEN
    FIRST_X_ASSUM(K ALL_TAC o
     check (can (term_match [] `read X4 s = x`) o concl)) THEN
    FIRST_X_ASSUM(K ALL_TAC o
     check (can (term_match [] `read X1 s = x`) o concl)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUC_CONV)) THEN
    STRIP_TAC];;

let HINV_PACKED_DIVSTEP_TAC execth n c =
  HINV_PACKED_DIVSTEP_GEN_TAC execth (`d:int`,`f:int`,`g:int`) n c;;

(* ------------------------------------------------------------------------- *)
(* Abbreviation in the goal and in all the assumptions.                      *)
(* ------------------------------------------------------------------------- *)

let HINV_ABBREV_TAC tm =
  let v,t = dest_eq tm in
  ABBREV_TAC tm THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = mk_eq(t,v) then
      RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
    else failwith "HINV_ABBREV_TAC");;

(* ------------------------------------------------------------------------- *)
(* Stepping a range of body positions by class: 'S' a packed divstep, 'N'    *)
(* a NEON instruction, 'G' a GPR one; hooks are tactics run after the step   *)
(* that ends at the given position.                                          *)
(* ------------------------------------------------------------------------- *)

let hinv_divstep_index cls c =
  let n = ref 0 in
  for i = 1 to c do if String.get cls i = 'S' then incr n done; !n;;

let HINV_STEPS_TAC execth cls dfg hooks a b =
  let hook c = try [assoc c hooks] with Failure _ -> [] in
  let rec tacs c =
    if c > b then [] else
    match String.get cls c with
      'S' ->
        (HINV_PACKED_DIVSTEP_GEN_TAC execth dfg (hinv_divstep_index cls c) c ::
              hook (c + 8)) @ tacs (c + 9)
    | 'N' -> (HNEON_STEP_TAC execth c :: hook c) @ tacs (c + 1)
    | 'G' -> (ARM_STEPS_TAC execth [c] :: hook c) @ tacs (c + 1)
    | _ -> failwith "HINV_STEPS_TAC" in
  EVERY (tacs a);;

(* ------------------------------------------------------------------------- *)
(* Tactics on the GPR values in the assumptions, and the classification of   *)
(* the instructions in a range of the code.                                  *)
(* ------------------------------------------------------------------------- *)

(* Apply a rule to the assumptions giving GPR (X0..X30) values. *)
let hinv_is_gpr_read th =
  let c = concl th in
  is_eq c &&
  (match lhs c with
     Comb(Comb(Const("read",_),Const(r,_)),Var(_,_)) ->
       String.length r >= 2 && String.sub r 0 1 = "X" &&
       can int_of_string (String.sub r 1 (String.length r - 1))
   | _ -> false);;

let HINV_GPR_RULE_TAC rule =
  RULE_ASSUM_TAC (fun th -> if hinv_is_gpr_read th then rule th else th);;

(* Stage 1 of the GPR normalization: everything into iword form, keeping     *)
(* the masks, then the bit-field operations.                                 *)
let HINV_GPR_NORM_TAC extra =
  HINV_GPR_RULE_TAC (REWRITE_RULE extra) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_IWORD_SHL; HINV_WORD_MADD]) THEN
  HINV_GPR_RULE_TAC
    (REWRITE_RULE[HINV_MUL_WORD; HINV_ADD_WORD; HINV_SUB_WORD]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE
   [GSYM IWORD_INT_ADD; GSYM IWORD_INT_SUB; GSYM IWORD_INT_MUL]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_UBFX_1_29; HINV_AND_M30_64]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE[HINV_ORR_2E62]);;

(* The decoded instruction at core offset a, as a term. *)
let hinv_ins execth a =
  match (snd execth).(a) with
    Some th -> rand(rand(concl(SPEC_ALL th)))
  | None -> failwith "hinv_ins";;

(* Classify the instructions from core offset a to b (exclusive): for each   *)
(* position c = 1..n (instruction at a + 4 * (c - 1)), 'S' if it starts a    *)
(* divstep (the instruction at tstoff, a tst x5,#1), 's' inside a divstep,   *)
(* 'N' a NEON instruction and 'G' any other (GPR) instruction.               *)
let hinv_tables execth tstoff a b =
  let qty = `:(armstate,int128)component` in
  let n = (b - a) / 4 in
  let ins c = hinv_ins execth (a + 4 * (c - 1)) in
  let tstpat = hinv_ins execth tstoff in
  let is_step_start c = (ins c = tstpat) in
  let isneon c = can (find_term (fun t -> type_of t = qty)) (ins c) in
  let cls = Bytes.make (n + 1) ' ' in
  let c = ref 1 in
  while !c <= n do
    if is_step_start !c then
      (for j = 0 to 8 do Bytes.set cls (!c + j)
       (if j = 0 then 'S' else 's') done;
       c := !c + 9)
    else
      (Bytes.set cls (!c) (if isneon !c then 'N' else 'G'); c := !c + 1)
  done;
  n,Bytes.to_string cls;;

(* Apply a rule to the assumption giving the value of one GPR (e.g. "X22"). *)
let HINV_XREG_RULE_TAC r rule =
  RULE_ASSUM_TAC (fun th ->
    if hinv_is_gpr_read th &&
       (match lhs(concl th) with
          Comb(Comb(_,Const(r',_)),_) -> r' = r | _ -> false)
    then rule th else th);;

(* ------------------------------------------------------------------------- *)
(* The NEON update of f, g, u and v by a matrix of single 30-bit digits      *)
(* (the scaled matrix of a batch of at most 30 divsteps), with exact         *)
(* division by 2^30.                                                         *)
(* ------------------------------------------------------------------------- *)

let HINV_SPLIT30 = prove
 (`!a v y:int.
      &0 <= a /\ a < &2 pow 30 /\ a + &2 pow 30 * v = &2 pow 30 * y
      ==> a = &0 /\ v = y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `v:int = y` SUBST_ALL_TAC THENL
   [ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The carry chain c_0 = x_0, c_i = x_i + c_(i-1) div 2^30 (i = 1..l) when   *)
(* the sum of the x_i * 2^(30 * i) is 2^30 * y: the result limbs are         *)
(* c_(j+1) rem 2^30 for j < l and c_l div 2^30 for j = l.                    *)
(* ------------------------------------------------------------------------- *)

let hinv_chain_lemma =
  let memo = ref [] in
  let ip = `(+):int->int->int` and im = `( * ):int->int->int`
  and idv = `(div):int->int->int` and irm = `(rem):int->int->int`
  and ile = `(<=):int->int->bool` and ilt = `(<):int->int->bool` in
  fun l ->
  try assoc l !memo with Failure _ ->
  let xv i = mk_var("x"^string_of_int i,`:int`)
  and cv i = mk_var("c"^string_of_int i,`:int`) in
  let fv = mk_var("y",`:int`) in
  let pw k =
    mk_comb(mk_comb(`(pow):int->num->int`,`&2:int`),mk_small_numeral k) in
  let p30 = pw 30 in
  let chain = mk_eq(cv 0,xv 0) ::
    map (fun i -> mk_eq(cv i,mk_binop ip (xv i) (mk_binop idv (cv(i-1)) p30)))
        (1--l) in
  let xsum = end_itlist (mk_binop ip)
    (map (fun i -> if i = 0 then xv 0 else mk_binop im (pw(30*i)) (xv i))
         (0--l)) in
  let hyp = list_mk_conj
    (chain @ [mk_eq(xsum,mk_binop im p30 fv);
              mk_binop ile (mk_comb(`abs:int->int`,fv)) (pw(30*(l+1)))]) in
  let rem i = mk_binop irm (cv i) p30 in
  let top = mk_binop idv (cv l) p30 in
  let vsum = end_itlist (mk_binop ip)
    (map (fun i -> if i = 1 then rem 1 else mk_binop im (pw(30*(i-1))) (rem i))
         (1--l) @ [mk_binop im (pw(30*l)) top]) in
  let cncl = list_mk_conj
    [mk_eq(rem 0,`&0:int`); mk_eq(vsum,fv);
     mk_binop ile `--(&2 pow 31):int` top; mk_binop ilt top (pw 31)] in
  let goal = list_mk_forall(map xv (0--l) @ map cv (0--l) @ [fv],
                            mk_imp(hyp,cncl)) in
  let xl = mk_abs(`i:num`,mk_comb(mk_comb(`EL:num->(int)list->int`,`i:num`),
                    mk_list(map xv (0--l),`:int`)))
  and cl = mk_abs(`i:num`,mk_comb(mk_comb(`EL:num->(int)list->int`,`i:num`),
                    mk_list(map cv (0--l),`:int`))) in
  let th = prove(goal,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      let chs,others = chop_list (l+1) (CONJUNCTS th) in
      MP_TAC(SPECL [mk_small_numeral l; xl; cl] HINV_CARRY) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[GSYM IN_NUMSEG] THEN
        CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN
        REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
        CONV_TAC(DEPTH_CONV(BETA_CONV ORELSEC NUM_RED_CONV)) THEN
        CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC chs;
        MAP_EVERY ASSUME_TAC others]) THEN
    CONV_TAC(DEPTH_CONV EXPAND_ISUM_CONV) THEN
    CONV_TAC(DEPTH_CONV(BETA_CONV ORELSEC NUM_RED_CONV)) THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN DISCH_TAC THEN
    MP_TAC(SPECL [rem 0; vsum; fv] HINV_SPLIT30) THEN
    MAP_EVERY (fun i -> MP_TAC(SPECL [cv i; p30] INT_DIVISION)) (0--l) THEN
    REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_POW;
                INT_ABS_NUM] THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN STRIP_TAC) THEN
    RULE_ASSUM_TAC(CONV_RULE INT_REDUCE_CONV) THEN CONV_TAC INT_REDUCE_CONV THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC) in
  memo := (l,th) :: !memo; th;;

let hinv_limbhyp l ov cv j =
  if j < l then
    subst [ov j,`z:int`; cv(j+1),`c:int`]
     `(z == c rem &2 pow 30) (mod &0) /\ &0 <= z /\ z <= &1073741823`
  else
    subst [ov j,`z:int`; cv l,`c:int`]
     `(z == c div &2 pow 30) (mod &4294967296) /\
      --(&2147483648) <= z /\ z <= &2147483647`;;

let hinv_row_lemma =
  let memo = ref [] in
  let ip = `(+):int->int->int` and im = `( * ):int->int->int`
  and idv = `(div):int->int->int` in
  fun l ->
  try assoc l !memo with Failure _ ->
  let xv i = mk_var("x"^string_of_int i,`:int`)
  and cv i = mk_var("c"^string_of_int i,`:int`)
  and ov i = mk_var("o"^string_of_int i,`:int`) in
  let yv = `y:int` in
  let pw k =
    mk_comb(mk_comb(`(pow):int->num->int`,`&2:int`),mk_small_numeral k) in
  let p30 = pw 30 in
  let chain = mk_eq(cv 0,xv 0) ::
    map (fun i -> mk_eq(cv i,mk_binop ip (xv i) (mk_binop idv (cv(i-1)) p30)))
        (1--l) in
  let xsum = end_itlist (mk_binop ip)
    (map (fun i -> if i = 0 then xv 0 else mk_binop im (pw(30*i)) (xv i))
         (0--l)) in
  let hyp = list_mk_conj
    (chain @ [mk_eq(xsum,mk_binop im p30 yv);
              mk_binop `(<=):int->int->bool` (mk_comb(`abs:int->int`,yv))
                (pw(30*(l+1)))] @
     map (hinv_limbhyp l ov cv) (0--l)) in
  let osum = end_itlist (mk_binop ip)
    (map (fun i -> mk_binop im (ov i) (pw(30*i))) (0--l)) in
  let goal = list_mk_forall(map xv (0--l) @ map cv (0--l) @ [yv] @
                            map ov (0--l),
                            mk_imp(hyp,mk_eq(osum,yv))) in
  let th = prove(goal,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      let chs,rest = chop_list (l+3) ths in
      MP_TAC(MP (SPECL (map xv (0--l) @ map cv (0--l) @ [yv])
                       (hinv_chain_lemma l))
                (end_itlist CONJ chs)) THEN
      MAP_EVERY ASSUME_TAC rest) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_CONG_MOD_0]) THEN
    SUBGOAL_THEN
      (subst [ov l,`z:int`; cv l,`c:int`] `z:int = c div &2 pow 30`)
    SUBST1_TAC THENL
     [MATCH_MP_TAC HINV_CONG32_EQ THEN ASM_REWRITE_TAC[] THEN
      ASM_INT_ARITH_TAC;
      ASM_REWRITE_TAC[]] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC) in
  memo := (l,th) :: !memo; th;;

let hinv_mrow_lemma =
  let memo = ref [] in
  let ip = `(+):int->int->int` and im = `( * ):int->int->int`
  and idv = `(div):int->int->int` and irm = `(rem):int->int->int` in
  fun l ->
  try assoc l !memo with Failure _ ->
  let xv i = mk_var("x"^string_of_int i,`:int`)
  and cv i = mk_var("c"^string_of_int i,`:int`)
  and ov i = mk_var("o"^string_of_int i,`:int`) in
  let pw k =
    mk_comb(mk_comb(`(pow):int->num->int`,`&2:int`),mk_small_numeral k) in
  let p30 = pw 30 in
  let chain = mk_eq(cv 0,xv 0) ::
    map (fun i -> mk_eq(cv i,mk_binop ip (xv i) (mk_binop idv (cv(i-1)) p30)))
        (1--l) in
  let xsum = end_itlist (mk_binop ip)
    (map (fun i -> if i = 0 then xv 0 else mk_binop im (pw(30*i)) (xv i))
         (0--l)) in
  let rem i = mk_binop irm (cv i) p30 in
  let vsum = end_itlist (mk_binop ip)
    (map (fun i -> if i = 1 then rem 1 else mk_binop im (pw(30*(i-1))) (rem i))
         (1--l) @ [mk_binop im (pw(30*l)) (mk_binop idv (cv l) p30)]) in
  let hyp = list_mk_conj
    (chain @ [mk_eq(rem 0,`&0:int`);
              mk_binop `(<=):int->int->bool` (mk_comb(`abs:int->int`,xsum))
                (mk_binop im p30 (pw(30*(l+1))))] @
     map (hinv_limbhyp l ov cv) (0--l)) in
  let osum = end_itlist (mk_binop ip)
    (map (fun i -> mk_binop im (ov i) (pw(30*i))) (0--l)) in
  let goal = list_mk_forall(map xv (0--l) @ map cv (0--l) @ map ov (0--l),
                            mk_imp(hyp,mk_eq(xsum,mk_binop im p30 osum))) in
  let xl = mk_abs(`i:num`,mk_comb(mk_comb(`EL:num->(int)list->int`,`i:num`),
                    mk_list(map xv (0--l),`:int`)))
  and cl = mk_abs(`i:num`,mk_comb(mk_comb(`EL:num->(int)list->int`,`i:num`),
                    mk_list(map cv (0--l),`:int`))) in
  let rec peel k th =
    if k = 0 then [th] else CONJUNCT1 th :: peel (k-1) (CONJUNCT2 th) in
  let eqtm = mk_eq(xsum,mk_binop im p30 vsum)
  and abstm =
    mk_binop `(<=):int->int->bool` (mk_comb(`abs:int->int`,vsum))
      (pw(30*(l+1))) in
  let th = prove(goal,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      let ths = peel (2 * l + 3) th in
      let chs,rest = chop_list (l+1) ths in
      let r0,rest' = chop_list 1 rest in
      let ab = hd rest' and lfs = tl rest' in
      MP_TAC(SPECL [mk_small_numeral l; xl; cl] HINV_CARRY) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[GSYM IN_NUMSEG] THEN
        CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN
        REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
        CONV_TAC(DEPTH_CONV(BETA_CONV ORELSEC NUM_RED_CONV)) THEN
        CONV_TAC(DEPTH_CONV EL_CONV) THEN REWRITE_TAC chs;
        ALL_TAC] THEN
      CONV_TAC(LAND_CONV(DEPTH_CONV EXPAND_ISUM_CONV)) THEN
      CONV_TAC(LAND_CONV(DEPTH_CONV(BETA_CONV ORELSEC NUM_RED_CONV))) THEN
      CONV_TAC(LAND_CONV(DEPTH_CONV EL_CONV)) THEN
      REWRITE_TAC r0 THEN DISCH_TAC THEN
      SUBGOAL_THEN eqtm ASSUME_TAC THENL
       [POP_ASSUM MP_TAC THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN abstm ASSUME_TAC THENL
       [MP_TAC ab THEN MP_TAC(ASSUME eqtm) THEN
        CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(MP (SPECL (map xv (0--l) @ map cv (0--l) @ [vsum] @
                        map ov (0--l))
                       (hinv_row_lemma l))
                (end_itlist CONJ
                   (chs @ [ASSUME eqtm; ASSUME abstm] @ lfs))) THEN
      DISCH_THEN SUBST1_TAC THEN ACCEPT_TAC(ASSUME eqtm))) in
  memo := (l,th) :: !memo; th;;

(* ------------------------------------------------------------------------- *)
(* Facts for the Montgomery rows and the f/g rows.                           *)
(* ------------------------------------------------------------------------- *)

let HINV_MONT_ABS = prove
 (`!x a b u v e B p k.
     x = (a * u + b * v) + e rem &2 pow 30 * p /\
     abs a + abs b <= &2 pow 30 /\ abs u <= B /\ abs v <= B /\
     &0 <= p /\ B + p <= &2 pow k
     ==> abs x <= &2 pow 30 * &2 pow k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  MP_TAC(SPECL [`e:int`; `(&2:int) pow 30`] INT_DIVISION) THEN
  REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_POW;
              INT_ABS_NUM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `abs(a * u + b * v:int) <= &2 pow 30 * B` ASSUME_TAC THENL
   [TRANS_TAC INT_LE_TRANS `abs(a:int) * abs u + abs b * abs v` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_ABS_MUL; INT_ABS_TRIANGLE]; ALL_TAC] THEN
    TRANS_TAC INT_LE_TRANS `(abs(a:int) + abs b) * B` THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_ADD_RDISTRIB] THEN MATCH_MP_TAC INT_LE_ADD2 THEN
      CONJ_TAC THEN MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_ABS_POS];
      MATCH_MP_TAC INT_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `m = e rem &2 pow 30` THEN
  SUBGOAL_THEN `&0 <= (m:int) * p /\ m * p <= &2 pow 30 * p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN ASM_INT_ARITH_TAC;
      MATCH_MP_TAC INT_LE_RMUL THEN ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow 30 * (B + p:int) <= &2 pow 30 * &2 pow k` MP_TAC THENL
   [MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_POS; INT_POW_LE];
    ALL_TAC] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let HINV_MONT_EXISTS = prove
 (`!x y t e p.
     x = &2 pow 30 * y /\ x = t + e rem &2 pow 30 * p
     ==> ?mu. &0 <= mu /\ mu < &2 pow 30 /\ &2 pow 30 * y = t + mu * p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `e rem &2 pow 30` THEN
  MP_TAC(SPECL [`e:int`; `(&2:int) pow 30`] INT_DIVISION) THEN
  REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_POW;
              INT_ABS_NUM] THEN
  REPEAT STRIP_TAC THEN TRY(ASM_INT_ARITH_TAC) THEN ASM_MESON_TAC[]);;

let HINV_ABS_ROW = prove
 (`!a b f g y:int k.
     (a:int) * f + b * g = &2 pow 30 * y /\ abs a + abs b <= &2 pow 30 /\
     abs f <= &2 pow k /\ abs g <= &2 pow k
     ==> abs y <= &2 pow k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(&2 pow 30 * y:int) <= &2 pow 30 * &2 pow k` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    TRANS_TAC INT_LE_TRANS `abs(a:int) * abs f + abs b * abs g` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_ABS_MUL; INT_ABS_TRIANGLE]; ALL_TAC] THEN
    TRANS_TAC INT_LE_TRANS `(abs(a:int) + abs b) * &2 pow k` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[INT_ADD_RDISTRIB] THEN MATCH_MP_TAC INT_LE_ADD2 THEN
      CONJ_TAC THEN MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_ABS_POS];
      MATCH_MP_TAC INT_LE_RMUL THEN ASM_SIMP_TAC[INT_POW_LE; INT_POS]];
    REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM] THEN
    SIMP_TAC[INT_LE_LMUL_EQ; INT_LT_POW2]]);;

(* ------------------------------------------------------------------------- *)
(* The row rules. The matrix entries are int32 atoms (a,b) = (u,v) for row   *)
(* 0 and (q,r) for row 1, and there are l limbs (columns 0 to l - 1).        *)
(* ------------------------------------------------------------------------- *)

let hinv_ival32 t = mk_comb(`ival:int32->int`,t);;

(* The column sum is ival a * F + ival b * G for the input rows F and G;     *)
(* semhyp is ival a * F + ival b * G = 2^30 * y with F, G as hinv_vals.      *)
let HNEON_ROWSUM_RULE xsum a b fexp gexp semhyp =
  let rhs = subst [hinv_ival32 a,`a:int`; hinv_ival32 b,`b:int`;
                   rand(concl fexp),`f:int`; rand(concl gexp),`g:int`]
     `a * f + b * (g:int)` in
  let th1 = INT_RING (mk_eq(xsum,rhs)) in
  let th2 = CONV_RULE(RAND_CONV(REWRITE_CONV[GSYM fexp; GSYM gexp])) th1 in
  TRANS th2 semhyp;;

let HNEON_ROW_RULE lc cbs sumth absth =
  let chain = hneon_chain_terms lc (hneon_cb_value (last cbs)) in
  let xs = map fst chain and cs = map snd chain in
  let y = rand(rand(concl sumth)) in
  let os = map (fun th -> lhand(rator(lhand(concl th)))) cbs in
  let hr = SPECL (xs @ cs @ [y] @ os) (hinv_row_lemma lc) in
  MP hr (end_itlist CONJ (map REFL cs @ [sumth; absth] @ cbs));;

(* The Montgomery column sum: (ival a * U + ival b * V) + m * p.             *)
let HNEON_MONT_RING_RULE xsum a b uexp vexp m p =
  let rhs = subst [hinv_ival32 a,`a:int`; hinv_ival32 b,`b:int`;
                   rand(concl uexp),`u:int`; rand(concl vexp),`v:int`;
                   m,`m:int`; p,`p:int`]
     `(a * u + b * v) + m * (p:int)` in
  let th1 = INT_RING (mk_eq(xsum,rhs)) in
  CONV_RULE(RAND_CONV(REWRITE_CONV[GSYM uexp; GSYM vexp])) th1;;

let HNEON_MROW_RULE lc cbs xs cs c0th absth =
  let os = map (fun th -> lhand(rator(lhand(concl th)))) cbs in
  let hr = SPECL (xs @ cs @ os) (hinv_mrow_lemma lc) in
  MP hr (end_itlist CONJ (map REFL cs @ [c0th; absth] @ cbs));;

let hneon_mat_lfn0 l qss ms =
  let lfn = ref undefined in
  List.iter (fun qs -> List.iter (fun (tm,top) ->
      let th = if top then HCB_BOUNDS_RULE(ISPEC tm CONGBOUND_ATOM)
               else hcb_atom_split `:32` tm `&0:int` `&1073741823:int` in
      lfn := (tm |-> th) !lfn) (hneon_inlimbs l qs)) qss;
  List.iter (fun m ->
     lfn := (m |-> hcb_atom_split `:32` m `--(&1073741824):int`
                                   `&1073741824:int`) !lfn) ms;
  !lfn;;

(* The multiplier of p in a Montgomery row and the vanishing of its column   *)
(* 0. When p == -1 (mod 2^30) column 0 is t - t rem 2^30 and the multiplier  *)
(* is t rem 2^30; otherwise p == -c (mod 2^30) for a small c and, with       *)
(* k = 1 / c mod 2^30, column 0 is t - ((t rem 2^30 * k) rem 2^30) * c and   *)
(* the multiplier is (t rem 2^30 * k) rem 2^30. kopt is None or Some of the  *)
(* theorem (c * k == 1) (mod 2^30).                                          *)
let HINV_KMONT_C0 = prove
 (`!a k c:int.
     (c * k == &1) (mod (&2 pow 30))
     ==> (a - ((a rem &2 pow 30 * k) rem &2 pow 30) * c) rem &2 pow 30 = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INT_REM_EQ_0] THEN
  MP_TAC(SPECL [`a rem &2 pow 30 * k:int`; `(&2:int) pow 30`]
               INT_REM_MOD_SELF) THEN
  MP_TAC(SPECL [`a:int`; `(&2:int) pow 30`] INT_REM_MOD_SELF) THEN
  SPEC_TAC(`(a rem &2 pow 30 * k) rem &2 pow 30`,`w:int`) THEN
  SPEC_TAC(`a rem &2 pow 30`,`r:int`) THEN
  SPEC_TAC(`(&2:int) pow 30`,`n:int`) THEN
  CONV_TAC INTEGER_RULE);;

let hinv_kcong (c,k) =
  let ic n = mk_comb(`(&):num->int`,mk_small_numeral n) in
  prove(subst [ic c,`c:int`; ic k,`k:int`]
         `(c * k:int == &1) (mod (&2 pow 30))`,
        REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REDUCE_CONV);;

let hinv_mont_c0 kopt x0 =
  match kopt with
    None -> rand x0, SPEC (lhand x0) HINV_MONT_C0
  | Some kth ->
      let m = lhand(rand x0) and c = rand(rand x0) in
      let k = rand(lhand m) in
      m, MP (SPECL [lhand x0; k; c] HINV_KMONT_C0) kth;;

(* The results for the state s: the norm and value of the new f and g, and   *)
(* the norm and Montgomery equations of the new u and v. The assumptions     *)
(* must include the bounds on the matrix atoms (see HNEON_MAT_PREP_TAC), the *)
(* row equations ival a * f + ival b * g = 2^30 * y, abs y <= 2^(30 l), the  *)
(* bounds abs u <= B, abs v <= B and B + p <= 2^(30 l).                      *)
let hneon_results kopt l fgregs uvregs fgq uvq (ma0,mb0,ma1,mb1) (y0,y1)
  bv pnum s asl =
  let lc = l - 1 in
  let defs = hneon_defs asl in
  let lfn = HCB_LOCAL (hneon_mat_lfn0 l [fgq; uvq] [ma0;mb0;ma1;mb1]) defs in
  let qv n = rand(concl(hneon_find_read s n asl)) in
  let elems t = match t with
     Comb(Comb(_,Comb(Comb(_,e3),e2)),Comb(Comb(_,e1),e0)) -> [e0;e1;e2;e3]
   | _ -> failwith "hneon_results: elems" in
  let rowouts regs row =
    List.concat
      (map (fun q -> let es = elems (qv q) in
            [el row es; el (2+row) es]) regs) in
  let canon regs = mk_list(map qv regs,`:int128`) in
  let fgc = canon fgregs and uvc = canon uvregs in
  let xsum_of xs = isum_terms (map (fun i -> let x = el i xs in
       if i = 0 then x else mk_binop `( * ):int->int->int` (ipw (30*i))
         x) (0--lc)) in
  let fexp = HINV_VAL_CONV (hneon_val l fgq 0)
  and gexp = HINV_VAL_CONV (hneon_val l fgq 1) in
  let uexp = HINV_VAL_CONV (hneon_val l uvq 0)
  and vexp = HINV_VAL_CONV (hneon_val l uvq 1) in
  let ile = `(<=):int->int->bool` and iabs = `abs:int->int` in
  let fgrow r ma mb y =
    let cbs = map (apply lfn) (rowouts fgregs r) in
    let chain = hneon_chain_terms lc (hneon_cb_value (last cbs)) in
    let xs = map fst chain in
    let sem = ASSUME(subst [hneon_val l fgq 0,`f:int`;
                            hneon_val l fgq 1,`g:int`;
                            ma,`a:int32`; mb,`b:int32`; y,`y:int`]
               `ival(a:int32) * f + ival(b:int32) * g = &2 pow 30 * y`) in
    let sumth = HNEON_ROWSUM_RULE (xsum_of xs) ma mb fexp gexp sem in
    let absth = ASSUME(mk_binop ile (mk_comb(iabs,y)) (ipw(30*l))) in
    let rowth = HNEON_ROW_RULE lc cbs sumth absth in
    cbs,TRANS (HNEON_VALC (hneon_val l fgc r)) rowth in
  let cbs0,val0 = fgrow 0 ma0 mb0 y0 and cbs1,val1 = fgrow 1 ma1 mb1 y1 in
  let fgnorm = HNEON_NORM_THM l fgc (butlast cbs0 @ butlast cbs1) in
  let uvrow r ma mb =
    let cbs = map (apply lfn) (rowouts uvregs r) in
    let chain = hneon_chain_terms lc (hneon_cb_value (last cbs)) in
    let xs = map fst chain and cs = map snd chain in
    let m,c0th = hinv_mont_c0 kopt (hd xs) in
    let ringth = HNEON_MONT_RING_RULE (xsum_of xs) ma mb uexp vexp m pnum in
    let matb = ASSUME(mk_binop ile
        (mk_binop `(+):int->int->int`
          (mk_comb(iabs,hinv_ival32 ma)) (mk_comb(iabs,hinv_ival32 mb)))
        `(&2:int) pow 30`) in
    let ub = ASSUME(mk_binop ile (mk_comb(iabs,hneon_val l uvq 0)) bv)
    and vb = ASSUME(mk_binop ile (mk_comb(iabs,hneon_val l uvq 1)) bv) in
    let pnn = EQT_ELIM(INT_REDUCE_CONV(mk_binop ile `&0:int` pnum)) in
    let bpb = ASSUME(mk_binop ile (mk_binop `(+):int->int->int` bv pnum)
                       (ipw(30*l))) in
    let absth = MATCH_MP HINV_MONT_ABS
                  (end_itlist CONJ [ringth; matb; ub; vb; pnn; bpb]) in
    let mrow = HNEON_MROW_RULE lc cbs xs cs c0th absth in
    let fin = MATCH_MP HINV_MONT_EXISTS (CONJ mrow ringth) in
    let valc = HNEON_VALC (hneon_val l uvc r) in
    cbs, PURE_REWRITE_RULE[SYM valc] fin in
  let ucbs0,uv0 = uvrow 0 ma0 mb0 and ucbs1,uv1 = uvrow 1 ma1 mb1 in
  let uvnorm = HNEON_NORM_THM l uvc (butlast ucbs0 @ butlast ucbs1) in
  [fgnorm; val0; val1; uvnorm; uv0; uv1];;

(* Add the facts that hneon_results uses: matrix atom bounds, the row        *)
(* equations in terms of the input hinv_vals, and the bounds on y0, y1.      *)
(* The arguments: the bound 2^kb on f and g in the assumptions, the input    *)
(* lists, the matrix atoms (ma0,mb0,ma1,mb1) with ival ma0 = sa0 and so on,  *)
(* the result rows y0, y1 with row equations sa0 * f + sb0 * g = 2^30 * y0   *)
(* etc. in the assumptions.                                                  *)
let HNEON_MAT_PREP_TAC kb (fgq,uvq) (ma0,mb0,ma1,mb1) (y0,y1) =
  let l = 2 * length(dest_list fgq) in
  let iv = hinv_ival32 and ile = `(<=):int->int->bool`
  and iabs = `abs:int->int` and ip = `(+):int->int->int` in
  let bnd = `&1073741824:int` in
  let atomb m = [mk_binop ile (mk_comb(`(--):int->int`,bnd)) (iv m);
                 mk_binop ile (iv m) bnd] in
  let rowtm ma mb y =
    subst [hneon_val l fgq 0,`f:int`; hneon_val l fgq 1,`g:int`;
           ma,`a:int32`; mb,`b:int32`; y,`y:int`]
     `ival(a:int32) * f + ival(b:int32) * g = &2 pow 30 * y` in
  let sumb ma mb =
    mk_binop ile (mk_binop ip (mk_comb(iabs,iv ma)) (mk_comb(iabs,iv mb)))
      `(&2:int) pow 30` in
  let yb y = mk_binop ile (mk_comb(iabs,y)) (ipw(30*l)) in
  SUBGOAL_THEN (list_mk_conj
    (List.concat(map atomb [ma0;mb0;ma1;mb1]) @
     [sumb ma0 mb0; sumb ma1 mb1;
      rowtm ma0 mb0 y0; rowtm ma1 mb1 y1]))
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      let c = concl th in
      can (term_match [] `abs(a:int) + abs b <= &2 pow 30`) c))) THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (ma,mb,y) ->
    SUBGOAL_THEN (yb y) ASSUME_TAC THENL
     [MP_TAC(SPECL [iv ma; iv mb; hneon_val l fgq 0; hneon_val l fgq 1; y;
                    mk_small_numeral kb] HINV_ABS_ROW) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
      ALL_TAC]) [ma0,mb0,y0; ma1,mb1,y1];;

let HNEON_FINISH_GEN_TAC kopt fgregs uvregs fgq uvq ms ys bv pnum : tactic =
  fun (asl,w) ->
    let s = match find_term (fun t -> match t with
               Comb(Comb(Const("read",_),Const("PC",_)),s) -> true | _ ->
                 false) w with
             Comb(_,s) -> s | _ -> failwith "HNEON_FINISH_TAC: state" in
    let l = 2 * length fgregs in
    let res = hneon_results kopt l fgregs uvregs fgq uvq ms ys bv pnum s asl in
    let reads = filter (fun th -> let c = concl th in is_eq c &&
                  (match lhs c with Comb(Comb(Const("read",_),_),s') ->
                    s' = s | _ -> false))
                (map snd asl) in
    (REWRITE_TAC reads THEN REWRITE_TAC res) (asl,w);;

let HNEON_FINISH_TAC = HNEON_FINISH_GEN_TAC None;;

let HNEON_FINISH_K_TAC ck = HNEON_FINISH_GEN_TAC (Some(hinv_kcong ck));;

(* Normalizing the postcondition of the batch body. *)
let HINV_HVAL_MUL_SYM = prove
 (`!L qs r. hinv_val L qs r * &2 pow 30 = &2 pow 30 * hinv_val L qs r`,
  REWRITE_TAC[INT_MUL_SYM]);;

let HINV_SCALE_ROW = prove
 (`!e a b u v:int. e * (a * u + b * v) = (e * a) * u + (e * b) * v`,
  CONV_TAC INT_RING);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the hooks in the batch body: the low 60 bits of the next f    *)
(* and g from the limbs on the stack, the sign extensions, the recovery of   *)
(* u and q and the moves of the next 1/f0 and g0.                            *)
(* ------------------------------------------------------------------------- *)

let HINV_LOW60_HOOK_TAC =
  HINV_GPR_RULE_TAC (REWRITE_RULE HINV_LOW60_RULES) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE [GSYM IWORD_INT_ADD; GSYM IWORD_INT_MUL]);;

let HINV_SXTW_HOOK_TAC =
  HINV_GPR_RULE_TAC (REWRITE_RULE [HINV_SXTW_ZX]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE
   [MATCH_MP HINV_SX_IVAL (ASSUME `ival(hu:int32) = su`);
    MATCH_MP HINV_SX_IVAL (ASSUME `ival(hq:int32) = sq`)]);;

let HINV_REC_HOOK_TAC = HINV_GPR_RULE_TAC (REWRITE_RULE HINV_REC_RULES);;

let hinv_dfg = (`dn:int`,`fn:int`,`gn:int`);;

let hinv_limbs =
  [`word_subword (q0:int128) (64,32):int32`;
   `word_subword (q0:int128) (96,32):int32`;
   `word_subword (q1:int128) (0,32):int32`;
   `word_subword (q1:int128) (32,32):int32`];;

let HINV_VAL_IVAL_TAC =
  W(fun (asl,w) ->
    let ths = map (fun l -> SYM(MP (ISPEC l HINV_IVAL_NONNEG)
                 (ASSUME(mk_binop `(<=):int->int->bool` `&0:int`
                          (mk_comb(`ival:int32->int`,l)))))) hinv_limbs in
    HINV_GPR_RULE_TAC(REWRITE_RULE ths));;

let hinv_zf = `((fl + su * ival(word_subword (q0:int128) (64,32):int32)) +
              sv * ival(word_subword q0 (96,32):int32)) +
             (su * ival(word_subword (q1:int128) (0,32):int32) +
              sv * ival(word_subword q1 (32,32):int32)) * &1073741824`
and hinv_zg = `((gl + sq * ival(word_subword (q0:int128) (64,32):int32)) +
              sr * ival(word_subword q0 (96,32):int32)) +
             (sq * ival(word_subword (q1:int128) (0,32):int32) +
              sr * ival(word_subword q1 (32,32):int32)) * &1073741824`;;

(* The low 60 bits of the next f (or g) from its low limbs; qs is the list   *)
(* of the f/g registers at the start of the batch.                           *)
let HINV_LOW60_TAC qs =
  MATCH_MP_TAC HINV_LOW60_LIMBS THEN
  MAP_EVERY EXISTS_TAC [`f:int`; `g:int`;
    `ival(word_subword (q0:int128) (0,32):int32)`;
    `ival(word_subword (q0:int128) (32,32):int32)`] THEN
  MP_TAC(hinv_hv_cong90 qs) THEN
  ASM_REWRITE_TAC[HINV_LT30] THEN SIMP_TAC[];;

let HINV_X23_HOOK_TAC =
  HINV_GPR_RULE_TAC
    (REWRITE_RULE [MATCH_MP HINV_MOVW_WORD (ASSUME `fi < 2 EXP 32`)]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE [HINV_ZX_IWORD_64_32]) THEN
  HINV_GPR_RULE_TAC
    (REWRITE_RULE [HINV_ZX_IWORD_32_64;
                   INT_ARITH `&1073741824:int = &2 pow 30`]) THEN
  HINV_GPR_RULE_TAC (REWRITE_RULE [INT_REM_REM_POW_MIN; HINV_MIN_RULES]);;

(* ------------------------------------------------------------------------- *)
(* The loop invariant facts: the u and v rows stay congruent and bounded     *)
(* under the scaled matrix update 2^30 * u' = 2^(30-nb) * (a*u + b*v) + mu*p *)
(* ------------------------------------------------------------------------- *)

let HINV_UV_CONG = prove
 (`!p v0 n f g f' u v u' a b nb mu:int.
     coprime(&2:int,p) /\ nb <= 30 /\
     (a:int) * f + b * g = &2 pow nb * f' /\
     (v0 * f == n * u) (mod p) /\ (v0 * g == n * v) (mod p) /\
     &2 pow 30 * u' = &2 pow (30 - nb) * (a * u + b * v) + mu * p
     ==> (v0 * f' == n * u') (mod p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!e:int. coprime(e,p) /\ (e * x == e * y) (mod p) ==> (x == y) (mod p)`) THEN
  EXISTS_TAC `(&2:int) pow 30` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[INT_COPRIME_LPOW]; ALL_TAC] THEN
  SUBGOAL_THEN `(&2:int) pow 30 = &2 pow (30 - nb) * &2 pow nb`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM INT_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o filter (fun th ->
    let c = concl th in
    not(is_binary "<=" c) &&
      not(can (term_match [] `coprime(a:int,b)`) c))) THEN
  SPEC_TAC(`(&2:int) pow (30 - nb)`,`e:int`) THEN
  SPEC_TAC(`(&2:int) pow nb`,`m:int`) THEN
  CONV_TAC INTEGER_RULE);;

let HINV_UV_BOUND = prove
 (`!p u v u' a b e mu B:int.
     &0 <= e /\ e * (abs a + abs b) <= &2 pow 30 /\
     abs u <= B /\ abs v <= B /\
     &0 <= p /\ &0 <= mu /\ mu < &2 pow 30 /\
     &2 pow 30 * u' = e * (a * u + b * v) + mu * p
     ==> abs u' <= B + p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC INT_LE_LCANCEL_IMP THEN EXISTS_TAC `(&2:int) pow 30` THEN
  REWRITE_TAC[INT_LT_POW2] THEN
  SUBGOAL_THEN `(&2:int) pow 30 * abs u' = abs(&2 pow 30 * u')` SUBST1_TAC THENL
   [REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  SUBGOAL_THEN `abs(a * u + b * v:int) <= (abs a + abs b) * B` ASSUME_TAC THENL
   [TRANS_TAC INT_LE_TRANS `abs(a:int) * abs u + abs b * abs v` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_ABS_MUL; INT_ABS_TRIANGLE]; ALL_TAC] THEN
    REWRITE_TAC[INT_ADD_RDISTRIB] THEN MATCH_MP_TAC INT_LE_ADD2 THEN
    CONJ_TAC THEN MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(e * (a * u + b * v):int) <= &2 pow 30 * B` ASSUME_TAC THENL
   [REWRITE_TAC[INT_ABS_MUL] THEN
    ASM_SIMP_TAC[INT_ARITH `&0 <= e ==> abs e:int = e`] THEN
    TRANS_TAC INT_LE_TRANS `e * (abs(a:int) + abs b) * B` THEN CONJ_TAC THENL
     [MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[INT_MUL_ASSOC] THEN MATCH_MP_TAC INT_LE_RMUL THEN
      ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= mu * p:int /\ mu * p <= &2 pow 30 * p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INT_LE_RMUL THEN ASM_SIMP_TAC[INT_LT_IMP_LE]];
    ALL_TAC] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let HINV_UV_DIVIDES = prove
 (`!p u v u' a e mu:int.
     coprime(&2:int,p) /\ p divides u /\
     &2 pow 30 * u' = e * (a * u + &0 * v) + mu * p
     ==> p divides u'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!e:int. coprime(e,p) /\ p divides (e * x) ==> p divides x`) THEN
  EXISTS_TAC `(&2:int) pow 30` THEN ASM_REWRITE_TAC[INT_COPRIME_LPOW] THEN
  UNDISCH_TAC `(p:int) divides u` THEN CONV_TAC INTEGER_RULE);;

let HINV_SCALED_ABS = prove
 (`!nb x:int. nb <= 30 /\ x <= &2 pow nb ==> &2 pow (30 - nb) * x <= &2 pow 30`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(&2:int) pow 30 = &2 pow (30 - nb) * &2 pow nb` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM INT_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC INT_LE_LMUL THEN ASM_SIMP_TAC[INT_POW_LE; INT_POS]]);;

(* ------------------------------------------------------------------------- *)
(* Facts and tactics for the initialization before the loop.                 *)
(* ------------------------------------------------------------------------- *)

(* The 32-bit product with a small constant, as left by a mul. *)
let HINV_WORD_MULC_32 = prove
 (`!x c. word(0 + val(iword x:int32) * c):int32 = iword(x * &c)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; WORD_IWORD; IWORD_EQ; GSYM INT_OF_NUM_MUL] THEN
  MP_TAC(ISPEC `x:int` (INST_TYPE [`:32`,`:N`] VAL_IWORD_CONG)) THEN
  SPEC_TAC(`(&2:int) pow dimindex(:32)`,`m:int`) THEN
  SPEC_TAC(`&(val(iword x:int32)):int`,`y:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* The initial gamma = g1 - g0 * c with c == finv * f1 (mod 2^30). *)
let HINV_INIT_GAMMA = prove
 (`!G B f finv c.
     (B == G rem &2 pow 30 * &c) (mod (&2 pow 32)) /\
     (&c == &finv * f div &2 pow 30) (mod (&2 pow 30))
     ==> ?gm. word_zx(word_sub (iword(G div &2 pow 30)) (iword B):int32):int64 =
              word gm /\ gm < 2 EXP 32 /\
              (&gm ==
               G div &2 pow 30 - G rem &2 pow 30 * &finv * f div &2 pow 30)
              (mod (&2 pow 30))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM IWORD_INT_SUB] THEN
  EXISTS_TAC `val(iword(G div &2 pow 30 - B):int32)` THEN
  REWRITE_TAC[word_zx] THEN
  MP_TAC(ISPEC `iword(G div &2 pow 30 - B):int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPEC `G div &2 pow 30 - B`
         (INST_TYPE [`:32`,`:N`] VAL_IWORD_CONG)) THEN
  REWRITE_TAC[DIMINDEX_32] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[INT_ARITH `(&2:int) pow 32 = &4 * &2 pow 30`] THEN
  SPEC_TAC(`&(val(iword(G div &2 pow 30 - B):int32)):int`,`x:int`) THEN
  SPEC_TAC(`f div &2 pow 30`,`fd:int`) THEN
  SPEC_TAC(`G div &2 pow 30`,`gd:int`) THEN
  SPEC_TAC(`G rem &2 pow 30`,`gr:int`) THEN
  SPEC_TAC(`(&2:int) pow 30`,`m:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* The 128-bit stack words at the given offsets from the 64-bit stores. *)
let HINV_Q_FROM_64_TAC s offs =
  MAP_EVERY (fun k ->
     let addr = if k = 0 then `stackpointer:int64` else
                subst [mk_small_numeral k,`n:num`]
                  `word_add stackpointer (word n):int64` in
     let tm = subst [addr,`a:int64`; mk_var(s,`:armstate`),`s:armstate`]
       `read (memory :> bytes128 a) s` in
     MP_TAC(HINV_MEMORY_MERGE_CONV tm) THEN ASM_REWRITE_TAC[] THEN
     DISCH_TAC) offs;;

(* The f = p and g facts for the vector registers loaded at state sv. *)
let HINV_INIT_FG_TAC L qregs pnum gtm sv (asl,w as gl) =
  let qexprs = map (fun q -> hinv_qval asl (mk_var(sv,`:armstate`))
                     (mk_const(q,[]))) qregs in
  ASSUME_TAC(HINV_INIT_FG_FACTS L qexprs pnum gtm) gl;;

(* ------------------------------------------------------------------------- *)
(* The final phase: the last update of u alone (UV rows only), and helpers.  *)
(* ------------------------------------------------------------------------- *)

(* The UV-only variant of hneon_results: the facts [uvnorm; uv0; uv1].       *)
let hneon_results_uv kopt l uvregs uvq (ma0,mb0,ma1,mb1) bv pnum s asl =
  let lc = l - 1 in
  let defs = hneon_defs asl in
  let lfn = HCB_LOCAL (hneon_mat_lfn0 l [uvq] [ma0;mb0;ma1;mb1]) defs in
  let qv n = rand(concl(hneon_find_read s n asl)) in
  let elems t = match t with
     Comb(Comb(_,Comb(Comb(_,e3),e2)),Comb(Comb(_,e1),e0)) -> [e0;e1;e2;e3]
   | _ -> failwith "hneon_results_uv: elems" in
  let rowouts regs row =
    List.concat
      (map (fun q -> let es = elems (qv q) in
            [el row es; el (2+row) es]) regs) in
  let canon regs = mk_list(map qv regs,`:int128`) in
  let uvc = canon uvregs in
  let xsum_of xs = isum_terms (map (fun i -> let x = el i xs in
       if i = 0 then x else mk_binop `( * ):int->int->int` (ipw (30*i))
         x) (0--lc)) in
  let uexp = HINV_VAL_CONV (hneon_val l uvq 0)
  and vexp = HINV_VAL_CONV (hneon_val l uvq 1) in
  let ile = `(<=):int->int->bool` and iabs = `abs:int->int` in
  let uvrow r ma mb =
    let cbs = map (apply lfn) (rowouts uvregs r) in
    let chain = hneon_chain_terms lc (hneon_cb_value (last cbs)) in
    let xs = map fst chain and cs = map snd chain in
    let m,c0th = hinv_mont_c0 kopt (hd xs) in
    let ringth = HNEON_MONT_RING_RULE (xsum_of xs) ma mb uexp vexp m pnum in
    let matb = ASSUME(mk_binop ile
        (mk_binop `(+):int->int->int`
          (mk_comb(iabs,hinv_ival32 ma)) (mk_comb(iabs,hinv_ival32 mb)))
        `(&2:int) pow 30`) in
    let ub = ASSUME(mk_binop ile (mk_comb(iabs,hneon_val l uvq 0)) bv)
    and vb = ASSUME(mk_binop ile (mk_comb(iabs,hneon_val l uvq 1)) bv) in
    let pnn = EQT_ELIM(INT_REDUCE_CONV(mk_binop ile `&0:int` pnum)) in
    let bpb = ASSUME(mk_binop ile (mk_binop `(+):int->int->int` bv pnum)
                       (ipw(30*l))) in
    let absth = MATCH_MP HINV_MONT_ABS
                  (end_itlist CONJ [ringth; matb; ub; vb; pnn; bpb]) in
    let mrow = HNEON_MROW_RULE lc cbs xs cs c0th absth in
    let fin = MATCH_MP HINV_MONT_EXISTS (CONJ mrow ringth) in
    let valc = HNEON_VALC (hneon_val l uvc r) in
    cbs, PURE_REWRITE_RULE[SYM valc] fin in
  let ucbs0,uv0 = uvrow 0 ma0 mb0 and ucbs1,uv1 = uvrow 1 ma1 mb1 in
  let uvnorm = HNEON_NORM_THM l uvc (butlast ucbs0 @ butlast ucbs1) in
  [uvnorm; uv0; uv1];;

(* The atom bounds for the matrix lanes from the row-sum bounds. *)
let HNEON_PREP_UV_TAC (ma0,mb0,ma1,mb1) =
  let iv = hinv_ival32 and ile = `(<=):int->int->bool` in
  let bnd = `&1073741824:int` in
  let atomb m = [mk_binop ile (mk_comb(`(--):int->int`,bnd)) (iv m);
                 mk_binop ile (iv m) bnd] in
  SUBGOAL_THEN (list_mk_conj (List.concat(map atomb [ma0;mb0;ma1;mb1])))
  STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `abs(a:int) + abs b <= &2 pow 30`) (concl th)))) THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    ALL_TAC];;

let HNEON_FINISH_UV_GEN_TAC kopt l uvregs uvq ms bv pnum : tactic =
  fun (asl,w) ->
    let s = match find_term (fun t -> match t with
               Comb(Comb(Const("read",_),Const("PC",_)),s) -> true | _ ->
                 false) w with
             Comb(_,s) -> s | _ -> failwith "HNEON_FINISH_UV_TAC: state" in
    let res = hneon_results_uv kopt l uvregs uvq ms bv pnum s asl in
    let reads = filter (fun th -> let c = concl th in is_eq c &&
                  (match lhs c with Comb(Comb(Const("read",_),_),s') ->
                    s' = s | _ -> false))
                (map snd asl) in
    (REWRITE_TAC reads THEN REWRITE_TAC res) (asl,w);;

let HNEON_FINISH_UV_TAC = HNEON_FINISH_UV_GEN_TAC None;;

let HNEON_FINISH_UV_K_TAC ck = HNEON_FINISH_UV_GEN_TAC (Some(hinv_kcong ck));;

(* The 32-bit words of the stored 128-bit values, at the given offsets. *)
let HINV_W32_FROM_Q_TAC s offs =
  MAP_EVERY (fun k ->
    let addr = if k = 0 then `stackpointer:int64` else
               subst [mk_small_numeral k,`n:num`]
                 `word_add stackpointer (word n):int64` in
    let tm = subst [addr,`a:int64`; mk_var(s,`:armstate`),`s:armstate`]
       `read (memory :> bytes128 a) s` in
    FIRST_ASSUM(MP_TAC o MATCH_MP HINV_BYTES128_W32 o
                check (fun th -> is_eq(concl th) && lhs(concl th) = tm)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV HINV_ADDR_NORM_CONV)) THEN
    STRIP_TAC) offs;;

let HINV_ADDKP_CONG = INTEGER_RULE `!x p k:int. (x + k * p == x) (mod p)`;;

(* The sign mask from bit 29 of T, and the sign from the final f = +/-1. *)
let HINV_SBFX29 = prove
 (`!x:int64. word_sxfrom 0 (word_subword x (29,1):int64):int64 =
             word_neg(word(bitval(bit 29 x)))`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let HINV_SIGN29 = prove
 (`!t f. t rem &2 pow 30 + &1 = f rem &2 pow 30 /\ abs f = &1
         ==> (bit 29 (iword t:int64) <=> f < &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `bit 29 (iword t:int64) <=>
                bit 29 (iword(t rem &2 pow 30):int64)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM HINV_AND_M30_64; BIT_WORD_AND; DIMINDEX_64] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP
   (INT_ARITH `abs(f:int) = &1 ==> f = &1 \/ f = -- &1`)) THEN
  FIRST_X_ASSUM(MP_TAC o CONV_RULE INT_REDUCE_CONV) THEN
  CONV_TAC INT_REDUCE_CONV THEN DISCH_THEN(SUBST1_TAC o MATCH_MP
   (INT_ARITH `(x:int) + &1 = c ==> x = c - &1`)) THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[GSYM WORD_IWORD] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV));;
let HINV_ZX_MASK_32 = prove
 (`!b. word_zx(word_neg(word(bitval b)):int64):int32 =
   word_neg(word(bitval b))`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;
let HINV_CNEG_IWORD_32 = prove
 (`!b x. word_sub (word_xor (iword x) (word_neg(word(bitval b))))
                  (word_neg(word(bitval b))):int32 =
         iword(if b then --x else x)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES; IWORD_INT_NEG] THEN
  SPEC_TAC(`iword x:int32`,`w:int32`) THEN CONV_TAC WORD_BLAST);;
let HINV_INSERT_JOIN = prove
 (`!(a:int32) (b:int32).
     (word_insert (word_zx (word_zx a:int64):int128) (64,64)
                  (word_zx b:int64):int128) =
     word_join (word_join (word 0:int32) b:int64)
               (word_join (word 0:int32) a:int64)`,
  REPEAT GEN_TAC THEN CONV_TAC WORD_BLAST);;
