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

let hcb_modulus th = dest_intconst(rand(rand(lhand(concl th))));;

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

let HINV_SPLIT60 = prove
 (`!a b v f:int.
      &0 <= a /\ a < &2 pow 30 /\ &0 <= b /\ b < &2 pow 30 /\
      a + &2 pow 30 * b + &2 pow 60 * v = &2 pow 60 * f
      ==> a = &0 /\ b = &0 /\ v = f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `v:int = f` SUBST_ALL_TAC THENL
   [ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]);;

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
    (chain @ [mk_eq(xsum,mk_binop im (pw 60) fv);
              mk_binop ile (mk_comb(`abs:int->int`,fv)) (pw(30*l))]) in
  let rem i = mk_binop irm (cv i) p30 in
  let top = mk_binop idv (cv l) p30 in
  let vsum = end_itlist (mk_binop ip)
    (map (fun i -> if i = 2 then rem 2 else mk_binop im (pw(30*(i-2))) (rem i))
         (2--l) @ [mk_binop im (pw(30*(l-1))) top]) in
  let cncl = list_mk_conj
    [mk_eq(rem 0,`&0:int`); mk_eq(rem 1,`&0:int`); mk_eq(vsum,fv);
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
    MP_TAC(SPECL [rem 0; rem 1; vsum; fv] HINV_SPLIT60) THEN
    MAP_EVERY (fun i -> MP_TAC(SPECL [cv i; p30] INT_DIVISION)) (0--l) THEN
    REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_POW;
                INT_ABS_NUM] THEN
    REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN STRIP_TAC) THEN
    RULE_ASSUM_TAC(CONV_RULE INT_REDUCE_CONV) THEN CONV_TAC INT_REDUCE_CONV THEN
    ANTS_TAC THENL [ASM_INT_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC) in
  memo := (l,th) :: !memo; th;;

let HINV_XLXH = prove
 (`!x:int. &2 * x = (x * &2 pow 1) rem &2 pow 30 +
   &2 pow 30 * (x div &2 pow 29)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`(x:int) * &2 pow 1`; `(&2:int) pow 30`] INT_DIVISION_SIMP) THEN
  SUBGOAL_THEN `(x * &2 pow 1) div &2 pow 30 = x div &2 pow 29` SUBST1_TAC THENL
   [REWRITE_TAC[INT_POW_1; INT_ARITH `(&2:int) pow 30 = &2 * &2 pow 29`] THEN
    SIMP_TAC[GSYM INT_DIV_DIV; INT_POS; INT_DIV_MUL; INT_OF_NUM_EQ; ARITH_EQ];
    REWRITE_TAC[INT_POW_1] THEN INT_ARITH_TAC]);;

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
  let limbhyp i =
    if i < l - 1 then
      subst [ov i,`z:int`; cv(i+2),`c:int`]
       `(z == c rem &2 pow 30) (mod &0) /\ &0 <= z /\ z <= &1073741823`
    else
      subst [ov i,`z:int`; cv l,`c:int`]
       `(z == c div &2 pow 30) (mod &4294967296) /\
        --(&2147483648) <= z /\ z <= &2147483647` in
  let hyp = list_mk_conj
    (chain @ [mk_eq(xsum,mk_binop im (pw 60) yv);
              mk_binop `(<=):int->int->bool` (mk_comb(`abs:int->int`,yv))
                (pw(30*l))] @
     map limbhyp (0--(l-1))) in
  let osum = end_itlist (mk_binop ip)
    (map (fun i -> mk_binop im (ov i) (pw(30*i))) (0--(l-1))) in
  let goal = list_mk_forall(map xv (0--l) @ map cv (0--l) @ [yv] @
                            map ov (0--(l-1)),
                            mk_imp(hyp,mk_eq(osum,yv))) in
  let th = prove(goal,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      let ths = CONJUNCTS th in
      let chs,rest = chop_list (l+3) ths in
      MP_TAC(MP (SPECL (map xv (0--l) @ map cv (0--l) @ [yv])
                       (hinv_chain_lemma l))
                (end_itlist CONJ chs)) THEN
      MAP_EVERY ASSUME_TAC rest) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[INT_CONG_MOD_0]) THEN
    SUBGOAL_THEN
      (subst [ov(l-1),`z:int`; cv l,`c:int`] `z:int = c div &2 pow 30`)
    SUBST1_TAC THENL
     [MATCH_MP_TAC HINV_CONG32_EQ THEN ASM_REWRITE_TAC[] THEN
      ASM_INT_ARITH_TAC;
      ASM_REWRITE_TAC[]] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC) in
  memo := (l,th) :: !memo; th;;

let HNEON_ROWSUM_RULE xsum a b fexp gexp semhyp =
  let fr = rand(concl fexp) and gr = rand(concl gexp) in
  let rhs = subst [xl a,`a:int`; xh a,`b:int`; xl b,`c:int`; xh b,`d:int`;
                   fr,`f:int`; gr,`g:int`]
     `(a + &2 pow 30 * b) * f + (c + &2 pow 30 * d) * (g:int)` in
  let th1 = INT_RING (mk_eq(xsum,rhs)) in
  let th2 =
    CONV_RULE(RAND_CONV(REWRITE_CONV[GSYM HINV_XLXH; GSYM fexp;
                                     GSYM gexp])) th1 in
  let th3 = INT_RING (mk_eq(rand(concl th2),lhand(concl semhyp))) in
  TRANS (TRANS th2 th3) semhyp;;

let HNEON_ROW_RULE l cbs sumth absth =
  let etop = hneon_cb_value (last cbs) in
  let chain = hneon_chain_terms l etop in
  let xs = map fst chain and cs = map snd chain in
  let y = rand(rand(concl sumth)) in
  let os = map (fun th -> lhand(rator(lhand(concl th)))) cbs in
  let hr = SPECL (xs @ cs @ [y] @ os) (hinv_row_lemma l) in
  let chths = REFL(hd cs) :: map REFL (tl cs) in
  MP hr (end_itlist CONJ (chths @ [sumth; absth] @ cbs));;

let HINV_MONT_C0 = prove
 (`!a:int. (a - a rem &2 pow 30) rem &2 pow 30 = &0`,
  GEN_TAC THEN REWRITE_TAC[INT_REM_EQ_0] THEN
  MP_TAC(SPECL [`a:int`; `(&2:int) pow 30`] INT_DIVISION_SIMP) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM th]) THEN
  REWRITE_TAC[INT_ARITH `(q * n + r) - r:int = n * q`] THEN
  CONV_TAC INTEGER_RULE);;

let HINV_MONT_C1 = prove
 (`!a b:int. ((b - (b + a div &2 pow 30) rem &2 pow 30) +
              (a - a rem &2 pow 30) div &2 pow 30) rem &2 pow 30 = &0`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(a - a rem &2 pow 30) div &2 pow 30 = a div &2 pow 30`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`a:int`; `(&2:int) pow 30`] INT_DIVISION_SIMP) THEN
    DISCH_THEN(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV o LAND_CONV) [GSYM th]) THEN
    REWRITE_TAC[INT_ARITH `(q * n + r) - r:int = q * n`] THEN
    SIMP_TAC[INT_DIV_MUL; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[INT_ARITH `(b - r) + q:int = (b + q) - r`] THEN
  REWRITE_TAC[HINV_MONT_C0]);;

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
  let limbhyp i =
    if i < l - 1 then
      subst [ov i,`z:int`; cv(i+2),`c:int`]
       `(z == c rem &2 pow 30) (mod &0) /\ &0 <= z /\ z <= &1073741823`
    else
      subst [ov i,`z:int`; cv l,`c:int`]
       `(z == c div &2 pow 30) (mod &4294967296) /\
        --(&2147483648) <= z /\ z <= &2147483647` in
  let rem i = mk_binop irm (cv i) p30 in
  let vsum = end_itlist (mk_binop ip)
    (map (fun i -> if i = 2 then rem 2 else mk_binop im (pw(30*(i-2))) (rem i))
         (2--l) @ [mk_binop im (pw(30*(l-1))) (mk_binop idv (cv l) p30)]) in
  let hyp = list_mk_conj
    (chain @ [mk_eq(rem 0,`&0:int`); mk_eq(rem 1,`&0:int`);
              mk_binop `(<=):int->int->bool` (mk_comb(`abs:int->int`,xsum))
                (mk_binop im (pw 60) (pw(30*l)))] @
     map limbhyp (0--(l-1))) in
  let osum = end_itlist (mk_binop ip)
    (map (fun i -> mk_binop im (ov i) (pw(30*i))) (0--(l-1))) in
  let goal = list_mk_forall(map xv (0--l) @ map cv (0--l) @ map ov (0--(l-1)),
                            mk_imp(hyp,mk_eq(xsum,mk_binop im (pw 60) osum))) in
  let xl = mk_abs(`i:num`,mk_comb(mk_comb(`EL:num->(int)list->int`,`i:num`),
                    mk_list(map xv (0--l),`:int`)))
  and cl = mk_abs(`i:num`,mk_comb(mk_comb(`EL:num->(int)list->int`,`i:num`),
                    mk_list(map cv (0--l),`:int`))) in
  let rec peel k th =
    if k = 0 then [th] else CONJUNCT1 th :: peel (k-1) (CONJUNCT2 th) in
  let eqtm = mk_eq(xsum,mk_binop im (pw 60) vsum)
  and abstm =
    mk_binop `(<=):int->int->bool` (mk_comb(`abs:int->int`,vsum)) (pw(30*l)) in
  let th = prove(goal,
    REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
      let ths = peel (2 * l + 3) th in
      let chs,rest = chop_list (l+1) ths in
      let r01,rest' = chop_list 2 rest in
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
      REWRITE_TAC r01 THEN DISCH_TAC THEN
      SUBGOAL_THEN eqtm ASSUME_TAC THENL
       [POP_ASSUM MP_TAC THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN abstm ASSUME_TAC THENL
       [MP_TAC ab THEN MP_TAC(ASSUME eqtm) THEN
        CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(MP (SPECL (map xv (0--l) @ map cv (0--l) @ [vsum] @
                        map ov (0--(l-1)))
                       (hinv_row_lemma l))
                (end_itlist CONJ
                   (chs @ [ASSUME eqtm; ASSUME abstm] @ lfs))) THEN
      DISCH_THEN SUBST1_TAC THEN ACCEPT_TAC(ASSUME eqtm))) in
  memo := (l,th) :: !memo; th;;

let HINV_MONT_ABS = prove
 (`!x a b u v m0 m1 B p k.
     x = &2 * (a * u + b * v) +
         (m0 rem &2 pow 30 + &2 pow 30 * m1 rem &2 pow 30) * p /\
     abs a + abs b <= &2 pow 59 /\ abs u <= B /\ abs v <= B /\
     &0 <= p /\ B + p <= &2 pow k
     ==> abs x <= &2 pow 60 * &2 pow k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  MP_TAC(SPECL [`m0:int`; `(&2:int) pow 30`] INT_DIVISION) THEN
  MP_TAC(SPECL [`m1:int`; `(&2:int) pow 30`] INT_DIVISION) THEN
  REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_POW;
              INT_ABS_NUM] THEN
  STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(a * u + b * v:int) <= &2 pow 59 * B` ASSUME_TAC THENL
   [TRANS_TAC INT_LE_TRANS `abs(a:int) * abs u + abs b * abs v` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM INT_ABS_MUL; INT_ABS_TRIANGLE]; ALL_TAC] THEN
    TRANS_TAC INT_LE_TRANS `(abs(a:int) + abs b) * B` THEN CONJ_TAC THENL
     [REWRITE_TAC[INT_ADD_RDISTRIB] THEN MATCH_MP_TAC INT_LE_ADD2 THEN
      CONJ_TAC THEN MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_ABS_POS];
      MATCH_MP_TAC INT_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `mu = m0 rem &2 pow 30 + &2 pow 30 * m1 rem &2 pow 30` THEN
  SUBGOAL_THEN `&0 <= (mu:int) * p /\
                mu * p <= &2 pow 60 * p` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC INT_LE_MUL THEN EXPAND_TAC "mu" THEN ASM_INT_ARITH_TAC;
      MATCH_MP_TAC INT_LE_RMUL THEN EXPAND_TAC "mu" THEN ASM_INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow 60 * (B + p:int) <= &2 pow 60 * &2 pow k` MP_TAC THENL
   [MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_POS; INT_POW_LE];
    ALL_TAC] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let HINV_MONT_EXISTS = prove
 (`!x y t m0 m1 p.
     x = &2 pow 60 * y /\
     x = t + (m0 rem &2 pow 30 + &2 pow 30 * m1 rem &2 pow 30) * p
     ==> ?mu. &0 <= mu /\ mu < &2 pow 60 /\ &2 pow 60 * y = t + mu * p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `m0 rem &2 pow 30 + &2 pow 30 * m1 rem &2 pow 30` THEN
  MP_TAC(SPECL [`m0:int`; `(&2:int) pow 30`] INT_DIVISION) THEN
  MP_TAC(SPECL [`m1:int`; `(&2:int) pow 30`] INT_DIVISION) THEN
  REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_POW;
              INT_ABS_NUM] THEN
  REPEAT STRIP_TAC THEN TRY(ASM_INT_ARITH_TAC) THEN
  ASM_MESON_TAC[]);;

let hn_p30 = `(&2:int) pow 30`;;

let hneon_xl_atom t =
  match t with
    Comb(Comb(Const("rem",_),
              Comb(Comb(Const("int_mul",_),Comb(Const("ival",_),_)),
                   _)),_) -> true
  | _ -> false;;

let rec hneon_rem_atoms t acc =
  match t with
    Comb(Comb(Const("rem",_),a),n) when n = hn_p30 ->
      if hneon_xl_atom t then acc else insert t acc
  | Comb(f,x) -> hneon_rem_atoms f (hneon_rem_atoms x acc)
  | Abs(_,b) -> hneon_rem_atoms b acc
  | _ -> acc;;

let hneon_mont_atoms xs =
  match hneon_rem_atoms (hd xs) [] with
    [m0] -> let all = itlist hneon_rem_atoms xs [] in
            (match subtract all [m0] with [m1] -> m0,m1
             | l ->
               failwith
                 ("hneon_mont_atoms: m1 candidates "^string_of_int(length l)))
  | l -> failwith ("hneon_mont_atoms: m0 candidates "^string_of_int(length l));;

let HNEON_MONT_RING_RULE xsum a b uexp vexp m0 m1 p =
  let ur = rand(concl uexp) and vr = rand(concl vexp) in
  let rhs = subst [xl a,`a:int`; xh a,`b:int`; xl b,`c:int`; xh b,`d:int`;
                   ur,`u:int`; vr,`v:int`; m0,`m0:int`; m1,`m1:int`; p,`p:int`]
     `(a + &2 pow 30 * b) * u + (c + &2 pow 30 * d) * v +
      (m0 + &2 pow 30 * m1) * (p:int)` in
  let th1 = INT_RING (mk_eq(xsum,rhs)) in
  let th2 =
    CONV_RULE(RAND_CONV(REWRITE_CONV[GSYM HINV_XLXH; GSYM uexp;
                                     GSYM vexp])) th1 in
  let tgt = subst [lhand(concl uexp),`u:int`; lhand(concl vexp),`v:int`;
                   mk_comb(`ival:int64->int`,a),`a:int`;
                   mk_comb(`ival:int64->int`,b),`b:int`;
                   m0,`m0:int`; m1,`m1:int`; p,`p:int`]
     `&2 * (a * u + b * v) + (m0 + &2 pow 30 * m1) * (p:int)` in
  TRANS th2 (INT_RING (mk_eq(rand(concl th2),tgt)));;

let HNEON_MROW_RULE l cbs xs cs c01 absth =
  let os = map (fun th -> lhand(rator(lhand(concl th)))) cbs in
  let hr = SPECL (xs @ cs @ os) (hinv_mrow_lemma l) in
  MP hr (end_itlist CONJ (map REFL cs @ c01 @ [absth] @ cbs));;

(* ------------------------------------------------------------------------- *)
(* The two low columns of a Montgomery row vanish. When p == -1 (mod 2^60)   *)
(* the multiplier is just the low 60 bits of the column sum (see             *)
(* HINV_MONT_C0 and HINV_MONT_C1); otherwise it is computed with the         *)
(* constant k = -1/p mod 2^60 in radix 2^30 (k0,k1), and the part of p       *)
(* below 2^60 is p0 + 2^30 * p1 in terms of the coefficients that the        *)
(* code adds into the two low columns.                                       *)
(* ------------------------------------------------------------------------- *)

let HINV_LOW60 = prove
 (`!a b c:int.
        c = b + a div &2 pow 30
        ==> (a rem &2 pow 30 + &2 pow 30 * c rem &2 pow 30 ==
             a + &2 pow 30 * b) (mod (&2 pow 60))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `--(c div &2 pow 30):int` THEN
  MP_TAC(SPECL [`a:int`; `(&2:int) pow 30`] INT_DIVISION_SIMP) THEN
  MP_TAC(SPECL [`c:int`; `(&2:int) pow 30`] INT_DIVISION_SIMP) THEN
  UNDISCH_TAC `c:int = b + a div &2 pow 30` THEN INT_ARITH_TAC);;

let HINV_LOW2_ZERO = prove
 (`!x0 x1:int.
        (x0 + &2 pow 30 * x1 == &0) (mod (&2 pow 60))
        ==> x0 rem &2 pow 30 = &0 /\
            (x1 + x0 div &2 pow 30) rem &2 pow 30 = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent; INT_SUB_RZERO] THEN
  DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  SUBGOAL_THEN `x0 div &2 pow 30 = &2 pow 30 * d - x1 /\ x0 rem &2 pow 30 = &0`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC INT_DIVMOD_UNIQ THEN
    REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
    POP_ASSUM MP_TAC THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_ARITH `x1 + &2 pow 30 * d - x1:int = d * &2 pow 30`] THEN
    REWRITE_TAC[INT_REM_MUL]]);;

let HINV_KMONT_CONG = prove
 (`!x tt m mu tl p k:int.
        (x == tt + p * m) (mod (&2 pow 60)) /\
        (m == mu) (mod (&2 pow 60)) /\
        (mu == tl * k) (mod (&2 pow 60)) /\
        (tl == tt) (mod (&2 pow 60)) /\
        (&1 + p * k == &0) (mod (&2 pow 60))
        ==> (x == &0) (mod (&2 pow 60))`,
  REPEAT GEN_TAC THEN SPEC_TAC(`(&2:int) pow 60`,`n:int`) THEN
  CONV_TAC INTEGER_RULE);;

let HINV_CONG_OF_EQ = prove
 (`!x y n e:int. x = y + n * e ==> (x == y) (mod n)`,
  CONV_TAC INTEGER_RULE);;

let hinv_iconst n =
  let t = mk_comb(`(&):num->int`,mk_small_numeral(abs n)) in
  if n < 0 then mk_comb(`(--):int->int`,t) else t;;

let HNEON_KMONT_LOW_RULE (k0,k1,p0,p1) xs m0 m1 =
  let ip = `(+):int->int->int` and im = `( * ):int->int->int`
  and isub = `(-):int->int->int` and idv = `(div):int->int->int`
  and ineg = `(--):int->int` in
  let p30 = `(&2:int) pow 30` and p60 = `(&2:int) pow 60` in
  let x0 = el 0 xs and x1 = el 1 xs in
  let u0 = lhand m0 and u1 = lhand m1 in
  let t0 = match hneon_rem_atoms u0 [] with
             [t] -> t | _ -> failwith "HNEON_KMONT_LOW_RULE: t0" in
  let t1 = match subtract (hneon_rem_atoms u1 []) [t0] with
             [t] -> t | _ -> failwith "HNEON_KMONT_LOW_RULE: t1" in
  let a = lhand t0 and c = lhand t1 in
  let qa = mk_binop idv a p30 and qu = mk_binop idv u0 p30 in
  let b = mk_binop isub c qa and bu = mk_binop isub u1 qu in
  let lin x y = mk_binop ip x (mk_binop im p30 y) in
  let tt = lin a b and mm = lin m0 m1 and mu = lin u0 bu
  and tl = lin t0 t1 and x = lin x0 x1 in
  let pl = hinv_iconst(p0 + 1073741824 * p1)
  and kk = hinv_iconst(k0 + 1073741824 * k1) in
  let h1 = MATCH_MP HINV_CONG_OF_EQ (INT_RING (mk_eq(x,
             mk_binop ip (mk_binop ip tt (mk_binop im pl mm))
               (mk_binop im p60
                (mk_comb(ineg,mk_binop im (hinv_iconst p1) m1))))))
  and h2 = MP (SPECL [u0; bu; u1] HINV_LOW60) (SYM(SPECL [u1; qu] INT_SUB_ADD))
  and h3 = MATCH_MP HINV_CONG_OF_EQ (INT_RING (mk_eq(mu,
             mk_binop ip (mk_binop im tl kk)
               (mk_binop im p60
                (mk_comb(ineg,mk_binop im t1 (hinv_iconst k1)))))))
  and h4 = MP (SPECL [a; b; c] HINV_LOW60) (SYM(SPECL [c; qa] INT_SUB_ADD))
  and h5 = EQT_ELIM((REWRITE_CONV[GSYM INT_REM_EQ] THENC INT_REDUCE_CONV)
             (subst [pl,`p:int`; kk,`k:int`]
                `(&1 + p * k:int == &0) (mod (&2 pow 60))`)) in
  let cong = MP (SPECL [x; tt; mm; mu; tl; pl; kk] HINV_KMONT_CONG)
                (end_itlist CONJ [h1; h2; h3; h4; h5]) in
  CONJUNCTS(MP (SPECL [x0; x1] HINV_LOW2_ZERO) cong);;

let HNEON_MONT_LOW kp xs cs m0 m1 =
  match kp with
    None ->
      let p30 = `(&2:int) pow 30` and irm = `(rem):int->int->int` in
      [PART_MATCH lhand HINV_MONT_C0 (mk_binop irm (el 0 cs) p30);
       PART_MATCH lhand HINV_MONT_C1 (mk_binop irm (el 1 cs) p30)]
  | Some k -> HNEON_KMONT_LOW_RULE k xs m0 m1;;

let HINV_WORD_USHR_NONNEG = prove
 (`!(u:N word) n. &0 <= ival u ==> word_ushr u n = iword(ival u div &2 pow n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[HINV_IVAL_NONNEG] THEN
  REWRITE_TAC[word_ushr; WORD_IWORD; INT_OF_NUM_POW; INT_OF_NUM_DIV]);;

let HINV_USHR_SHL_64 = prove
 (`!x:int64. ival(word_ushr (word_shl x 34) 34) = ival x rem &2 pow 30`,
  GEN_TAC THEN MP_TAC(ISPECL [`x:int64`; `34`] HINV_IVAL_USHR_SHL) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let HINV_FGW1 = prove
 (`!c4 c5 c6:int64 y r0 r1 z.
     &0 <= r0 /\ r0 < &2 pow 30 /\ &0 <= r1 /\ r1 < &2 pow 30 /\
     y = r0 + &2 pow 30 * r1 + &2 pow 60 * ival c4 rem &2 pow 30 +
         &2 pow 90 * ival c5 rem &2 pow 30 +
           &2 pow 120 * ival c6 rem &2 pow 30 +
         &2 pow 150 * z
     ==> word_or (word_shl c6 56)
           (word_and (word_or (word_shl c5 26)
                        (word_and (word_ushr (word_shl c4 34) 38)
                         (word 67108863)))
                     (word 72057594037927935)) = iword(y div &2 pow 64)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  SUBGOAL_THEN
   `word_or (word_shl c6 56)
      (word_and (word_or (word_shl c5 26)
                   (word_and (word_ushr (word_shl c4 34) 38) (word 67108863)))
                (word 72057594037927935)) =
    word_add (word_ushr (word_ushr (word_shl c4 34) 34) 4)
     (word_add (word_shl (word_ushr (word_shl c5 34) 34) 26)
               (word_shl (c6:int64) 56))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `word_or (word_ushr (word_ushr (word_shl c4 34) 34) 4)
       (word_or (word_shl (word_ushr (word_shl c5 34) 34) 26)
                (word_shl (c6:int64) 56))` THEN
    CONJ_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
    SUBGOAL_THEN
     `word_add (word_shl (word_ushr (word_shl c5 34) 34) 26)
               (word_shl (c6:int64) 56) =
      word_or (word_shl (word_ushr (word_shl c5 34) 34) 26)
              (word_shl (c6:int64) 56)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC WORD_ADD_OR THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC WORD_ADD_OR THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  REWRITE_TAC[ISPECL [`word_ushr (word_shl (c5:int64) 34) 34`; `26`]
                     WORD_SHL_AS_IWORD;
              ISPECL [`c6:int64`; `56`] WORD_SHL_AS_IWORD] THEN
  SIMP_TAC[HINV_WORD_USHR_NONNEG; HINV_USHR_SHL_64; INT_REM_POS_EQ;
           INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[GSYM IWORD_INT_ADD; IWORD_EQ; DIMINDEX_64] THEN
  ABBREV_TAC `a = ival(c4:int64) rem &2 pow 30` THEN
  ABBREV_TAC `b = ival(c5:int64) rem &2 pow 30` THEN
  ABBREV_TAC `c = ival(c6:int64) rem &2 pow 30` THEN
  ABBREV_TAC `q6 = ival(c6:int64) div &2 pow 30` THEN
  MP_TAC(SPECL [`ival(c6:int64)`; `(&2:int) pow 30`] INT_DIVISION) THEN
  MP_TAC(SPECL [`a:int`; `(&2:int) pow 4`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ; INT_ABS_POW;
                  INT_ABS_NUM] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(r0 + &2 pow 30 * r1 + &2 pow 60 * a + &2 pow 90 * b + &2 pow 120 * c +
     &2 pow 150 * z) div &2 pow 64 =
    a div &2 pow 4 + &2 pow 26 * b + &2 pow 56 * c + &2 pow 86 * z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INT_DIV_UNIQ THEN
    EXISTS_TAC `r0 + &2 pow 30 * r1 + &2 pow 60 * a rem &2 pow 4` THEN
    REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
    RULE_ASSUM_TAC(CONV_RULE INT_REDUCE_CONV) THEN CONV_TAC INT_REDUCE_CONV THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o
    check (fun th -> lhand(concl th) = `ival(c6:int64)`)) THEN
  CONV_TAC INTEGER_RULE);;

let hinv_fgw1_row_lemma =
  let memo = ref [] in
  let ip = `(+):int->int->int` and im = `( * ):int->int->int` in
  fun l ->
  try assoc l !memo with Failure _ ->
  let ov i = mk_var("o"^string_of_int i,`:int`) in
  let pw k =
    mk_comb(mk_comb(`(pow):int->num->int`,`&2:int`),mk_small_numeral k) in
  let osum = end_itlist (mk_binop ip)
    (map (fun i -> mk_binop im (ov i) (pw(30*i))) (0--(l-1))) in
  let hyp = list_mk_conj
    [`ival(c4:int64) rem &2 pow 30 = (o2:int)`;
     `ival(c5:int64) rem &2 pow 30 = (o3:int)`;
     `ival(c6:int64) rem &2 pow 30 = (o4:int)`;
     `&0 <= (o0:int) /\ o0 <= &1073741823`;
     `&0 <= (o1:int) /\ o1 <= &1073741823`;
     mk_eq(osum,`y:int`)] in
  let cncl = `word_or (word_shl (c6:int64) 56)
               (word_and (word_or (word_shl (c5:int64) 26)
                  (word_and (word_ushr (word_shl (c4:int64) 34) 38)
                   (word 67108863)))
                (word 72057594037927935)) = iword(y div &2 pow 64)` in
  let goal = list_mk_forall([`c4:int64`;`c5:int64`;`c6:int64`] @
                            map ov (0--(l-1)) @ [`y:int`],
                            mk_imp(hyp,cncl)) in
  let z = end_itlist (mk_binop ip)
    (map (fun i -> if i = 5 then ov 5 else mk_binop im (pw(30*(i-5))) (ov i))
     (5--(l-1))) in
  let th = prove(goal,
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC HINV_FGW1 THEN
    MAP_EVERY EXISTS_TAC [`o0:int`; `o1:int`; z] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check
                  (fun th -> rhs(concl th) = `y:int`)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC) in
  memo := (l,th) :: !memo; th;;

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

let hneon_def asl v =
  snd(find (fun (_,th) -> let c = concl th in is_eq c && rand c = v) asl);;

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

let hneon_results kp l fgregs uvregs fgq uvq (m00,m01,m10,m11) (y0,y1) bv pnum
  memc s asl =
  let defs = hneon_defs asl in
  let lfn = HCB_LOCAL (hneon_lfn0 l [fgq; uvq] [m00;m01;m10;m11]) defs in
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
         x) (0--l)) in
  let fexp = HINV_VAL_CONV (hneon_val l fgq 0)
  and gexp = HINV_VAL_CONV (hneon_val l fgq 1) in
  let uexp = HINV_VAL_CONV (hneon_val l uvq 0)
  and vexp = HINV_VAL_CONV (hneon_val l uvq 1) in
  let fgrow r ma mb y =
    let cbs = map (apply lfn) (rowouts fgregs r) in
    let chain = hneon_chain_terms l (hneon_cb_value (last cbs)) in
    let xs = map fst chain in
    let sem = ASSUME(subst [hneon_val l fgq 0,`f:int`;
                            hneon_val l fgq 1,`g:int`;
                            ma,`a:int64`; mb,`b:int64`; y,`y:int`]
               `&2 * (ival(a:int64) * f + ival(b:int64) * g) =
                &2 pow 60 * y`) in
    let sumth = HNEON_ROWSUM_RULE (xsum_of xs) ma mb fexp gexp sem in
    let absth =
      ASSUME(mk_binop `(<=):int->int->bool` (mk_comb(`abs:int->int`,y))
             (ipw(30*l))) in
    let rowth = HNEON_ROW_RULE l cbs sumth absth in
    let valth = TRANS (HNEON_VALC (hneon_val l fgc r)) rowth in
    cbs,rowth,valth in
  let cbs0,row0,val0 = fgrow 0 m00 m01 y0
  and cbs1,row1,val1 = fgrow 1 m10 m11 y1 in
  let fgnorm = HNEON_NORM_THM l fgc (butlast cbs0 @ butlast cbs1) in
  (* FGW1 *)
  let memth = snd(find (fun (_,th) -> is_eq(concl th) &&
                    lhs(concl th) = list_mk_icomb "read" [memc; s]) asl) in
  let lane1,lane0 = dest_binary "word_join" (rhs(concl memth)) in
  let p30 = `(&2:int) pow 30` in
  let fgw1row lane cbs rowth y =
    let dl = hneon_def asl lane in
    let c6 = lhand(lhand(lhand(concl dl)))
    and w2 = lhand(rand(lhand(concl dl))) in
    let d2 = hneon_def asl w2 in
    let c5 = lhand(lhand(lhand(concl d2)))
    and w1 = lhand(rand(lhand(concl d2))) in
    let d1 = hneon_def asl w1 in
    let c4 = lhand(lhand(lhand(concl d1))) in
    let expth =
      CONV_RULE(LAND_CONV(SUBS_CONV[SYM d2] THENC SUBS_CONV[SYM d1])) dl in
    let os = map (fun th -> lhand(rator(lhand(concl th)))) cbs in
    let remth c j =
      let ec = REWRITE_RULE[INT_CONG_MOD_0] (CONJUNCT1 (apply lfn c))
      and lj = REWRITE_RULE[INT_CONG_MOD_0] (CONJUNCT1 (el j cbs)) in
      TRANS (AP_THM (AP_TERM `(rem):int->int->int` ec) p30) (SYM lj) in
    let fth = MP (SPECL ([c4;c5;c6] @ os @ [y]) (hinv_fgw1_row_lemma l))
                 (end_itlist CONJ [remth c4 2; remth c5 3; remth c6 4;
                                   CONJUNCT2(el 0 cbs);
                                   CONJUNCT2(el 1 cbs); rowth]) in
    TRANS (SYM expth) fth in
  let fgw0 = fgw1row lane0 cbs0 row0 y0 and fgw1 = fgw1row lane1 cbs1 row1 y1 in
  (* UV rows *)
  let uvrow r ma mb =
    let cbs = map (apply lfn) (rowouts uvregs r) in
    let chain = hneon_chain_terms l (hneon_cb_value (last cbs)) in
    let xs = map fst chain and cs = map snd chain in
    let m0,m1 = hneon_mont_atoms xs in
    let ringth = HNEON_MONT_RING_RULE (xsum_of xs) ma mb uexp vexp m0 m1 pnum in
    let ile = `(<=):int->int->bool` and iabs = `abs:int->int` in
    let matb = ASSUME(mk_binop ile
        (mk_binop `(+):int->int->int`
         (mk_comb(iabs,mk_comb(`ival:int64->int`,ma)))
                                       (mk_comb(iabs,
                                                mk_comb(`ival:int64->int`,mb))))
        `(&2:int) pow 59`) in
    let ub = ASSUME(mk_binop ile (mk_comb(iabs,hneon_val l uvq 0)) bv)
    and vb = ASSUME(mk_binop ile (mk_comb(iabs,hneon_val l uvq 1)) bv) in
    let pnn = EQT_ELIM(INT_REDUCE_CONV(mk_binop ile `&0:int` pnum)) in
    let bpb =
      ASSUME(mk_binop ile (mk_binop `(+):int->int->int` bv pnum) (ipw(30*l))) in
    let absth =
      MATCH_MP HINV_MONT_ABS
        (end_itlist CONJ [ringth; matb; ub; vb; pnn; bpb]) in
    let c01 = HNEON_MONT_LOW kp xs cs m0 m1 in
    let mrow = HNEON_MROW_RULE l cbs xs cs c01 absth in
    let fin = MATCH_MP HINV_MONT_EXISTS (CONJ mrow ringth) in
    let valc = HNEON_VALC (hneon_val l uvc r) in
    cbs, PURE_REWRITE_RULE[SYM valc] fin in
  let ucbs0,uv0 = uvrow 0 m00 m01 and ucbs1,uv1 = uvrow 1 m10 m11 in
  let uvnorm = HNEON_NORM_THM l uvc (butlast ucbs0 @ butlast ucbs1) in
  [fgnorm; val0; val1; fgw0; fgw1; uvnorm; uv0; uv1];;

let HNEON_FINISH_K_TAC kp l fgregs uvregs fgq uvq ms ys bv pnum memc : tactic =
  fun (asl,w) ->
    let s = match find_term (fun t -> match t with
               Comb(Comb(Const("read",_),Const("PC",_)),s) -> true | _ ->
                 false) w with
             Comb(_,s) -> s | _ -> failwith "HNEON_FINISH_TAC: state" in
    let res =
      hneon_results kp l fgregs uvregs fgq uvq ms ys bv pnum memc s asl in
    let reads = filter (fun th -> let c = concl th in is_eq c &&
                  (match lhs c with Comb(Comb(Const("read",_),_),s') ->
                    s' = s | _ -> false))
                (map snd asl) in
    (REWRITE_TAC reads THEN REWRITE_TAC res) (asl,w);;

let HNEON_FINISH_TAC l = HNEON_FINISH_K_TAC None l;;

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
(* A localized form of the word_divstep59 proof, almost identical            *)
(* except for the context and the lack of store back to memory.              *)
(* ------------------------------------------------------------------------- *)

let lemma1,lemma2 = (CONJ_PAIR o prove)
 (`(--(&2 pow 20) <= h /\ h < &2 pow 20 /\ &0 <= l /\ l < &2 pow 43
    ==> word_ishr (iword(&2 pow 43 * h + l):int64) 43 = iword h) /\
   (--(&2 pow 20) <= h /\ h < &2 pow 20 /\ &0 <= l /\ l < &2 pow 42
    ==> word_ishr (iword(&2 pow 42 * h + l):int64) 42 = iword h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_ishr] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC INT_DIV_UNIQ THEN
  EXISTS_TAC `l:int` THEN ASM_REWRITE_TAC[INT_ABS_POW; INT_ABS_NUM] THEN
  REWRITE_TAC[INT_MUL_SYM] THEN MATCH_MP_TAC IVAL_IWORD THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_INT_ARITH_TAC);;

let INT_DIV2_LINEAR = prove
 (`!k b. (&2 * k + b) div &2 = k + b div &2`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
  SIMP_TAC[INT_DIV_MUL_ADD; INT_OF_NUM_EQ; ARITH_EQ]);;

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

let divstep_fvec = define
 `divstep_fvec n (d,f,g) =
    divstep_f n (d,f rem &2 pow 20,g rem &2 pow 20) -
    &2 pow (41 - n) *
    (divstep_mat n (d,f rem &2 pow 20,g rem &2 pow 20))$1$1 -
    &2 pow (62 - n) *
    (divstep_mat n (d,f rem &2 pow 20,g rem &2 pow 20))$1$2`;;

let divstep_gvec = define
 `divstep_gvec n (d,f,g) =
    divstep_g n (d,f rem &2 pow 20,g rem &2 pow 20) -
    &2 pow (41 - n) *
    (divstep_mat n (d,f rem &2 pow 20,g rem &2 pow 20))$2$1 -
    &2 pow (62 - n) *
    (divstep_mat n (d,f rem &2 pow 20,g rem &2 pow 20))$2$2`;;

let divstep_dvec = define
 `divstep_dvec n (d,f,g) =
  divstep_d n (d,f rem &2 pow 20,g rem &2 pow 20)`;;

let DIVSTEP_DVEC_BOUND = prove
 (`!n d f g. abs(divstep_dvec n (d,f,g)) <= abs(d) + &2 * &n`,
  REPLICATE_TAC 3 (GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC) THEN
  REWRITE_TAC[divstep_dvec] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[DIVSTEP_D; GSYM INT_OF_NUM_SUC] THEN
  ASM_INT_ARITH_TAC);;

let DIVSTEP_FVEC_PARITY = prove
 (`!n d f g.
        n <= 20
        ==> divstep_fvec n (d,f,g) rem &2 =
            divstep_f n (d,f rem &2 pow 20,g rem &2 pow 20) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divstep_fvec; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p /\ n pow 1 divides q
    ==> (x - p * a - q * b:int == x) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let DIVSTEP_GVEC_PARITY = prove
 (`!n d f g.
        n <= 20
        ==> divstep_gvec n (d,f,g) rem &2 =
            divstep_g n (d,f rem &2 pow 20,g rem &2 pow 20) rem &2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divstep_gvec; INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `n pow 1 divides p /\ n pow 1 divides q
    ==> (x - p * a - q * b:int == x) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC INT_DIVIDES_POW_LE_IMP THEN ASM_ARITH_TAC);;

let DIVSTEP_DVEC = prove
 (`(!d f g. divstep_dvec 0 (d,f,g) = d) /\
   (!n t. n <= 20
          ==> divstep_dvec (SUC n) t =
              if divstep_dvec n t >= &0 /\ divstep_gvec n t rem &2 = &1
              then &2 - divstep_dvec n t else &2 + divstep_dvec n t)`,
  REWRITE_TAC[FORALL_PAIR_THM; divstep_dvec; DIVSTEP_D] THEN
  SIMP_TAC[DIVSTEP_GVEC_PARITY]);;

let DIVSTEP_FVEC = prove
 (`(!d f g. divstep_fvec 0 (d,f,g) = f rem &2 pow 20 - &2 pow 41) /\
   (!n t. n <= 20
          ==> divstep_fvec (SUC n) t =
              if divstep_dvec n t >= &0 /\ divstep_gvec n t rem &2 = &1
              then divstep_gvec n t else divstep_fvec n t)`,
  REWRITE_TAC[FORALL_PAIR_THM; divstep_fvec; DIVSTEP_F; divstep_mat] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THENL [CONV_TAC INT_ARITH; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `d:int`; `f:int`; `g:int`] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[DIVSTEP_GVEC_PARITY] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[divstep_dvec; divstep_gvec] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 20 ==> 41 - n = (41 - SUC n) + 1`] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 20 ==> 62 - n = (62 - SUC n) + 1`] THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
  SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  INT_ARITH_TAC);;

let DIVSTEP_GVEC = prove
 (`(!d f g. divstep_gvec 0 (d,f,g) = g rem &2 pow 20 - &2 pow 62) /\
   (!n t. n <= 20
          ==> divstep_gvec (SUC n) t =
              if divstep_dvec n t >= &0 /\ divstep_gvec n t rem &2 = &1
              then (divstep_gvec n t - divstep_fvec n t) div &2
              else (divstep_gvec n t +
                    divstep_gvec n t rem &2 * divstep_fvec n t) div &2)`,
  REWRITE_TAC[FORALL_PAIR_THM; divstep_gvec; DIVSTEP_G; divstep_mat] THEN
  REWRITE_TAC[GSYM divstep_gvec] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  CONJ_TAC THENL [CONV_TAC INT_ARITH; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `d:int`; `f:int`; `g:int`] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[DIVSTEP_GVEC_PARITY] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[divstep_dvec; divstep_fvec; divstep_gvec] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 20 ==> 41 - n = 1 + (41 - SUC n)`] THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= 20 ==> 62 - n = 1 + (62 - SUC n)`] THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_1; GSYM INT_MUL_ASSOC] THEN
  REWRITE_TAC[INT_ARITH
   `(x - &2 * y - &2 * z) - (x' - &2 * y' - &2 * z'):int =
    (x - x') + &2 * ((y' + z') - (y + z))`] THEN
  REWRITE_TAC[INT_ARITH
   `(x - &2 * y - &2 * z) + b * (x' - &2 * y' - &2 * z'):int =
    (x + b * x') + &2 * --(b * (y' + z') + (y + z))`] THEN
  SIMP_TAC[INT_DIV_MUL_ADD; INT_OF_NUM_EQ; ARITH_EQ] THEN
  SIMP_TAC[imat_mul; VECTOR_2; ISUM_2; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  INT_ARITH_TAC);;

let DIVSTEP_FGVEC_PACK = prove
 (`!d f g. word_or (word_and (iword f) (word 1048575))
                   (word 18446741874686296064):int64 =
           iword(divstep_fvec 0 (d,f,g)) /\
           word_or (word_and (iword g) (word 1048575))
                   (word 13835058055282163712):int64 =
           iword(divstep_gvec 0 (d,f,g))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DIVSTEP_FVEC; DIVSTEP_GVEC;
              DIVSTEP_F; DIVSTEP_G; divstep_mat] THEN
  SIMP_TAC[imat_I; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  W(MP_TAC o PART_MATCH (rand o rand) WORD_ADD_OR o lhand o snd) THEN
  (ANTS_TAC THENL [CONV_TAC WORD_BLAST; DISCH_THEN(SUBST1_TAC o SYM)]) THEN
  REWRITE_TAC[INT_SUB] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[IWORD_INT_ADD] THEN
  CONV_TAC WORD_REDUCE_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[WORD_AND_MASK_WORD; GSYM(NUM_REDUCE_CONV `2 EXP 20 - 1`)] THEN
  REWRITE_TAC[WORD_IWORD; IWORD_EQ; GSYM INT_OF_NUM_CLAUSES; DIMINDEX_64] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  MATCH_MP_TAC INT_EQ_IMP_CONG THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!m:int. (x == y) (mod m) /\ n divides m ==> (x == y) (mod n)`) THEN
  EXISTS_TAC `(&2:int) pow dimindex(:64)` THEN REWRITE_TAC[VAL_IWORD_CONG] THEN
  REWRITE_TAC[DIMINDEX_64; GSYM INT_REM_EQ_0] THEN CONV_TAC INT_REDUCE_CONV);;

let DIVSTEP_FVEC_BOUNDS,DIVSTEP_GVEC_BOUNDS = (CONJ_PAIR o prove)
 (`(!n d f g.
        n <= 20
        ==> --(&2 pow 62) <= divstep_fvec n (d,f,g) /\
            divstep_fvec n (d,f,g) < &2 pow 62) /\
   (!n d f g.
        n <= 20
        ==> --(&2 pow 62) <= divstep_gvec n (d,f,g) /\
            divstep_gvec n (d,f,g) < &2 pow 62)`,
  REWRITE_TAC[AND_FORALL_THM; TAUT
   `(p ==> q) /\ (p ==> r) <=> p ==> q /\ r`] THEN
  REPLICATE_TAC 3 (GEN_REWRITE_TAC I [SWAP_FORALL_THM] THEN GEN_TAC) THEN
  REWRITE_TAC[divstep_dvec] THEN INDUCT_TAC THENL
   [REWRITE_TAC[DIVSTEP_FVEC; DIVSTEP_GVEC; ARITH] THEN
    MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_DIVISION) THEN
    MP_TAC(SPECL [`g:int`; `(&2:int) pow 20`] INT_DIVISION) THEN
    INT_ARITH_TAC;
    DISCH_THEN(ASSUME_TAC o MATCH_MP
     (ARITH_RULE `SUC n <= 20 ==> n <= 20`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_SIMP_TAC[DIVSTEP_FVEC; DIVSTEP_GVEC] THEN STRIP_TAC] THEN
  COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_LE_DIV_EQ; INT_DIV_LT_EQ;  INT_ARITH `(&0:int) < &2`] THEN
  DISJ_CASES_THEN SUBST1_TAC
   (SPEC `divstep_gvec n (d,f,g)` INT_REM_2_CASES) THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The code keeps c = (d - 1) / 2 instead of d, and floor(fuv / 2) instead   *)
(* of fuv, which makes the divstep a little shorter. These are cvec and hvec *)
(* here, with the obvious recurrences when d (and for gvec also f) is odd.   *)
(* ------------------------------------------------------------------------- *)

let divstep_cvec = define
 `divstep_cvec n (d,f,g) = (divstep_dvec n (d,f,g) - &1) div &2`;;

let divstep_hvec = define
 `divstep_hvec n (d,f,g) = divstep_fvec n (d,f,g) div &2`;;

let DIVSTEP_DVEC_ODD = prove
 (`!n d f g. d rem &2 = &1 ==> divstep_dvec n (d,f,g) rem &2 = &1`,
  SIMP_TAC[divstep_dvec; DIVSTEP_D_PARITY]);;

let DIVSTEP_FVEC_ODD = prove
 (`!n d f g. n <= 20 /\ f rem &2 = &1 ==> divstep_fvec n (d,f,g) rem &2 = &1`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DIVSTEP_FVEC_PARITY] THEN
  MATCH_MP_TAC DIVSTEP_F_ODD THEN
  MP_TAC(SPECL [`f:int`; `&2:int`; `20`; `1`] INT_REM_REM_POW_MIN) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[INT_POW_1]);;

let DIVSTEP_DVEC_CVEC = prove
 (`!n d f g. d rem &2 = &1
             ==> divstep_dvec n (d,f,g) = &2 * divstep_cvec n (d,f,g) + &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divstep_cvec] THEN
  MATCH_MP_TAC INT_ODD_DIV2_SUB1 THEN ASM_SIMP_TAC[DIVSTEP_DVEC_ODD]);;

let DIVSTEP_CVEC = prove
 (`(!d f g. divstep_cvec 0 (d,f,g) = (d - &1) div &2) /\
   (!n d f g.
        n <= 20 /\ d rem &2 = &1
        ==> divstep_cvec (SUC n) (d,f,g) =
            if divstep_cvec n (d,f,g) >= &0 /\
               divstep_gvec n (d,f,g) rem &2 = &1
            then --(divstep_cvec n (d,f,g))
            else divstep_cvec n (d,f,g) + &1)`,
  CONJ_TAC THENL
   [REWRITE_TAC[divstep_cvec; divstep_dvec; DIVSTEP_D]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`SUC n`; `d:int`; `f:int`; `g:int`] DIVSTEP_DVEC_CVEC) THEN
  ASM_SIMP_TAC[DIVSTEP_DVEC] THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DVEC_CVEC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ARITH `&2 * c + &1 >= &0 <=> c:int >= &0`] THEN
  COND_CASES_TAC THEN INT_ARITH_TAC);;

let DIVSTEP_HVEC = prove
 (`(!d f g. divstep_hvec 0 (d,f,g) = (f rem &2 pow 20 - &2 pow 41) div &2) /\
   (!n d f g.
        n <= 20 /\ d rem &2 = &1
        ==> divstep_hvec (SUC n) (d,f,g) =
            if divstep_cvec n (d,f,g) >= &0 /\
               divstep_gvec n (d,f,g) rem &2 = &1
            then divstep_gvec n (d,f,g) div &2
            else divstep_hvec n (d,f,g))`,
  CONJ_TAC THENL [REWRITE_TAC[divstep_hvec; DIVSTEP_FVEC]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[divstep_hvec; DIVSTEP_FVEC] THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DVEC_CVEC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INT_ARITH `&2 * c + &1 >= &0 <=> c:int >= &0`] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let DIVSTEP_GVEC_H = prove
 (`!n d f g.
        n <= 20 /\ d rem &2 = &1 /\ f rem &2 = &1
        ==> divstep_gvec (SUC n) (d,f,g) =
            divstep_gvec n (d,f,g) div &2 -
            (if divstep_gvec n (d,f,g) rem &2 = &1
             then if divstep_cvec n (d,f,g) < &0
                  then --(divstep_hvec n (d,f,g)) - &1
                  else divstep_hvec n (d,f,g)
             else &0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[DIVSTEP_GVEC; divstep_hvec] THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DVEC_CVEC) THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_FVEC_ODD) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`divstep_cvec n (d,f,g)`,`c:int`) THEN
  SPEC_TAC(`divstep_dvec n (d,f,g)`,`e:int`) THEN
  SPEC_TAC(`divstep_fvec n (d,f,g)`,`x:int`) THEN
  SPEC_TAC(`divstep_gvec n (d,f,g)`,`y:int`) THEN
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

let DIVSTEP_CVEC_BOUND = prove
 (`!n d f g. d rem &2 = &1
             ==> &2 * abs(divstep_cvec n (d,f,g)) <= abs(d) + &2 * &n + &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DVEC_BOUND) THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_DVEC_CVEC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC);;

let DIVSTEP_HGVEC_PACK = prove
 (`!d f g. word_or (word_subword (iword f:int64) (1,19))
                   (word 18446742974197923840):int64 =
           iword(divstep_hvec 0 (d,f,g)) /\
           word_or (word_and (iword g) (word 1048575))
                   (word 13835058055282163712):int64 =
           iword(divstep_gvec 0 (d,f,g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DIVSTEP_FGVEC_PACK] THEN
  REWRITE_TAC[divstep_hvec] THEN
  W(MP_TAC o PART_MATCH (rand o rand) WORD_ISHR_1_IWORD o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DIVSTEP_FVEC] THEN
    MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_DIVISION) THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[GSYM DIVSTEP_FGVEC_PACK] THEN CONV_TAC WORD_BLAST);;

let DIVSTEP_CVEC_PACK = prove
 (`!d f g. abs(d) < &2 pow 62 /\ d rem &2 = &1
           ==> word_ishr (iword d) 1:int64 = iword(divstep_cvec 0 (d,f,g))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[divstep_cvec; divstep_dvec; DIVSTEP_D] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WORD_ISHR_1_IWORD o lhand o snd) THEN
  ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&0:int` THEN
  MP_TAC(SPECL [`d:int`; `&2:int`] INT_DIVISION) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let WORD_DIVSTEP_D_RECOVER = prove
 (`!n d f g.
        d rem &2 = &1
        ==> word_add (word_add (iword((divstep_d n (d,f,g) - &1) div &2))
                               (iword((divstep_d n (d,f,g) - &1) div &2)))
                     (word 1):int64 =
            iword(divstep_d n (d,f,g))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `divstep_d n (d,f,g)` INT_ODD_DIV2_SUB1) THEN
  ASM_REWRITE_TAC[DIVSTEP_D_PARITY] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THEN
  SPEC_TAC(`(divstep_d n (d,f,g) - &1) div &2`,`y:int`) THEN GEN_TAC THEN
  REWRITE_TAC[IWORD_INT_ADD; IWORD_INT_MUL; GSYM WORD_IWORD] THEN
  SPEC_TAC(`iword y:int64`,`x:int64`) THEN GEN_TAC THEN
  CONV_TAC WORD_RULE);;

let RENAME_DFG_TAC d0 f0 g0 =
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
  SPEC_TAC(`f:int`,f0) THEN
  SPEC_TAC(`g:int`,g0) THEN
  SPEC_TAC(`d:int`,d0) THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[]
   (`read X1 s = iword((a - &1) div &2) ==> ?a'. a = a'`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:int`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[]
   (`read X2 s = iword a ==> ?a'. a = a'`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `f:int`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (MESON[]
   (`read X3 s = iword a ==> ?a'. a = a'`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th));;

let DIVSTEP_MAT_UNPACK_20 = prove
 (`word_sxfrom 20
    (word_subword (word_add (iword(divstep_fvec 20 (d,f,g)):int64)
                            (word 1048576))
                  (21,21)):int64 =
   iword(--(divstep_mat 20 (d,f rem &2 pow 20,g rem &2 pow 20)$1$1)) /\
   word_ishr (word_add (iword (divstep_fvec 20 (d,f,g))) (word 2199024304128))
             42:int64 =
   iword(--(divstep_mat 20 (d,f rem &2 pow 20,g rem &2 pow 20)$1$2)) /\
   word_sxfrom 20
    (word_subword (word_add (iword(divstep_gvec 20 (d,f,g)):int64)
                            (word 1048576))
                  (21,21)):int64 =
   iword(--(divstep_mat 20 (d,f rem &2 pow 20,g rem &2 pow 20)$2$1)) /\
   word_ishr (word_add (iword (divstep_gvec 20 (d,f,g))) (word 2199024304128))
             42:int64 =
   iword(--(divstep_mat 20 (d,f rem &2 pow 20,g rem &2 pow 20)$2$2))`,
  MP_TAC(GENL [`x:int64`; `pos:num`]
   (ISPECL [`x:int64`; `pos:num`; `21`] WORD_SXFROM_SUBWORD_AS_ISHR_SHL)) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(fun th -> SIMP_TAC[th; ARITH]) THEN
  REWRITE_TAC[WORD_RULE `word_add (iword x) (word y) = iword(x + &y)`] THEN
  REWRITE_TAC[WORD_SHL_IWORD] THEN
  REWRITE_TAC[divstep_fvec; divstep_gvec] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[INT_ARITH
   `&2 pow 22 * (l - &2 pow 21 * m - &2 pow 42 * h + z):int =
    &2 pow 64 * --h + &2 pow 43 * --m + &2 pow 22 * (l + z)`] THEN
  REWRITE_TAC[INT_ARITH
   `l - &2 pow 21 * m - &2 pow 42 * h + z:int =
    &2 pow 42 * --h + &2 pow 21 * --m + (l + z)`] THEN
  ONCE_REWRITE_TAC[GSYM IWORD_REM_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; INT_REM_MUL_ADD] THEN
  REWRITE_TAC[GSYM DIMINDEX_64; IWORD_REM_SIZE] THEN
  REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC lemma1 ORELSE MATCH_MP_TAC lemma2) THEN
  MP_TAC(SPECL [`20`; `(d:int,f rem &2 pow 20,g rem &2 pow 20)`]
        DIVSTEP_MAT_BOUNDS) THEN
  MP_TAC(SPECL [`(&2:int) pow 20`; `20`; `d:int`; `f rem &2 pow 20`;
                `g rem &2 pow 20`] DIVSTEP_F_BOUNDS) THEN
  MP_TAC(SPECL [`(&2:int) pow 20`; `20`; `d:int`; `f rem &2 pow 20`;
                `g rem &2 pow 20`] DIVSTEP_G_BOUNDS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_REM_POS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_LT_REM) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 20`] INT_REM_POS) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 20`] INT_LT_REM) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let DIVSTEP_MAT_UNPACK_19 = prove
 (`word_sxfrom 20
    (word_subword (word_add (iword(divstep_fvec 19 (d,f,g)):int64)
                            (word 1048576))
                  (22,21)):int64 =
   iword(--(divstep_mat 19 (d,f rem &2 pow 20,g rem &2 pow 20)$1$1)) /\
   word_ishr (word_add (iword(divstep_fvec 19 (d,f,g)):int64)
                       (word 2199024304128)) 43:int64 =
   iword(--(divstep_mat 19 (d,f rem &2 pow 20,g rem &2 pow 20)$1$2)) /\
   word_sxfrom 20
    (word_subword (word_add (iword(divstep_gvec 19 (d,f,g)):int64)
                            (word 1048576))
                  (22,21)):int64 =
   iword(--(divstep_mat 19 (d,f rem &2 pow 20,g rem &2 pow 20)$2$1)) /\
   word_ishr (word_add (iword(divstep_gvec 19 (d,f,g)):int64)
                       (word 2199024304128)) 43:int64 =
   iword(--(divstep_mat 19 (d,f rem &2 pow 20,g rem &2 pow 20)$2$2))`,
  MP_TAC(GENL [`x:int64`; `pos:num`]
   (ISPECL [`x:int64`; `pos:num`; `21`] WORD_SXFROM_SUBWORD_AS_ISHR_SHL)) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(fun th -> SIMP_TAC[th; ARITH]) THEN
  REWRITE_TAC[WORD_RULE `word_add (iword x) (word y) = iword(x + &y)`] THEN
  REWRITE_TAC[WORD_SHL_IWORD] THEN
  REWRITE_TAC[divstep_fvec; divstep_gvec] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[INT_ARITH
   `&2 pow 21 * (l - &2 pow 22 * m - &2 pow 43 * h + z):int =
    &2 pow 64 * --h + &2 pow 43 * --m + &2 pow 21 * (l + z)`] THEN
  REWRITE_TAC[INT_ARITH
   `l - &2 pow 22 * m - &2 pow 43 * h + z:int =
    &2 pow 43 * --h + &2 pow 22 * --m + (l + z)`] THEN
  ONCE_REWRITE_TAC[GSYM IWORD_REM_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; INT_REM_MUL_ADD] THEN
  REWRITE_TAC[GSYM DIMINDEX_64; IWORD_REM_SIZE] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC lemma1 THEN
  MP_TAC(SPECL [`19`; `(d:int,f rem &2 pow 20,g rem &2 pow 20)`]
        DIVSTEP_MAT_BOUNDS) THEN
  MP_TAC(SPECL [`(&2:int) pow 20`; `19`; `d:int`; `f rem &2 pow 20`;
                `g rem &2 pow 20`] DIVSTEP_F_BOUNDS) THEN
  MP_TAC(SPECL [`(&2:int) pow 20`; `19`; `d:int`; `f rem &2 pow 20`;
                `g rem &2 pow 20`] DIVSTEP_G_BOUNDS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_REM_POS) THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 20`] INT_LT_REM) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 20`] INT_REM_POS) THEN
  MP_TAC(SPECL [`g:int`; `(&2:int) pow 20`] INT_LT_REM) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let DIVSTEP_HVEC_FVEC_UNPACK = prove
 (`!n d f g.
     n <= 20
     ==> word_add (iword(divstep_hvec n (d,f,g))) (word 524288):int64 =
         word_ishr (word_add (iword(divstep_fvec n (d,f,g))) (word 1048576))
                   1 /\
         word_add (iword(divstep_hvec n (d,f,g))) (word 1099512152064):int64 =
         word_ishr (word_add (iword(divstep_fvec n (d,f,g)))
                             (word 2199024304128)) 1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `d:int`; `f:int`; `g:int`] DIVSTEP_FVEC_BOUNDS) THEN
  ASM_REWRITE_TAC[divstep_hvec] THEN
  SPEC_TAC(`divstep_fvec n (d,f,g)`,`x:int`) THEN GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[WORD_IWORD; GSYM IWORD_INT_ADD] THEN
  CONJ_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WORD_ISHR_1_IWORD o rand o snd) THEN
  (ANTS_TAC THENL [ASM_INT_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  REWRITE_TAC[INT_ARITH `x + &1048576:int = &2 * &524288 + x`;
              INT_ARITH `x + &2199024304128:int = &2 * &1099512152064 + x`] THEN
  REWRITE_TAC[INT_DIV2_LINEAR] THEN INT_ARITH_TAC);;

let DIVSTEP_MAT_UNPACK_20H = prove
 (`word_sxfrom 20
    (word_subword (word_add (iword(divstep_hvec 20 (d,f,g)):int64)
                            (word 524288))
                  (20,21)):int64 =
   iword(--(divstep_mat 20 (d,f rem &2 pow 20,g rem &2 pow 20)$1$1)) /\
   word_ishr (word_add (iword (divstep_hvec 20 (d,f,g)))
                       (word 1099512152064)) 41:int64 =
   iword(--(divstep_mat 20 (d,f rem &2 pow 20,g rem &2 pow 20)$1$2))`,
  SIMP_TAC[DIVSTEP_HVEC_FVEC_UNPACK; ARITH_LE; ARITH_LT] THEN
  REWRITE_TAC[WORD_BLAST
   `word_sxfrom 20 (word_subword (word_ishr (y:int64) 1) (20,21)):int64 =
    word_sxfrom 20 (word_subword y (21,21))`;
   WORD_BLAST `word_ishr (word_ishr (y:int64) 1) 41 = word_ishr y 42`] THEN
  REWRITE_TAC[DIVSTEP_MAT_UNPACK_20]);;

let DIVSTEP_MAT_UNPACK_19H = prove
 (`word_sxfrom 20
    (word_subword (word_add (iword(divstep_hvec 19 (d,f,g)):int64)
                            (word 524288))
                  (21,21)):int64 =
   iword(--(divstep_mat 19 (d,f rem &2 pow 20,g rem &2 pow 20)$1$1)) /\
   word_ishr (word_add (iword (divstep_hvec 19 (d,f,g)))
                       (word 1099512152064)) 42:int64 =
   iword(--(divstep_mat 19 (d,f rem &2 pow 20,g rem &2 pow 20)$1$2))`,
  SIMP_TAC[DIVSTEP_HVEC_FVEC_UNPACK; ARITH_LE; ARITH_LT] THEN
  REWRITE_TAC[WORD_BLAST
   `word_sxfrom 20 (word_subword (word_ishr (y:int64) 1) (21,21)):int64 =
    word_sxfrom 20 (word_subword y (22,21))`;
   WORD_BLAST `word_ishr (word_ishr (y:int64) 1) 42 = word_ishr y 43`] THEN
  REWRITE_TAC[DIVSTEP_MAT_UNPACK_19]);;

let hb_neon_vars =
  ["m00";"m01";"m10";"m11";"q0";"q1";"q2";"q3";"q4";"q5";"q6";"q7";
   "q16";"q17";"q18";"q19";"q20";"q21";"y0";"y1";"B"];;

let hb_neon_var v = let n = fst(dest_var v) in
  (String.length n > 2 && String.sub n 0 2 = "hn") || mem n hb_neon_vars;;

let HB_RULE_ASSUM_TAC rule =
  RULE_ASSUM_TAC
    (fun th -> if exists hb_neon_var (frees(concl th)) then th else rule th);;

let IWORD_CASES_ABS = prove
 (`!m. (if m < &0 then word_neg(iword m) else iword m) = iword(abs m)`,
  GEN_TAC THEN REWRITE_TAC[GSYM IWORD_INT_NEG] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  ASM_INT_ARITH_TAC);;

let HINV_INT_VAL_WORD_NOT = prove
 (`!x:int64. &(val(word_not x)):int = &2 pow 64 - &1 - &(val x)`,
  GEN_TAC THEN
  REWRITE_TAC[INT_ARITH `a:int = b - &1 - c <=> a + c + &1 = b`] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; VAL_WORD_NOT; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:int64` VAL_BOUND_64) THEN ARITH_TAC);;

let HINV_VAL_IWORD64 = prove
 (`!x. &(val(iword x:int64)):int = x rem &2 pow 64`,
  GEN_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN
  EXISTS_TAC `(&2:int) pow 64` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `iword x:int64` VAL_BOUND_64) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_POW] THEN
    MP_TAC(SPECL [`x:int`; `(&2:int) pow 64`] INT_DIVISION) THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    MATCH_MP_TAC(INTEGER_RULE
     `(a:int == x) (mod n) /\ (b == x) (mod n) ==> (a == b) (mod n)`) THEN
    REWRITE_TAC[INT_REM_MOD_SELF] THEN
    REWRITE_TAC[REWRITE_RULE[DIMINDEX_64]
     (INST_TYPE [`:64`,`:N`] VAL_IWORD_CONG)]]);;

let HINV_WORDS2_CONG = prove
 (`!f. (&(val(iword f:int64)) + &2 pow 64 * &(val(iword(f div &2 pow 64):int64))
        == f) (mod (&2 pow 128))`,
  GEN_TAC THEN REWRITE_TAC[HINV_VAL_IWORD64] THEN
  MP_TAC(SPECL [`f:int`; `(&2:int) pow 64`] INT_DIVISION_SIMP) THEN
  MP_TAC(SPECL [`f div &2 pow 64`; `(&2:int) pow 64`] INT_REM_MOD_SELF) THEN
  REWRITE_TAC[INT_ARITH `(&2:int) pow 128 = &2 pow 64 * &2 pow 64`] THEN
  SPEC_TAC(`(f div &2 pow 64) rem &2 pow 64`,`qr:int`) THEN
  SPEC_TAC(`f rem &2 pow 64`,`r:int`) THEN
  SPEC_TAC(`f div &2 pow 64`,`q:int`) THEN
  SPEC_TAC(`(&2:int) pow 64`,`n:int`) THEN
  CONV_TAC INTEGER_RULE);;

let HINV_DIGIT_TERM = prove
 (`!m f:int.
     abs m <= &2 pow 59
     ==> (&(val(if m < &0 then iword(abs m) else word 0:int64)) +
          (&(val(if m < &0 then word_not(iword f) else iword f:int64)) +
           &2 pow 64 *
           &(val(if m < &0 then word_not(iword(f div &2 pow 64))
                 else iword(f div &2 pow 64):int64))) *
          &(val(iword(abs m):int64))
          == m * f) (mod (&2 pow 128))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `f:int` HINV_WORDS2_CONG) THEN
  SUBGOAL_THEN `&(val(iword(abs m):int64)):int = abs m` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_VAL_IWORD THEN REWRITE_TAC[DIMINDEX_64] THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[HINV_INT_VAL_WORD_NOT; VAL_WORD_0] THENL
   [ASM_SIMP_TAC[INT_ARITH `m:int < &0 ==> abs m = --m`];
    ASM_SIMP_TAC[INT_ARITH `~(m:int < &0) ==> abs m = m`]] THEN
  REWRITE_TAC[INT_ARITH `(&2:int) pow 128 = &2 pow 64 * &2 pow 64`] THEN
  SPEC_TAC(`&(val(iword(f div &2 pow 64):int64)):int`,`b:int`) THEN
  SPEC_TAC(`&(val(iword f:int64)):int`,`a:int`) THEN
  SPEC_TAC(`(&2:int) pow 64`,`n:int`) THEN
  CONV_TAC INTEGER_RULE);;

let HINV_EXTR59 = prove
 (`!(h:int64) (l:int64) (y:int).
     (&(val l) + &2 pow 64 * &(val h) == &2 pow 59 * y) (mod (&2 pow 128))
     ==> word_subword (word_join h l:int128) (59,64):int64 = iword y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[int_congruent] THEN
  DISCH_THEN(X_CHOOSE_TAC `k:int`) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[WORD_IWORD; IWORD_EQ; DIMINDEX_64] THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; VAL_WORD_JOIN; DIMINDEX_64; DIMINDEX_128] THEN
  REWRITE_TAC[ARITH_RULE `MIN 64 64 = 64`] THEN
  SUBGOAL_THEN
   `(2 EXP 64 * val(h:int64) + val(l:int64)) MOD 2 EXP 128 =
    2 EXP 64 * val h + val l`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `h:int64` VAL_BOUND_64) THEN
    MP_TAC(ISPEC `l:int64` VAL_BOUND_64) THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_DIV] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN
   `(&2 pow 64 * &(val(h:int64)) + &(val(l:int64))) div &2 pow 59 =
    y + &2 pow 69 * k`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INT_DIV_UNIQ THEN EXISTS_TAC `&0:int` THEN
    CONV_TAC INT_REDUCE_CONV THEN
    POP_ASSUM MP_TAC THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    REWRITE_TAC[INT_CONG_LREM] THEN
    REWRITE_TAC[INT_ARITH `(&2:int) pow 69 = &2 pow 64 * &2 pow 5`] THEN
    SPEC_TAC(`(&2:int) pow 64`,`n:int`) THEN
    CONV_TAC INTEGER_RULE]);;

let HINV_NOCARRY = prove
 (`!c (s:int64) (a:int64) (b:int64) (ma:int64) (mb:int64).
     &2 pow 64 * &(bitval c) + &(val s):real =
     &(val(word_and a ma)) + &(val(word_and b mb))
     ==> val a <= 576460752303423488 ==> val b <= 576460752303423488
     ==> ~c`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `ma:int64`] (CONJUNCT1 VAL_WORD_AND_LE)) THEN
  MP_TAC(ISPECL [`b:int64`; `mb:int64`] (CONJUNCT1 VAL_WORD_AND_LE)) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  BOOL_CASES_TAC `c:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  MP_TAC(SPEC `val(s:int64)` REAL_POS) THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

let HINV_DIGITS_ROW_TAC (sl,sh) (ma,mb) (fv,gv) =
  let gl = subst [sl,`sl:int64`; sh,`sh:int64`; ma,`ma:int`; mb,`mb:int`;
                  fv,`fv:int`; gv,`gv:int`]
   `(&(val(sl:int64)) + &2 pow 64 * &(val(sh:int64)):int ==
     (ma:int) * (fv:int) + (mb:int) * (gv:int)) (mod (&2 pow 128))` in
  let abs_hyp m =
    mk_binop `(<=):int->int->bool` (mk_comb(`abs:int->int`,m))
      `(&2:int) pow 59` in
  SUBGOAL_THEN gl ASSUME_TAC THENL
   [MP_TAC(MP (SPECL [ma; fv] HINV_DIGIT_TERM) (ASSUME (abs_hyp ma))) THEN
    MP_TAC(MP (SPECL [mb; gv] HINV_DIGIT_TERM) (ASSUME (abs_hyp mb))) THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(r:int == x + y) (mod n)
      ==> (y == b) (mod n) ==> (x == a) (mod n) ==> (r == a + b) (mod n)`) THEN
    REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
    REWRITE_TAC[INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
    REWRITE_TAC[int_add_th; int_sub_th; int_mul_th; int_pow_th;
                int_of_num_th] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC;
    ALL_TAC];;

let HINV_NOCARRY_TAC c =
  FIRST_ASSUM(MP_TAC o MATCH_MP HINV_NOCARRY o check
   (fun th -> let t = concl th in
              is_eq t && can (find_term ((=) c)) (lhs t)));;

let HINV_INSERT_ZX = prove
 (`!(a:int64) (b:int64). (word_insert (word_zx a:int128) (64,64) b:int128) =
   word_join b a`,
  CONV_TAC WORD_BLAST);;

let HINV_JOIN_EQ = prove
 (`!(p:int64) (q:int64) (a:int64) (b:int64).
     (word_join p q:int128) = word_join a b <=> p = a /\ q = b`,
  REPEAT GEN_TAC THEN EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  DISCH_THEN(fun th ->
    MP_TAC(AP_TERM `\w:int128. (word_subword w (64,64):int64)` th) THEN
    MP_TAC(AP_TERM `\w:int128. (word_subword w (0,64):int64)` th)) THEN
  CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN CONV_TAC WORD_BLAST);;

let HINV_BYTES128_SPLIT = prove
 (`!(x:int64) s (a:int64) (b:int64).
     read (memory :> bytes128 x) s = word_join a b
     ==> read (memory :> bytes64 x) s = b /\
         read (memory :> bytes64 (word_add x (word 8))) s = a`,
  REWRITE_TAC[el 1 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[HINV_JOIN_EQ] THEN MESON_TAC[]);;

let HINV_UV_CONG = prove
 (`!p v0 n f g f' u v u' m0 m1 mu:int.
     coprime(&2,p) /\
     m0 * f + m1 * g = &2 pow 59 * f' /\
     (v0 * f == n * u) (mod p) /\ (v0 * g == n * v) (mod p) /\
     &2 pow 60 * u' = &2 * (m0 * u + m1 * v) + mu * p
     ==> (v0 * f' == n * u') (mod p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!e:int. coprime(e,p) /\ (e * x == e * y) (mod p) ==> (x == y) (mod p)`) THEN
  EXISTS_TAC `(&2:int) pow 60` THEN
  ASM_REWRITE_TAC[INT_COPRIME_LPOW] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN DISCH_THEN(K ALL_TAC) THEN
  CONV_TAC INTEGER_RULE);;

let HINV_UV_BOUND = prove
 (`!p u v u' m0 m1 mu B:int.
     abs m0 + abs m1 <= &2 pow 59 /\ abs u <= B /\ abs v <= B /\
     &0 <= p /\ &0 <= mu /\ mu < &2 pow 60 /\
     &2 pow 60 * u' = &2 * (m0 * u + m1 * v) + mu * p
     ==> abs u' <= B + p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC INT_LE_LCANCEL_IMP THEN EXISTS_TAC `(&2:int) pow 60` THEN
  REWRITE_TAC[INT_LT_POW2] THEN
  SUBGOAL_THEN `(&2:int) pow 60 * abs u' = abs(&2 pow 60 * u')` SUBST1_TAC THENL
   [REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
  SUBGOAL_THEN `abs(m0 * u:int) <= abs m0 * B /\ abs(m1 * v:int) <= abs m1 * B`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INT_ABS_MUL] THEN CONJ_TAC THEN
    MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[INT_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(abs m0 + abs m1) * B:int <= &2 pow 59 * B /\ mu * p:int <= &2 pow 60 * p /\
    &0 <= mu * p`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC INT_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC;
      MATCH_MP_TAC INT_LE_RMUL THEN ASM_SIMP_TAC[INT_LT_IMP_LE];
      MATCH_MP_TAC INT_LE_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let HINV_UV_DIVIDES = prove
 (`!p u v u' m0 mu.
     coprime(&2,p) /\ p divides u /\
     &2 pow 60 * u' = &2 * (m0 * u + &0 * v) + mu * p
     ==> p divides u'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!e:int. coprime(e,p) /\ p divides (e * x) ==> p divides x`) THEN
  EXISTS_TAC `(&2:int) pow 60` THEN ASM_REWRITE_TAC[INT_COPRIME_LPOW] THEN
  UNDISCH_TAC `(p:int) divides u` THEN CONV_TAC INTEGER_RULE);;

let HINV_IVAL_IWORD_REM2 = prove
 (`!x. ival(iword x:int64) rem &2 = x rem &2`,
  GEN_TAC THEN REWRITE_TAC[INT_REM_EQ] THEN
  MP_TAC(ISPEC `x:int` (INST_TYPE [`:64`,`:N`] IVAL_IWORD_CONG)) THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  SUBGOAL_THEN `(&2:int) pow 64 = &2 * &2 pow 63` SUBST1_TAC THENL
   [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  SPEC_TAC(`(&2:int) pow 63`,`e:int`) THEN
  SPEC_TAC(`ival(iword x:int64)`,`y:int`) THEN
  SPEC_TAC(`&2:int`,`c:int`) THEN
  CONV_TAC INTEGER_RULE);;

let HINV_IVAL_IWORD_CONG59 = prove
 (`!x. (ival(iword x:int64) == x) (mod (&2 pow 59))`,
  GEN_TAC THEN
  MP_TAC(ISPEC `x:int` (INST_TYPE [`:64`,`:N`] IVAL_IWORD_CONG)) THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  SUBGOAL_THEN `(&2:int) pow 64 = &2 pow 59 * &2 pow 5` SUBST1_TAC THENL
   [CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  SPEC_TAC(`(&2:int) pow 5`,`e:int`) THEN
  SPEC_TAC(`(&2:int) pow 59`,`b:int`) THEN
  SPEC_TAC(`ival(iword x:int64)`,`y:int`) THEN
  CONV_TAC INTEGER_RULE);;

let HINV_TWICE_59 = prove
 (`!x y:int. x = &2 pow 59 * y ==> &2 * x = &2 pow 60 * y`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[INT_MUL_ASSOC] THEN CONV_TAC INT_REDUCE_CONV);;

let HINV_BYTES128_SPLIT16 = prove
 (`!(x:int64) s (a:int64) (b:int64).
     read (memory :> bytes128 (word_add x (word 16))) s = word_join a b
     ==> read (memory :> bytes64 (word_add x (word 16))) s = b /\
         read (memory :> bytes64 (word_add x (word 24))) s = a`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP HINV_BYTES128_SPLIT) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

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

let HINV_Q_FROM_64_TAC s offs =
  MAP_EVERY (fun k ->
     let tm = subst [mk_small_numeral k,`n:num`;
                     mk_var(s,`:armstate`),`s:armstate`]
       `read (memory :> bytes128 (word_add stackpointer (word n))) s` in
     MP_TAC(HINV_MEMORY_MERGE_CONV tm) THEN ASM_REWRITE_TAC[] THEN
     DISCH_TAC) offs;;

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

let HINV_IVAL_LOW_CONG = prove
 (`!w ws. (ival(w:int64) == &(bignum_of_wordlist (CONS w ws)))
          (mod (&2 pow 59))`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC(INTEGER_RULE
   `!x y a b:int. (x == y) (mod (a * b)) ==> (x == y) (mod a)`) THEN
  EXISTS_TAC `(&2 pow 5):int` THEN REWRITE_TAC[GSYM INT_POW_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  MP_TAC(ISPEC `w:int64` IVAL_VAL_CONG) THEN
  REWRITE_TAC[DIMINDEX_64; bignum_of_wordlist; GSYM INT_OF_NUM_CLAUSES] THEN
  SPEC_TAC(`(&2 pow 64):int`,`m:int`) THEN CONV_TAC INTEGER_RULE);;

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

(* UV-only variant of hneon_results for the final update (no f and g). *)

let hneon_results_uv kp l uvregs uvq (m00,m01,m10,m11) bv pnum s asl =
  let defs = hneon_defs asl in
  let lfn = HCB_LOCAL (hneon_lfn0 l [uvq] [m00;m01;m10;m11]) defs in
  let qv n = rand(concl(hneon_find_read s n asl)) in
  let elems t = match t with
     Comb(Comb(_,Comb(Comb(_,e3),e2)),Comb(Comb(_,e1),e0)) -> [e0;e1;e2;e3]
   | _ -> failwith "hneon_results_uv: elems" in
  let rowouts regs row = List.concat (map (fun q -> let es = elems (qv q) in
                           [el row es; el (2+row) es]) regs) in
  let canon regs = mk_list(map qv regs,`:int128`) in
  let uvc = canon uvregs in
  let xsum_of xs = isum_terms (map (fun i -> let x = el i xs in
       if i = 0 then x else mk_binop `( * ):int->int->int` (ipw (30*i))
         x) (0--l)) in
  let uexp = HINV_VAL_CONV (hneon_val l uvq 0)
  and vexp = HINV_VAL_CONV (hneon_val l uvq 1) in
  let uvrow r ma mb =
    let cbs = map (apply lfn) (rowouts uvregs r) in
    let chain = hneon_chain_terms l (hneon_cb_value (last cbs)) in
    let xs = map fst chain and cs = map snd chain in
    let m0,m1 = hneon_mont_atoms xs in
    let ringth = HNEON_MONT_RING_RULE (xsum_of xs) ma mb uexp vexp m0 m1 pnum in
    let ile = `(<=):int->int->bool` and iabs = `abs:int->int` in
    let matb = ASSUME(mk_binop ile
        (mk_binop `(+):int->int->int`
         (mk_comb(iabs,mk_comb(`ival:int64->int`,ma)))
                                       (mk_comb(iabs,
                                                mk_comb(`ival:int64->int`,mb))))
        `(&2:int) pow 59`) in
    let ub = ASSUME(mk_binop ile (mk_comb(iabs,hneon_val l uvq 0)) bv)
    and vb = ASSUME(mk_binop ile (mk_comb(iabs,hneon_val l uvq 1)) bv) in
    let pnn = EQT_ELIM(INT_REDUCE_CONV(mk_binop ile `&0:int` pnum)) in
    let bpb =
      ASSUME(mk_binop ile (mk_binop `(+):int->int->int` bv pnum) (ipw(30*l))) in
    let absth =
      MATCH_MP HINV_MONT_ABS
        (end_itlist CONJ [ringth; matb; ub; vb; pnn; bpb]) in
    let c01 = HNEON_MONT_LOW kp xs cs m0 m1 in
    let mrow = HNEON_MROW_RULE l cbs xs cs c01 absth in
    let fin = MATCH_MP HINV_MONT_EXISTS (CONJ mrow ringth) in
    let valc = HNEON_VALC (hneon_val l uvc r) in
    cbs, PURE_REWRITE_RULE[SYM valc] fin in
  let ucbs0,uv0 = uvrow 0 m00 m01 and ucbs1,uv1 = uvrow 1 m10 m11 in
  let uvnorm = HNEON_NORM_THM l uvc (butlast ucbs0 @ butlast ucbs1) in
  [uvnorm; uv0; uv1];;

let HNEON_FINISH_UV_K_TAC kp l uvregs uvq ms bv pnum : tactic =
  fun (asl,w) ->
    let s = match find_term (fun t -> match t with
               Comb(Comb(Const("read",_),Const("PC",_)),s) -> true | _ ->
                 false) w with
             Comb(_,s) -> s | _ -> failwith "HNEON_FINISH_UV_TAC: state" in
    let res = hneon_results_uv kp l uvregs uvq ms bv pnum s asl in
    let reads = filter (fun th -> let c = concl th in is_eq c &&
                  (match lhs c with Comb(Comb(Const("read",_),_),s') ->
                    s' = s | _ -> false))
                (map snd asl) in
    (REWRITE_TAC reads THEN REWRITE_TAC res) (asl,w);;

let HNEON_FINISH_UV_TAC l = HNEON_FINISH_UV_K_TAC None l;;

(* The final conversion to words and the reduction mod p. *)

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

let HINV_W32_FROM_Q_TAC s offs =
  MAP_EVERY (fun k ->
    let tm = subst [mk_small_numeral k,`n:num`;
                    mk_var(s,`:armstate`),`s:armstate`]
       `read (memory :> bytes128 (word_add stackpointer (word n))) s` in
    FIRST_ASSUM(MP_TAC o MATCH_MP HINV_BYTES128_W32 o
                check (fun th -> is_eq(concl th) && lhs(concl th) = tm)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV HINV_ADDR_NORM_CONV)) THEN
    STRIP_TAC) offs;;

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

let HINV_ADD16P_CONG = INTEGER_RULE `!x p:int. (x + &16 * p == x) (mod p)`;;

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
(* The final phase: the sign fix of the last matrix, the final update of u   *)
(* and v, the final reduction and the mathematics of the result.             *)
(* ------------------------------------------------------------------------- *)

let HINV_MADD_IWORD = prove
 (`!a b c d:int.
     word(val(word(0 + val(iword a:int64) * val(iword b:int64)):int64) +
          val(iword c:int64) * val(iword d:int64)):int64 =
     iword(a * b + c * d)`,
  REWRITE_TAC[IWORD_INT_ADD; IWORD_INT_MUL; ADD_CLAUSES] THEN
  REWRITE_TAC[WORD_ADD; WORD_MUL; WORD_VAL]);;

let HINV_CNEG_IWORD = prove
 (`!b x. word_sub (word_xor (iword x) (word_neg(word(bitval b))))
                  (word_neg(word(bitval b))):int64 =
         iword(if b then --x else x)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES; IWORD_INT_NEG] THEN
  SPEC_TAC(`iword x:int64`,`w:int64`) THEN CONV_TAC WORD_BLAST);;

let HINV_ISHR63 = prove
 (`!x:int64. word_ishr x 63 = word_neg(word(bitval(bit 63 x)))`,
  GEN_TAC THEN MP_TAC(ISPEC `x:int64` WORD_ISHR_MSB) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The interleaving of a batch: for the code from offset a to offset b in    *)
(* the core, the number n of instructions, the array of the positions of the *)
(* scalar (GPR) instructions, with 0 as an extra first entry, and an array   *)
(* telling for each position 1..n whether it is a NEON instruction (one      *)
(* that uses a 128-bit Q register).                                          *)
(* ------------------------------------------------------------------------- *)

let hinv_batch_tables execth a b =
  let qty = `:(armstate,int128)component` in
  let isneon c =
    match (snd execth).(a + 4 * (c - 1)) with
      Some th -> let ins = rand(rand(concl(SPEC_ALL th))) in
                 can (find_term (fun t -> type_of t = qty)) ins
    | None -> failwith "hinv_batch_tables: no instruction" in
  let n = (b - a) / 4 in
  let neon = Array.init (n + 1) (fun c -> c > 0 && isneon c) in
  let gpos = Array.of_list (filter (fun c -> not neon.(c)) (0--n)) in
  n,gpos,neon;;

(* ------------------------------------------------------------------------- *)
(* Support for a nonunit initial v and the constant register Q31.            *)
(* ------------------------------------------------------------------------- *)

let HINV_V0_CONG = prove
 (`!c n p:int. (c * n rem p == n * c) (mod p)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`n:int`; `p:int`] INT_REM_MOD_SELF) THEN
  SPEC_TAC(`n rem p`,`r:int`) THEN CONV_TAC INTEGER_RULE);;

let HINV_ADD32P_CONG = INTEGER_RULE `!x p:int. (x + &32 * p == x) (mod p)`;;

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
