(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Mathematics of the signed multi-comb ("Hamburg comb") for fixed-base      *)
(* scalar multiplication on edwards448, the counterpart of                   *)
(* common/p521_signed_comb.ml (whose structure and proofs it follows) for    *)
(* the complete Edwards group law, where no addition is exceptional and so   *)
(* there is no folding, no forced oddness and no final correction.           *)
(* Architecture-independent: it uses only the HOL Light libraries and is     *)
(* meant to be loaded after arm/proofs/base.ml or x86/proofs/base.ml. All    *)
(* names are edwards448_comb_* (definitions, OCaml values) or               *)
(* EDWARDS448_COMB_* (theorems, rules and conversions).                      *)
(*                                                                           *)
(* The comb has 5 blocks of 6 teeth with spacing 15, recoding D = 450 bits.  *)
(* For any scalar s < 2^448 (a 7-word input, for example clamped):           *)
(*                                                                           *)
(*   c0 = edwards448_comb_c0 = 2^450 - 1 - 16 * n_448   (< 2^229)            *)
(*   e  = edwards448_comb_e s = (s + c0) MOD 2                               *)
(*   u  = edwards448_comb_u s = (s + c0 + e * n_448) DIV 2   (< 2^450)       *)
(*                                                                           *)
(* so that sum_{p<450} (2 * u_p - 1) * 2^p = 2 * u - (2^450 - 1) =           *)
(* s - (16 - e) * n_448, which is s modulo the order n_448 of the basepoint  *)
(* F_448 (the RFC 8032 one). No reduction of s mod n_448 is needed. Bit      *)
(* p = 90 * m + 15 * t + i (m < 5, t < 6, i < 15) of u is tooth t of block   *)
(* m in round i, and with the signed digits edwards448_comb_sbit u p =       *)
(* 2 * u_p - 1,                                                              *)
(*                                                                           *)
(*   edwards448_comb_comb u m i = sum_{t<6} (2 u_{90m+15t+i} - 1)            *)
(*                                  2^(90m+15t),  "d(m,i)"                   *)
(*   edwards448_comb_acc u i m  = the accumulator scalar just after block m  *)
(*                                has been added in round i                  *)
(*                                                                           *)
(* The order of operations is, for i = 14 downto 0:                          *)
(*                                                                           *)
(*   i = 14: acc := d(4,14)          (a copy: EDWARDS448_COMB_ACC_FIRST)     *)
(*   i < 14: acc := 2 * acc + d(4,i) (EDWARDS448_COMB_ACC_DOUBLE)            *)
(*   then for m = 3 downto 0: acc := acc + d(m,i) (EDWARDS448_COMB_ACC_STEP) *)
(*                                                                           *)
(* ending with acc = edwards448_comb_acc u 0 0 = 2 * u - (2^450 - 1)         *)
(* (EDWARDS448_COMB_ACC_FINAL), and then                                     *)
(* group_zpow edwards448_group F_448 acc = group_pow edwards448_group F_448 s*)
(* (EDWARDS448_COMB_FINAL_GROUP).                                            *)
(*                                                                           *)
(* Digit selection: the 6 tooth bits of block m in round i form              *)
(* v = edwards448_comb_window u m i; the entry is negated iff the top tooth  *)
(* is 0 (edwards448_comb_neg u m i, i.e. v < 32), and the index is           *)
(* edwards448_comb_idx u m i (v - 32, or its complement 31 - v when          *)
(* negating), so that d(m,i) = +/- edwards448_comb_entry m idx               *)
(* (EDWARDS448_COMB_COMB_ENTRY), where edwards448_comb_entry m idx =         *)
(* 2^(90m) * (2^75 + sum_{t<5} (2 b_t - 1) 2^(15t)), b_t the bits of idx.    *)
(* The table point for (m,idx) is group_zpow edwards448_group F_448          *)
(* (edwards448_comb_entry m idx); EDWARDS448_COMB_ENTRY_THM m idx proves its *)
(* affine coordinates by explicit additions (lazily, with caching). Affine   *)
(* points are pairs (&x,&y) with numerals x, y < p_448.                      *)
(*                                                                           *)
(* The exact statements are the prove terms below; the interface:           *)
(*   EDWARDS448_COMB_U_EQ, EDWARDS448_COMB_U_BOUND                           *)
(*   EDWARDS448_COMB_ACC_FIRST, _STEP, _DOUBLE, _FINAL_GEN, _FINAL           *)
(*   EDWARDS448_COMB_ACC_STEP_GROUP, EDWARDS448_COMB_ACC_DOUBLE_GROUP,       *)
(*   EDWARDS448_COMB_FINAL_GROUP, EDWARDS448_COMB_ZPOW_ADD, _ZPOW_DOUBLE,    *)
(*   _ZPOW_NEG, _ZPOW_EQ                                                     *)
(*   EDWARDS448_COMB_COMB_ENTRY, EDWARDS448_COMB_COMB_GROUP,                 *)
(*   EDWARDS448_COMB_WINDOW_BOUND, EDWARDS448_COMB_IDX_BOUND,                *)
(*   EDWARDS448_COMB_ENTRY_NEG                                               *)
(*   EDWARDS448_COMB_ADD, EDWARDS448_COMB_NEG (affine group steps),          *)
(*   EDWARDS448_COMB_ADD_RULE, EDWARDS448_COMB_NEG_RULE,                     *)
(*   EDWARDS448_COMB_ENTRY_THM                                               *)
(* ========================================================================= *)

needs "EC/edwards448.ml";;
needs "Library/isum.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Scalar preparation.                                                       *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb_c0 = new_definition
 `edwards448_comb_c0 = 2 EXP 450 - 1 - 16 * n_448`;;

let edwards448_comb_e = new_definition
 `edwards448_comb_e s = (s + edwards448_comb_c0) MOD 2`;;

let edwards448_comb_u = new_definition
 `edwards448_comb_u s =
    (s + edwards448_comb_c0 + edwards448_comb_e s * n_448) DIV 2`;;

let EDWARDS448_COMB_C0 = prove
 (`edwards448_comb_c0 =
   221089068958321845632118187976246830085387079598114857758312760062159 /\
   2 EXP 450 = edwards448_comb_c0 + 16 * n_448 + 1 /\
   ODD n_448`,
  REWRITE_TAC[edwards448_comb_c0; n_448] THEN CONV_TAC NUM_REDUCE_CONV);;

let EDWARDS448_COMB_U_EQ = prove
 (`!s. 2 * edwards448_comb_u s =
       s + edwards448_comb_c0 + edwards448_comb_e s * n_448`,
  GEN_TAC THEN REWRITE_TAC[edwards448_comb_u; edwards448_comb_e; ADD_ASSOC] THEN
  SPEC_TAC(`s + edwards448_comb_c0`,`x:num`) THEN GEN_TAC THEN
  SUBGOAL_THEN `EVEN(x + x MOD 2 * n_448)` MP_TAC THENL
   [REWRITE_TAC[EVEN_ADD; EVEN_MULT] THEN
    MP_TAC(CONJUNCT2(CONJUNCT2 EDWARDS448_COMB_C0)) THEN
    REWRITE_TAC[GSYM NOT_EVEN] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[EVEN_MOD; MOD_MOD_REFL];
    REWRITE_TAC[EVEN_EXISTS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ]]);;

let EDWARDS448_COMB_E_BOUND = prove
 (`!s. edwards448_comb_e s <= 1`,
  REWRITE_TAC[edwards448_comb_e] THEN
  MESON_TAC[MOD_2_CASES; ARITH_RULE `0 <= 1 /\ 1 <= 1`]);;

let EDWARDS448_COMB_U_BOUND = prove
 (`!s. s < 2 EXP 448 ==> edwards448_comb_u s < 2 EXP 450`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `s:num` EDWARDS448_COMB_U_EQ) THEN
  MP_TAC(SPEC `s:num` EDWARDS448_COMB_E_BOUND) THEN
  REWRITE_TAC[CONJUNCT1 EDWARDS448_COMB_C0; n_448] THEN
  UNDISCH_TAC `s < 2 EXP 448` THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The signed digits, the comb values and the accumulator.                  *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb_sbit = new_definition
 `edwards448_comb_sbit u p:int = &2 * &((u DIV 2 EXP p) MOD 2) - &1`;;

(* d(m,i): the signed comb value of block m at round i *)

let edwards448_comb_comb = new_definition
 `edwards448_comb_comb u m i =
    isum (0..5)
         (\t. edwards448_comb_sbit u (90 * m + 15 * t + i) *
              &2 pow (90 * m + 15 * t))`;;

(* The accumulator just after block m of round i has been added *)

let edwards448_comb_acc = new_definition
 `edwards448_comb_acc u i m =
    isum (0..449)
     (\p. if i < p MOD 15 \/ p MOD 15 = i /\ m <= p DIV 90
          then edwards448_comb_sbit u p * &2 pow (p - i) else &0)`;;

let EDWARDS448_COMB_SBIT_CASES = prove
 (`!u p. edwards448_comb_sbit u p = &1 \/ edwards448_comb_sbit u p = -- &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards448_comb_sbit; MOD_2_CASES] THEN
  COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV);;

(* The signed-digit value of the low n + 1 bits of u. *)

let EDWARDS448_COMB_SBIT_SUM = prove
 (`!u n. isum (0..n) (\p. edwards448_comb_sbit u p * &2 pow p) =
         &2 * &(u MOD 2 EXP (n + 1)) - (&2 pow (n + 1) - &1)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THENL
   [REWRITE_TAC[edwards448_comb_sbit] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[DIV_1] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `u MOD 2 EXP (SUC n + 1) =
                  2 EXP (n + 1) * (u DIV 2 EXP (n + 1)) MOD 2 +
                  u MOD 2 EXP (n + 1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM MOD_MULT_MOD] THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXP_ADD; EXP_1; ADD1];
      ALL_TAC] THEN
    REWRITE_TAC[edwards448_comb_sbit; ADD1; GSYM INT_OF_NUM_CLAUSES;
                INT_POW_ADD; INT_POW_1] THEN
    CONV_TAC INT_RING]);;

(* Position p = 90 * (p DIV 90) + 15 * t + p MOD 15 with t < 6, uniquely. *)

let EDWARDS448_COMB_POS_DECOMP = prove
 (`!p. p = 90 * p DIV 90 + 15 * (p MOD 90) DIV 15 + p MOD 15 /\
       (p MOD 90) DIV 15 < 6 /\ p MOD 15 < 15 /\ p MOD 15 <= p`,
  GEN_TAC THEN
  MP_TAC(SPECL [`p:num`; `90`] DIVISION) THEN
  MP_TAC(SPECL [`p MOD 90`; `15`] DIVISION) THEN
  SUBGOAL_THEN `(p MOD 90) MOD 15 = p MOD 15` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `90 = 15 * 6`; MOD_MOD]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC);;

let EDWARDS448_COMB_POS_UNIQUE = prove
 (`!m t i. t < 6 /\ i < 15
           ==> (90 * m + 15 * t + i) MOD 15 = i /\
               (90 * m + 15 * t + i) DIV 90 = m /\
               ((90 * m + 15 * t + i) MOD 90) DIV 15 = t`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `6 * m + t` THEN ASM_ARITH_TAC;
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `15 * t + i` THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `(90 * m + 15 * t + i) MOD 90 = 15 * t + i`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `m:num` THEN ASM_ARITH_TAC;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `i:num` THEN ASM_ARITH_TAC]]);;

let EDWARDS448_COMB_POS_BLOCK = prove
 (`!p. p <= 449 ==> p DIV 90 <= 4`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `90`] DIVISION) THEN ASM_ARITH_TAC);;

(* The comb value as a sum over all positions. *)

let EDWARDS448_COMB_COMB_FLAT = prove
 (`!u m i. m <= 4 /\ i < 15
           ==> edwards448_comb_comb u m i =
               isum (0..449)
                (\p. if p MOD 15 = i /\ p DIV 90 = m
                     then edwards448_comb_sbit u p * &2 pow (p - i) else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ISUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{p | p IN 0..449 /\ p MOD 15 = i /\ p DIV 90 = m} =
    IMAGE (\t. 90 * m + 15 * t + i) (0..5)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `p:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `(p MOD 90) DIV 15` THEN
      MP_TAC(SPEC `p:num` EDWARDS448_COMB_POS_DECOMP) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `t < 6` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[EDWARDS448_COMB_POS_UNIQUE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[edwards448_comb_comb; o_DEF] THEN
  REWRITE_TAC[ARITH_RULE `(90 * m + 15 * t + i) - i = 90 * m + 15 * t`]);;

(* Pointwise splitting of conditional terms. *)

let EDWARDS448_COMB_COND_SPLIT = prove
 (`!P Q R (x:int).
        ~(Q /\ R) /\ (P <=> Q \/ R)
        ==> (if P then x else &0) =
            (if Q then x else &0) + (if R then x else &0)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`P:bool`; `Q:bool`; `R:bool`] THEN
  REWRITE_TAC[] THEN INT_ARITH_TAC);;

let EDWARDS448_COMB_COND_SPLIT2 = prove
 (`!P Q R (x:int) y.
        ~(Q /\ R) /\ (P <=> Q \/ R) /\ (Q ==> x = &2 * y)
        ==> (if P then x else &0) =
            &2 * (if Q then y else &0) + (if R then x else &0)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`P:bool`; `Q:bool`; `R:bool`] THEN
  REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* The accumulator recurrences, in the order of the code. *)

let EDWARDS448_COMB_ACC_FIRST = prove
 (`!u. edwards448_comb_acc u 14 4 = edwards448_comb_comb u 4 14`,
  GEN_TAC THEN SIMP_TAC[EDWARDS448_COMB_COMB_FLAT; ARITH] THEN
  REWRITE_TAC[edwards448_comb_acc] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPEC `p:num` EDWARDS448_COMB_POS_DECOMP) THEN
  MP_TAC(SPEC `p:num` EDWARDS448_COMB_POS_BLOCK) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let EDWARDS448_COMB_ACC_STEP = prove
 (`!u i m. i < 15 /\ m < 4
           ==> edwards448_comb_acc u i m =
               edwards448_comb_acc u i (m + 1) + edwards448_comb_comb u m i`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EDWARDS448_COMB_COMB_FLAT; LT_IMP_LE] THEN
  REWRITE_TAC[edwards448_comb_acc; GSYM ISUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EDWARDS448_COMB_COND_SPLIT THEN ARITH_TAC);;

let EDWARDS448_COMB_ACC_DOUBLE = prove
 (`!u i. i < 14
         ==> edwards448_comb_acc u i 4 =
             &2 * edwards448_comb_acc u (i + 1) 0 + edwards448_comb_comb u 4 i`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EDWARDS448_COMB_COMB_FLAT; ARITH_RULE `i < 14 ==> i < 15`;
               LE_REFL] THEN
  REWRITE_TAC[edwards448_comb_acc; GSYM ISUM_LMUL; GSYM ISUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EDWARDS448_COMB_COND_SPLIT2 THEN
  MP_TAC(SPEC `p:num` EDWARDS448_COMB_POS_DECOMP) THEN
  MP_TAC(SPEC `p:num` EDWARDS448_COMB_POS_BLOCK) THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `p - i = SUC(p - (i + 1))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[INT_POW] THEN CONV_TAC INT_RING]);;

(* The final accumulator is the signed-digit value of all 450 digits. *)

let EDWARDS448_COMB_ACC_FINAL_GEN = prove
 (`!u. u < 2 EXP 450
       ==> edwards448_comb_acc u 0 0 = &2 * &u - (&2 pow 450 - &1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[edwards448_comb_acc; LE_0; SUB_0; ARITH_RULE `0 < a \/ a = 0`] THEN
  REWRITE_TAC[EDWARDS448_COMB_SBIT_SUM] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN ASM_SIMP_TAC[MOD_LT]);;

let EDWARDS448_COMB_ACC_FINAL = prove
 (`!s. s < 2 EXP 448
       ==> edwards448_comb_acc (edwards448_comb_u s) 0 0 =
           &s - (&16 - &(edwards448_comb_e s)) * &n_448`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EDWARDS448_COMB_U_BOUND; EDWARDS448_COMB_ACC_FINAL_GEN] THEN
  MP_TAC(SPEC `s:num` EDWARDS448_COMB_U_EQ) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC EDWARDS448_COMB_C0 THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[INT_OF_NUM_POW] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Table entries and the signed lookups.                                     *)
(* ------------------------------------------------------------------------- *)

(* The 6-bit index v gathered for block m at round i: bit t of v is      *)
(* tooth t, i.e. bit 90 * m + 15 * t + i of u.                           *)

let edwards448_comb_window = new_definition
 `edwards448_comb_window u m i =
    nsum (0..5) (\t. ((u DIV 2 EXP (90 * m + 15 * t + i)) MOD 2) * 2 EXP t)`;;

(* The scalar of table entry idx of row m (block m, shift 2^(90 * m)).   *)

let edwards448_comb_entry = new_definition
 `edwards448_comb_entry m idx =
    &2 pow (90 * m) *
    (&2 pow 75 +
     isum (0..4)
          (\t. (&2 * &((idx DIV 2 EXP t) MOD 2) - &1) * &2 pow (15 * t)))`;;

(* Negate iff the top tooth is 0; the index is then the complement.      *)

let edwards448_comb_neg = new_definition
 `edwards448_comb_neg u m i <=> edwards448_comb_window u m i < 32`;;

let edwards448_comb_idx = new_definition
 `edwards448_comb_idx u m i =
    if edwards448_comb_neg u m i then 31 - edwards448_comb_window u m i
    else edwards448_comb_window u m i - 32`;;

(* The decoding identity on 6 arbitrary bits, by enumeration. *)

let EDWARDS448_COMB_DIGIT_DECODE = prove
 (`!b. (!t. t < 6 ==> b t < 2)
       ==> isum (0..5) (\t. (&2 * &(b t) - &1) * &2 pow (15 * t)) =
           (if nsum (0..5) (\t. b t * 2 EXP t) < 32
            then --(&2 pow 75 +
                    isum (0..4)
                     (\t. (&2 * &(((31 - nsum (0..5) (\t. b t * 2 EXP t))
                                   DIV 2 EXP t) MOD 2) - &1) *
                          &2 pow (15 * t)))
            else &2 pow 75 +
                 isum (0..4)
                  (\t. (&2 * &(((nsum (0..5) (\t. b t * 2 EXP t) - 32)
                                DIV 2 EXP t) MOD 2) - &1) *
                       &2 pow (15 * t)))`,
  GEN_TAC THEN
  CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC(DEPTH_CONV(EXPAND_ISUM_CONV ORELSEC EXPAND_NSUM_CONV)) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REPEAT(W(fun (asl,w) ->
    let t = find_term (fun t -> is_comb t && rator t = `b:num->num`) w in
    SPEC_TAC(t,genvar `:num`))) THEN
  REWRITE_TAC[ARITH_RULE `x < 2 <=> x = 0 \/ x = 1`; IMP_CONJ] THEN
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* The selected entry: d(m,i) is +/- the entry at the index. *)

let EDWARDS448_COMB_COMB_ENTRY = prove
 (`!u m i. edwards448_comb_comb u m i =
           if edwards448_comb_neg u m i
           then --(edwards448_comb_entry m (edwards448_comb_idx u m i))
           else edwards448_comb_entry m (edwards448_comb_idx u m i)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `\t. (u DIV 2 EXP (90 * m + 15 * t + i)) MOD 2`
    EDWARDS448_COMB_DIGIT_DECODE) THEN
  REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
  REWRITE_TAC[edwards448_comb_comb; edwards448_comb_neg; edwards448_comb_idx;
              edwards448_comb_entry; edwards448_comb_window;
              edwards448_comb_sbit] THEN
  DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `&2 pow (90 * m) *
    isum (0..5)
     (\t. (&2 * &((u DIV 2 EXP (90 * m + 15 * t + i)) MOD 2) - &1) *
          &2 pow (15 * t))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    REWRITE_TAC[INT_POW_ADD] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC INT_RING;
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_RING]);;

let EDWARDS448_COMB_NSUM_BITS_BOUND = prove
 (`!b n. (!t. t <= n ==> b t < 2)
         ==> nsum (0..n) (\t. b t * 2 EXP t) < 2 EXP (n + 1)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[NSUM_CLAUSES_NUMSEG; LE_0] THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL] THEN ARITH_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `t <= n ==> t <= SUC n`]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL] THEN
    REWRITE_TAC[ADD1; EXP_ADD; EXP_1] THEN
    REWRITE_TAC[ARITH_RULE `b < 2 <=> b = 0 \/ b = 1`] THEN
    DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN ARITH_TAC]);;

(* Ranges of the window and of the index. *)

let EDWARDS448_COMB_WINDOW_BOUND = prove
 (`!u m i. edwards448_comb_window u m i < 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards448_comb_window] THEN
  MP_TAC(ISPECL [`\t. (u DIV 2 EXP (90 * m + 15 * t + i)) MOD 2`; `5`]
    EDWARDS448_COMB_NSUM_BITS_BOUND) THEN
  REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let EDWARDS448_COMB_IDX_BOUND = prove
 (`!u m i. edwards448_comb_idx u m i < 32`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] EDWARDS448_COMB_WINDOW_BOUND) THEN
  REWRITE_TAC[edwards448_comb_idx; edwards448_comb_neg] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The group-level invariants, in the order of the code.                     *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_COMB_ZPOW_ADD = prove
 (`!a b. group_mul edwards448_group (group_zpow edwards448_group F_448 a)
                                    (group_zpow edwards448_group F_448 b) =
         group_zpow edwards448_group F_448 (a + b)`,
  SIMP_TAC[GROUP_ZPOW_ADD; GENERATOR_IN_GROUP_CARRIER_F448]);;

let EDWARDS448_COMB_ZPOW_DOUBLE = prove
 (`!a. group_mul edwards448_group (group_zpow edwards448_group F_448 a)
                                  (group_zpow edwards448_group F_448 a) =
       group_zpow edwards448_group F_448 (&2 * a)`,
  REWRITE_TAC[EDWARDS448_COMB_ZPOW_ADD; INT_ARITH `a + a:int = &2 * a`]);;

let EDWARDS448_COMB_ZPOW_NEG = prove
 (`!a. group_zpow edwards448_group F_448 (--a) =
       group_inv edwards448_group (group_zpow edwards448_group F_448 a)`,
  SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_F448]);;

let EDWARDS448_COMB_ZPOW_EQ = prove
 (`!a b. group_zpow edwards448_group F_448 a =
         group_zpow edwards448_group F_448 b <=>
         (a == b) (mod &n_448)`,
  SIMP_TAC[GROUP_ZPOW_EQ; GENERATOR_IN_GROUP_CARRIER_F448] THEN
  REWRITE_TAC[GROUP_ELEMENT_ORDER_EDWARDS448_F448]);;

let EDWARDS448_COMB_ACC_FIRST_GROUP = prove
 (`!u. group_zpow edwards448_group F_448 (edwards448_comb_acc u 14 4) =
       group_zpow edwards448_group F_448 (edwards448_comb_comb u 4 14)`,
  REWRITE_TAC[EDWARDS448_COMB_ACC_FIRST]);;

let EDWARDS448_COMB_ACC_STEP_GROUP = prove
 (`!u i m. i < 15 /\ m < 4
           ==> group_mul edwards448_group
                 (group_zpow edwards448_group F_448
                    (edwards448_comb_acc u i (m + 1)))
                 (group_zpow edwards448_group F_448
                    (edwards448_comb_comb u m i)) =
               group_zpow edwards448_group F_448 (edwards448_comb_acc u i m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EDWARDS448_COMB_ZPOW_ADD] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC EDWARDS448_COMB_ACC_STEP THEN ASM_REWRITE_TAC[]);;

let EDWARDS448_COMB_ACC_DOUBLE_GROUP = prove
 (`!u i. i < 14
         ==> group_mul edwards448_group
               (group_mul edwards448_group
                 (group_zpow edwards448_group F_448
                    (edwards448_comb_acc u (i + 1) 0))
                 (group_zpow edwards448_group F_448
                    (edwards448_comb_acc u (i + 1) 0)))
               (group_zpow edwards448_group F_448
                  (edwards448_comb_comb u 4 i)) =
             group_zpow edwards448_group F_448 (edwards448_comb_acc u i 4)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EDWARDS448_COMB_ACC_DOUBLE] THEN
  REWRITE_TAC[EDWARDS448_COMB_ZPOW_ADD] THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let EDWARDS448_COMB_COMB_GROUP = prove
 (`!u m i. group_zpow edwards448_group F_448 (edwards448_comb_comb u m i) =
           if edwards448_comb_neg u m i
           then group_inv edwards448_group
                 (group_zpow edwards448_group F_448
                    (edwards448_comb_entry m (edwards448_comb_idx u m i)))
           else group_zpow edwards448_group F_448
                  (edwards448_comb_entry m (edwards448_comb_idx u m i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EDWARDS448_COMB_COMB_ENTRY] THEN
  COND_CASES_TAC THEN REWRITE_TAC[EDWARDS448_COMB_ZPOW_NEG]);;

(* The whole computation: the final accumulator gives s * F_448. *)

let EDWARDS448_COMB_FINAL_GROUP = prove
 (`!s. s < 2 EXP 448
       ==> group_zpow edwards448_group F_448
            (edwards448_comb_acc (edwards448_comb_u s) 0 0) =
           group_pow edwards448_group F_448 s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EDWARDS448_COMB_ACC_FINAL] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW); EDWARDS448_COMB_ZPOW_EQ] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Affine points of edwards448: addition (complete) and negation.            *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_COMB_NZ = prove
 (`~(&p_448:int = &0) /\ ~(p_448 = 0) /\ ~(p_448 = 1) /\ 1 < p_448`,
  REWRITE_TAC[INT_OF_NUM_EQ; p_448] THEN CONV_TAC NUM_REDUCE_CONV);;

let EDWARDS448_COMB_REM_EQ_NUM = prove
 (`!a:int z p. z < p ==> (a rem &p = &z <=> (a == &z) (mod &p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&z:int = &z rem &p`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
    ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT];
    REWRITE_TAC[INT_REM_EQ]]);;

let EDWARDS448_COMB_DIV_LEMMA = prove
 (`!f (x:A) y z.
        field f /\ y IN ring_carrier f /\ z IN ring_carrier f /\
        ~(y = ring_0 f) /\ ring_mul f z y = x
        ==> ring_div f x y = z`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
               RING_MUL_RID]);;

let EDWARDS448_COMB_EDWARDS_ADD = prove
 (`!f a (d:A) x1 y1 x2 y2 x3 y3.
        field f /\ a IN ring_carrier f /\ d IN ring_carrier f /\
        edwards_nonsingular(f,a,d) /\
        edwards_curve(f,a,d) (x1,y1) /\ edwards_curve(f,a,d) (x2,y2) /\
        x3 IN ring_carrier f /\ y3 IN ring_carrier f /\
        ring_mul f x3
         (ring_add f (ring_1 f)
           (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) =
        ring_add f (ring_mul f x1 y2) (ring_mul f y1 x2) /\
        ring_mul f y3
         (ring_sub f (ring_1 f)
           (ring_mul f d (ring_mul f x1 (ring_mul f y1 (ring_mul f x2 y2))))) =
        ring_sub f (ring_mul f y1 y2) (ring_mul f a (ring_mul f x1 x2))
        ==> edwards_add (f,a,d) (x1,y1) (x2,y2) = (x3,y3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A ring`; `a:A`; `d:A`; `x1:A`; `y1:A`; `x2:A`; `y2:A`]
    EDWARDS_NONSINGULAR_DENOMINATORS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[edwards_add; PAIR_EQ] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[edwards_curve]) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN STRIP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC EDWARDS448_COMB_DIV_LEMMA THEN
  ASM_REWRITE_TAC[] THEN RING_CARRIER_TAC);;

let EDWARDS448_COMB_CURVE = prove
 (`!x y. (x,y) IN group_carrier edwards448_group <=>
         &0 <= x /\ x < &p_448 /\ &0 <= y /\ y < &p_448 /\
         (x pow 2 + y pow 2 == &1 + &d_448 * x pow 2 * y pow 2) (mod &p_448)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EDWARDS448_GROUP] THEN
  GEN_REWRITE_TAC LAND_CONV [IN] THEN
  REWRITE_TAC[edwards_curve; IN_INTEGER_MOD_RING_CARRIER;
              INTEGER_MOD_RING_CLAUSES; EDWARDS448_COMB_NZ] THEN
  REWRITE_TAC[e_448; INT_MUL_LID] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ; GSYM CONJ_ASSOC] THEN
  REWRITE_TAC[INT_MUL_LID]);;

(* Addition of two affine multiples of F_448, from explicit congruences.     *)

let EDWARDS448_COMB_ADD = prove
 (`!a b x1 y1 x2 y2 x3 y3.
        group_zpow edwards448_group F_448 a = (&x1,&y1) /\
        group_zpow edwards448_group F_448 b = (&x2,&y2) /\
        x3 < p_448 /\ y3 < p_448 /\
        (&x3 * (&1 + &d_448 * &x1 * &y1 * &x2 * &y2):int ==
         &x1 * &y2 + &y1 * &x2) (mod &p_448) /\
        (&y3 * (&1 - &d_448 * &x1 * &y1 * &x2 * &y2):int ==
         &y1 * &y2 - &x1 * &x2) (mod &p_448)
        ==> group_zpow edwards448_group F_448 (a + b) = (&x3,&y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM EDWARDS448_COMB_ZPOW_ADD] THEN
  SUBGOAL_THEN
   `(&x1:int,&y1:int) IN group_carrier edwards448_group /\
    (&x2:int,&y2:int) IN group_carrier edwards448_group`
  MP_TAC THENL
   [ASM_MESON_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448]; ALL_TAC] THEN
  ASM_REWRITE_TAC[EDWARDS448_GROUP] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV) [IN] THEN STRIP_TAC THEN
  MATCH_MP_TAC EDWARDS448_COMB_EDWARDS_ADD THEN
  ASM_REWRITE_TAC[EDWARDS_NONSINGULAR_448; FIELD_INTEGER_MOD_RING;
                  PRIME_P448] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES;
              EDWARDS448_COMB_NZ; INT_POS; INT_OF_NUM_LT] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[e_448; d_448; p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM p_448; GSYM d_448] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ; INT_MUL_LID] THEN
  ASM_REWRITE_TAC[]);;

(* Negation of an affine multiple of F_448 (x <> 0, as x = 0 only for the   *)
(* points of order 1 and 2).                                                 *)

let EDWARDS448_COMB_NEG = prove
 (`!a x y. group_zpow edwards448_group F_448 a = (&x,&y) /\ ~(x = 0)
           ==> group_zpow edwards448_group F_448 (--a) = (&(p_448 - x),&y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EDWARDS448_COMB_ZPOW_NEG] THEN
  SUBGOAL_THEN `(&x:int,&y:int) IN group_carrier edwards448_group`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [EDWARDS448_COMB_CURVE]) THEN
  ASM_REWRITE_TAC[EDWARDS448_GROUP; edwards_neg; PAIR_EQ;
                  INTEGER_MOD_RING_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT; INT_OF_NUM_EQ]) THEN
  SUBGOAL_THEN `p_448 - x < p_448 /\ x <= p_448` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EDWARDS448_COMB_REM_EQ_NUM] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  CONV_TAC INTEGER_RULE);;

(* The signed selection on affine coordinates. *)

let EDWARDS448_COMB_ENTRY_NEG = prove
 (`!u m i x y.
        group_zpow edwards448_group F_448
          (edwards448_comb_entry m (edwards448_comb_idx u m i)) = (&x,&y) /\
        ~(x = 0)
        ==> group_zpow edwards448_group F_448 (edwards448_comb_comb u m i) =
            (&(if edwards448_comb_neg u m i then p_448 - x else x),&y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EDWARDS448_COMB_COMB_ENTRY] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[EDWARDS448_COMB_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Proving the coordinates of the table entries.                             *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb_p = dest_numeral(rand(concl p_448));;
let edwards448_comb_d = dest_numeral(rand(concl d_448));;

let edwards448_comb_mod a =
  let r = mod_num a edwards448_comb_p in
  if r </ num 0 then r +/ edwards448_comb_p else r;;

let edwards448_comb_inv a =
  let rec egcd a b =
    if b =/ num 0 then (a,num 1,num 0) else
    let q = quo_num a b in
    let (g,s,t) = egcd b (a -/ q */ b) in (g,t,s -/ q */ t) in
  let (g,s,_) = egcd (edwards448_comb_mod a) edwards448_comb_p in
  if g =/ num 1 then edwards448_comb_mod s
  else failwith "edwards448_comb_inv";;

let edwards448_comb_int_tm n =
  if n </ num 0
  then mk_comb(`(--):int->int`,mk_comb(`(&):num->int`,mk_numeral(minus_num n)))
  else mk_comb(`(&):num->int`,mk_numeral n);;

let EDWARDS448_COMB_CONG_WITNESS = prove
 (`!a b d:int. a - b = &p_448 * d ==> (a == b) (mod &p_448)`,
  REWRITE_TAC[int_congruent] THEN MESON_TAC[]);;

(* Prove (a == b) (mod &p_448) for closed integer terms a, b (which may    *)
(* mention &d_448) by an explicit witness.                                  *)

let edwards448_comb_cong_prove a b =
  let ev t = dest_intconst(rhs(concl
               ((REWRITE_CONV[d_448] THENC INT_REDUCE_CONV) t))) in
  let df = ev a -/ ev b in
  let d = quo_num df edwards448_comb_p in
  if not (df =/ d */ edwards448_comb_p)
  then failwith "edwards448_comb_cong_prove" else
  let tm = mk_eq(mk_binop `(-):int->int->int` a b,
                 mk_binop `( * ):int->int->int` `&p_448:int`
                          (edwards448_comb_int_tm d)) in
  MATCH_MP EDWARDS448_COMB_CONG_WITNESS
   (EQT_ELIM((REWRITE_CONV[p_448; d_448] THENC INT_REDUCE_CONV) tm));;

let edwards448_comb_lt_p n =
  EQT_ELIM((REWRITE_CONV[p_448] THENC NUM_REDUCE_CONV)
           (mk_binop `(<):num->num->bool` (mk_numeral n) `p_448`));;

let edwards448_comb_dest_pt th =
  let l,r = dest_eq(concl th) in
  let x,y = dest_pair r in
  (rand l,dest_numeral(rand x),dest_numeral(rand y));;

let edwards448_comb_mk_num n = mk_comb(`(&):num->int`,mk_numeral n);;

(* From |- zpow a = (&x1,&y1) and |- zpow b = (&x2,&y2), with numerals,     *)
(* |- zpow c = (&x3,&y3) where c is the evaluated a + b.                    *)

let EDWARDS448_COMB_ADD_RULE th1 th2 =
  let _,x1,y1 = edwards448_comb_dest_pt th1
  and _,x2,y2 = edwards448_comb_dest_pt th2 in
  let dd = edwards448_comb_d in
  let t = edwards448_comb_mod (dd */ x1 */ y1 */ x2 */ y2) in
  let x3 = edwards448_comb_mod
    ((x1 */ y2 +/ y1 */ x2) */ edwards448_comb_inv (num 1 +/ t))
  and y3 = edwards448_comb_mod
    ((y1 */ y2 -/ x1 */ x2) */ edwards448_comb_inv (num 1 -/ t)) in
  let tx1 = edwards448_comb_mk_num x1 and ty1 = edwards448_comb_mk_num y1
  and tx2 = edwards448_comb_mk_num x2 and ty2 = edwards448_comb_mk_num y2
  and tx3 = edwards448_comb_mk_num x3 and ty3 = edwards448_comb_mk_num y3 in
  let mul = mk_binop `( * ):int->int->int`
  and add = mk_binop `(+):int->int->int`
  and sub = mk_binop `(-):int->int->int`
  and one = `&1:int` in
  let dt = mul `&d_448:int` (mul tx1 (mul ty1 (mul tx2 ty2))) in
  let c1 = edwards448_comb_cong_prove (mul tx3 (add one dt))
             (add (mul tx1 ty2) (mul ty1 tx2))
  and c2 = edwards448_comb_cong_prove (mul ty3 (sub one dt))
             (sub (mul ty1 ty2) (mul tx1 tx2)) in
  let th = MATCH_MP EDWARDS448_COMB_ADD
    (end_itlist CONJ
      [th1;th2;edwards448_comb_lt_p x3;edwards448_comb_lt_p y3;c1;c2]) in
  CONV_RULE(LAND_CONV(RAND_CONV INT_REDUCE_CONV)) th;;

let EDWARDS448_COMB_NEG_RULE th =
  let _,x,_ = edwards448_comb_dest_pt th in
  let nz = EQF_ELIM(NUM_EQ_CONV(mk_eq(mk_numeral x,`0`))) in
  CONV_RULE(LAND_CONV(RAND_CONV INT_REDUCE_CONV) THENC
            RAND_CONV(LAND_CONV(RAND_CONV
             (LAND_CONV(REWR_CONV p_448) THENC NUM_SUB_CONV))))
           (MATCH_MP EDWARDS448_COMB_NEG (CONJ th nz));;

let EDWARDS448_COMB_F_THM = prove
 (mk_eq(`group_zpow edwards448_group F_448 (&1)`,rand(concl F_448)),
  SIMP_TAC[GROUP_ZPOW_1; GENERATOR_IN_GROUP_CARRIER_F448] THEN
  REWRITE_TAC[F_448]);;

(* zpow (&2 pow k) as |- zpow (&N) = (&x,&y), by doubling. *)

let edwards448_comb_pow2 =
  let arr = Array.make 450 EDWARDS448_COMB_F_THM and n = ref 1 in
  fun k ->
    if k < 0 || k > 449 then failwith "edwards448_comb_pow2: out of range" else
    (while !n <= k do
       arr.(!n) <- EDWARDS448_COMB_ADD_RULE arr.(!n - 1) arr.(!n - 1);
       n := !n + 1
     done;
     arr.(k));;

let rec edwards448_comb_lowbit i =
  if i land 1 = 1 then 0 else 1 + edwards448_comb_lowbit (i lsr 1);;

(* Row m: entry 0 is 2^(90m) * (2^75 - sum_{t<5} 2^(15t)); entry idx is     *)
(* entry idx - 2^t0 plus 2 * 2^(90m + 15 t0) for t0 the lowest set bit.     *)

let edwards448_comb_row =
  let cache = Array.make 5 [||] in
  fun m ->
    if m < 0 || m > 4 then failwith "edwards448_comb_row: out of range" else
    if Array.length cache.(m) > 0 then cache.(m) else
    let b = 90 * m in
    let e0 = itlist
     (fun t th ->
        EDWARDS448_COMB_ADD_RULE th
         (EDWARDS448_COMB_NEG_RULE (edwards448_comb_pow2 (b + 15 * t))))
     (rev(0--4)) (edwards448_comb_pow2 (b + 75)) in
    let arr = Array.make 32 e0 in
    for idx = 1 to 31 do
      let t0 = edwards448_comb_lowbit idx in
      arr.(idx) <- EDWARDS448_COMB_ADD_RULE arr.(idx - 1 lsl t0)
                                            (edwards448_comb_pow2 (b + 15 * t0 + 1))
    done;
    cache.(m) <- arr; arr;;

let EDWARDS448_COMB_ENTRY_EVAL_CONV =
  REWRITE_CONV[edwards448_comb_entry] THENC
  DEPTH_CONV NUM_RED_CONV THENC
  ONCE_DEPTH_CONV EXPAND_ISUM_CONV THENC
  DEPTH_CONV NUM_RED_CONV THENC INT_REDUCE_CONV;;

(* |- group_zpow edwards448_group F_448 (edwards448_comb_entry m idx) =    *)
(*    (&x,&y) with numerals x, y < p_448 (x <> 0).                          *)

let EDWARDS448_COMB_ENTRY_THM =
  let cache = Hashtbl.create 200 in
  fun m idx ->
    try Hashtbl.find cache (m,idx) with Not_found ->
    if m < 0 || m > 4 || idx < 0 || idx >= 32
    then failwith "EDWARDS448_COMB_ENTRY_THM: out of range" else
    let th = (edwards448_comb_row m).(idx) in
    let eth = EDWARDS448_COMB_ENTRY_EVAL_CONV
     (list_mk_comb(`edwards448_comb_entry`,
                   [mk_small_numeral m; mk_small_numeral idx])) in
    let th' = CONV_RULE(LAND_CONV(RAND_CONV(REWR_CONV(SYM eth)))) th in
    Hashtbl.add cache (m,idx) th'; th';;
