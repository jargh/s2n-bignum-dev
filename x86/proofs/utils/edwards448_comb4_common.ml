(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared part of the proofs of the x86 fixed-base scalar multiplications    *)
(* edwards448_scalarmulbase and curve448_x448base by a signed comb with 4    *)
(* blocks of 8 teeth of spacing 15 and batched AVX2 byte-plane lookups:      *)
(*                                                                           *)
(*  - the comb: the recoded scalar u, the digits, the accumulator and its    *)
(*    steps (part 1);                                                        *)
(*  - the table: the byte planes of the blocks and the lanes of the passes,  *)
(*    the logical table of 512 entries, their points (by computation) and    *)
(*    the table data of the objects (part 2);                                *)
(*  - the lookup pass (part 3), the mixed additions and the doubling (part  *)
(*    4), the digit loop (part 5);                                           *)
(*  - the main code: the entries and steps (part 6), the segments between    *)
(*    the routine calls and the main theorem (part 7);                       *)
(*  - constant-time and memory safety, and the Windows entries (part 8).     *)
(*                                                                           *)
(* The routines and the point algebra use the framework of                   *)
(* edwards448_scalarmulbase_common.ml (the edwards448_cb_ names). The names  *)
(* here start with edwards448_comb4_ or EDWARDS448_COMB4_ (and e448c_ for    *)
(* the goal builders of the main code).                                      *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "x86/proofs/utils/edwards448_scalarmulbase_common.ml";;

(* ========================================================================= *)
(* Part 1. The mathematics of the comb with 4 blocks of 8 teeth, spacing 15  *)
(* (480 recoded positions), after common/edwards448_signed_comb.ml, whose     *)
(* generic lemmas (the signed bits edwards448_comb_sbit, the group lemmas    *)
(* EDWARDS448_COMB_ZPOW_*, the affine addition rules) it uses.               *)
(*                                                                           *)
(* For any scalar k (a 7-word number, k < 2^448):                            *)
(*                                                                           *)
(*   e = edwards448_comb4_e k = 1 - k MOD 2                                  *)
(*   u = edwards448_comb4_u k = 2^479 + (k + e * n_448) DIV 2   (< 2^480)    *)
(*                                                                           *)
(* so that sum_{p<480} (2 * u_p - 1) * 2^p = 2 * u - (2^480 - 1) =           *)
(* k + e * n_448. Bit p = 120 * m + 15 * t + i (m < 4, t < 8, i < 15) of u   *)
(* is tooth t of block m in round i; edwards448_comb4_comb u m i is the      *)
(* signed digit d(m,i) and edwards448_comb4_acc u i m the accumulator just   *)
(* after block m has been added in round i. The order of operations is, for  *)
(* i = 14 downto 0:                                                          *)
(*                                                                           *)
(*   i = 14: acc := d(3,14)           (EDWARDS448_COMB4_ACC_FIRST)           *)
(*   i < 14: acc := 2 * acc + d(3,i)  (EDWARDS448_COMB4_ACC_DOUBLE)          *)
(*   then for m = 2 downto 0: acc := acc + d(m,i) (EDWARDS448_COMB4_ACC_STEP)*)
(*                                                                           *)
(* ending with acc = k + e * n_448 (EDWARDS448_COMB4_ACC_FINAL), whence      *)
(* EDWARDS448_COMB4_FINAL_GROUP. The 8 tooth bits of block m in round i form *)
(* the window edwards448_comb4_window u m i; the entry is negated iff the    *)
(* top tooth is 0 (edwards448_comb4_neg u m i, the window < 128) and then    *)
(* the index edwards448_comb4_idx u m i is the complement 127 - window, else *)
(* window - 128, so that d(m,i) = +/- edwards448_comb4_entry m idx            *)
(* (EDWARDS448_COMB4_COMB_ENTRY), where edwards448_comb4_entry m idx =       *)
(* 2^(120m) * (2^105 + sum_{t<7} (2 b_t - 1) 2^(15t)), b_t the bits of idx.  *)
(* EDWARDS448_COMB4_ENTRY_THM m idx proves the affine coordinates of         *)
(* group_zpow edwards448_group F_448 (edwards448_comb4_entry m idx) by       *)
(* explicit additions (lazily, with caching).                                *)
(* ========================================================================= *)

let edwards448_comb4_e = new_definition
 `edwards448_comb4_e k = 1 - k MOD 2`;;

let edwards448_comb4_u = new_definition
 `edwards448_comb4_u k = 2 EXP 479 + (k + edwards448_comb4_e k * n_448) DIV 2`;;

let EDWARDS448_COMB4_N_ODD = prove
 (`ODD n_448`,
  REWRITE_TAC[n_448] THEN CONV_TAC NUM_REDUCE_CONV);;

let EDWARDS448_COMB4_E_BOUND = prove
 (`!k. edwards448_comb4_e k <= 1`,
  REWRITE_TAC[edwards448_comb4_e] THEN ARITH_TAC);;

let EDWARDS448_COMB4_ODD = prove
 (`!k. ODD(k + edwards448_comb4_e k * n_448)`,
  GEN_TAC THEN REWRITE_TAC[edwards448_comb4_e; MOD_2_CASES] THEN
  MP_TAC EDWARDS448_COMB4_N_ODD THEN
  COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[ODD_ADD; MULT_CLAUSES; ADD_CLAUSES; GSYM NOT_EVEN; EVEN]);;

let EDWARDS448_COMB4_U_EQ = prove
 (`!k. 2 * edwards448_comb4_u k + 1 =
       2 EXP 480 + (k + edwards448_comb4_e k * n_448)`,
  GEN_TAC THEN REWRITE_TAC[edwards448_comb4_u] THEN
  MP_TAC(SPEC `k:num` EDWARDS448_COMB4_ODD) THEN
  SPEC_TAC(`k + edwards448_comb4_e k * n_448`,`x:num`) THEN
  GEN_TAC THEN REWRITE_TAC[ODD_EXISTS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `SUC(2 * m) DIV 2 = m` SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `1` THEN ARITH_TAC;
    REWRITE_TAC[ARITH_RULE `2 EXP 480 = 2 * 2 EXP 479`] THEN ARITH_TAC]);;

let EDWARDS448_COMB4_U_BOUND = prove
 (`!k. k < 2 EXP 448 ==> edwards448_comb4_u k < 2 EXP 480`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:num` EDWARDS448_COMB4_U_EQ) THEN
  MP_TAC(SPEC `k:num` EDWARDS448_COMB4_E_BOUND) THEN
  REWRITE_TAC[n_448] THEN
  UNDISCH_TAC `k < 2 EXP 448` THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The signed digits, the comb values and the accumulator.                  *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb4_comb = new_definition
 `edwards448_comb4_comb u m i =
    isum (0..7)
         (\t. edwards448_comb_sbit u (120 * m + 15 * t + i) *
              &2 pow (120 * m + 15 * t))`;;

let edwards448_comb4_acc = new_definition
 `edwards448_comb4_acc u i m =
    isum (0..479)
     (\p. if i < p MOD 15 \/ p MOD 15 = i /\ m <= p DIV 120
          then edwards448_comb_sbit u p * &2 pow (p - i) else &0)`;;

let EDWARDS448_COMB4_POS_DECOMP = prove
 (`!p. p = 120 * p DIV 120 + 15 * (p MOD 120) DIV 15 + p MOD 15 /\
       (p MOD 120) DIV 15 < 8 /\ p MOD 15 < 15 /\ p MOD 15 <= p`,
  GEN_TAC THEN
  MP_TAC(SPECL [`p:num`; `120`] DIVISION) THEN
  MP_TAC(SPECL [`p MOD 120`; `15`] DIVISION) THEN
  SUBGOAL_THEN `(p MOD 120) MOD 15 = p MOD 15` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `120 = 15 * 8`; MOD_MOD]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC);;

let EDWARDS448_COMB4_POS_UNIQUE = prove
 (`!m t i. t < 8 /\ i < 15
           ==> (120 * m + 15 * t + i) MOD 15 = i /\
               (120 * m + 15 * t + i) DIV 120 = m /\
               ((120 * m + 15 * t + i) MOD 120) DIV 15 = t`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `8 * m + t` THEN ASM_ARITH_TAC;
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `15 * t + i` THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `(120 * m + 15 * t + i) MOD 120 = 15 * t + i`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `m:num` THEN ASM_ARITH_TAC;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `i:num` THEN ASM_ARITH_TAC]]);;

let EDWARDS448_COMB4_POS_BLOCK = prove
 (`!p. p <= 479 ==> p DIV 120 <= 3`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `120`] DIVISION) THEN ASM_ARITH_TAC);;

let EDWARDS448_COMB4_COMB_FLAT = prove
 (`!u m i. m <= 3 /\ i < 15
           ==> edwards448_comb4_comb u m i =
               isum (0..479)
                (\p. if p MOD 15 = i /\ p DIV 120 = m
                     then edwards448_comb_sbit u p * &2 pow (p - i) else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ISUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{p | p IN 0..479 /\ p MOD 15 = i /\ p DIV 120 = m} =
    IMAGE (\t. 120 * m + 15 * t + i) (0..7)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `p:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `(p MOD 120) DIV 15` THEN
      MP_TAC(SPEC `p:num` EDWARDS448_COMB4_POS_DECOMP) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `t < 8` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[EDWARDS448_COMB4_POS_UNIQUE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[edwards448_comb4_comb; o_DEF] THEN
  REWRITE_TAC[ARITH_RULE `(120 * m + 15 * t + i) - i = 120 * m + 15 * t`]);;

let EDWARDS448_COMB4_ACC_FIRST = prove
 (`!u. edwards448_comb4_acc u 14 3 = edwards448_comb4_comb u 3 14`,
  GEN_TAC THEN SIMP_TAC[EDWARDS448_COMB4_COMB_FLAT; ARITH] THEN
  REWRITE_TAC[edwards448_comb4_acc] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPEC `p:num` EDWARDS448_COMB4_POS_DECOMP) THEN
  MP_TAC(SPEC `p:num` EDWARDS448_COMB4_POS_BLOCK) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let EDWARDS448_COMB4_ACC_STEP = prove
 (`!u i m. i < 15 /\ m < 3
           ==> edwards448_comb4_acc u i m =
               edwards448_comb4_acc u i (m + 1) + edwards448_comb4_comb u m i`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EDWARDS448_COMB4_COMB_FLAT; LT_IMP_LE] THEN
  REWRITE_TAC[edwards448_comb4_acc; GSYM ISUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EDWARDS448_COMB_COND_SPLIT THEN ARITH_TAC);;

let EDWARDS448_COMB4_ACC_DOUBLE = prove
 (`!u i. i < 14
         ==> edwards448_comb4_acc u i 3 =
             &2 * edwards448_comb4_acc u (i + 1) 0 + edwards448_comb4_comb u 3 i`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_COMB_FLAT; ARITH_RULE `i < 14 ==> i < 15`;
               LE_REFL] THEN
  REWRITE_TAC[edwards448_comb4_acc; GSYM ISUM_LMUL; GSYM ISUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EDWARDS448_COMB_COND_SPLIT2 THEN
  MP_TAC(SPEC `p:num` EDWARDS448_COMB4_POS_DECOMP) THEN
  MP_TAC(SPEC `p:num` EDWARDS448_COMB4_POS_BLOCK) THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `p - i = SUC(p - (i + 1))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[INT_POW] THEN CONV_TAC INT_RING]);;

let EDWARDS448_COMB4_ACC_FINAL_GEN = prove
 (`!u. u < 2 EXP 480
       ==> edwards448_comb4_acc u 0 0 = &2 * &u - (&2 pow 480 - &1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[edwards448_comb4_acc; LE_0; SUB_0;
              ARITH_RULE `0 < a \/ a = 0`] THEN
  REWRITE_TAC[EDWARDS448_COMB_SBIT_SUM] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN ASM_SIMP_TAC[MOD_LT]);;

let EDWARDS448_COMB4_ACC_FINAL = prove
 (`!k. k < 2 EXP 448
       ==> edwards448_comb4_acc (edwards448_comb4_u k) 0 0 =
           &k + &(edwards448_comb4_e k) * &n_448`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_U_BOUND; EDWARDS448_COMB4_ACC_FINAL_GEN] THEN
  MP_TAC(SPEC `k:num` EDWARDS448_COMB4_U_EQ) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Table entries and the signed lookups.                                     *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb4_window = new_definition
 `edwards448_comb4_window u m i =
    nsum (0..7) (\t. ((u DIV 2 EXP (120 * m + 15 * t + i)) MOD 2) * 2 EXP t)`;;

let edwards448_comb4_entry = new_definition
 `edwards448_comb4_entry m idx =
    &2 pow (120 * m) *
    (&2 pow 105 +
     isum (0..6)
          (\t. (&2 * &((idx DIV 2 EXP t) MOD 2) - &1) * &2 pow (15 * t)))`;;

let edwards448_comb4_neg = new_definition
 `edwards448_comb4_neg u m i <=> edwards448_comb4_window u m i < 128`;;

let edwards448_comb4_idx = new_definition
 `edwards448_comb4_idx u m i =
    if edwards448_comb4_neg u m i then 127 - edwards448_comb4_window u m i
    else edwards448_comb4_window u m i - 128`;;

(* The decoding identity on 8 arbitrary bits, by enumeration. *)

let EDWARDS448_COMB4_DIGIT_DECODE = prove
 (`!b. (!t. t < 8 ==> b t < 2)
       ==> isum (0..7) (\t. (&2 * &(b t) - &1) * &2 pow (15 * t)) =
           (if nsum (0..7) (\t. b t * 2 EXP t) < 128
            then --(&2 pow 105 +
                    isum (0..6)
                     (\t. (&2 * &(((127 - nsum (0..7) (\t. b t * 2 EXP t))
                                   DIV 2 EXP t) MOD 2) - &1) *
                          &2 pow (15 * t)))
            else &2 pow 105 +
                 isum (0..6)
                  (\t. (&2 * &(((nsum (0..7) (\t. b t * 2 EXP t) - 128)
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

let EDWARDS448_COMB4_COMB_ENTRY = prove
 (`!u m i. edwards448_comb4_comb u m i =
           if edwards448_comb4_neg u m i
           then --(edwards448_comb4_entry m (edwards448_comb4_idx u m i))
           else edwards448_comb4_entry m (edwards448_comb4_idx u m i)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `\t. (u DIV 2 EXP (120 * m + 15 * t + i)) MOD 2`
    EDWARDS448_COMB4_DIGIT_DECODE) THEN
  REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
  REWRITE_TAC[edwards448_comb4_comb; edwards448_comb4_neg; edwards448_comb4_idx;
              edwards448_comb4_entry; edwards448_comb4_window;
              edwards448_comb_sbit] THEN
  DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `&2 pow (120 * m) *
    isum (0..7)
     (\t. (&2 * &((u DIV 2 EXP (120 * m + 15 * t + i)) MOD 2) - &1) *
          &2 pow (15 * t))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    REWRITE_TAC[INT_POW_ADD] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC INT_RING;
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_RING]);;

let EDWARDS448_COMB4_WINDOW_BOUND = prove
 (`!u m i. edwards448_comb4_window u m i < 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards448_comb4_window] THEN
  MP_TAC(ISPECL [`\t. (u DIV 2 EXP (120 * m + 15 * t + i)) MOD 2`; `7`]
    EDWARDS448_COMB_NSUM_BITS_BOUND) THEN
  REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let EDWARDS448_COMB4_IDX_BOUND = prove
 (`!u m i. edwards448_comb4_idx u m i < 128`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] EDWARDS448_COMB4_WINDOW_BOUND) THEN
  REWRITE_TAC[edwards448_comb4_idx; edwards448_comb4_neg] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The group-level invariants, in the order of the code.                     *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_COMB4_ACC_STEP_GROUP = prove
 (`!u i m. i < 15 /\ m < 3
           ==> group_mul edwards448_group
                 (group_zpow edwards448_group F_448
                    (edwards448_comb4_acc u i (m + 1)))
                 (group_zpow edwards448_group F_448
                    (edwards448_comb4_comb u m i)) =
               group_zpow edwards448_group F_448 (edwards448_comb4_acc u i m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EDWARDS448_COMB_ZPOW_ADD] THEN
  AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC EDWARDS448_COMB4_ACC_STEP THEN ASM_REWRITE_TAC[]);;

let EDWARDS448_COMB4_ACC_DOUBLE_GROUP = prove
 (`!u i. i < 14
         ==> group_mul edwards448_group
               (group_mul edwards448_group
                 (group_zpow edwards448_group F_448
                    (edwards448_comb4_acc u (i + 1) 0))
                 (group_zpow edwards448_group F_448
                    (edwards448_comb4_acc u (i + 1) 0)))
               (group_zpow edwards448_group F_448
                  (edwards448_comb4_comb u 3 i)) =
             group_zpow edwards448_group F_448 (edwards448_comb4_acc u i 3)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EDWARDS448_COMB4_ACC_DOUBLE] THEN
  REWRITE_TAC[EDWARDS448_COMB_ZPOW_ADD] THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let EDWARDS448_COMB4_COMB_GROUP = prove
 (`!u m i. group_zpow edwards448_group F_448 (edwards448_comb4_comb u m i) =
           if edwards448_comb4_neg u m i
           then group_inv edwards448_group
                 (group_zpow edwards448_group F_448
                    (edwards448_comb4_entry m (edwards448_comb4_idx u m i)))
           else group_zpow edwards448_group F_448
                  (edwards448_comb4_entry m (edwards448_comb4_idx u m i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EDWARDS448_COMB4_COMB_ENTRY] THEN
  COND_CASES_TAC THEN REWRITE_TAC[EDWARDS448_COMB_ZPOW_NEG]);;

let EDWARDS448_COMB4_FINAL_GROUP = prove
 (`!k. k < 2 EXP 448
       ==> group_zpow edwards448_group F_448
            (edwards448_comb4_acc (edwards448_comb4_u k) 0 0) =
           group_pow edwards448_group F_448 k`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EDWARDS448_COMB4_ACC_FINAL] THEN
  REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW); EDWARDS448_COMB_ZPOW_EQ] THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The affine coordinates of the table entries, by explicit additions.       *)
(* ------------------------------------------------------------------------- *)

(* zpow (&2 pow k) as |- zpow (&N) = (&x,&y), by doubling, k < 480. *)

let edwards448_comb4_pow2 =
  let arr = Array.make 480 EDWARDS448_COMB_F_THM and n = ref 1 in
  fun k ->
    if k < 0 || k > 479 then failwith "edwards448_comb4_pow2: out of range" else
    (while !n <= k do
       arr.(!n) <- EDWARDS448_COMB_ADD_RULE arr.(!n - 1) arr.(!n - 1);
       n := !n + 1
     done;
     arr.(k));;

(* Row m: entry 0 is 2^(120m) * (2^105 - sum_{t<7} 2^(15t)); entry idx is     *)
(* entry idx - 2^t0 plus 2 * 2^(120m + 15 t0) for t0 the lowest set bit.      *)

let edwards448_comb4_row =
  let cache = Array.make 4 [||] in
  fun m ->
    if m < 0 || m > 3 then failwith "edwards448_comb4_row: out of range" else
    if Array.length cache.(m) > 0 then cache.(m) else
    let b = 120 * m in
    let e0 = itlist
     (fun t th ->
        EDWARDS448_COMB_ADD_RULE th
         (EDWARDS448_COMB_NEG_RULE (edwards448_comb4_pow2 (b + 15 * t))))
     (rev(0--6)) (edwards448_comb4_pow2 (b + 105)) in
    let arr = Array.make 128 e0 in
    for idx = 1 to 127 do
      let t0 = edwards448_comb_lowbit idx in
      arr.(idx) <- EDWARDS448_COMB_ADD_RULE arr.(idx - 1 lsl t0)
                                            (edwards448_comb4_pow2 (b + 15 * t0 + 1))
    done;
    cache.(m) <- arr; arr;;

let EDWARDS448_COMB4_ENTRY_EVAL_CONV =
  REWRITE_CONV[edwards448_comb4_entry] THENC
  DEPTH_CONV NUM_RED_CONV THENC
  ONCE_DEPTH_CONV EXPAND_ISUM_CONV THENC
  DEPTH_CONV NUM_RED_CONV THENC INT_REDUCE_CONV;;

(* |- group_zpow edwards448_group F_448 (edwards448_comb4_entry m idx) =     *)
(*    (&x,&y) with numerals x, y < p_448 (x <> 0).                           *)

let EDWARDS448_COMB4_ENTRY_THM =
  let cache = Hashtbl.create 600 in
  fun m idx ->
    try Hashtbl.find cache (m,idx) with Not_found ->
    if m < 0 || m > 3 || idx < 0 || idx >= 128
    then failwith "EDWARDS448_COMB4_ENTRY_THM: out of range" else
    let th = (edwards448_comb4_row m).(idx) in
    let eth = EDWARDS448_COMB4_ENTRY_EVAL_CONV
     (list_mk_comb(`edwards448_comb4_entry`,
                   [mk_small_numeral m; mk_small_numeral idx])) in
    let th' = CONV_RULE(LAND_CONV(RAND_CONV(REWR_CONV(SYM eth)))) th in
    Hashtbl.add cache (m,idx) th'; th';;

(* ========================================================================= *)
(* Part 2a. The table: the entries as numbers E = x + 2^448 * y + 2^896 * k   *)
(* (k = d_448 * x * y mod p_448, the 168 bytes of the entry), the byte-plane *)
(* layout of a block of 128 entries, the lanes of the lookup passes, and the *)
(* logical table edwards448_comb4_tab (the 512 entry numbers, block m at     *)
(* 128 * m, computed by EDWARDS448_COMB4_ENTRY_THM). The byte-plane          *)
(* machinery follows the x86 p521_jscalarmulbase proof.                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Byte planes of a list l of 128 entry numbers (168 bytes each): first, for *)
(* j < 8 and groups g < 8 of 16 entries, the bytes 160 + j of the 16         *)
(* entries; then for j < 80 and g < 8, the bytes j of the 16 entries and     *)
(* then their bytes 80 + j. 21504 bytes.                                     *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb4_lconcat = define
 `edwards448_comb4_lconcat ([]:(A list)list) = [] /\
  edwards448_comb4_lconcat (CONS (h:A list) t) =
    APPEND h (edwards448_comb4_lconcat t)`;;

let edwards448_comb4_byte = new_definition
 `edwards448_comb4_byte j c = (word((c DIV 2 EXP (8 * j)) MOD 256):byte)`;;

let edwards448_comb4_groups = new_definition
 `edwards448_comb4_groups (l:num list) =
    MAP (\g. SUB_LIST(16 * g,16) l) (list_of_seq (\g. g) 8)`;;

let edwards448_comb4_xpart = new_definition
 `edwards448_comb4_xpart (l:num list) =
    edwards448_comb4_lconcat
     (MAP (\j. edwards448_comb4_lconcat
                (MAP (\gl. MAP (\c. edwards448_comb4_byte (160 + j) c) gl)
                     (edwards448_comb4_groups l)))
          (list_of_seq (\j. j) 8))`;;

let edwards448_comb4_ypart = new_definition
 `edwards448_comb4_ypart (l:num list) =
    edwards448_comb4_lconcat
     (MAP (\j. edwards448_comb4_lconcat
                (MAP (\gl. APPEND (MAP (\c. edwards448_comb4_byte j c) gl)
                                  (MAP (\c. edwards448_comb4_byte (80 + j) c) gl))
                     (edwards448_comb4_groups l)))
          (list_of_seq (\j. j) 80))`;;

let edwards448_comb4_planes = new_definition
 `edwards448_comb4_planes (l:num list) =
    APPEND (edwards448_comb4_xpart l) (edwards448_comb4_ypart l)`;;

let EDWARDS448_COMB4_LENGTH_LCONCAT = prove
 (`!m (ls:(A list)list).
        ALL (\x. LENGTH x = m) ls
          ==> LENGTH (edwards448_comb4_lconcat ls) = m * LENGTH ls`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[edwards448_comb4_lconcat; ALL; LENGTH; LENGTH_APPEND] THEN
  ARITH_TAC);;

let EDWARDS448_COMB4_EL_LCONCAT = prove
 (`!m (ls:(A list)list) b e.
        ALL (\x. LENGTH x = m) ls /\ b < LENGTH ls /\ e < m
        ==> EL (m * b + e) (edwards448_comb4_lconcat ls) = EL e (EL b ls)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  REWRITE_TAC[ALL; edwards448_comb4_lconcat] THEN
  X_GEN_TAC `b:num` THEN STRUCT_CASES_TAC(SPEC `b:num` num_CASES) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[EL_APPEND] THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; EL; HD];
    REWRITE_TAC[ARITH_RULE `~(m * SUC b + e < m)`;
                ARITH_RULE `(m * SUC b + e) - m = m * b + e`; EL; TL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SUC n < SUC (LENGTH (t:(A list)list))` THEN ARITH_TAC]);;

let EDWARDS448_COMB4_EL_SUB_LIST = prove
 (`!(l:A list) k n e. e < n /\ k + n <= LENGTH l
                      ==> EL e (SUB_LIST(k,n) l) = EL (k + e) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH] THENL
   [ARITH_TAC; ALL_TAC] THEN
  INDUCT_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[LT] THEN INDUCT_TAC THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; EL; HD; TL; ADD_CLAUSES] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n:num`; `e:num`]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[SUB_LIST_CLAUSES] THEN
    REWRITE_TAC[ADD_CLAUSES; EL; TL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let EDWARDS448_COMB4_NUM_OF_BYTELIST_BYTE = prove
 (`!l k. k < LENGTH l
         ==> (num_of_bytelist l DIV 2 EXP (8 * k)) MOD 256 = val(EL k l:byte)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; CONJUNCT1 LT] THEN
  INDUCT_TAC THEN REWRITE_TAC[num_of_bytelist; EL; HD; TL; LT_SUC] THENL
   [REWRITE_TAC[MULT_CLAUSES; EXP; DIV_1] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `a + 256 * b = b * 256 + a`] THEN
    REWRITE_TAC[MOD_MULT_ADD] THEN DISCH_TAC THEN MATCH_MP_TAC MOD_LT THEN
    MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ARITH_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
     (ASSUME `k < LENGTH(t:byte list)`))]) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ARITH_RULE `8 * SUC k = 8 + 8 * k`; EXP_ADD; GSYM DIV_DIV] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `val(h:byte)` THEN
    MP_TAC(ISPEC `h:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    ARITH_TAC]);;

let EDWARDS448_COMB4_LENGTH_GROUPS = prove
 (`!l. LENGTH(edwards448_comb4_groups l) = 8`,
  REWRITE_TAC[edwards448_comb4_groups; LENGTH_MAP; LENGTH_LIST_OF_SEQ]);;

let EDWARDS448_COMB4_EL_GROUPS = prove
 (`!l g. g < 8 ==> EL g (edwards448_comb4_groups l) = SUB_LIST(16 * g,16) l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards448_comb4_groups] THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ]);;

let EDWARDS448_COMB4_ALL_GROUPS = prove
 (`!l. LENGTH l = 128
       ==> ALL (\x. LENGTH x = 16) (edwards448_comb4_groups l)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_EL; EDWARDS448_COMB4_LENGTH_GROUPS] THEN
  X_GEN_TAC `g:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_EL_GROUPS] THEN
  REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC);;

let EDWARDS448_COMB4_ALL_XROWS = prove
 (`!l j. LENGTH l = 128
         ==> ALL (\x. LENGTH x = 16)
              (MAP (\gl. MAP (\c. edwards448_comb4_byte (160 + j) c) gl)
                   (edwards448_comb4_groups l))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ALL_MAP; o_DEF; LENGTH_MAP] THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_ALL_GROUPS]);;

let EDWARDS448_COMB4_ALL_YROWS = prove
 (`!l j. LENGTH l = 128
         ==> ALL (\x. LENGTH x = 32)
              (MAP (\gl. APPEND (MAP (\c. edwards448_comb4_byte j c) gl)
                                (MAP (\c. edwards448_comb4_byte (80 + j) c) gl))
                   (edwards448_comb4_groups l))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ALL_MAP; o_DEF; LENGTH_APPEND; LENGTH_MAP] THEN
  MP_TAC(SPEC `l:num list` EDWARDS448_COMB4_ALL_GROUPS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN
  SIMP_TAC[] THEN ARITH_TAC);;

let EDWARDS448_COMB4_LENGTH_XROW = prove
 (`!l j. LENGTH l = 128
         ==> LENGTH (edwards448_comb4_lconcat
                     (MAP (\gl. MAP (\c. edwards448_comb4_byte (160 + j) c) gl)
                          (edwards448_comb4_groups l))) = 128`,
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`16`; rand(rand(lhand w))]
                     EDWARDS448_COMB4_LENGTH_LCONCAT)) THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_ALL_XROWS; LENGTH_MAP;
               EDWARDS448_COMB4_LENGTH_GROUPS] THEN
  ARITH_TAC);;

let EDWARDS448_COMB4_LENGTH_YROW = prove
 (`!l j. LENGTH l = 128
         ==> LENGTH (edwards448_comb4_lconcat
                     (MAP (\gl. APPEND (MAP (\c. edwards448_comb4_byte j c) gl)
                                       (MAP (\c. edwards448_comb4_byte (80 + j) c) gl))
                          (edwards448_comb4_groups l))) = 256`,
  REPEAT STRIP_TAC THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`32`; rand(rand(lhand w))]
                     EDWARDS448_COMB4_LENGTH_LCONCAT)) THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_ALL_YROWS; LENGTH_MAP;
               EDWARDS448_COMB4_LENGTH_GROUPS] THEN
  ARITH_TAC);;

let EDWARDS448_COMB4_LENGTH_XPART = prove
 (`!l. LENGTH l = 128 ==> LENGTH (edwards448_comb4_xpart l) = 1024`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards448_comb4_xpart] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`128`; rand(rand(lhand w))]
                     EDWARDS448_COMB4_LENGTH_LCONCAT)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL_MAP; o_DEF; GSYM ALL_EL; LENGTH_LIST_OF_SEQ] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ; EDWARDS448_COMB4_LENGTH_XROW];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
    ARITH_TAC]);;

let EDWARDS448_COMB4_LENGTH_YPART = prove
 (`!l. LENGTH l = 128 ==> LENGTH (edwards448_comb4_ypart l) = 20480`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards448_comb4_ypart] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`256`; rand(rand(lhand w))]
                     EDWARDS448_COMB4_LENGTH_LCONCAT)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALL_MAP; o_DEF; GSYM ALL_EL; LENGTH_LIST_OF_SEQ] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[EL_LIST_OF_SEQ; EDWARDS448_COMB4_LENGTH_YROW];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
    ARITH_TAC]);;

let EDWARDS448_COMB4_LENGTH_PLANES = prove
 (`!l. LENGTH l = 128 ==> LENGTH (edwards448_comb4_planes l) = 21504`,
  SIMP_TAC[edwards448_comb4_planes; LENGTH_APPEND;
           EDWARDS448_COMB4_LENGTH_XPART; EDWARDS448_COMB4_LENGTH_YPART] THEN
  ARITH_TAC);;

let EDWARDS448_COMB4_EL_GROUP_ENTRY = prove
 (`!l e. LENGTH l = 128 /\ e < 128
         ==> e DIV 16 < 8 /\ e MOD 16 < 16 /\
             EL (e MOD 16) (EL (e DIV 16) (edwards448_comb4_groups l)) = EL e l /\
             LENGTH (EL (e DIV 16) (edwards448_comb4_groups l)) = 16`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `e DIV 16 < 8` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `e MOD 16 < 16 /\
                16 * (e DIV 16) + e MOD 16 = e /\ 16 * (e DIV 16) + 16 <= 128`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`e:num`; `16`] DIVISION) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_EL_GROUPS; LENGTH_SUB_LIST] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `16 * e DIV 16`; `16`; `e MOD 16`]
      EDWARDS448_COMB4_EL_SUB_LIST) THEN ASM_SIMP_TAC[];
    ASM_ARITH_TAC]);;

let EDWARDS448_COMB4_EL_PLANES_X = prove
 (`!l j e. LENGTH l = 128 /\ j < 8 /\ e < 128
           ==> EL (128 * j + 16 * (e DIV 16) + e MOD 16)
                  (edwards448_comb4_planes l) =
               edwards448_comb4_byte (160 + j) (EL e l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:num list`; `e:num`] EDWARDS448_COMB4_EL_GROUP_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[edwards448_comb4_planes; EL_APPEND] THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_LENGTH_XPART] THEN
  SUBGOAL_THEN `128 * j + 16 * e DIV 16 + e MOD 16 < 1024` (fun th ->
    REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[edwards448_comb4_xpart] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`128`; rand(rand(lhand w)); `j:num`;
                                  `16 * e DIV 16 + e MOD 16`]
                     EDWARDS448_COMB4_EL_LCONCAT)) THEN
  REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL_MAP; o_DEF] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM ALL_EL; LENGTH_LIST_OF_SEQ] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[EL_LIST_OF_SEQ; EDWARDS448_COMB4_LENGTH_XROW];
      ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`16`; rand(rand(lhand w)); `e DIV 16`; `e MOD 16`]
                     EDWARDS448_COMB4_EL_LCONCAT)) THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_ALL_XROWS; LENGTH_MAP;
               EDWARDS448_COMB4_LENGTH_GROUPS] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[EL_MAP; EDWARDS448_COMB4_LENGTH_GROUPS]);;

let EDWARDS448_COMB4_EL_PLANES_Y = prove
 (`!l j e. LENGTH l = 128 /\ j < 80 /\ e < 128
           ==> EL (1024 + 256 * j + 32 * (e DIV 16) + e MOD 16)
                  (edwards448_comb4_planes l) =
               edwards448_comb4_byte j (EL e l) /\
               EL (1024 + 256 * j + 32 * (e DIV 16) + 16 + e MOD 16)
                  (edwards448_comb4_planes l) =
               edwards448_comb4_byte (80 + j) (EL e l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`l:num list`; `e:num`] EDWARDS448_COMB4_EL_GROUP_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[edwards448_comb4_planes; EL_APPEND] THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_LENGTH_XPART] THEN
  REWRITE_TAC[ARITH_RULE `~(1024 + x < 1024) /\ (1024 + x) - 1024 = x`] THEN
  REWRITE_TAC[edwards448_comb4_ypart] THEN
  SUBGOAL_THEN
   `!x. x < 32
        ==> EL (256 * j + 32 * e DIV 16 + x)
             (edwards448_comb4_lconcat
              (MAP (\j. edwards448_comb4_lconcat
                     (MAP (\gl. APPEND (MAP (\c. edwards448_comb4_byte j c) gl)
                                       (MAP (\c. edwards448_comb4_byte (80 + j) c) gl))
                          (edwards448_comb4_groups l)))
                   (list_of_seq (\j. j) 80))) =
            EL x (APPEND (MAP (\c. edwards448_comb4_byte j c)
                              (EL (e DIV 16) (edwards448_comb4_groups l)))
                         (MAP (\c. edwards448_comb4_byte (80 + j) c)
                              (EL (e DIV 16) (edwards448_comb4_groups l))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num` THEN DISCH_TAC THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`256`; rand(rand(lhand w)); `j:num`;
                                    `32 * e DIV 16 + x`]
                       EDWARDS448_COMB4_EL_LCONCAT)) THEN
    REWRITE_TAC[LENGTH_MAP; LENGTH_LIST_OF_SEQ; ADD_ASSOC] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ALL_MAP; o_DEF] THEN CONJ_TAC THENL
       [REWRITE_TAC[GSYM ALL_EL; LENGTH_LIST_OF_SEQ] THEN REPEAT STRIP_TAC THEN
        ASM_SIMP_TAC[EL_LIST_OF_SEQ; EDWARDS448_COMB4_LENGTH_YROW];
        ASM_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM ADD_ASSOC] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[EL_MAP; LENGTH_LIST_OF_SEQ; EL_LIST_OF_SEQ] THEN
    W(fun (asl,w) -> MP_TAC(ISPECL [`32`; rand(rand(lhand w)); `e DIV 16`; `x:num`]
                       EDWARDS448_COMB4_EL_LCONCAT)) THEN
    ASM_SIMP_TAC[EDWARDS448_COMB4_ALL_YROWS; LENGTH_MAP;
                 EDWARDS448_COMB4_LENGTH_GROUPS] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[EL_MAP; EDWARDS448_COMB4_LENGTH_GROUPS];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `e MOD 16` th) THEN
                          MP_TAC(SPEC `16 + e MOD 16` th)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[EL_APPEND; LENGTH_MAP] THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(16 + x < 16) /\ (16 + x) - 16 = x`] THEN
  ASM_SIMP_TAC[EL_MAP]);;

(* ------------------------------------------------------------------------- *)
(* Chunks of a number t (the plane table as read from memory) and the lanes *)
(* of a pass: lane e gets bytes 16 * k + i (h = 0) and 80 + 16 * k + i       *)
(* (h = 1) of the entry in block k < 5 and bytes 160 + i in the last 8.      *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb4_chunk = new_definition
 `edwards448_comb4_chunk (t:num) k:N word = word(t DIV 2 EXP (8 * k))`;;

let edwards448_comb4_lblk = new_definition
 `edwards448_comb4_lblk t e k h =
   (word_join
    (word_join
     (word_join
      (word_join
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 15) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte)
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 14) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte):(16)word)
      (word_join
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 13) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte)
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 12) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte):(16)word):(32)word)
     (word_join
      (word_join
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 11) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte)
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 10) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte):(16)word)
      (word_join
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 9) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte)
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 8) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte):(16)word):(32)word):(64)word)
    (word_join
     (word_join
      (word_join
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 7) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte)
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 6) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte):(16)word)
      (word_join
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 5) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte)
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 4) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte):(16)word):(32)word)
     (word_join
      (word_join
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 3) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte)
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 2) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte):(16)word)
      (word_join
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 1) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte)
       (edwards448_comb4_chunk t (1024 + 256 * (16 * k + 0) + 32 * (e DIV 16) + 16 * h + e MOD 16):byte):(16)word):(32)word):(64)word):int128)`;;

let edwards448_comb4_lx8 = new_definition
 `edwards448_comb4_lx8 t e =
   (word_join
    (word_join
     (word_join (edwards448_comb4_chunk t (128 * 7 + e):byte)
                (edwards448_comb4_chunk t (128 * 6 + e):byte):(16)word)
     (word_join (edwards448_comb4_chunk t (128 * 5 + e):byte)
                (edwards448_comb4_chunk t (128 * 4 + e):byte):(16)word):(32)word)
    (word_join
     (word_join (edwards448_comb4_chunk t (128 * 3 + e):byte)
                (edwards448_comb4_chunk t (128 * 2 + e):byte):(16)word)
     (word_join (edwards448_comb4_chunk t (128 * 1 + e):byte)
                (edwards448_comb4_chunk t (128 * 0 + e):byte):(16)word):(32)word):int64)`;;

let edwards448_comb4_lane = new_definition
 `edwards448_comb4_lane t e =
    val(edwards448_comb4_lblk t e 0 0) +
    2 EXP 128 * val(edwards448_comb4_lblk t e 1 0) +
    2 EXP 256 * val(edwards448_comb4_lblk t e 2 0) +
    2 EXP 384 * val(edwards448_comb4_lblk t e 3 0) +
    2 EXP 512 * val(edwards448_comb4_lblk t e 4 0) +
    2 EXP 640 * val(edwards448_comb4_lblk t e 0 1) +
    2 EXP 768 * val(edwards448_comb4_lblk t e 1 1) +
    2 EXP 896 * val(edwards448_comb4_lblk t e 2 1) +
    2 EXP 1024 * val(edwards448_comb4_lblk t e 3 1) +
    2 EXP 1152 * val(edwards448_comb4_lblk t e 4 1) +
    2 EXP 1280 * val(edwards448_comb4_lx8 t e)`;;

let EDWARDS448_COMB4_VAL_BYTE = prove
 (`!j c. val(edwards448_comb4_byte j c) = (c DIV 2 EXP (8 * j)) MOD 256`,
  REWRITE_TAC[edwards448_comb4_byte; VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL]);;

let EDWARDS448_COMB4_VAL_CHUNK_BYTELIST = prove
 (`!l k. k < LENGTH l
         ==> val(edwards448_comb4_chunk (num_of_bytelist l) k:byte) =
             val(EL k l:byte)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[edwards448_comb4_chunk; VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_NUM_OF_BYTELIST_BYTE]);;

let EDWARDS448_COMB4_CHUNK_PLANES = prove
 (`!l j e.
     LENGTH l = 128 /\ e < 128
     ==> (j < 8
          ==> val(edwards448_comb4_chunk
                   (num_of_bytelist (edwards448_comb4_planes l))
                   (128 * j + e):byte) =
              (EL e l DIV 2 EXP (8 * (160 + j))) MOD 256) /\
         (j < 80
          ==> val(edwards448_comb4_chunk
                   (num_of_bytelist (edwards448_comb4_planes l))
                   (1024 + 256 * j + 32 * (e DIV 16) + e MOD 16):byte) =
              (EL e l DIV 2 EXP (8 * j)) MOD 256 /\
              val(edwards448_comb4_chunk
                   (num_of_bytelist (edwards448_comb4_planes l))
                   (1024 + 256 * j + 32 * (e DIV 16) + 16 + e MOD 16):byte) =
              (EL e l DIV 2 EXP (8 * (80 + j))) MOD 256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `e DIV 16 < 8 /\ e MOD 16 < 16` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`e:num`; `16`] DIVISION) THEN
    ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `128 * j + e = 128 * j + 16 * e DIV 16 + e MOD 16`
    SUBST1_TAC THENL
     [MP_TAC(SPECL [`e:num`; `16`] DIVISION) THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `128 * j + 16 * e DIV 16 + e MOD 16 <
                  LENGTH (edwards448_comb4_planes l)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[EDWARDS448_COMB4_LENGTH_PLANES] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[EDWARDS448_COMB4_VAL_CHUNK_BYTELIST] THEN
      ASM_SIMP_TAC[EDWARDS448_COMB4_EL_PLANES_X; EDWARDS448_COMB4_VAL_BYTE]];
    SUBGOAL_THEN `1024 + 256 * j + 32 * e DIV 16 + e MOD 16 <
                  LENGTH (edwards448_comb4_planes l) /\
                  1024 + 256 * j + 32 * e DIV 16 + 16 + e MOD 16 <
                  LENGTH (edwards448_comb4_planes l)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[EDWARDS448_COMB4_LENGTH_PLANES] THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[EDWARDS448_COMB4_VAL_CHUNK_BYTELIST] THEN
      ASM_SIMP_TAC[EDWARDS448_COMB4_EL_PLANES_Y; EDWARDS448_COMB4_VAL_BYTE]]]);;

let EDWARDS448_COMB4_VAL_JOINS = prove
 (`(!(h:byte) (l:byte). val(word_join h l:(16)word) = 2 EXP 8 * val h + val l) /\
   (!(h:(16)word) (l:(16)word). val(word_join h l:(32)word) = 2 EXP 16 * val h + val l) /\
   (!(h:(32)word) (l:(32)word). val(word_join h l:(64)word) = 2 EXP 32 * val h + val l) /\
   (!(h:(64)word) (l:(64)word). val(word_join h l:(128)word) = 2 EXP 64 * val h + val l)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_JOIN_SIMPLE o lhand o snd) THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_16; DIMINDEX_32; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let EDWARDS448_COMB4_JOIN16_SUM = prove
 (`!f:num->num.
     2 EXP 64 *
     (2 EXP 32 * (2 EXP 16 * (2 EXP 8 * f 15 + f 14) + 2 EXP 8 * f 13 + f 12) +
      2 EXP 16 * (2 EXP 8 * f 11 + f 10) + 2 EXP 8 * f 9 + f 8) +
     2 EXP 32 * (2 EXP 16 * (2 EXP 8 * f 7 + f 6) + 2 EXP 8 * f 5 + f 4) +
     2 EXP 16 * (2 EXP 8 * f 3 + f 2) + 2 EXP 8 * f 1 + f 0 =
     nsum(0..15) (\i. 2 EXP (8 * i) * f i)`,
  GEN_TAC THEN CONV_TAC(RAND_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let EDWARDS448_COMB4_JOIN8_SUM = prove
 (`!f:num->num.
     2 EXP 32 * (2 EXP 16 * (2 EXP 8 * f 7 + f 6) + 2 EXP 8 * f 5 + f 4) +
     2 EXP 16 * (2 EXP 8 * f 3 + f 2) + 2 EXP 8 * f 1 + f 0 =
     nsum(0..7) (\i. 2 EXP (8 * i) * f i)`,
  GEN_TAC THEN CONV_TAC(RAND_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let EDWARDS448_COMB4_LBLK_SUM = prove
 (`!t e k h. val(edwards448_comb4_lblk t e k h) =
     nsum(0..15) (\i. 2 EXP (8 * i) *
       val(edwards448_comb4_chunk t (1024 + 256 * (16 * k + i) +
                                     32 * (e DIV 16) + 16 * h + e MOD 16):byte))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[edwards448_comb4_lblk; EDWARDS448_COMB4_VAL_JOINS] THEN
  W(fun (asl,w) ->
    let f = mk_abs(`i:num`,
      mk_comb(`val:byte->num`,
       subst [`i:num`,`ii:num`]
        `edwards448_comb4_chunk t (1024 + 256 * (16 * k + ii) +
                                  32 * (e DIV 16) + 16 * h + e MOD 16):byte`)) in
    MP_TAC(BETA_RULE(SPEC f EDWARDS448_COMB4_JOIN16_SUM))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let EDWARDS448_COMB4_LX8_SUM = prove
 (`!t e. val(edwards448_comb4_lx8 t e) =
     nsum(0..7) (\i. 2 EXP (8 * i) *
       val(edwards448_comb4_chunk t (128 * i + e):byte))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[edwards448_comb4_lx8; EDWARDS448_COMB4_VAL_JOINS] THEN
  W(fun (asl,w) ->
    let f = mk_abs(`i:num`,
      mk_comb(`val:byte->num`,
       subst [`i:num`,`ii:num`]
        `edwards448_comb4_chunk t (128 * ii + e):byte`)) in
    MP_TAC(BETA_RULE(SPEC f EDWARDS448_COMB4_JOIN8_SUM))) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC);;

let EDWARDS448_COMB4_BYTES_SUM = prove
 (`!x n. nsum(0..n) (\b. ((x DIV 2 EXP (8 * b)) MOD 256) * 2 EXP (8 * b)) =
         x MOD 2 EXP (8 * (n + 1))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[NSUM_CLAUSES_NUMSEG] THENL
   [REWRITE_TAC[MULT_CLAUSES; EXP; DIV_1] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[LE_0] THEN
    REWRITE_TAC[ARITH_RULE `8 * (SUC n + 1) = 8 * (n + 1) + 8`; EXP_ADD] THEN
    REWRITE_TAC[MOD_MULT_MOD] THEN
    REWRITE_TAC[ARITH_RULE `SUC n = n + 1`; ARITH_RULE `2 EXP 8 = 256`] THEN
    ARITH_TAC]);;

let EDWARDS448_COMB4_LBLK_PLANES = prove
 (`!l e k h.
     LENGTH l = 128 /\ e < 128 /\ k < 5 /\ h < 2
     ==> val(edwards448_comb4_lblk
              (num_of_bytelist (edwards448_comb4_planes l)) e k h) =
         (EL e l DIV 2 EXP (640 * h + 128 * k)) MOD 2 EXP 128`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EDWARDS448_COMB4_LBLK_SUM] THEN
  TRANS_TAC EQ_TRANS
   `nsum(0..15) (\i. ((EL e (l:num list) DIV 2 EXP (640 * h + 128 * k) DIV
                       2 EXP (8 * i)) MOD 256) * 2 EXP (8 * i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`l:num list`; `16 * k + i`; `e:num`]
                 EDWARDS448_COMB4_CHUNK_PLANES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `h < 2` THEN SPEC_TAC(`h:num`,`h:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ADD_CLAUSES] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    REWRITE_TAC[EDWARDS448_COMB4_BYTES_SUM] THEN CONV_TAC NUM_REDUCE_CONV]);;

let EDWARDS448_COMB4_LX8_PLANES = prove
 (`!l e.
     LENGTH l = 128 /\ e < 128
     ==> val(edwards448_comb4_lx8
              (num_of_bytelist (edwards448_comb4_planes l)) e) =
         (EL e l DIV 2 EXP 1280) MOD 2 EXP 64`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EDWARDS448_COMB4_LX8_SUM] THEN
  TRANS_TAC EQ_TRANS
   `nsum(0..7) (\i. ((EL e (l:num list) DIV 2 EXP 1280 DIV
                       2 EXP (8 * i)) MOD 256) * 2 EXP (8 * i))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [MULT_SYM] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(SPECL [`l:num list`; `i:num`; `e:num`]
                 EDWARDS448_COMB4_CHUNK_PLANES) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    REWRITE_TAC[EDWARDS448_COMB4_BYTES_SUM] THEN CONV_TAC NUM_REDUCE_CONV]);;

let EDWARDS448_COMB4_SPLIT_STEP = prove
 (`!x n. x DIV 2 EXP n =
         (x DIV 2 EXP n) MOD 2 EXP 128 + 2 EXP 128 * x DIV 2 EXP (n + 128)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  MP_TAC(SPECL [`x DIV 2 EXP n`; `2 EXP 128`] (CONJUNCT2 DIVISION_SIMP)) THEN
  ARITH_TAC);;

let EDWARDS448_COMB4_SPLIT1344 = prove
 (`!x. x < 2 EXP 1344
       ==> (x DIV 2 EXP (640 * 0 + 128 * 0)) MOD 2 EXP 128 +
           2 EXP 128 * (x DIV 2 EXP (640 * 0 + 128 * 1)) MOD 2 EXP 128 +
           2 EXP 256 * (x DIV 2 EXP (640 * 0 + 128 * 2)) MOD 2 EXP 128 +
           2 EXP 384 * (x DIV 2 EXP (640 * 0 + 128 * 3)) MOD 2 EXP 128 +
           2 EXP 512 * (x DIV 2 EXP (640 * 0 + 128 * 4)) MOD 2 EXP 128 +
           2 EXP 640 * (x DIV 2 EXP (640 * 1 + 128 * 0)) MOD 2 EXP 128 +
           2 EXP 768 * (x DIV 2 EXP (640 * 1 + 128 * 1)) MOD 2 EXP 128 +
           2 EXP 896 * (x DIV 2 EXP (640 * 1 + 128 * 2)) MOD 2 EXP 128 +
           2 EXP 1024 * (x DIV 2 EXP (640 * 1 + 128 * 3)) MOD 2 EXP 128 +
           2 EXP 1152 * (x DIV 2 EXP (640 * 1 + 128 * 4)) MOD 2 EXP 128 +
           2 EXP 1280 * (x DIV 2 EXP 1280) MOD 2 EXP 64 = x`,
  REPEAT STRIP_TAC THEN CONV_TAC(LAND_CONV(DEPTH_CONV NUM_RED_CONV)) THEN
  SUBGOAL_THEN `(x DIV 2 EXP 1280) MOD 2 EXP 64 = x DIV 2 EXP 1280`
  MP_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `x < 2 EXP 1344` THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun n -> MP_TAC(SPECL [`x:num`; mk_small_numeral n]
                                   EDWARDS448_COMB4_SPLIT_STEP))
   [0;128;256;384;512;640;768;896;1024;1152] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[EXP; DIV_1] THEN CONV_TAC NUM_REDUCE_CONV THEN
  W(fun (asl,w) ->
    let ts = setify(find_terms (fun t -> is_binop `(MOD):num->num->num` t) w) in
    MAP_EVERY (fun (k,t) -> SPEC_TAC(t, mk_var("a"^string_of_int k,`:num`)))
              (zip (0--(length ts - 1)) ts)) THEN
  W(fun (asl,w) ->
    let ts = setify(find_terms (fun t -> is_binop `(DIV):num->num->num` t) w) in
    MAP_EVERY (fun (k,t) -> SPEC_TAC(t, mk_var("d"^string_of_int k,`:num`)))
              (zip (0--(length ts - 1)) ts)) THEN
  REPEAT GEN_TAC THEN ARITH_TAC);;

let EDWARDS448_COMB4_LANE_PLANES = prove
 (`!l e. LENGTH l = 128 /\ e < 128 /\ EL e l < 2 EXP 1344
         ==> edwards448_comb4_lane
              (num_of_bytelist (edwards448_comb4_planes l)) e = EL e l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards448_comb4_lane] THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_LBLK_PLANES; EDWARDS448_COMB4_LX8_PLANES;
               ARITH_RULE `0 < 5 /\ 1 < 5 /\ 2 < 5 /\ 3 < 5 /\ 4 < 5 /\
                           0 < 2 /\ 1 < 2`] THEN
  MP_TAC(SPEC `EL e (l:num list)` EDWARDS448_COMB4_SPLIT1344) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV(LAND_CONV NUM_REDUCE_CONV)) THEN
  CONV_TAC(RAND_CONV(LAND_CONV NUM_REDUCE_CONV)) THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* Part 2b. The logical table, its points and the table data.                *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The affine coordinates of the entries by plain arithmetic, for the table  *)
(* definition (their proofs are EDWARDS448_COMB4_ENTRY_THM, used by          *)
(* EDWARDS448_COMB4_TAB_NIELS): the same additions as edwards448_comb4_row.  *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb4_ml_p =
  (num 2 **/ num 448) -/ (num 2 **/ num 224) -/ num 1;;

let edwards448_comb4_ml_d = edwards448_comb4_ml_p -/ num 39081;;

let edwards448_comb4_ml_mod a =
  let r = mod_num a edwards448_comb4_ml_p in
  if r </ num 0 then r +/ edwards448_comb4_ml_p else r;;

let edwards448_comb4_ml_inv a =
  let rec egcd a b =
    if b =/ num 0 then (a,num 1,num 0) else
    let q = quo_num a b in
    let (g,s,t) = egcd b (a -/ q */ b) in (g,t,s -/ q */ t) in
  let (g,s,_) = egcd (edwards448_comb4_ml_mod a) edwards448_comb4_ml_p in
  if g =/ num 1 then edwards448_comb4_ml_mod s
  else failwith "edwards448_comb4_ml_inv";;

let edwards448_comb4_ml_add (x1,y1) (x2,y2) =
  let t = edwards448_comb4_ml_mod (edwards448_comb4_ml_d */ x1 */ y1 */ x2 */ y2) in
  (edwards448_comb4_ml_mod
    ((x1 */ y2 +/ y1 */ x2) */ edwards448_comb4_ml_inv (num 1 +/ t)),
   edwards448_comb4_ml_mod
    ((y1 */ y2 -/ x1 */ x2) */ edwards448_comb4_ml_inv (num 1 -/ t)));;

let edwards448_comb4_ml_neg (x,y) = (edwards448_comb4_ml_mod (minus_num x),y);;

let edwards448_comb4_ml_pow2 =
  let f = let x,y = dest_pair(rand(concl F_448)) in
          (dest_numeral(rand x),dest_numeral(rand y)) in
  let arr = Array.make 480 f and n = ref 1 in
  fun k ->
    (while !n <= k do
       arr.(!n) <- edwards448_comb4_ml_add arr.(!n - 1) arr.(!n - 1);
       n := !n + 1
     done;
     arr.(k));;

let edwards448_comb4_ml_row =
  let cache = Array.make 4 [||] in
  fun m ->
    if Array.length cache.(m) > 0 then cache.(m) else
    let b = 120 * m in
    let e0 = itlist
     (fun t p -> edwards448_comb4_ml_add p
                   (edwards448_comb4_ml_neg (edwards448_comb4_ml_pow2 (b + 15 * t))))
     (rev(0--6)) (edwards448_comb4_ml_pow2 (b + 105)) in
    let arr = Array.make 128 e0 in
    for idx = 1 to 127 do
      let t0 = edwards448_comb_lowbit idx in
      arr.(idx) <- edwards448_comb4_ml_add arr.(idx - 1 lsl t0)
                    (edwards448_comb4_ml_pow2 (b + 15 * t0 + 1))
    done;
    cache.(m) <- arr; arr;;

(* ------------------------------------------------------------------------- *)
(* The logical table: the 512 entry numbers x + 2^448 * y + 2^896 * k, entry *)
(* e of block m at 128 * m + e.                                              *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb4_entry_num m e =
  let x,y = (edwards448_comb4_ml_row m).(e) in
  let k = mod_num (edwards448_comb4_ml_d */ x */ y) edwards448_comb4_ml_p in
  x +/ (num 2 **/ num 448) */ y +/ (num 2 **/ num 896) */ k;;

let edwards448_comb4_tab = new_definition
 (mk_eq(`edwards448_comb4_tab:num list`,
        mk_list(map (fun i -> mk_numeral(edwards448_comb4_entry_num (i / 128) (i mod 128)))
                    (0--511),`:num`)));;

let EDWARDS448_COMB4_TAB_LENGTH = prove
 (`LENGTH edwards448_comb4_tab = 512`,
  REWRITE_TAC[edwards448_comb4_tab] THEN CONV_TAC(LAND_CONV LENGTH_CONV) THEN
  REFL_TAC);;

let edwards448_comb4_tx = new_definition
 `edwards448_comb4_tx (E:num) = E MOD 2 EXP 448`;;

let edwards448_comb4_ty = new_definition
 `edwards448_comb4_ty (E:num) = (E DIV 2 EXP 448) MOD 2 EXP 448`;;

let edwards448_comb4_tk = new_definition
 `edwards448_comb4_tk (E:num) = E DIV 2 EXP 896`;;

let EDWARDS448_COMB4_TAB_ALL = prove
 (`ALL (\x. x < 2 EXP 1344) edwards448_comb4_tab`,
  REWRITE_TAC[edwards448_comb4_tab; ALL] THEN CONV_TAC NUM_REDUCE_CONV);;

let EDWARDS448_COMB4_TAB_BOUND = prove
 (`!i. i < 512 ==> EL i edwards448_comb4_tab < 2 EXP 1344`,
  MP_TAC EDWARDS448_COMB4_TAB_ALL THEN
  REWRITE_TAC[GSYM ALL_EL; EDWARDS448_COMB4_TAB_LENGTH] THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The table elements as niels forms of the comb entries, by computation:    *)
(* the instance for entry e of block m (EDWARDS448_COMB4_ENTRY_THM and the   *)
(* fields of the element), then all 512 by case analysis.                    *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_COMB4_TAB_NIELS_INSTANCE m e =
  let i = 128 * m + e in
  let eltm = list_mk_comb(`EL:num->num list->num`,
                          [mk_small_numeral i; `edwards448_comb4_tab`]) in
  let eth = (RAND_CONV(REWR_CONV edwards448_comb4_tab) THENC EL_CONV) eltm in
  let nth = edwards448_cb_niels_rule (EDWARDS448_COMB4_ENTRY_THM m e) in
  let fld c f = (RAND_CONV(REWR_CONV eth) THENC REWR_CONV f THENC NUM_REDUCE_CONV)
                  (mk_comb(c,eltm)) in
  let txth = fld `edwards448_comb4_tx` edwards448_comb4_tx
  and tyth = fld `edwards448_comb4_ty` edwards448_comb4_ty
  and tkth = fld `edwards448_comb4_tk` edwards448_comb4_tk in
  CONV_RULE(RAND_CONV(LAND_CONV(REWR_CONV(SYM txth)) THENC
                      RAND_CONV(LAND_CONV(REWR_CONV(SYM tyth)) THENC
                                RAND_CONV(REWR_CONV(SYM tkth))))) nth;;

let EDWARDS448_COMB4_TAB_NIELS = time prove
 (`!m e. m < 4 /\ e < 128
         ==> edwards448_niels
              (group_zpow edwards448_group F_448 (edwards448_comb4_entry m e))
              (edwards448_comb4_tx (EL (128 * m + e) edwards448_comb4_tab),
               edwards448_comb4_ty (EL (128 * m + e) edwards448_comb4_tab),
               edwards448_comb4_tk (EL (128 * m + e) edwards448_comb4_tab))`,
  let ths = flat(map (fun m -> map (EDWARDS448_COMB4_TAB_NIELS_INSTANCE m) (0--127))
                     (0--3)) in
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC ths);;

(* ========================================================================= *)
(* Part 2d. The table data of the object: the four plane tables of the      *)
(* blocks (21504 bytes each) and the 320 bytes of constants of the passes   *)
(* (the vpshufb controls 16 * g, 0x70 x 32 and the transposition shuffle),  *)
(* by linear-time conversions on explicit lists (after the x86 P-384 proof). *)
(* ========================================================================= *)

let EDWARDS448_COMB4_MAP_CONV (elconv:conv) : conv =
  let pth0 = CONJUNCT1 MAP and pth1 = CONJUNCT2 MAP in
  let conv0 = GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm =
    (conv0 ORELSEC (conv1 THENC COMB2_CONV (RAND_CONV elconv) conv)) tm in
  conv;;

let EDWARDS448_COMB4_APPEND_CONV : conv =
  let pth0 = CONJUNCT1 APPEND and pth1 = CONJUNCT2 APPEND in
  let conv0 = GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm = (conv0 ORELSEC (conv1 THENC RAND_CONV conv)) tm in
  conv;;

let EDWARDS448_COMB4_LCONCAT_CONV : conv =
  let pth0 = CONJUNCT1 edwards448_comb4_lconcat
  and pth1 = CONJUNCT2 edwards448_comb4_lconcat in
  let conv0 = GEN_REWRITE_CONV I [pth0] and conv1 = GEN_REWRITE_CONV I [pth1] in
  let rec conv tm =
    (conv0 ORELSEC
     (conv1 THENC RAND_CONV conv THENC EDWARDS448_COMB4_APPEND_CONV)) tm in
  conv;;

let EDWARDS448_COMB4_BYTE_CONV =
  REWR_CONV edwards448_comb4_byte THENC RAND_CONV NUM_REDUCE_CONV;;

(* edwards448_comb4_planes l for an explicit list l of 128 numerals: to an  *)
(* explicit list of 21504 bytes word n. *)

let EDWARDS448_COMB4_PLANES_CONV : conv =
  let MAPC = EDWARDS448_COMB4_MAP_CONV in
  fun tm ->
    let l = rand tm in
    let gth =
      (REWR_CONV edwards448_comb4_groups THENC
       RAND_CONV LIST_OF_SEQ_CONV THENC
       MAPC (BETA_CONV THENC
             RATOR_CONV(RAND_CONV(LAND_CONV NUM_REDUCE_CONV)) THENC
             SUB_LIST_CONV))
      (mk_comb(`edwards448_comb4_groups`,l)) in
    let xconv =
      REWR_CONV edwards448_comb4_xpart THENC
      GEN_REWRITE_CONV ONCE_DEPTH_CONV [gth] THENC
      RAND_CONV(RAND_CONV LIST_OF_SEQ_CONV THENC
                MAPC(BETA_CONV THENC
                     RAND_CONV(MAPC(BETA_CONV THENC
                                    MAPC(BETA_CONV THENC
                                         RATOR_CONV(RAND_CONV NUM_REDUCE_CONV) THENC
                                         EDWARDS448_COMB4_BYTE_CONV))) THENC
                     EDWARDS448_COMB4_LCONCAT_CONV)) THENC
      EDWARDS448_COMB4_LCONCAT_CONV
    and yconv =
      REWR_CONV edwards448_comb4_ypart THENC
      GEN_REWRITE_CONV ONCE_DEPTH_CONV [gth] THENC
      RAND_CONV(RAND_CONV LIST_OF_SEQ_CONV THENC
                MAPC(BETA_CONV THENC
                     RAND_CONV(MAPC(BETA_CONV THENC
                       COMB2_CONV
                        (RAND_CONV(MAPC(BETA_CONV THENC EDWARDS448_COMB4_BYTE_CONV)))
                        (MAPC(BETA_CONV THENC
                              RATOR_CONV(RAND_CONV NUM_REDUCE_CONV) THENC
                              EDWARDS448_COMB4_BYTE_CONV)) THENC
                       EDWARDS448_COMB4_APPEND_CONV)) THENC
                     EDWARDS448_COMB4_LCONCAT_CONV)) THENC
      EDWARDS448_COMB4_LCONCAT_CONV in
    (REWR_CONV edwards448_comb4_planes THENC
     COMB2_CONV (RAND_CONV xconv) yconv THENC
     EDWARDS448_COMB4_APPEND_CONV) tm;;

(* SUB_LIST(k,128) edwards448_comb4_tab for a numeral k, explicitly. *)

let EDWARDS448_COMB4_TAB_SUB_CONV =
  RAND_CONV(REWR_CONV edwards448_comb4_tab) THENC SUB_LIST_CONV;;

(* The table data datadef (the read-only data of the object) as the planes  *)
(* of the four blocks followed by the 320 bytes of constants. *)

let edwards448_comb4_table_split_tm datadef =
  let data = dest_list(rhs(concl datadef)) in
  let rec drop n l = if n = 0 then l else drop (n - 1) (tl l) in
  let consts = mk_list(drop 86016 data,`:byte`) in
  let pl k = subst [mk_small_numeral (128 * k),`k:num`]
     `edwards448_comb4_planes (SUB_LIST(k,128) edwards448_comb4_tab)` in
  let app a b = mk_comb(mk_comb(`APPEND:byte list->byte list->byte list`,a),b) in
  mk_eq(lhs(concl datadef),itlist app (map pl (0--3)) consts);;

let EDWARDS448_COMB4_TABLE_SPLIT_TAC datadef =
  let PL = RAND_CONV EDWARDS448_COMB4_TAB_SUB_CONV THENC
           EDWARDS448_COMB4_PLANES_CONV in
  let rec conv tm =
    if is_comb tm && is_comb(rator tm) &&
       fst(dest_const(fst(strip_comb tm))) = "APPEND"
    then (COMB2_CONV (RAND_CONV PL) conv THENC EDWARDS448_COMB4_APPEND_CONV) tm
    else REFL tm in
  CONV_TAC(RAND_CONV conv) THEN REWRITE_TAC[datadef];;

(* The table data loaded, as a read of its 86336 bytes. *)

let EDWARDS448_COMB4_BYTES_LOADED_TAC datadef =
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num` datadef)];;

let edwards448_comb4_bytes_loaded_tm datadef =
  subst [lhs(concl datadef),`d:byte list`]
   `bytes_loaded s tab d <=>
    read (memory :> bytes(tab,86336)) s = num_of_bytelist d`;;

(* The reads of the table data, in the forms the pass routine takes. *)

let edwards448_comb4_table_reads_tm datadef =
  let data = dest_list(rhs(concl datadef)) in
  let rec drop n l = if n = 0 then l else drop (n - 1) (tl l) in
  let cn = mk_numeral(itlist (fun b n -> dest_numeral(rand b) +/ num 256 */ n)
                             (drop 86016 data) (num 0)) in
  let addr k = if k = 0 then `word tables:int64`
               else subst [mk_small_numeral k,`k:num`]
                      `word_add (word tables) (word k):int64` in
  let rd m = subst [addr(21504 * m),`a:int64`; mk_small_numeral (128 * m),`k:num`]
    `read (memory :> bytes(a,21504)) s =
     num_of_bytelist (edwards448_comb4_planes (SUB_LIST(k,128) edwards448_comb4_tab))` in
  list_mk_forall([`s:x86state`; `tables:num`],
   mk_imp(subst [lhs(concl datadef),`d:byte list`]
           `read (memory :> bytes(word tables,86336)) s = num_of_bytelist d`,
          list_mk_conj(map rd (0--3) @
                       [subst [addr 86016,`a:int64`; cn,`c:num`]
                         `read (memory :> bytes(a,320)) s = c`])));;

let EDWARDS448_COMB4_LENGTH_BLOCKS = map (fun k ->
  prove(subst [mk_small_numeral (128 * k),`k:num`]
         `LENGTH (edwards448_comb4_planes (SUB_LIST(k,128) edwards448_comb4_tab)) =
          21504`,
        MATCH_MP_TAC EDWARDS448_COMB4_LENGTH_PLANES THEN
        REWRITE_TAC[LENGTH_SUB_LIST; EDWARDS448_COMB4_TAB_LENGTH; MIN] THEN
        CONV_TAC NUM_REDUCE_CONV)) (0--3);;

let EDWARDS448_COMB4_TABLE_READS_TAC bldth splitth =
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM bldth] THEN
  ONCE_REWRITE_TAC[splitth] THEN
  REWRITE_TAC[bytes_loaded_append] THEN
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES] THEN
  REWRITE_TAC EDWARDS448_COMB4_LENGTH_BLOCKS THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[num_of_bytelist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV);;

(* ========================================================================= *)
(* Part 3. The byte-plane lookup pass on the routines blob (after the x86    *)
(* p521_jscalarmulbase proof): the control vectors, the selections of the    *)
(* planes, the byte transpositions, the 16-row blocks and the whole pass.   *)
(* The blob offsets are those of the generated code (the routines blob is    *)
(* the same in both functions); the goals take the blob mc and the tactics   *)
(* its EXEC theorem.                                                         *)
(* ========================================================================= *)

let edwards448_comb4_cb128 = new_definition
 `edwards448_comb4_cb128 g (b:byte) =
    word_add (word_xor b (word(16 * g))) (word 112):byte`;;

let edwards448_comb4_cv = new_definition
 `edwards448_comb4_cv (f:byte->byte) (ctl:int128) =
    (word_join (usimd16 f ctl) (usimd16 f ctl):int256)`;;

let edwards448_comb4_xsel = new_definition
 `edwards448_comb4_xsel t k (ctl:int128) =
    usimd16 (\b:byte. edwards448_comb4_chunk t (k + val b):byte) ctl`;;

let edwards448_comb4_ysel = new_definition
 `edwards448_comb4_ysel t ro (ctl:int128) =
    (word_join
      (usimd16 (\b:byte. edwards448_comb4_chunk t
                  (ro + 32 * (val b DIV 16) + 16 + val b MOD 16):byte) ctl)
      (usimd16 (\b:byte. edwards448_comb4_chunk t
                  (ro + 32 * (val b DIV 16) + val b MOD 16):byte) ctl):int256)`;;

let edwards448_comb4_tcol = new_definition
 `edwards448_comb4_tcol (R:num->N word) c =
   (word_join
    (word_join
     (word_join
      (word_join (word_subword ((R:num->N word) 15) (8 * c,8):byte)
                 (word_subword ((R:num->N word) 14) (8 * c,8):byte):(16)word)
      (word_join (word_subword ((R:num->N word) 13) (8 * c,8):byte)
                 (word_subword ((R:num->N word) 12) (8 * c,8):byte):(16)word):(32)word)
     (word_join
      (word_join (word_subword ((R:num->N word) 11) (8 * c,8):byte)
                 (word_subword ((R:num->N word) 10) (8 * c,8):byte):(16)word)
      (word_join (word_subword ((R:num->N word) 9) (8 * c,8):byte)
                 (word_subword ((R:num->N word) 8) (8 * c,8):byte):(16)word):(32)word):(64)word)
    (word_join
     (word_join
      (word_join (word_subword ((R:num->N word) 7) (8 * c,8):byte)
                 (word_subword ((R:num->N word) 6) (8 * c,8):byte):(16)word)
      (word_join (word_subword ((R:num->N word) 5) (8 * c,8):byte)
                 (word_subword ((R:num->N word) 4) (8 * c,8):byte):(16)word):(32)word)
     (word_join
      (word_join (word_subword ((R:num->N word) 3) (8 * c,8):byte)
                 (word_subword ((R:num->N word) 2) (8 * c,8):byte):(16)word)
      (word_join (word_subword ((R:num->N word) 1) (8 * c,8):byte)
                 (word_subword ((R:num->N word) 0) (8 * c,8):byte):(16)word):(32)word):(64)word):int128)`;;

(* ------------------------------------------------------------------------- *)
(* Byte-level lemmas and normalizing conversions.                            *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_COMB4_ZX_ZX = prove
 (`!x:int128. word_zx (word_zx x:int256):int128 = x`, CONV_TAC WORD_BLAST);;

let EDWARDS448_COMB4_USIMD16_BYTES =
  let mk k =
    let p = mk_small_numeral(8 * k) in
    let t1 = subst [p,`p:num`]
     `!f c. word_subword (usimd16 (f:byte->byte) c:int128) (p,8):byte =
            f (word_subword c (p,8))`
    and t2 = subst [p,`p:num`]
     `!f c. word_subword (usimd16 (f:byte->byte) c:int128) (p,4):nybble =
            word_subword (f (word_subword c (p,8)):byte) (0,4)` in
    let tac = REPEAT GEN_TAC THEN REWRITE_TAC[usimd16; usimd8; usimd4; usimd2] THEN
              CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
              CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REFL_TAC in
    [prove(t1,tac); prove(t2,tac)] in
  flat (map mk (0--15));;

let EDWARDS448_COMB4_CB128_NUM = time prove
 (`!g. g < 8
       ==> !n. n < 128
               ==> (bit 7 (edwards448_comb4_cb128 g (word n)) <=> ~(n DIV 16 = g)) /\
                   val(word_subword (edwards448_comb4_cb128 g (word n)) (0,4):nybble) =
                   n MOD 16`,
  REWRITE_TAC[edwards448_comb4_cb128] THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV)) THEN
  REWRITE_TAC[]);;

let EDWARDS448_COMB4_CB128 = prove
 (`!g b. g < 8 /\ val b < 128
         ==> (bit 7 (edwards448_comb4_cb128 g b) <=> ~(val b DIV 16 = g)) /\
             val(word_subword (edwards448_comb4_cb128 g b) (0,4):nybble) =
             val b MOD 16`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`g:num`; `val(b:byte)`]
    (REWRITE_RULE[IMP_IMP; RIGHT_IMP_FORALL_THM] EDWARDS448_COMB4_CB128_NUM)) THEN
  ASM_REWRITE_TAC[WORD_VAL]);;

let EDWARDS448_COMB4_CHUNK_SUBWORD = prove
 (`!t k j l. 8 * j + l <= dimindex(:N) /\ l = dimindex(:M)
     ==> word_subword (edwards448_comb4_chunk t k:N word) (8 * j,l):M word =
         edwards448_comb4_chunk t (k + j)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards448_comb4_chunk] THEN
  ASM_SIMP_TAC[WORD_SUBWORD_WORD] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN
  ASM_REWRITE_TAC[DIV_DIV; GSYM EXP_ADD; LEFT_ADD_DISTRIB]);;

let EDWARDS448_COMB4_CHUNK_BYTE128 = prove
 (`!t k b. word_subword (edwards448_comb4_chunk t k:int128)
                        (8 * (val(b:byte) MOD 16),8):byte =
           edwards448_comb4_chunk t (k + val b MOD 16)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC EDWARDS448_COMB4_CHUNK_SUBWORD THEN
  REWRITE_TAC[DIMINDEX_8; DIMINDEX_128] THEN
  MP_TAC(SPECL [`val(b:byte)`; `16`] MOD_LT_EQ) THEN ARITH_TAC);;

let EDWARDS448_COMB4_VAL_DIV16_8 = prove
 (`!b:byte. val b < 128 ==> val b DIV 16 < 8`, GEN_TAC THEN ARITH_TAC);;

let EDWARDS448_COMB4_READ_CHUNK = prove
 (`(!a n t s k.
      read (memory :> bytes(a,n)) s = t /\ k + 32 <= n
      ==> read (memory :> bytes256 (word_add a (word k))) s =
          edwards448_comb4_chunk t k) /\
   (!a n t s k.
      read (memory :> bytes(a,n)) s = t /\ k + 16 <= n
      ==> read (memory :> bytes128 (word_add a (word k))) s =
          edwards448_comb4_chunk t k)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[edwards448_comb4_chunk] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_256; DIMINDEX_128] THEN
  REWRITE_TAC[bytes256; bytes128; READ_COMPONENT_COMPOSE; asword;
              through; read] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `256 = 8 * 32`; ARITH_RULE `128 = 8 * 16`;
              READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let EDWARDS448_COMB4_GNORM g kk c =
  let num = mk_small_numeral in
  let tm = subst [num g,`g:num`; num kk,`kk:num`; num c,`c:num`]
   `!b t. (if ~(val(b:byte) DIV 16 = g) then word 0
           else edwards448_comb4_chunk t (kk + val b MOD 16):byte) =
          (if ~(val b DIV 16 = g) then word 0
           else edwards448_comb4_chunk t (c + val b))` in
  prove(tm, REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
            AP_TERM_TAC THEN
            MP_TAC(SPECL [`val(b:byte)`; `16`] DIVISION) THEN
            REWRITE_TAC[ARITH_EQ] THEN ASM_ARITH_TAC);;

let EDWARDS448_COMB4_CV_BYTES =
  let mk k =
    let p = mk_small_numeral(8 * k) and q = mk_small_numeral(8 * (k mod 16)) in
    let t1 = subst [p,`p:num`; q,`q:num`]
     `!f c. word_subword (edwards448_comb4_cv (f:byte->byte) c) (p,8):byte =
            f (word_subword c (q,8))`
    and t2 = subst [p,`p:num`; q,`q:num`]
     `!f c. word_subword (edwards448_comb4_cv (f:byte->byte) c) (p,4):nybble =
            word_subword (f (word_subword c (q,8)):byte) (0,4)` in
    let tac = REPEAT GEN_TAC THEN
              REWRITE_TAC[edwards448_comb4_cv; usimd16; usimd8; usimd4; usimd2] THEN
              CONV_TAC(DEPTH_CONV DIMINDEX_CONV) THEN
              CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN REFL_TAC in
    [prove(t1,tac); prove(t2,tac)] in
  flat (map mk (0--31));;

let EDWARDS448_COMB4_WORD_EQ_BYTES64 = prove
 (`!x y:int64.
     (word_subword x (0,8):byte) = word_subword y (0,8) /\
     (word_subword x (8,8):byte) = word_subword y (8,8) /\
     (word_subword x (16,8):byte) = word_subword y (16,8) /\
     (word_subword x (24,8):byte) = word_subword y (24,8) /\
     (word_subword x (32,8):byte) = word_subword y (32,8) /\
     (word_subword x (40,8):byte) = word_subword y (40,8) /\
     (word_subword x (48,8):byte) = word_subword y (48,8) /\
     (word_subword x (56,8):byte) = word_subword y (56,8)
     ==> x = y`,
  CONV_TAC WORD_BLAST);;

let EDWARDS448_COMB4_WORD_EQ_BYTES128 = time prove
 (`!x y:int128.
     (word_subword x (0,8):byte) = word_subword y (0,8) /\
     (word_subword x (8,8):byte) = word_subword y (8,8) /\
     (word_subword x (16,8):byte) = word_subword y (16,8) /\
     (word_subword x (24,8):byte) = word_subword y (24,8) /\
     (word_subword x (32,8):byte) = word_subword y (32,8) /\
     (word_subword x (40,8):byte) = word_subword y (40,8) /\
     (word_subword x (48,8):byte) = word_subword y (48,8) /\
     (word_subword x (56,8):byte) = word_subword y (56,8) /\
     (word_subword x (64,8):byte) = word_subword y (64,8) /\
     (word_subword x (72,8):byte) = word_subword y (72,8) /\
     (word_subword x (80,8):byte) = word_subword y (80,8) /\
     (word_subword x (88,8):byte) = word_subword y (88,8) /\
     (word_subword x (96,8):byte) = word_subword y (96,8) /\
     (word_subword x (104,8):byte) = word_subword y (104,8) /\
     (word_subword x (112,8):byte) = word_subword y (112,8) /\
     (word_subword x (120,8):byte) = word_subword y (120,8)
     ==> x = y`,
  CONV_TAC WORD_BLAST);;

let EDWARDS448_COMB4_WORD_EQ_BYTES256 = time prove
 (`!x y:int256.
     (word_subword x (0,8):byte) = word_subword y (0,8) /\
     (word_subword x (8,8):byte) = word_subword y (8,8) /\
     (word_subword x (16,8):byte) = word_subword y (16,8) /\
     (word_subword x (24,8):byte) = word_subword y (24,8) /\
     (word_subword x (32,8):byte) = word_subword y (32,8) /\
     (word_subword x (40,8):byte) = word_subword y (40,8) /\
     (word_subword x (48,8):byte) = word_subword y (48,8) /\
     (word_subword x (56,8):byte) = word_subword y (56,8) /\
     (word_subword x (64,8):byte) = word_subword y (64,8) /\
     (word_subword x (72,8):byte) = word_subword y (72,8) /\
     (word_subword x (80,8):byte) = word_subword y (80,8) /\
     (word_subword x (88,8):byte) = word_subword y (88,8) /\
     (word_subword x (96,8):byte) = word_subword y (96,8) /\
     (word_subword x (104,8):byte) = word_subword y (104,8) /\
     (word_subword x (112,8):byte) = word_subword y (112,8) /\
     (word_subword x (120,8):byte) = word_subword y (120,8) /\
     (word_subword x (128,8):byte) = word_subword y (128,8) /\
     (word_subword x (136,8):byte) = word_subword y (136,8) /\
     (word_subword x (144,8):byte) = word_subword y (144,8) /\
     (word_subword x (152,8):byte) = word_subword y (152,8) /\
     (word_subword x (160,8):byte) = word_subword y (160,8) /\
     (word_subword x (168,8):byte) = word_subword y (168,8) /\
     (word_subword x (176,8):byte) = word_subword y (176,8) /\
     (word_subword x (184,8):byte) = word_subword y (184,8) /\
     (word_subword x (192,8):byte) = word_subword y (192,8) /\
     (word_subword x (200,8):byte) = word_subword y (200,8) /\
     (word_subword x (208,8):byte) = word_subword y (208,8) /\
     (word_subword x (216,8):byte) = word_subword y (216,8) /\
     (word_subword x (224,8):byte) = word_subword y (224,8) /\
     (word_subword x (232,8):byte) = word_subword y (232,8) /\
     (word_subword x (240,8):byte) = word_subword y (240,8) /\
     (word_subword x (248,8):byte) = word_subword y (248,8)
     ==> x = y`,
  CONV_TAC WORD_BLAST);;

let EDWARDS448_COMB4_OR8_COLLAPSE = time prove
 (`!d (x:byte).
     d < 8
     ==> word_or
          (word_or (word_or (word_or (if ~(d = 0) then word 0 else x)
                                     (if ~(d = 2) then word 0 else x))
                            (if ~(d = 4) then word 0 else x))
                   (if ~(d = 6) then word 0 else x))
          (word_or (word_or (word_or (if ~(d = 1) then word 0 else x)
                                     (if ~(d = 3) then word 0 else x))
                            (if ~(d = 5) then word 0 else x))
                   (if ~(d = 7) then word 0 else x)) = x`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_OR_0]);;

let EDWARDS448_COMB4_BYTE_NORM_CONV =
  let rwc = GEN_REWRITE_CONV I ([WORD_SUBWORD_OR; WORD_SUBWORD_XOR; WORD_SUBWORD_AND;
                                 COND_CLAUSES] @
                                EDWARDS448_COMB4_CV_BYTES @
                                EDWARDS448_COMB4_USIMD16_BYTES) in
  TOP_DEPTH_CONV (WORD_SIMPLE_SUBWORD_CONV ORELSEC rwc ORELSEC
                  WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let EDWARDS448_COMB4_WORD_EQ_TAC defs =
  W(fun (asl,w) ->
    let ty = type_of(lhs w) in
    let th = if ty = `:int256` then EDWARDS448_COMB4_WORD_EQ_BYTES256
             else if ty = `:int128` then EDWARDS448_COMB4_WORD_EQ_BYTES128
             else if ty = `:int64` then EDWARDS448_COMB4_WORD_EQ_BYTES64
             else failwith "EDWARDS448_COMB4_WORD_EQ_TAC" in
    MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
    CONV_TAC(BINOP_CONV EDWARDS448_COMB4_BYTE_NORM_CONV) THEN
    REWRITE_TAC defs THEN CONV_TAC NUM_REDUCE_CONV);;

let EDWARDS448_COMB4_ZX_ZX_128 = prove
 (`!x:int128. word_zx(word_zx x:int256):int128 = x`, CONV_TAC WORD_BLAST);;
let EDWARDS448_COMB4_ZX_ZX_256 = prove
 (`!x:int256. word_zx(word_zx x:(512)word):int256 = x`, CONV_TAC WORD_BLAST);;
let EDWARDS448_COMB4_ZX_ZX_128_512 = prove
 (`!x:int128. word_zx(word_zx x:(512)word):int128 = x`, CONV_TAC WORD_BLAST);;

let EDWARDS448_COMB4_VALUE_NORM_CONV =
  let rwc = GEN_REWRITE_CONV I ([WORD_SUBWORD_OR; WORD_SUBWORD_XOR; WORD_SUBWORD_AND;
                                 COND_CLAUSES; EDWARDS448_COMB4_ZX_ZX_128;
                                 EDWARDS448_COMB4_ZX_ZX_256;
                                 EDWARDS448_COMB4_ZX_ZX_128_512;
                                 WORD_ZX_TRIVIAL] @
                                EDWARDS448_COMB4_CV_BYTES @
                                EDWARDS448_COMB4_USIMD16_BYTES) in
  TOP_DEPTH_CONV (WORD_SIMPLE_SUBWORD_CONV ORELSEC rwc ORELSEC
                  WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let edwards448_comb4_is_vreg_fact tm =
  match tm with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),Const(r,_)),_)),_) ->
      String.length r >= 3 &&
      (let p = String.sub r 0 3 in p = "XMM" || p = "YMM" || p = "ZMM")
  | _ -> false;;

let EDWARDS448_COMB4_NORM_VREGS_TAC =
  RULE_ASSUM_TAC(fun th ->
    if edwards448_comb4_is_vreg_fact (concl th)
    then CONV_RULE(RAND_CONV EDWARDS448_COMB4_VALUE_NORM_CONV) th
    else th);;

let EDWARDS448_COMB4_NSTEPS_TAC execth ns =
  MAP_EVERY (fun k -> X86_STEPS_TAC execth [k] THEN
                      EDWARDS448_COMB4_NORM_VREGS_TAC) ns;;

let EDWARDS448_COMB4_READS_TAC big nb ks =
  let th = (if big then CONJUNCT1 else CONJUNCT2) EDWARDS448_COMB4_READ_CHUNK in
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun wth ->
      if can (term_match [] `read (memory :> bytes(tab,n)) s0 = t`) (concl wth)
      then let ith = SPECL [`tab:int64`; mk_small_numeral nb; `t:num`;
                            `s0:x86state`; mk_small_numeral k] th in
           let ith = CONV_RULE(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) ith in
           let rth = MP (REWRITE_RULE[] ith) wth in
           ASSUME_TAC rth THEN
           (if k = 0 then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] rth) else ALL_TAC)
      else NO_TAC)) ks;;

let EDWARDS448_COMB4_READS_O_TAC big nb rot ks =
  let th = (if big then CONJUNCT1 else CONJUNCT2) EDWARDS448_COMB4_READ_CHUNK in
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun wth ->
      if can (term_match [] `read (memory :> bytes(tab,n)) s0 = t`) (concl wth)
      then FIRST_ASSUM(fun bth ->
        if is_binary "<=" (concl bth) && free_in rot (concl bth) then
          let kt = if k = 0 then rot
                   else mk_binop `(+):num->num->num` rot (mk_small_numeral k) in
          let ith = SPECL [`tab:int64`; mk_small_numeral nb; `t:num`;
                           `s0:x86state`; kt] th in
          let bnd = rand(lhand(concl ith)) in
          let bth' = MP (ARITH_RULE(mk_imp(concl bth, bnd))) bth in
          let rth = MP ith (CONJ wth bth') in
          ASSUME_TAC rth
        else NO_TAC)
      else NO_TAC)) ks;;

let EDWARDS448_COMB4_CHUNK_LO128 = prove
 (`!t k. word_subword (edwards448_comb4_chunk t k:int256) (0,128):int128 =
         edwards448_comb4_chunk t k`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`t:num`; `k:num`; `0`; `128`]
    (INST_TYPE [`:256`,`:N`; `:128`,`:M`] EDWARDS448_COMB4_CHUNK_SUBWORD)) THEN
  REWRITE_TAC[DIMINDEX_128; DIMINDEX_256; ADD_CLAUSES; MULT_CLAUSES] THEN
  ARITH_TAC);;

let EDWARDS448_COMB4_CHUNK_HI128 = prove
 (`!t k. word_subword (edwards448_comb4_chunk t k:int256) (128,128):int128 =
         edwards448_comb4_chunk t (k + 16)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`t:num`; `k:num`; `16`; `128`]
    (INST_TYPE [`:256`,`:N`; `:128`,`:M`] EDWARDS448_COMB4_CHUNK_SUBWORD)) THEN
  REWRITE_TAC[DIMINDEX_128; DIMINDEX_256] THEN CONV_TAC NUM_REDUCE_CONV);;

(* the group normalization for the ymm rows: group g, half d (0 or 16) *)

let EDWARDS448_COMB4_YNORM g d =
  let k = 32 * g in
  let lhs_off =
    if d = 0 then
      (if k = 0 then `ro + val(b:byte) MOD 16`
       else subst [mk_small_numeral k,`k:num`] `ro + k + val(b:byte) MOD 16`)
    else
      (if k = 0 then `ro + 16 + val(b:byte) MOD 16`
       else subst [mk_small_numeral k,`k:num`] `ro + k + 16 + val(b:byte) MOD 16`) in
  let rhs_off = if d = 0 then `ro + 32 * val(b:byte) DIV 16 + val(b:byte) MOD 16`
                else `ro + 32 * val(b:byte) DIV 16 + 16 + val(b:byte) MOD 16` in
  let body = subst [mk_small_numeral g,`g:num`; lhs_off,`x:num`; rhs_off,`y:num`]
   `(if ~(val(b:byte) DIV 16 = g) then word 0
     else edwards448_comb4_chunk t x:byte) =
    (if ~(val(b:byte) DIV 16 = g) then word 0 else edwards448_comb4_chunk t y)` in
  let tm = list_mk_forall([`b:byte`; `t:num`; `ro:num`], body) in
  prove(tm, REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
            AP_TERM_TAC THEN POP_ASSUM MP_TAC THEN REWRITE_TAC[] THEN
            DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The pass offsets in the routines blob and the constants of the passes.    *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb4_pass_ctl = 4352 and edwards448_comb4_pass_x = 4477
and edwards448_comb4_pass_xsel = [4553; 4677; 4826; 4975; 5124; 5273; 5422; 5571]
and edwards448_comb4_pass_xtr = 5720 and edwards448_comb4_pass_xend = 6968
and edwards448_comb4_pass_block = 6978 and edwards448_comb4_pass_row = 6991
and edwards448_comb4_pass_ytr = 7143 and edwards448_comb4_pass_ytrend = 8544
and edwards448_comb4_pass_end = 8562;;

(* The frame offset of the pass buffer from the pass routine's RSP *)

let edwards448_comb4_pbr = 424;;

(* The 320 bytes of constants as a number, from the generator's layout *)

let edwards448_comb4_consts_num =
  let bytes = (flat(map (fun g -> replicate (16 * g) 32) (0--7))) @
              replicate 112 32 @
              (let s = map (fun k -> 4 * (k mod 4) + k / 4) (0--15) in s @ s) in
  itlist (fun b acc -> num b +/ num 256 */ acc) bytes (num 0);;

let edwards448_comb4_const256 k =
  mod_num (quo_num edwards448_comb4_consts_num (num 2 **/ num (8 * k))) (num 2 **/ num 256);;

let edwards448_comb4_const128 k =
  mod_num (quo_num edwards448_comb4_consts_num (num 2 **/ num (8 * k))) (num 2 **/ num 128);;

let edwards448_comb4_ctl_regs =
  map (fun g -> mk_const("YMM"^string_of_int (8 + g),[]),
                subst [mk_small_numeral g,`g:num`]
                 `edwards448_comb4_cv (edwards448_comb4_cb128 g) ctlw`) (0--7);;

let edwards448_comb4_ctl_pre =
  list_mk_conj(map (fun (r,v) ->
    mk_eq(mk_comb(mk_comb(`read:(x86state,int256)component->x86state->int256`,r),
                  `s:x86state`),v)) edwards448_comb4_ctl_regs);;

(* Instantiate a goal template: substitute into the body under the outer
   universal quantifiers (so that free variables of the substituted terms
   that are bound by them are not renamed), then beta-reduce. *)

let edwards448_comb4_mk_goal tm (substs:(term*term)list) =
  let vs,bod = strip_forall tm in
  let bod' = subst substs bod in
  let bod'' = rhs(concl(TOP_DEPTH_CONV BETA_CONV bod')) in
  list_mk_forall(vs,bod'');;

(* ------------------------------------------------------------------------- *)
(* The control vectors (18 instructions from the pass entry).                *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb4_ctl_goal mc =
  edwards448_comb4_mk_goal
   `!pc stackpointer ctlp ctlw cst.
     ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = stackpointer /\
           read RDX s = ctlp /\ read RAX s = cst /\
           read (memory :> bytes128 ctlp) s = ctlw /\
           read (memory :> bytes256 cst) s = word c0 /\
           read (memory :> bytes256 (word_add cst (word 32))) s = word c1 /\
           read (memory :> bytes256 (word_add cst (word 64))) s = word c2 /\
           read (memory :> bytes256 (word_add cst (word 96))) s = word c3 /\
           read (memory :> bytes256 (word_add cst (word 128))) s = word c4 /\
           read (memory :> bytes256 (word_add cst (word 160))) s = word c5 /\
           read (memory :> bytes256 (word_add cst (word 192))) s = word c6 /\
           read (memory :> bytes256 (word_add cst (word 224))) s = word c7 /\
           read (memory :> bytes256 (word_add cst (word 256))) s = word c70)
      (\s. read RIP s = word(pc + offe) /\ ctlpost s)
      (MAYCHANGE [RIP] ,,
       MAYCHANGE [ZMM0; ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
       MAYCHANGE [events])`
   ([mc,`mc:byte list`; mk_small_numeral edwards448_comb4_pass_ctl,`off:num`;
     mk_small_numeral edwards448_comb4_pass_x,`offe:num`;
     mk_abs(`s:x86state`,edwards448_comb4_ctl_pre),`ctlpost:x86state->bool`] @
    map (fun g -> mk_numeral(edwards448_comb4_const256 (32 * g)),
                  mk_var("c"^string_of_int g,`:num`)) (0--7) @
    [mk_numeral(edwards448_comb4_const256 256),`c70:num`]);;

let EDWARDS448_COMB4_CTL_TAC execth =
  REWRITE_TAC[fst execth] THEN REPEAT GEN_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_COMB4_NSTEPS_TAC execth (1--18) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN EDWARDS448_COMB4_WORD_EQ_TAC
   [edwards448_comb4_cb128; edwards448_comb4_cv];;

(* ------------------------------------------------------------------------- *)
(* The selection of xmm plane j (26 instructions) into row j of the buffer.  *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb4_xsel_goal mc j =
  let off = el j edwards448_comb4_pass_xsel in
  let offe = if j = 7 then edwards448_comb4_pass_xtr else el (j + 1) edwards448_comb4_pass_xsel in
  edwards448_comb4_mk_goal
   `!pc stackpointer tab t ctlw.
     (!c. c < 16 ==> val(word_subword (ctlw:int128) (8 * c,8):byte) < 128) /\
     nonoverlapping (word pc,LENGTH mc) (word_add stackpointer (word rowoff),16)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = stackpointer /\ read RSI s = tab /\
           read (memory :> bytes(tab,21504)) s = t /\ ctlpre s)
      (\s. read RIP s = word(pc + offe) /\
           read (memory :> bytes128 (word_add stackpointer (word rowoff))) s =
           edwards448_comb4_xsel t kk ctlw)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3] ,,
       MAYCHANGE [memory :> bytes128 (word_add stackpointer (word rowoff))] ,,
       MAYCHANGE [events])`
   [mc,`mc:byte list`; mk_small_numeral off,`off:num`;
    mk_small_numeral offe,`offe:num`;
    mk_small_numeral (edwards448_comb4_pbr + 16 * j),`rowoff:num`;
    mk_small_numeral (128 * j),`kk:num`;
    mk_abs(`s:x86state`,edwards448_comb4_ctl_pre),`ctlpre:x86state->bool`];;

let EDWARDS448_COMB4_XSEL_TAC execth j =
  let k0 = 128 * j in
  let gn = map (fun gg -> EDWARDS448_COMB4_GNORM gg (k0 + 16 * gg) k0) (0--7) in
  let bound_tac =
    FIRST_X_ASSUM(fun th ->
      if can (term_match [] `!c. c < 16 ==> P c`) (concl th) then
        MAP_EVERY (fun k -> ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV
           (MP (SPEC (mk_small_numeral k) th)
               (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool`
                  (mk_small_numeral k) `16`)))))) (0--15)
      else NO_TAC) in
  REWRITE_TAC[fst execth] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_COMB4_READS_TAC false 21504 (map (fun gg -> k0 + 16 * gg) (0--7)) THEN
  EDWARDS448_COMB4_NSTEPS_TAC execth (1--26) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[edwards448_comb4_xsel] THEN bound_tac THEN
  MATCH_MP_TAC EDWARDS448_COMB4_WORD_EQ_BYTES128 THEN REPEAT CONJ_TAC THEN
  CONV_TAC(BINOP_CONV EDWARDS448_COMB4_BYTE_NORM_CONV) THEN BETA_TAC THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_CB128; ARITH] THEN
  REWRITE_TAC[EDWARDS448_COMB4_ZX_ZX; EDWARDS448_COMB4_CHUNK_BYTE128] THEN
  REWRITE_TAC gn THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_OR8_COLLAPSE; EDWARDS448_COMB4_VAL_DIV16_8];;

(* ------------------------------------------------------------------------- *)
(* The selection of one ymm row (26 instructions) at RSI = tab + ro into     *)
(* the 32 bytes at R9.                                                       *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb4_row_goal mc =
  edwards448_comb4_mk_goal
   `!pc stackpointer tab t ro dst ctlw.
     (!c. c < 16 ==> val(word_subword (ctlw:int128) (8 * c,8):byte) < 128) /\
     ro + 256 <= 21504 /\
     nonoverlapping (word pc,LENGTH mc) (dst,32)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = stackpointer /\ read RSI s = word_add tab (word ro) /\
           read R9 s = dst /\
           read (memory :> bytes(tab,21504)) s = t /\ ctlpre s)
      (\s. read RIP s = word(pc + offe) /\
           read (memory :> bytes256 dst) s = edwards448_comb4_ysel t ro ctlw)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3] ,,
       MAYCHANGE [memory :> bytes256 dst] ,,
       MAYCHANGE [events])`
   [mc,`mc:byte list`; mk_small_numeral edwards448_comb4_pass_row,`off:num`;
    mk_small_numeral (edwards448_comb4_pass_row + 132),`offe:num`;
    mk_abs(`s:x86state`,edwards448_comb4_ctl_pre),`ctlpre:x86state->bool`];;

let EDWARDS448_COMB4_ROW_TAC execth =
  let yn = flat(map (fun gg -> [EDWARDS448_COMB4_YNORM gg 0;
                                EDWARDS448_COMB4_YNORM gg 16]) (0--7)) in
  let bound_tac =
    FIRST_X_ASSUM(fun th ->
      if can (term_match [] `!c. c < 16 ==> P c`) (concl th) then
        MAP_EVERY (fun k -> ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV
           (MP (SPEC (mk_small_numeral k) th)
               (EQT_ELIM(NUM_REDUCE_CONV(mk_binop `(<):num->num->bool`
                  (mk_small_numeral k) `16`)))))) (0--15)
      else NO_TAC) in
  REWRITE_TAC[fst execth] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_COMB4_READS_O_TAC true 21504 `ro:num` (map (fun gg -> 32 * gg) (0--7)) THEN
  EDWARDS448_COMB4_NSTEPS_TAC execth (1--26) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[edwards448_comb4_ysel] THEN bound_tac THEN
  MATCH_MP_TAC EDWARDS448_COMB4_WORD_EQ_BYTES256 THEN REPEAT CONJ_TAC THEN
  CONV_TAC(BINOP_CONV EDWARDS448_COMB4_VALUE_NORM_CONV) THEN BETA_TAC THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_CB128; ARITH] THEN
  REWRITE_TAC[EDWARDS448_COMB4_CHUNK_LO128; EDWARDS448_COMB4_CHUNK_HI128;
              WORD_XOR_0] THEN
  REWRITE_TAC[EDWARDS448_COMB4_CHUNK_BYTE128] THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC yn THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_OR8_COLLAPSE; EDWARDS448_COMB4_VAL_DIV16_8];;

(* ------------------------------------------------------------------------- *)
(* The transpositions: the xmm one (192 instructions; rows R 0..15 of 16     *)
(* bytes, stores of the low 8 bytes of column c at out + 168 c + 160) and    *)
(* the ymm one (208 instructions; rows of 32 bytes, columns c and 16 + c at  *)
(* out + 168 c and out + 168 c + 80).                                        *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb4_xtr_goal mc =
  let rowpre = list_mk_conj(map (fun i ->
    subst [mk_small_numeral (edwards448_comb4_pbr + 16 * i),`k:num`; mk_small_numeral i,`i:num`]
     `read (memory :> bytes128 (word_add stackpointer (word k))) s = (R:num->int128) (i:num)`) (0--15)) in
  let post = list_mk_conj(map (fun c ->
    subst [mk_small_numeral (168 * c + 160),`k:num`; mk_small_numeral c,`c:num`]
     `read (memory :> bytes64 (word_add out (word k))) s =
      word_zx(edwards448_comb4_tcol (R:num->int128) c)`) (0--15)) in
  let mcl = list_mk_comb(`MAYCHANGE:((x86state,int64)component)list->x86state->x86state->bool`,
   [mk_list(map (fun c ->
      subst [mk_small_numeral (168 * c + 160),`k:num`]
       `memory :> bytes64 (word_add out (word k))`) (0--15),
     `:(x86state,int64)component`)]) in
  edwards448_comb4_mk_goal
   `!pc stackpointer out cst (R:num->int128).
     nonoverlapping (word pc,LENGTH mc) (word_add stackpointer (word pbr),256) /\
     nonoverlapping (word pc,LENGTH mc) (out,2688) /\
     nonoverlapping (word_add stackpointer (word pbr),256) (out,2688) /\
     nonoverlapping (cst,320) (word_add stackpointer (word pbr),256)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = stackpointer /\ read RDI s = out /\ read RAX s = cst /\
           rowpre s /\
           read (memory :> bytes128 (word_add cst (word 288))) s = word sh)
      (\s. read RIP s = word(pc + offe) /\ post s)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word pbr),256)] ,,
       mcl ,, MAYCHANGE [events])`
   [mc,`mc:byte list`; mk_small_numeral edwards448_comb4_pass_xtr,`off:num`;
    mk_small_numeral edwards448_comb4_pass_xend,`offe:num`;
    mk_small_numeral edwards448_comb4_pbr,`pbr:num`;
    mk_abs(`s:x86state`,rowpre),`rowpre:x86state->bool`;
    mk_abs(`s:x86state`,post),`post:x86state->bool`;
    mcl,`mcl:x86state->x86state->bool`;
    mk_numeral(edwards448_comb4_const128 288),`sh:num`];;

let edwards448_comb4_ytr_goal mc =
  let rowpre = list_mk_conj(map (fun i ->
    subst [mk_small_numeral (edwards448_comb4_pbr + 32 * i),`k:num`; mk_small_numeral i,`i:num`]
     `read (memory :> bytes256 (word_add stackpointer (word k))) s = (R:num->int256) (i:num)`) (0--15)) in
  let post = list_mk_conj(flat(map (fun c ->
    [subst [mk_small_numeral (168 * c),`k:num`; mk_small_numeral c,`c:num`]
      (if c = 0 then `read (memory :> bytes128 out) s =
                      edwards448_comb4_tcol (R:num->int256) c`
       else `read (memory :> bytes128 (word_add out (word k))) s =
             edwards448_comb4_tcol (R:num->int256) c`);
     subst [mk_small_numeral (168 * c + 80),`k:num`; mk_small_numeral (16 + c),`c:num`]
      `read (memory :> bytes128 (word_add out (word k))) s =
       edwards448_comb4_tcol (R:num->int256) c`]) (0--15))) in
  let mcl = list_mk_comb(`MAYCHANGE:((x86state,int128)component)list->x86state->x86state->bool`,
   [mk_list(flat(map (fun c ->
      [(if c = 0 then `memory :> bytes128 out` else
        subst [mk_small_numeral (168 * c),`k:num`]
         `memory :> bytes128 (word_add out (word k))`);
       subst [mk_small_numeral (168 * c + 80),`k:num`]
        `memory :> bytes128 (word_add out (word k))`]) (0--15)),
     `:(x86state,int128)component`)]) in
  edwards448_comb4_mk_goal
   `!pc stackpointer out cst (R:num->int256).
     nonoverlapping (word pc,LENGTH mc) (word_add stackpointer (word pbr),512) /\
     nonoverlapping (word pc,LENGTH mc) (out,2616) /\
     nonoverlapping (word_add stackpointer (word pbr),512) (out,2616) /\
     nonoverlapping (cst,320) (word_add stackpointer (word pbr),512)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = stackpointer /\ read RDI s = out /\ read RAX s = cst /\
           rowpre s /\
           read (memory :> bytes256 (word_add cst (word 288))) s = word sh)
      (\s. read RIP s = word(pc + offe) /\ post s)
      (MAYCHANGE [RIP] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word pbr),512)] ,,
       mcl ,, MAYCHANGE [events])`
   [mc,`mc:byte list`; mk_small_numeral edwards448_comb4_pass_ytr,`off:num`;
    mk_small_numeral edwards448_comb4_pass_ytrend,`offe:num`;
    mk_small_numeral edwards448_comb4_pbr,`pbr:num`;
    mk_abs(`s:x86state`,rowpre),`rowpre:x86state->bool`;
    mk_abs(`s:x86state`,post),`post:x86state->bool`;
    mcl,`mcl:x86state->x86state->bool`;
    mk_numeral(edwards448_comb4_const256 288),`sh:num`];;

let EDWARDS448_COMB4_XTR_TAC execth ni =
  REWRITE_TAC[fst execth] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_COMB4_NSTEPS_TAC execth (1--ni) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[edwards448_comb4_tcol] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN EDWARDS448_COMB4_WORD_EQ_TAC [];;

(* ------------------------------------------------------------------------- *)
(* Big steps by lemmas, and the 16-row blocks.                               *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb4_state_num (asl,w) =
  let fils = can (term_match [] `read RIP s = a`) o concl o snd in
  let rips = concl(snd(find fils asl)) in
  let sv = rand(lhand rips) in
  int_of_string(implode(tl(explode(fst(dest_var sv)))));;

let EDWARDS448_COMB4_LEMMA_STEP_TAC execth th insts hyptac (asl,w) =
  let n = edwards448_comb4_state_num (asl,w) in
  let sv = "s"^string_of_int(n+1) in
  let th' = REWRITE_RULE[fst execth; SOME_FLAGS] (ISPECL insts th) in
  (MP_TAC th' THEN
   (if is_imp(concl th') && is_imp(snd(strip_forall(concl th'))) &&
       not (is_comb(fst(dest_imp(concl th'))) &&
            name_of(fst(strip_comb(fst(dest_imp(concl th'))))) = "ensures")
    then ANTS_TAC THENL [hyptac; ALL_TAC] else ALL_TAC) THEN
   X86_BIGSTEP_TAC execth sv) (asl,w);;

let EDWARDS448_COMB4_HYP_TAC =
  REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) ORELSE
   ASM_ARITH_TAC ORELSE
   NONOVERLAPPING_TAC);;

let edwards448_comb4_read_val c (asl,w) =
  let n = edwards448_comb4_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let tm = mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,c),sv) in
  rand(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = tm) asl)));;

let EDWARDS448_COMB4_NORM_ADDR_TAC =
  let conv = ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV THENC
             REWRITE_CONV[GSYM ADD_ASSOC] THENC NUM_REDUCE_CONV in
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && is_comb(lhand c) && is_comb(rator(lhand c)) &&
       (rand(rator(lhand c)) = `RSI` || rand(rator(lhand c)) = `R9`)
    then CONV_RULE conv th else th);;

let EDWARDS448_COMB4_ROW_STEP_TAC execth rowth (asl,w) =
  let rsi = edwards448_comb4_read_val `RSI` (asl,w)
  and r9 = edwards448_comb4_read_val `R9` (asl,w) in
  let ro = rand(rand rsi) in
  EDWARDS448_COMB4_LEMMA_STEP_TAC execth rowth
   [`pc:num`; `stackpointer:int64`; `tab:int64`; `t:num`; ro; r9; `ctlw:int128`]
   EDWARDS448_COMB4_HYP_TAC (asl,w);;

let edwards448_comb4_block_goal mc =
  let post = list_mk_conj(flat(map (fun c ->
    [subst [mk_small_numeral (168 * c),`k:num`; mk_small_numeral c,`c:num`]
      (if c = 0 then `read (memory :> bytes128 out) s =
          edwards448_comb4_tcol (\i. edwards448_comb4_ysel t (ro0 + 256 * i) ctlw) c`
       else `read (memory :> bytes128 (word_add out (word k))) s =
          edwards448_comb4_tcol (\i. edwards448_comb4_ysel t (ro0 + 256 * i) ctlw) c`);
     subst [mk_small_numeral (168 * c + 80),`k:num`; mk_small_numeral (16 + c),`c:num`]
      `read (memory :> bytes128 (word_add out (word k))) s =
       edwards448_comb4_tcol (\i. edwards448_comb4_ysel t (ro0 + 256 * i) ctlw) c`])
    (0--15))) in
  let mcl = list_mk_comb(`MAYCHANGE:((x86state,int128)component)list->x86state->x86state->bool`,
   [mk_list(flat(map (fun c ->
      [(if c = 0 then `memory :> bytes128 out` else
        subst [mk_small_numeral (168 * c),`k:num`]
         `memory :> bytes128 (word_add out (word k))`);
       subst [mk_small_numeral (168 * c + 80),`k:num`]
        `memory :> bytes128 (word_add out (word k))`]) (0--15)),
     `:(x86state,int128)component`)]) in
  edwards448_comb4_mk_goal
   `!pc stackpointer tab t ro0 ctlw out cst.
     (!c. c < 16 ==> val(word_subword (ctlw:int128) (8 * c,8):byte) < 128) /\
     ro0 + 4096 <= 21504 /\
     nonoverlapping (word pc,LENGTH mc) (word_add stackpointer (word pbr),512) /\
     nonoverlapping (word pc,LENGTH mc) (out,2616) /\
     nonoverlapping (word_add stackpointer (word pbr),512) (out,2616) /\
     nonoverlapping (cst,320) (word_add stackpointer (word pbr),512) /\
     nonoverlapping (tab,21504) (word_add stackpointer (word pbr),512)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = stackpointer /\ read RSI s = word_add tab (word ro0) /\
           read RDI s = out /\ read RAX s = cst /\
           read (memory :> bytes(tab,21504)) s = t /\ ctlpre s /\
           read (memory :> bytes256 (word_add cst (word 288))) s = word sh)
      (\s. read RIP s = word(pc + offe) /\
           read RSI s = word_add tab (word (ro0 + 4096)) /\ post s)
      (MAYCHANGE [RIP; RCX; RSI; R9] ,, MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word pbr),512)] ,,
       mcl)`
   [mc,`mc:byte list`; mk_small_numeral edwards448_comb4_pass_block,`off:num`;
    mk_small_numeral edwards448_comb4_pass_ytrend,`offe:num`;
    mk_small_numeral edwards448_comb4_pbr,`pbr:num`;
    mk_abs(`s:x86state`,edwards448_comb4_ctl_pre),`ctlpre:x86state->bool`;
    mk_abs(`s:x86state`,post),`post:x86state->bool`;
    mcl,`mcl:x86state->x86state->bool`;
    mk_numeral(edwards448_comb4_const256 288),`sh:num`];;

let EDWARDS448_COMB4_BLOCK_TAC execth rowth ytrth =
  let rows = `\i. edwards448_comb4_ysel t (ro0 + 256 * i) ctlw` in
  REWRITE_TAC[fst execth; SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC execth (1--2) THEN
  MAP_EVERY (fun i ->
    EDWARDS448_COMB4_ROW_STEP_TAC execth rowth THEN
    W(fun (asl,w) -> let k = edwards448_comb4_state_num (asl,w) in
       X86_STEPS_TAC execth ((k+1)--(k+4))) THEN
    EDWARDS448_COMB4_NORM_ADDR_TAC) (0--15) THEN
  W(fun (asl,w) ->
    let ytr' = CONV_RULE(DEPTH_CONV BETA_CONV THENC NUM_REDUCE_CONV THENC
                         REWRITE_CONV[ADD_CLAUSES])
                (ISPECL [`pc:num`; `stackpointer:int64`; `out:int64`; `cst:int64`;
                         rows] ytrth) in
    EDWARDS448_COMB4_LEMMA_STEP_TAC execth ytr' [] EDWARDS448_COMB4_HYP_TAC) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ADD_CLAUSES];;

(* ------------------------------------------------------------------------- *)
(* The whole pass, called with RSI = the plane table of a block, RDX = the  *)
(* 16 index bytes, RDI = the entry of lane 0, RAX = the constants: lane c    *)
(* (the 168 bytes at out + 168 c) is the entry selected by index byte c.     *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_COMB4_VAL_BYTES128 = prove
 (`!a s. val(read (memory :> bytes128 a) s) = read (memory :> bytes(a,16)) s`,
  REWRITE_TAC[BYTES128_WBYTES; READ_COMPONENT_COMPOSE; VAL_READ_WBYTES] THEN
  REWRITE_TAC[DIMINDEX_128] THEN CONV_TAC NUM_REDUCE_CONV);;

let EDWARDS448_COMB4_VAL_BYTES64 = prove
 (`!a s. val(read (memory :> bytes64 a) s) = read (memory :> bytes(a,8)) s`,
  REWRITE_TAC[BYTES64_WBYTES; READ_COMPONENT_COMPOSE; VAL_READ_WBYTES] THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV);;

let EDWARDS448_COMB4_BYTES168 = prove
 (`!a s. read (memory :> bytes(a,168)) s =
         val(read (memory :> bytes128 a) s) +
         2 EXP 128 * val(read (memory :> bytes128 (word_add a (word 16))) s) +
         2 EXP 256 * val(read (memory :> bytes128 (word_add a (word 32))) s) +
         2 EXP 384 * val(read (memory :> bytes128 (word_add a (word 48))) s) +
         2 EXP 512 * val(read (memory :> bytes128 (word_add a (word 64))) s) +
         2 EXP 640 * val(read (memory :> bytes128 (word_add a (word 80))) s) +
         2 EXP 768 * val(read (memory :> bytes128 (word_add a (word 96))) s) +
         2 EXP 896 * val(read (memory :> bytes128 (word_add a (word 112))) s) +
         2 EXP 1024 * val(read (memory :> bytes128 (word_add a (word 128))) s) +
         2 EXP 1152 * val(read (memory :> bytes128 (word_add a (word 144))) s) +
         2 EXP 1280 * val(read (memory :> bytes64 (word_add a (word 160))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EDWARDS448_COMB4_VAL_BYTES128; EDWARDS448_COMB4_VAL_BYTES64] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE
   `168 = 16 + 152 /\ 152 = 16 + 136 /\ 136 = 16 + 120 /\ 120 = 16 + 104 /\
    104 = 16 + 88 /\ 88 = 16 + 72 /\ 72 = 16 + 56 /\ 56 = 16 + 40 /\
    40 = 16 + 24 /\ 24 = 16 + 8`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  REWRITE_TAC[WORD_ADD_ASSOC_CONSTS; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let EDWARDS448_COMB4_VAL11_CONG = prove
 (`!(a0:int128) (a1:int128) (a2:int128) (a3:int128) (a4:int128)
    (a5:int128) (a6:int128) (a7:int128) (a8:int128) (a9:int128) (a10:int64)
    (b0:int128) (b1:int128) (b2:int128) (b3:int128) (b4:int128)
    (b5:int128) (b6:int128) (b7:int128) (b8:int128) (b9:int128) (b10:int64).
     a0 = b0 /\ a1 = b1 /\ a2 = b2 /\ a3 = b3 /\ a4 = b4 /\
     a5 = b5 /\ a6 = b6 /\ a7 = b7 /\ a8 = b8 /\ a9 = b9 /\ a10 = b10
     ==> val a0 + 2 EXP 128 * val a1 + 2 EXP 256 * val a2 + 2 EXP 384 * val a3 +
         2 EXP 512 * val a4 + 2 EXP 640 * val a5 + 2 EXP 768 * val a6 +
         2 EXP 896 * val a7 + 2 EXP 1024 * val a8 + 2 EXP 1152 * val a9 +
         2 EXP 1280 * val a10 =
         val b0 + 2 EXP 128 * val b1 + 2 EXP 256 * val b2 + 2 EXP 384 * val b3 +
         2 EXP 512 * val b4 + 2 EXP 640 * val b5 + 2 EXP 768 * val b6 +
         2 EXP 896 * val b7 + 2 EXP 1024 * val b8 + 2 EXP 1152 * val b9 +
         2 EXP 1280 * val b10`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let edwards448_comb4_pass_goal mc =
  let post = list_mk_conj(map (fun c ->
    subst [mk_small_numeral (168 * c),`k:num`; mk_small_numeral (8 * c),`p:num`]
     (if c = 0 then
       `read (memory :> bytes(out,168)) s =
        edwards448_comb4_lane t (val(word_subword (ctlw:int128) (p,8):byte))`
      else
       `read (memory :> bytes(word_add out (word k),168)) s =
        edwards448_comb4_lane t (val(word_subword (ctlw:int128) (p,8):byte))`)) (0--15)) in
  edwards448_comb4_mk_goal
   `!pc stackpointer returnaddress tab t ctlp ctlw out cst.
     (!c. c < 16 ==> val(word_subword (ctlw:int128) (8 * c,8):byte) < 128) /\
     nonoverlapping (word pc,LENGTH mc) (word_add stackpointer (word pbr),512) /\
     nonoverlapping (word pc,LENGTH mc) (out,2688) /\
     nonoverlapping (word_add stackpointer (word pbr),512) (out,2688) /\
     nonoverlapping (cst,320) (word_add stackpointer (word pbr),512) /\
     nonoverlapping (cst,320) (out,2688) /\
     nonoverlapping (tab,21504) (word_add stackpointer (word pbr),512) /\
     nonoverlapping (tab,21504) (out,2688) /\
     nonoverlapping (stackpointer,8) (out,2688) /\
     nonoverlapping (ctlp,16) (word_add stackpointer (word pbr),512)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           read RSI s = tab /\ read RDX s = ctlp /\
           read RDI s = out /\ read RAX s = cst /\
           read (memory :> bytes(tab,21504)) s = t /\
           read (memory :> bytes128 ctlp) s = ctlw /\
           read (memory :> bytes(cst,320)) s = cn)
      (\s. read RIP s = returnaddress /\
           read RSP s = word_add stackpointer (word 8) /\ post s)
      (MAYCHANGE [RSP; RIP; RCX; RSI; RDI; R9; R11] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8; ZMM9;
                  ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word pbr),512)] ,,
       MAYCHANGE [memory :> bytes(out,2688)])`
   [mc,`mc:byte list`; mk_small_numeral edwards448_comb4_pass_ctl,`off:num`;
    mk_small_numeral edwards448_comb4_pbr,`pbr:num`;
    mk_abs(`s:x86state`,post),`post:x86state->bool`;
    mk_numeral edwards448_comb4_consts_num,`cn:num`];;

let EDWARDS448_COMB4_CONST_FACTS_TAC =
  let rd256,rd128 = CONJ_PAIR EDWARDS448_COMB4_READ_CHUNK in
  let mk big k wth =
    let th0 = SPECL [`cst:int64`; `320`; rand(concl wth); `s0:x86state`;
                     mk_small_numeral k] (if big then rd256 else rd128) in
    let th1 = MP (CONV_RULE(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) th0 |>
                  REWRITE_RULE[]) wth in
    let th2 = CONV_RULE(RAND_CONV(REWRITE_CONV[edwards448_comb4_chunk] THENC
                 NUM_REDUCE_CONV THENC WORD_REDUCE_CONV)) th1 in
    if k = 0 then REWRITE_RULE[WORD_ADD_0] th2 else th2 in
  FIRST_ASSUM(fun wth ->
    if can (term_match [] `read (memory :> bytes(cst,320)) s0 = c`) (concl wth) then
      MAP_EVERY (fun (big,k) -> ASSUME_TAC(mk big k wth))
        [true,0; true,32; true,64; true,96; true,128; true,160; true,192; true,224;
         true,256; true,288; false,288]
    else NO_TAC);;

let edwards448_comb4_xrows =
  `\i. if i < 8 then edwards448_comb4_xsel t (128 * i) ctlw else word 0:int128`;;

let EDWARDS448_COMB4_XTR_STEP_TAC execth xtrth =
  let th = CONV_RULE(DEPTH_CONV BETA_CONV THENC NUM_REDUCE_CONV THENC
                     REWRITE_CONV[COND_CLAUSES])
            (ISPECL [`pc:num`; `stackpointer:int64`; `out:int64`; `cst:int64`;
                     edwards448_comb4_xrows] xtrth) in
  EDWARDS448_COMB4_LEMMA_STEP_TAC execth th [] EDWARDS448_COMB4_HYP_TAC;;

let EDWARDS448_COMB4_BLOCK_STEP_TAC execth blkth k (asl,w) =
  let ro0 = mk_small_numeral (1024 + 4096 * k) in
  let rdi = edwards448_comb4_read_val `RDI` (asl,w) in
  EDWARDS448_COMB4_LEMMA_STEP_TAC execth blkth
   [`pc:num`; `stackpointer:int64`; `tab:int64`; `t:num`; ro0; `ctlw:int128`;
    rdi; `cst:int64`] EDWARDS448_COMB4_HYP_TAC (asl,w);;

let EDWARDS448_COMB4_NORM_RDI_TAC =
  let conv = ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV THENC
             REWRITE_CONV[GSYM ADD_ASSOC] THENC NUM_REDUCE_CONV in
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && is_comb(lhand c) && is_comb(rator(lhand c)) &&
       rand(rator(lhand c)) = `RDI`
    then CONV_RULE conv th else th);;

let EDWARDS448_COMB4_NORM_MEM_ADDR_TAC =
  RULE_ASSUM_TAC(fun th ->
    let c = concl th in
    if is_eq c && is_comb(lhand c) &&
       (match lhand c with
          Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),_)),_) -> true
        | _ -> false)
    then CONV_RULE(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) th
    else th);;

let EDWARDS448_COMB4_BYTE_NORM2_CONV =
  let rwc = GEN_REWRITE_CONV I ([WORD_SUBWORD_OR; WORD_SUBWORD_XOR; WORD_SUBWORD_AND;
                                 COND_CLAUSES; EDWARDS448_COMB4_ZX_ZX_128;
                                 EDWARDS448_COMB4_ZX_ZX_256; WORD_ZX_TRIVIAL] @
                                EDWARDS448_COMB4_CV_BYTES @
                                EDWARDS448_COMB4_USIMD16_BYTES) in
  TOP_DEPTH_CONV (WORD_SIMPLE_SUBWORD_CONV ORELSEC rwc ORELSEC BETA_CONV ORELSEC
                  WORD_RED_CONV ORELSEC NUM_RED_CONV);;

let EDWARDS448_COMB4_LANE_WORD_TAC =
  W(fun (asl,w) ->
    let ty = type_of(lhs w) in
    let th = if ty = `:int128` then EDWARDS448_COMB4_WORD_EQ_BYTES128
             else EDWARDS448_COMB4_WORD_EQ_BYTES64 in
    MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
    CONV_TAC(BINOP_CONV EDWARDS448_COMB4_BYTE_NORM2_CONV) THEN
    REWRITE_TAC[ADD_ASSOC; ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV);;

let EDWARDS448_COMB4_LANE_TAC =
  REWRITE_TAC[EDWARDS448_COMB4_BYTES168] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[edwards448_comb4_lane] THEN
  MATCH_MP_TAC EDWARDS448_COMB4_VAL11_CONG THEN
  REWRITE_TAC[edwards448_comb4_tcol; edwards448_comb4_ysel; edwards448_comb4_lblk;
              edwards448_comb4_lx8; edwards448_comb4_xsel] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN EDWARDS448_COMB4_LANE_WORD_TAC;;

let EDWARDS448_COMB4_PASS_TAC execth (ctlth,xsths,xtrth,blkth) =
  let base = [`pc:num`; `stackpointer:int64`; `tab:int64`; `t:num`; `ctlw:int128`] in
  REWRITE_TAC[fst execth; SOME_FLAGS] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN EDWARDS448_COMB4_CONST_FACTS_TAC THEN
  EDWARDS448_COMB4_LEMMA_STEP_TAC execth ctlth
   [`pc:num`; `stackpointer:int64`; `ctlp:int64`; `ctlw:int128`; `cst:int64`]
   EDWARDS448_COMB4_HYP_TAC THEN
  X86_STEPS_TAC execth (2--10) THEN
  MAP_EVERY (fun th ->
    EDWARDS448_COMB4_LEMMA_STEP_TAC execth th base EDWARDS448_COMB4_HYP_TAC) xsths THEN
  EDWARDS448_COMB4_XTR_STEP_TAC execth xtrth THEN
  X86_STEPS_TAC execth (20--21) THEN EDWARDS448_COMB4_NORM_ADDR_TAC THEN
  MAP_EVERY (fun k ->
    EDWARDS448_COMB4_BLOCK_STEP_TAC execth blkth k THEN
    W(fun (asl,w) -> let j = edwards448_comb4_state_num (asl,w) in
       X86_STEPS_TAC execth ((j+1)--(j+4))) THEN
    EDWARDS448_COMB4_NORM_RDI_TAC THEN EDWARDS448_COMB4_NORM_ADDR_TAC) (0--4) THEN
  W(fun (asl,w) -> let j = edwards448_comb4_state_num (asl,w) in
     X86_STEPS_TAC execth [j+1]) THEN
  ENSURES_FINAL_STATE_TAC THEN EDWARDS448_COMB4_NORM_MEM_ADDR_TAC THEN
  REPEAT CONJ_TAC THEN (ASM_REWRITE_TAC[] THEN NO_TAC ORELSE EDWARDS448_COMB4_LANE_TAC);;

(* ========================================================================= *)
(* Part 4. The point routines: the mixed additions madd8 (extended result)   *)
(* and madd7 (projective result, T3 not computed), with the entry at RBP     *)
(* and the negation flag in RBX, and the doubling (CB's goal and tactics,    *)
(* edwards448_cb_dbl_goal). The routines work on the accumulator of the      *)
(* caller's frame at stackpointer + 8 (stackpointer = their return address  *)
(* location) and on their own frame of 392 (madd) or 280 (dbl) bytes, with   *)
(* the calls of the local mul and sqr below: 512 and 400 bytes below the     *)
(* return address.                                                           *)
(* ========================================================================= *)

let EDWARDS448_COMB4_NIELS_OPTNEG = prove
 (`!Q x y k (neg:int64) ex et.
     edwards448_niels Q (x,y,k) /\
     (x < p_448 ==> ex = if ~(neg = word 0) then (p_448 - x) MOD p_448 else x) /\
     (k < p_448 ==> et = if ~(neg = word 0) then (p_448 - k) MOD p_448 else k)
     ==> edwards448_niels
          (if neg = word 0 then Q else group_inv edwards448_group Q) (ex,y,et)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `x < p_448 /\ k < p_448` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `edwards448_niels Q (x,y,k)` THEN REWRITE_TAC[edwards448_niels] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[MOD_LT_EQ; EDWARDS448_CB_P448_NZ];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `neg:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EDWARDS448_CB_NIELS_NEG THEN ASM_REWRITE_TAC[]);;

let EDWARDS448_COMB4_OPTNEG_IN = prove
 (`!(neg:int64) Q. Q IN group_carrier edwards448_group
                   ==> (if neg = word 0 then Q else group_inv edwards448_group Q)
                       IN group_carrier edwards448_group`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[GROUP_INV]);;

let EDWARDS448_COMB4_MADD7_LEMMA = prove
 (`!P Q x1 y1 z1 w1 x2 y2 k2 a b c s1 s2 e' h ab e f g X3 Y3 Z3.
     P IN group_carrier edwards448_group /\
     Q IN group_carrier edwards448_group /\
     edwards448_exprojective P (x1,y1,z1,w1) /\
     edwards448_niels Q (x2,y2,k2) /\
     a = (x1 * x2) MOD p_448 /\
     b = (y1 * y2) MOD p_448 /\
     c = (w1 * k2) MOD p_448 /\
     (x1 < p_448 /\ y1 < p_448 ==> s1 = (x1 + y1) MOD p_448) /\
     (x2 < p_448 /\ y2 < p_448 ==> s2 = (x2 + y2) MOD p_448) /\
     e' = (s1 * s2) MOD p_448 /\
     (b < p_448 /\ a < p_448 ==> &h = (&b - &a) rem &p_448) /\
     (a < p_448 /\ b < p_448 ==> ab = (a + b) MOD p_448) /\
     (e' < p_448 /\ ab < p_448 ==> &e = (&e' - &ab) rem &p_448) /\
     (z1 < p_448 /\ c < p_448 ==> &f = (&z1 - &c) rem &p_448) /\
     (z1 < p_448 /\ c < p_448 ==> g = (z1 + c) MOD p_448) /\
     X3 = (e * f) MOD p_448 /\
     Y3 = (g * h) MOD p_448 /\
     Z3 = (f * g) MOD p_448
     ==> edwards448_projective (group_mul edwards448_group P Q) (X3,Y3,Z3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC EDWARDS448_CB_EXPROJECTIVE_PROJECTIVE THEN
  EXISTS_TAC `(e * h) MOD p_448` THEN
  MATCH_MP_TAC EDWARDS448_CB_MADD_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`x1:num`; `y1:num`; `z1:num`; `w1:num`; `x2:num`; `y2:num`; `k2:num`;
    `a:num`; `b:num`; `c:num`; `s1:num`; `s2:num`; `e':num`; `h:num`;
    `ab:num`; `e:num`; `f:num`; `g:num`] THEN
  ASM_REWRITE_TAC[]);;

(* The statement of a mixed addition routine (kind 8 or 7) at offset off of  *)
(* the routines blob mc. *)

let edwards448_comb4_madd_goal mc off kind =
  let tm8 =
 `!x1 y1 z1 w1 x2 y2 k2 ent (neg:int64) pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 512),744))
         [(word pc,LENGTH (mc:byte list)); (ent,168)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RBP s = ent /\ read RBX s = neg /\
               read (memory :> bytes(word_add stackpointer (word 8),8 * 7)) s =
               x1 /\
               read (memory :> bytes(word_add stackpointer (word 64),8 * 7)) s =
               y1 /\
               read (memory :> bytes(word_add stackpointer (word 120),8 * 7))
                    s = z1 /\
               read (memory :> bytes(word_add stackpointer (word 176),8 * 7))
                    s = w1 /\
               read (memory :> bytes(ent,8 * 7)) s = x2 /\
               read (memory :> bytes(word_add ent (word 56),8 * 7)) s = y2 /\
               read (memory :> bytes(word_add ent (word 112),8 * 7)) s = k2)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P Q. P IN group_carrier edwards448_group /\
                      Q IN group_carrier edwards448_group /\
                      edwards448_exprojective P (x1,y1,z1,w1) /\
                      edwards448_niels Q (x2,y2,k2)
                      ==> edwards448_exprojective
                          (group_mul edwards448_group P
                            (if neg = word 0 then Q else group_inv edwards448_group Q))
                          (read (memory :> bytes(word_add stackpointer (word 8),8 * 7)) s,
                           read (memory :> bytes(word_add stackpointer (word 64),8 * 7)) s,
                           read (memory :> bytes(word_add stackpointer (word 120),8 * 7)) s,
                           read (memory :> bytes(word_add stackpointer (word 176),8 * 7)) s)))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(word_add stackpointer (word 8),224);
             memory :> bytes(word_sub stackpointer (word 512),512)])`
  and tm7 =
 `!x1 y1 z1 w1 x2 y2 k2 ent (neg:int64) pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 512),744))
         [(word pc,LENGTH (mc:byte list)); (ent,168)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RBP s = ent /\ read RBX s = neg /\
               read (memory :> bytes(word_add stackpointer (word 8),8 * 7)) s =
               x1 /\
               read (memory :> bytes(word_add stackpointer (word 64),8 * 7)) s =
               y1 /\
               read (memory :> bytes(word_add stackpointer (word 120),8 * 7))
                    s = z1 /\
               read (memory :> bytes(word_add stackpointer (word 176),8 * 7))
                    s = w1 /\
               read (memory :> bytes(ent,8 * 7)) s = x2 /\
               read (memory :> bytes(word_add ent (word 56),8 * 7)) s = y2 /\
               read (memory :> bytes(word_add ent (word 112),8 * 7)) s = k2)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P Q. P IN group_carrier edwards448_group /\
                      Q IN group_carrier edwards448_group /\
                      edwards448_exprojective P (x1,y1,z1,w1) /\
                      edwards448_niels Q (x2,y2,k2)
                      ==> edwards448_projective
                          (group_mul edwards448_group P
                            (if neg = word 0 then Q else group_inv edwards448_group Q))
                          (read (memory :> bytes(word_add stackpointer (word 8),8 * 7)) s,
                           read (memory :> bytes(word_add stackpointer (word 64),8 * 7)) s,
                           read (memory :> bytes(word_add stackpointer (word 120),8 * 7)) s)))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(word_add stackpointer (word 8),224);
             memory :> bytes(word_sub stackpointer (word 512),512)])` in
  edwards448_cb_pc0
   (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
          (if kind = 8 then tm8 else tm7));;

(* The action lists of the routines: steps, inline bodies at their blob     *)
(* offsets, mul and sqr calls, with the output names and the output offsets *)
(* from the routine's RSP (stackpointer + 120 after the frame offset).       *)

let edwards448_comb4_madd_body (optnegtac,addtac,subtac) offs kind =
  let [o0;o1;o2;o3;o4;o5;o6;o7;o8] = offs in
  [Ed448cb_steps 1;
   Ed448cb_steps 3; Ed448cb_inline(optnegtac o0,"ex",280);
   Ed448cb_steps 3; Ed448cb_inline(optnegtac o1,"et",336);
   Ed448cb_steps 3; Ed448cb_inline(addtac o2,"s1",168);
   Ed448cb_steps 3; Ed448cb_inline(addtac o3,"s2",224);
   Ed448cb_steps 4; Ed448cb_mul("a",0);
   Ed448cb_steps 4; Ed448cb_mul("b",56);
   Ed448cb_steps 4; Ed448cb_mul("c",112);
   Ed448cb_steps 4; Ed448cb_mul("e'",168);
   Ed448cb_steps 3; Ed448cb_inline(subtac o4,"h",224);
   Ed448cb_steps 3; Ed448cb_inline(addtac o5,"ab",0);
   Ed448cb_steps 3; Ed448cb_inline(subtac o6,"e",168);
   Ed448cb_steps 3; Ed448cb_inline(subtac o7,"f",0);
   Ed448cb_steps 3; Ed448cb_inline(addtac o8,"g",56);
   Ed448cb_steps 4; Ed448cb_mul("X3",400);
   Ed448cb_steps 4; Ed448cb_mul("Y3",456);
   Ed448cb_steps 4; Ed448cb_mul("Z3",512)] @
  (if kind = 8 then [Ed448cb_steps 4; Ed448cb_mul("T3",568)] else []) @
  [Ed448cb_steps 2];;

let edwards448_comb4_dbl_body (addtac,subtac) offs =
  let [o0;o5;o6;o7;o8;o9] = offs in
  [Ed448cb_steps 1;
   Ed448cb_steps 3; Ed448cb_inline(addtac o0,"s",168);
   Ed448cb_steps 3; Ed448cb_sqr("a",0);
   Ed448cb_steps 3; Ed448cb_sqr("b",56);
   Ed448cb_steps 3; Ed448cb_sqr("c",112);
   Ed448cb_steps 3; Ed448cb_sqr("s2",168);
   Ed448cb_steps 3; Ed448cb_inline(addtac o5,"g",224);
   Ed448cb_steps 3; Ed448cb_inline(subtac o6,"h",0);
   Ed448cb_steps 3; Ed448cb_inline(subtac o7,"e",168);
   Ed448cb_steps 3; Ed448cb_inline(addtac o8,"c2",112);
   Ed448cb_steps 3; Ed448cb_inline(subtac o9,"f",56);
   Ed448cb_steps 4; Ed448cb_mul("X3",288);
   Ed448cb_steps 4; Ed448cb_mul("Y3",344);
   Ed448cb_steps 4; Ed448cb_mul("Z3",400);
   Ed448cb_steps 4; Ed448cb_mul("T3",456);
   Ed448cb_steps 2];;

(* The point algebra at the end of the mixed additions *)

let EDWARDS448_COMB4_MADD_POINT_TAC kind =
  RULE_ASSUM_TAC(REWRITE_RULE[edwards448_cb_val]) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (if kind = 8 then MATCH_MP_TAC EDWARDS448_CB_MADD_LEMMA
   else MATCH_MP_TAC EDWARDS448_COMB4_MADD7_LEMMA) THEN
  MAP_EVERY EXISTS_TAC
   [`x1:num`; `y1:num`; `z1:num`; `w1:num`; `ex:num`; `y2:num`; `et:num`;
    `a:num`; `b:num`; `c:num`; `s1:num`; `s2:num`; `e':num`; `h:num`;
    `ab:num`; `e:num`; `f:num`; `g:num`] THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_OPTNEG_IN] THEN
  MATCH_MP_TAC EDWARDS448_COMB4_NIELS_OPTNEG THEN
  MAP_EVERY EXISTS_TAC [`x2:num`; `k2:num`] THEN ASM_REWRITE_TAC[];;

(* A routine proof from its action list *)

(* The routine intro of EDWARDS448_CB_ROUTINE_INTRO_TAC without the        *)
(* preservation of RBX and RBP, which the mixed additions take as inputs     *)
(* (the entry pointer and the negation flag) and never write.               *)

let EDWARDS448_COMB4_ROUTINE_INTRO_TAC execth vars frame =
  MAP_EVERY X_GEN_TAC vars THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst execth] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`R12`; `R13`; `R14`; `R15`] THEN
  ENSURES_INIT_TAC "s0";;

let EDWARDS448_COMB4_MADD_TAC execth (multac,sqrtac) body kind =
  EDWARDS448_COMB4_ROUTINE_INTRO_TAC execth
   [`x1:num`; `y1:num`; `z1:num`; `w1:num`; `x2:num`; `y2:num`; `k2:num`;
    `ent:int64`; `neg:int64`; `pc:num`] 512 THEN
  EDWARDS448_CB_ACTIONS_TAC execth (multac,sqrtac,120) body THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EDWARDS448_COMB4_MADD_POINT_TAC kind;;

let EDWARDS448_COMB4_DBL_TAC execth (multac,sqrtac) body =
  EDWARDS448_CB_ROUTINE_INTRO_TAC execth
   [`x1:num`; `y1:num`; `z1:num`; `pc:num`] 400 ALL_TAC THEN
  EDWARDS448_CB_ACTIONS_TAC execth (multac,sqrtac,120) body THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EDWARDS448_CB_DBL_POINT_TAC;;

(* ========================================================================= *)
(* Part 5. The digits of the comb: byte sequences and 16-byte vectors, the  *)
(* index and negation bytes of a block computed from the tooth bits, and    *)
(* their relation to edwards448_comb4_idx / _neg (after the x86             *)
(* p521_jscalarmulbase proof).                                               *)
(* ========================================================================= *)

let edwards448_comb4_bseq = define
 `edwards448_comb4_bseq (f:num->num) 0 = 0 /\
  edwards448_comb4_bseq f (SUC i) =
    edwards448_comb4_bseq f i + 2 EXP (8 * i) * (f i MOD 256)`;;

let edwards448_comb4_vec = new_definition
 `edwards448_comb4_vec (f:num->num) = (word(edwards448_comb4_bseq f 16):int128)`;;

let EDWARDS448_COMB4_MOD256_LE = prove
 (`!x. x MOD 256 <= 255`,
  GEN_TAC THEN MATCH_MP_TAC(ARITH_RULE `x < 256 ==> x <= 255`) THEN
  REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC);;

let EDWARDS448_COMB4_BSEQ_BOUND = prove
 (`!f i. edwards448_comb4_bseq f i < 2 EXP (8 * i)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[edwards448_comb4_bseq] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `8 * SUC i = 8 * i + 8`; EXP_ADD] THEN
  SUBGOAL_THEN `2 EXP (8 * i) * (f:num->num) i MOD 256 <= 2 EXP (8 * i) * 255`
  MP_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL; EDWARDS448_COMB4_MOD256_LE]; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let EDWARDS448_COMB4_BSEQ_ADD = prove
 (`!f m n. edwards448_comb4_bseq f (m + n) =
           edwards448_comb4_bseq f m +
           2 EXP (8 * m) * edwards448_comb4_bseq (\j. f(m + j)) n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; edwards448_comb4_bseq; MULT_CLAUSES] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD; MULT_ASSOC] THEN ARITH_TAC);;

let EDWARDS448_COMB4_BSEQ_EQ = prove
 (`!f g i. (!j. j < i ==> f j = g j)
           ==> edwards448_comb4_bseq f i = edwards448_comb4_bseq g i`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[edwards448_comb4_bseq] THEN
  DISCH_TAC THEN BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[ARITH_RULE `j < i ==> j < SUC i`];
    AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let EDWARDS448_COMB4_DIGIT_UNIQ = prove
 (`!a b c d e. a < e /\ c < e /\ a + e * b = c + e * d ==> a = c /\ b = d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(a + e * b) MOD e = a /\ (a + e * b) DIV e = b /\
                (c + e * d) MOD e = c /\ (c + e * d) DIV e = d` MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `b:num`;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `a:num`;
      MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `d:num`;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `c:num`] THEN
    (CONJ_TAC THENL [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]);
    ASM_MESON_TAC[]]);;

let EDWARDS448_COMB4_BSEQ_DIGIT = prove
 (`!f n k. k < n
           ==> (edwards448_comb4_bseq f n DIV 2 EXP (8 * k)) MOD 256 =
               f k MOD 256`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n = k + 1 + (n - k - 1)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EDWARDS448_COMB4_BSEQ_ADD] THEN
  REWRITE_TAC[ONE; edwards448_comb4_bseq; ADD_CLAUSES; MULT_CLAUSES; EXP] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  SIMP_TAC[GSYM ADD_ASSOC; ONCE_REWRITE_RULE[MULT_SYM] DIV_MULT_ADD;
           EXP_EQ_0; ARITH_EQ; DIV_LT; EDWARDS448_COMB4_BSEQ_BOUND] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  REWRITE_TAC[ARITH_RULE `8 * SUC 0 = 8`] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD] THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let EDWARDS448_COMB4_WORD_MOD_BYTE = prove
 (`!x. (word(x MOD 256):byte) = word x`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP 8`; GSYM DIMINDEX_8; WORD_MOD_SIZE]);;

let EDWARDS448_COMB4_READ_BYTES128 = prove
 (`!a s. read (memory :> bytes128 a) s = word(read (memory :> bytes(a,16)) s)`,
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read]);;

let EDWARDS448_COMB4_BSEQ_BYTE = prove
 (`!(a:int64) f n k s.
        read (memory :> bytes(a,n)) s = edwards448_comb4_bseq f n /\ k < n
        ==> read (memory :> bytes8 (word_add a (word k))) s = word(f k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM WORD_VAL] THEN
  REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`word_add a (word k):int64`; `n - k:num`; `1`;
                 `read memory s`] READ_BYTES_MOD) THEN
  ASM_SIMP_TAC[ARITH_RULE `k < n ==> MIN (n - k) 1 = 1`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM READ_BYTES_DIV] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_BSEQ_DIGIT] THEN
  REWRITE_TAC[EDWARDS448_COMB4_WORD_MOD_BYTE; WORD_VAL]);;

let EDWARDS448_COMB4_BSEQ_STEP = prove
 (`!(a:int64) f i s.
        read (memory :> bytes(a,i)) s = edwards448_comb4_bseq f i /\
        read (memory :> bytes8 (word_add a (word i))) s = word(f i)
        ==> read (memory :> bytes(a,i + 1)) s = edwards448_comb4_bseq f (i + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
  REWRITE_TAC[READ_BYTES_COMBINE; READ_BYTES_BYTES8] THEN
  ASM_REWRITE_TAC[GSYM ADD1; edwards448_comb4_bseq] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let EDWARDS448_COMB4_VEC_SUBWORD = prove
 (`!f c. c < 16
         ==> word_subword (edwards448_comb4_vec f) (8 * c,8):byte = word(f c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards448_comb4_vec] THEN
  ONCE_REWRITE_TAC[GSYM WORD_VAL] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_8; DIMINDEX_128] THEN
  SIMP_TAC[MOD_LT; REWRITE_RULE[ARITH_RULE `8 * 16 = 128`]
             (SPECL [`f:num->num`; `16`] EDWARDS448_COMB4_BSEQ_BOUND)] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[EDWARDS448_COMB4_BSEQ_DIGIT]);;

let EDWARDS448_COMB4_BSEQ_VEC = prove
 (`!(a:int64) f s.
        read (memory :> bytes(a,16)) s = edwards448_comb4_bseq f 16
        ==> read (memory :> bytes128 a) s = edwards448_comb4_vec f`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[EDWARDS448_COMB4_READ_BYTES128; edwards448_comb4_vec]);;

(* The index function on the 8 tooth bits (LSB first): the code computes    *)
(* the index (window XOR (top - 1)) AND 127 and the byte -(1 - top).          *)

let edwards448_comb4_idxw = new_definition
 `edwards448_comb4_idxw (bs:bool list) =
    let w = nsum (0..7) (\t. bitval(EL t bs) * 2 EXP t) in
    if w < 128 then 127 - w else w - 128`;;

let EDWARDS448_COMB4_NSUM_BITS_BOUND = prove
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

let EDWARDS448_COMB4_WINDOW_TOP = prove
 (`!b. (!t. t <= 7 ==> b t < 2)
       ==> (nsum (0..7) (\t. b t * 2 EXP t) < 128 <=> b 7 = 0)`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[NSUM_CLAUSES_NUMSEG; ARITH_RULE `0 <= 7`; ARITH_RULE `7 = SUC 6`] THEN
  MP_TAC(ISPECL [`b:num->num`; `6`] EDWARDS448_COMB4_NSUM_BITS_BOUND) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUC 6`) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

(* The per-block index lemma: idxw of the tooth bits of u >> i read from the *)
(* register words of u >> i is the comb index, and the top bit decides the   *)
(* negation. pos t = 120 * m + 15 * t = 64 * w + r for the register word w.  *)

let EDWARDS448_COMB4_BIT_WORD_DIV = prove
 (`!B e r. r < 64
           ==> (bit r (word(B DIV 2 EXP e):int64) <=> ODD(B DIV 2 EXP (e + r)))`,
  SIMP_TAC[BIT_WORD; DIMINDEX_64; DIV_DIV; GSYM EXP_ADD]);;

let EDWARDS448_COMB4_EXP_NORM_CONV =
  ONCE_DEPTH_CONV (fun t -> if is_binop `(EXP):num->num->num` t && lhand t = `2`
                       then RAND_CONV NUM_NORMALIZE_CONV t
                       else failwith "EDWARDS448_COMB4_EXP_NORM_CONV");;

let edwards448_comb4_tooth_bit m t =
  let p = 120 * m + 15 * t in
  let w = p / 64 and r = p mod 64 in
  let e = if w = 0 then `i:num`
          else mk_binop `(+):num->num->num` (mk_small_numeral (64 * w)) `i:num` in
  subst [mk_small_numeral r,`r:num`; e,`e:num`]
   `bit r (word(u DIV 2 EXP e):int64)`;;

let edwards448_comb4_idx_goal m =
  let bits = map (edwards448_comb4_tooth_bit m) (0--7) in
  let body = subst [mk_list(bits,`:bool`),`bs:bool list`; el 7 bits,`b7:bool`;
                    mk_small_numeral m,`m:num`]
   `edwards448_comb4_idxw bs = edwards448_comb4_idx u m i /\
    (b7 <=> ~edwards448_comb4_neg u m i)` in
  list_mk_forall([`u:num`; `i:num`],body);;

let EDWARDS448_COMB4_IDX_TAC =
  REPEAT GEN_TAC THEN
  SIMP_TAC[EDWARDS448_COMB4_BIT_WORD_DIV; ARITH] THEN
  REWRITE_TAC[edwards448_comb4_idxw; edwards448_comb4_idx; edwards448_comb4_neg;
              edwards448_comb4_window] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC EDWARDS448_COMB4_EXP_NORM_CONV THEN
  REWRITE_TAC[BITVAL_ODD] THEN REWRITE_TAC[ODD_MOD] THEN
  W(fun (asl,w) ->
    let ts = setify(find_terms (fun t -> is_binop `(MOD):num->num->num` t &&
                                         rand t = `2`) w) in
    MAP_EVERY (fun t -> MP_TAC(SPECL [lhand t; `2`] MOD_LT_EQ)) ts THEN
    MAP_EVERY (fun (k,t) -> SPEC_TAC(t, mk_var("b"^string_of_int k,`:num`)))
              (zip (0--(length ts - 1)) ts)) THEN
  REWRITE_TAC[ARITH_EQ] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  ASM_ARITH_TAC;;

let EDWARDS448_COMB4_IDX_LEMMAS =
  map (fun m -> prove(edwards448_comb4_idx_goal m, EDWARDS448_COMB4_IDX_TAC)) (0--3);;

(* ------------------------------------------------------------------------- *)
(* The digit code of block m in the main code (tmc at offsets off .. offe):  *)
(* from the 8 register words w0..w7 (of u >> i) and RDI = p, the index byte   *)
(* at p + 16 m and the negation byte at p + 64 + 16 m.                        *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb4_dig_bits m =
  let ws = [`w0:int64`; `w1:int64`; `w2:int64`; `w3:int64`; `w4:int64`;
            `w5:int64`; `w6:int64`; `w7:int64`] in
  map (fun t -> let p = 120 * m + 15 * t in
                mk_comb(mk_comb(`bit:num->int64->bool`,mk_small_numeral (p mod 64)),
                        el (p / 64) ws)) (0--7);;

let edwards448_comb4_dig_goal tmc m (off,offe) =
  let bits = edwards448_comb4_dig_bits m in
  let pa k = if k = 0 then `p:int64`
             else mk_comb(mk_comb(`word_add:int64->int64->int64`,`p:int64`),
                          mk_comb(`word:num->int64`,mk_small_numeral k)) in
  let body = subst
   [tmc,`tmc:num->num->byte list`; mk_small_numeral off,`off:num`;
    mk_small_numeral offe,`offe:num`; mk_list(bits,`:bool`),`bs:bool list`;
    el 7 bits,`b7:bool`; pa (16 * m),`p1:int64`; pa (64 + 16 * m),`p2:int64`]
   `nonoverlapping (word pc,LENGTH(tmc pc (tables:num))) (p:int64,113)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) (tmc pc tables) /\
          read RIP s = word(pc + off) /\
          read R8 s = w0 /\ read R9 s = w1 /\ read R10 s = w2 /\
          read R11 s = w3 /\ read R12 s = w4 /\ read R13 s = w5 /\
          read R14 s = w6 /\ read R15 s = w7 /\ read RDI s = p)
     (\s. read RIP s = word(pc + offe) /\
          read (memory :> bytes8 p1) s = word(edwards448_comb4_idxw bs) /\
          read (memory :> bytes8 p2) s = word(if b7 then 0 else 255))
     (MAYCHANGE [RIP; RAX; RDX] ,, MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes8 p1; memory :> bytes8 p2])` in
  list_mk_forall([`pc:num`; `tables:num`; `w0:int64`; `w1:int64`; `w2:int64`;
                  `w3:int64`; `w4:int64`; `w5:int64`; `w6:int64`; `w7:int64`;
                  `p:int64`], body);;

let EDWARDS448_COMB4_DIG_TAC execth ni =
  REWRITE_TAC[fst execth; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC execth (1--ni) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[edwards448_comb4_idxw] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; BIT_WORD_USHR; DIMINDEX_32;
              DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  W(fun (asl,w) ->
     let bits = find_terms (fun t -> match t with
                  Comb(Comb(Const("bit",_),n),Var(_,_)) -> is_numeral n
                | _ -> false) w in
     MAP_EVERY BOOL_CASES_TAC (setify bits)) THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(REDEPTH_CONV(WORD_RED_CONV ORELSEC NUM_RED_CONV));;

(* ------------------------------------------------------------------------- *)
(* The digit loop of the main code: 16 rounds i (round 15 unused), the       *)
(* registers r8..r15 hold the words of u >> i, RDI = IDX + i.                 *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_COMB4_SHRD = prove
 (`!B a b c. b = a + 64 /\ c = a + 1
             ==> word_subword (word_join (word (B DIV 2 EXP b):int64)
                                         (word (B DIV 2 EXP a):int64):int128)
                              (1,64):int64 =
                 word(B DIV 2 EXP c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD;
              DIMINDEX_64; DIMINDEX_128; DIV_DIV; GSYM EXP_ADD] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[ARITH_RULE `MIN 64 64 = 64`] THEN
  SUBGOAL_THEN `1 + k < 128` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    SUBGOAL_THEN `(1 + k) - 64 < 64` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC]);;

let EDWARDS448_COMB4_USHR = prove
 (`!B a c. B < 2 EXP (a + 64) /\ c = a + 1
           ==> word_ushr (word (B DIV 2 EXP a):int64) 1 = word(B DIV 2 EXP c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_USHR; BIT_WORD; DIMINDEX_64;
              DIV_DIV; GSYM EXP_ADD] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `k + 1 < 64` THEN ASM_REWRITE_TAC[] THENL
   [AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    SUBGOAL_THEN `B DIV 2 EXP ((a + 1) + k) = 0`
     (fun th -> REWRITE_TAC[th; ODD]) THEN
    SIMP_TAC[DIV_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    TRANS_TAC LTE_TRANS `2 EXP (a + 64)` THEN
    ASM_REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC]);;

(* Canonical stack addresses: word_add stackpointer (word (i + K)). *)

let EDWARDS448_COMB4_ADDR_CANON_CONV tm =
  match tm with
    Comb(Comb(Const("word_add",_),_),_) when type_of tm = `:int64` ->
      let th = REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] tm in
      (match rhs(concl th) with
         Comb(Comb(Const("word_add",_),b),Comb(Const("word",_),e))
           when b = `stackpointer:int64` ->
           let th' = CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV NUM_NORMALIZE_CONV))) th in
           if rhs(concl th') = tm then failwith "EDWARDS448_COMB4_ADDR_CANON_CONV"
           else th'
       | _ -> failwith "EDWARDS448_COMB4_ADDR_CANON_CONV")
  | _ -> failwith "EDWARDS448_COMB4_ADDR_CANON_CONV";;

let EDWARDS448_COMB4_ADDR_CANON_TAC =
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV EDWARDS448_COMB4_ADDR_CANON_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV EDWARDS448_COMB4_ADDR_CANON_CONV);;

(* The loop statement for a main code tmc with the loop at offsets
   (init, head, jne, exit) and the frame IDX at stackpointer + ib (NEG at
   ib + 64), RSP = stackpointer + fb. *)

let edwards448_comb4_digloop_goal tmc (off0,offh,offj,offe) fb ib =
  let num = mk_small_numeral in
  let rd k v = subst [num k,`k:num`; v,`v:int128`]
    `read (memory :> bytes128 (word_add stackpointer (word k))) s = v` in
  let idxv m = subst [num m,`m:num`]
    `edwards448_comb4_vec (\j. edwards448_comb4_idx u m j)`
  and negv m = subst [num m,`m:num`]
    `edwards448_comb4_vec (\j. if edwards448_comb4_neg u m j then 255 else 0)` in
  let post = list_mk_conj(map (fun m -> rd (ib + 16 * m) (idxv m)) (0--3) @
                          map (fun m -> rd (ib + 64 + 16 * m) (negv m)) (0--3)) in
  let regs = list_mk_conj(map (fun w ->
    let e = if w = 0 then `0` else num (64 * w) in
    subst [mk_const("R"^string_of_int (8 + w),[]),`R:(x86state,int64)component`;
           e,`e:num`] `read (R:(x86state,int64)component) s = (word(u DIV 2 EXP e):int64)`) (0--7)) in
  let body = subst
   [tmc,`tmc:num->num->byte list`; num off0,`off0:num`; num offe,`offe:num`;
    num fb,`fb:num`; num ib,`ib:num`;
    mk_abs(`s:x86state`,regs),`regs:x86state->bool`;
    mk_abs(`s:x86state`,post),`post:x86state->bool`]
   `u < 2 EXP 480 /\
    nonoverlapping (word pc,LENGTH(tmc pc (tables:num)))
                   (word_add stackpointer (word ib),128)
    ==> ensures x86
     (\s. bytes_loaded s (word pc) (tmc pc tables) /\
          read RIP s = word(pc + off0) /\
          read RSP s = word_add stackpointer (word fb) /\ regs s)
     (\s. read RIP s = word(pc + offe) /\ post s)
     (MAYCHANGE [RIP; RAX; RCX; RDX; RDI; R8; R9; R10; R11; R12; R13; R14; R15] ,,
      MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
      MAYCHANGE [memory :> bytes(word_add stackpointer (word ib),128)])` in
  rhs(concl(TOP_DEPTH_CONV BETA_CONV
   (list_mk_forall([`pc:num`; `tables:num`; `stackpointer:int64`; `u:num`],body))));;

let edwards448_comb4_digloop_inv fb ib =
  let num = mk_small_numeral in
  let regs = map (fun w ->
    let e = if w = 0 then `i:num` else mk_binop `(+):num->num->num` (num (64 * w)) `i:num` in
    subst [mk_const("R"^string_of_int (8 + w),[]),`R:(x86state,int64)component`;
           e,`e:num`] `read (R:(x86state,int64)component) s = (word(u DIV 2 EXP e):int64)`) (0--7) in
  let mems = map (fun m -> subst [num (ib + 16 * m),`k:num`; num m,`m:num`]
    `read (memory :> bytes(word_add stackpointer (word k),i)) s =
     edwards448_comb4_bseq (\j. edwards448_comb4_idx u m j) i`) (0--3) @
             map (fun m -> subst [num (ib + 64 + 16 * m),`k:num`; num m,`m:num`]
    `read (memory :> bytes(word_add stackpointer (word k),i)) s =
     edwards448_comb4_bseq (\j. if edwards448_comb4_neg u m j then 255 else 0) i`) (0--3) in
  let base = subst [num fb,`fb:num`; num ib,`ib:num`]
   `read RSP s = word_add stackpointer (word fb) /\
    read RDI s = word_add stackpointer (word (i + ib)) /\
    read RCX s = word i` in
  list_mk_abs([`i:num`; `s:x86state`],
   mk_conj(list_mk_conj(conjuncts base @ regs @ mems), `read ZF s <=> i = 16`));;

let edwards448_comb4_dig_insts ib =
  [`pc:num`; `tables:num`] @
  map (fun w -> let e = if w = 0 then `i:num`
                        else mk_binop `(+):num->num->num`
                               (mk_small_numeral(64*w)) `i:num` in
                subst [e,`e:num`] `word(u DIV 2 EXP e):int64`) (0--7) @
  [subst [mk_small_numeral ib,`ib:num`] `word_add stackpointer (word (i + ib)):int64`];;

let EDWARDS448_COMB4_DIGSTEP_TAC execth digth idxth ib (asl,w) =
  let th = REWRITE_RULE [fst execth; SOME_FLAGS; idxth]
            (ISPECL (edwards448_comb4_dig_insts ib) digth) in
  let n = edwards448_comb4_state_num (asl,w) in
  (MP_TAC th THEN ANTS_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
   X86_BIGSTEP_TAC execth ("s"^string_of_int(n+1))) (asl,w);;

let EDWARDS448_COMB4_DIGCOUNT_TAC =
  UNDISCH_TAC `i < 16` THEN SPEC_TAC(`i:num`,`i:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV;;

let EDWARDS448_COMB4_DIGFIN_TAC =
  EDWARDS448_COMB4_ADDR_CANON_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  FIRST
   [MATCH_MP_TAC EDWARDS448_COMB4_SHRD THEN ARITH_TAC;
    MATCH_MP_TAC EDWARDS448_COMB4_USHR THEN CONJ_TAC THENL
     [TRANS_TAC LTE_TRANS `2 EXP 480` THEN ASM_REWRITE_TAC[LE_EXP] THEN ARITH_TAC;
      ARITH_TAC];
    MATCH_MP_TAC EDWARDS448_COMB4_BSEQ_STEP THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      EDWARDS448_COMB4_ADDR_CANON_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      ASM_REWRITE_TAC[COND_SWAP] THEN NO_TAC];
    EDWARDS448_COMB4_DIGCOUNT_TAC];;

let EDWARDS448_COMB4_DIGLOOP_TAC execth digths idxths (offh,offj) fb ib =
  REWRITE_TAC[fst execth] THEN
  MAP_EVERY X_GEN_TAC [`pc:num`; `tables:num`; `stackpointer:int64`; `u:num`] THEN
  STRIP_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_WHILE_PUP_TAC `16` (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral offh))
    (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral offj))
    (edwards448_comb4_digloop_inv fb ib) THEN
  REWRITE_TAC[ARITH_RULE `~(16 = 0)`] THEN REPEAT CONJ_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC execth (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN
    REWRITE_TAC[ADD_CLAUSES; EXP; DIV_1; edwards448_comb4_bseq;
                READ_MEMORY_BYTES_TRIVIAL] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
    MAP_EVERY (fun (th,ith) -> EDWARDS448_COMB4_DIGSTEP_TAC execth th ith ib)
              (zip digths idxths) THEN
    X86_STEPS_TAC execth (5--15) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN EDWARDS448_COMB4_DIGFIN_TAC;
    REPEAT STRIP_TAC THEN X86_SIM_TAC execth (1--1);
    ENSURES_INIT_TAC "s0" THEN X86_STEPS_TAC execth (1--1) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC EDWARDS448_COMB4_BSEQ_VEC THEN
    FIRST_ASSUM ACCEPT_TAC];;

(* ========================================================================= *)
(* Part 6. The mathematics of the main code: the looked-up entries in the    *)
(* frame (one 2688-byte block of 16 entries per block of the comb), the comb *)
(* steps of the routine calls, and the final conversions.                    *)
(* ========================================================================= *)

(* Entry i (round i, lane i) of block m: the table element at the index.    *)

let edwards448_comb4_sel = new_definition
 `edwards448_comb4_sel u m i =
    EL (128 * m + edwards448_comb4_idx u m i) edwards448_comb4_tab`;;

(* Sequences of 168-byte entries *)

let edwards448_comb4_eseq = define
 `edwards448_comb4_eseq (f:num->num) 0 = 0 /\
  edwards448_comb4_eseq f (SUC i) =
    edwards448_comb4_eseq f i + 2 EXP (1344 * i) * (f i MOD 2 EXP 1344)`;;

let edwards448_comb4_blk = new_definition
 `edwards448_comb4_blk u m = edwards448_comb4_eseq (edwards448_comb4_sel u m) 16`;;

let EDWARDS448_COMB4_ESEQ_BOUND = prove
 (`!f i. edwards448_comb4_eseq f i < 2 EXP (1344 * i)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[edwards448_comb4_eseq] THENL
   [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `1344 * SUC i = 1344 * i + 1344`; EXP_ADD] THEN
  MP_TAC(SPECL [`(f:num->num) i`; `2 EXP 1344`] MOD_LT_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  UNDISCH_TAC `edwards448_comb4_eseq f i < 2 EXP (1344 * i)` THEN
  SPEC_TAC(`(f:num->num) i MOD 2 EXP 1344`,`r:num`) THEN
  SPEC_TAC(`edwards448_comb4_eseq f i`,`a:num`) THEN
  SPEC_TAC(`2 EXP 1344`,`N:num`) THEN SPEC_TAC(`2 EXP (1344 * i)`,`M:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  TRANS_TAC LTE_TRANS `M * (r + 1)` THEN CONJ_TAC THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_CLAUSES] THEN ASM_ARITH_TAC;
    REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC]);;

let EDWARDS448_COMB4_ESEQ_ADD = prove
 (`!f m n. edwards448_comb4_eseq f (m + n) =
           edwards448_comb4_eseq f m +
           2 EXP (1344 * m) * edwards448_comb4_eseq (\j. f(m + j)) n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; edwards448_comb4_eseq; MULT_CLAUSES] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD; MULT_ASSOC] THEN ARITH_TAC);;

let EDWARDS448_COMB4_ESEQ_DIGIT = prove
 (`!f n k. k < n
           ==> (edwards448_comb4_eseq f n DIV 2 EXP (1344 * k)) MOD 2 EXP 1344 =
               f k MOD 2 EXP 1344`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `n = k + 1 + (n - k - 1)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EDWARDS448_COMB4_ESEQ_ADD] THEN
  REWRITE_TAC[ONE; edwards448_comb4_eseq; ADD_CLAUSES; MULT_CLAUSES; EXP] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  SIMP_TAC[GSYM ADD_ASSOC; ONCE_REWRITE_RULE[MULT_SYM] DIV_MULT_ADD;
           EXP_EQ_0; ARITH_EQ; DIV_LT; EDWARDS448_COMB4_ESEQ_BOUND] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  REWRITE_TAC[ARITH_RULE `1344 * SUC 0 = 1344`] THEN
  REWRITE_TAC[ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD] THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let EDWARDS448_COMB4_ESEQ_STEP = prove
 (`!(a:int64) f i s.
        read (memory :> bytes(a,168 * i)) s = edwards448_comb4_eseq f i /\
        read (memory :> bytes(word_add a (word(168 * i)),168)) s = f i
        ==> read (memory :> bytes(a,168 * (i + 1))) s =
            edwards448_comb4_eseq f (i + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
  REWRITE_TAC[ARITH_RULE `168 * (i + 1) = 168 * i + 168`; READ_BYTES_COMBINE] THEN
  ASM_REWRITE_TAC[GSYM ADD1; edwards448_comb4_eseq] THEN
  REWRITE_TAC[ARITH_RULE `8 * 168 * i = 1344 * i`] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MOD_LT THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `(f:num->num) i`)) THEN
  REWRITE_TAC[ARITH_RULE `1344 = 8 * 168`; READ_BYTES_BOUND]);;

let EDWARDS448_COMB4_ESEQ_READ = prove
 (`!(a:int64) f n k s.
        read (memory :> bytes(a,168 * n)) s = edwards448_comb4_eseq f n /\
        k < n /\ f k < 2 EXP 1344
        ==> read (memory :> bytes(word_add a (word(168 * k)),168)) s = f k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`word_add a (word(168 * k)):int64`; `168 * n - 168 * k`; `168`;
                 `read memory s`] READ_BYTES_MOD) THEN
  ASM_SIMP_TAC[ARITH_RULE `k < n ==> MIN (168 * n - 168 * k) 168 = 168`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[GSYM READ_BYTES_DIV] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[ARITH_RULE `8 * 168 = 1344`; ARITH_RULE `8 * 168 * k = 1344 * k`] THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_ESEQ_DIGIT; MOD_LT]);;

(* The 16 entries of a block after its pass: lane c is the entry of round c *)

let EDWARDS448_COMB4_SEL_LT = prove
 (`!u m i. m < 4 ==> edwards448_comb4_sel u m i < 2 EXP 1344`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards448_comb4_sel] THEN
  MATCH_MP_TAC EDWARDS448_COMB4_TAB_BOUND THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] EDWARDS448_COMB4_IDX_BOUND) THEN
  ASM_ARITH_TAC);;

let EDWARDS448_COMB4_LANE_SEL = prove
 (`!u m i.
     m < 4
     ==> edwards448_comb4_lane
          (num_of_bytelist
            (edwards448_comb4_planes (SUB_LIST(128 * m,128) edwards448_comb4_tab)))
          (edwards448_comb4_idx u m i) =
         edwards448_comb4_sel u m i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards448_comb4_sel] THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] EDWARDS448_COMB4_IDX_BOUND) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `EL (edwards448_comb4_idx u m i) (SUB_LIST(128 * m,128) edwards448_comb4_tab) =
    EL (128 * m + edwards448_comb4_idx u m i) edwards448_comb4_tab`
  (SUBST1_TAC o SYM) THENL
   [MATCH_MP_TAC EDWARDS448_COMB4_EL_SUB_LIST THEN
    REWRITE_TAC[EDWARDS448_COMB4_TAB_LENGTH] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EDWARDS448_COMB4_LANE_PLANES THEN
  ASM_REWRITE_TAC[LENGTH_SUB_LIST; EDWARDS448_COMB4_TAB_LENGTH] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_EL_SUB_LIST; EDWARDS448_COMB4_TAB_LENGTH;
               ARITH_RULE `m < 4 /\ i < 128 ==> 128 * m + 128 <= 512`] THEN
  MATCH_MP_TAC EDWARDS448_COMB4_TAB_BOUND THEN ASM_ARITH_TAC);;

(* The fields of an entry read from memory *)

let EDWARDS448_COMB4_FIELDS_ARITH = prove
 (`!X Y K. X < 2 EXP 448 /\ Y < 2 EXP 448
           ==> X = (X + 2 EXP 448 * (Y + 2 EXP 448 * K)) MOD 2 EXP 448 /\
               Y = ((X + 2 EXP 448 * (Y + 2 EXP 448 * K)) DIV 2 EXP 448) MOD
                   2 EXP 448 /\
               K = (X + 2 EXP 448 * (Y + 2 EXP 448 * K)) DIV 2 EXP 896`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC SYM_CONV THENL
   [ONCE_REWRITE_TAC[ADD_SYM] THEN
    REWRITE_TAC[ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD] THEN
    ASM_SIMP_TAC[MOD_LT];
    SIMP_TAC[ONCE_REWRITE_RULE[MULT_SYM] DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    ASM_SIMP_TAC[DIV_LT; ADD_CLAUSES] THEN
    ONCE_REWRITE_TAC[ADD_SYM] THEN
    REWRITE_TAC[ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD] THEN
    ASM_SIMP_TAC[MOD_LT];
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `X + 2 EXP 448 * Y` THEN CONJ_TAC THENL
     [REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_ASSOC; GSYM EXP_ADD] THEN
      CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      MATCH_MP_TAC(ARITH_RULE
       `X < e /\ e * (Y + 1) <= f ==> X + e * Y < f`) THEN
      ASM_REWRITE_TAC[ARITH_RULE `2 EXP 896 = 2 EXP 448 * 2 EXP 448`] THEN
      ASM_REWRITE_TAC[LE_MULT_LCANCEL; ARITH_RULE `y + 1 <= n <=> y < n`]]]);;

let EDWARDS448_COMB4_ENTRY_FIELDS = prove
 (`!(a:int64) E s.
        read (memory :> bytes(a,168)) s = E
        ==> read (memory :> bytes(a,8 * 7)) s = edwards448_comb4_tx E /\
            read (memory :> bytes(word_add a (word 56),8 * 7)) s =
            edwards448_comb4_ty E /\
            read (memory :> bytes(word_add a (word 112),8 * 7)) s =
            edwards448_comb4_tk E`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[edwards448_comb4_tx; edwards448_comb4_ty; edwards448_comb4_tk] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  SUBGOAL_THEN
   `read (bytes(a,168)) (read memory s) =
    read (bytes(a,8 * 7)) (read memory s) + 2 EXP 448 *
    (read (bytes(word_add a (word 56),8 * 7)) (read memory s) + 2 EXP 448 *
     read (bytes(word_add a (word 112),8 * 7)) (read memory s))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `168 = 56 + 112`; READ_BYTES_COMBINE] THEN
    REWRITE_TAC[ARITH_RULE `112 = 56 + 56`; READ_BYTES_COMBINE] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC;
    MATCH_MP_TAC EDWARDS448_COMB4_FIELDS_ARITH THEN
    REWRITE_TAC[ARITH_RULE `448 = 8 * 8 * 7`; READ_BYTES_BOUND]]);;

(* The negation flag from a negation byte, as loaded by movzx *)

let EDWARDS448_COMB4_NEGW = prove
 (`!b. (word_zx (word(if b then 255 else 0):byte):int64 = word 0 <=> ~b)`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN CONV_TAC WORD_REDUCE_CONV);;

(* ========================================================================= *)
(* Part 6b. The comb steps of the routine calls and the final conversion.    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The comb steps of the routine calls.                                      *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_COMB4_ZPOW_IN = prove
 (`!a. group_zpow edwards448_group F_448 a IN group_carrier edwards448_group`,
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448]);;

let EDWARDS448_COMB4_OPTNEG_COMB = prove
 (`!u m i (negw:int64).
     (negw = word 0 <=> ~edwards448_comb4_neg u m i)
     ==> (if negw = word 0
          then group_zpow edwards448_group F_448
                 (edwards448_comb4_entry m (edwards448_comb4_idx u m i))
          else group_inv edwards448_group
                 (group_zpow edwards448_group F_448
                   (edwards448_comb4_entry m (edwards448_comb4_idx u m i)))) =
         group_zpow edwards448_group F_448 (edwards448_comb4_comb u m i)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[EDWARDS448_COMB4_COMB_GROUP] THEN
  BOOL_CASES_TAC `edwards448_comb4_neg u m i` THEN REWRITE_TAC[]);;

let EDWARDS448_COMB4_ADD_STEP = prove
 (`!u i m t1 x2 y2 k2 (negw:int64) t3.
     i < 15 /\ m < 3 /\
     edwards448_exprojective
      (group_zpow edwards448_group F_448 (edwards448_comb4_acc u i (m + 1))) t1 /\
     edwards448_niels
      (group_zpow edwards448_group F_448
        (edwards448_comb4_entry m (edwards448_comb4_idx u m i))) (x2,y2,k2) /\
     (negw = word 0 <=> ~edwards448_comb4_neg u m i) /\
     (!P Q. P IN group_carrier edwards448_group /\
            Q IN group_carrier edwards448_group /\
            edwards448_exprojective P t1 /\ edwards448_niels Q (x2,y2,k2)
            ==> edwards448_exprojective
                 (group_mul edwards448_group P
                   (if negw = word 0 then Q else group_inv edwards448_group Q))
                 t3)
     ==> edwards448_exprojective
          (group_zpow edwards448_group F_448 (edwards448_comb4_acc u i m)) t3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `m:num`] EDWARDS448_COMB4_ACC_STEP_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP EDWARDS448_COMB4_OPTNEG_COMB) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[EDWARDS448_COMB4_ZPOW_IN]);;

let EDWARDS448_COMB4_ADD7_STEP = prove
 (`!u i t1 x2 y2 k2 (negw:int64) t3.
     i < 15 /\
     edwards448_exprojective
      (group_zpow edwards448_group F_448 (edwards448_comb4_acc u i 1)) t1 /\
     edwards448_niels
      (group_zpow edwards448_group F_448
        (edwards448_comb4_entry 0 (edwards448_comb4_idx u 0 i))) (x2,y2,k2) /\
     (negw = word 0 <=> ~edwards448_comb4_neg u 0 i) /\
     (!P Q. P IN group_carrier edwards448_group /\
            Q IN group_carrier edwards448_group /\
            edwards448_exprojective P t1 /\ edwards448_niels Q (x2,y2,k2)
            ==> edwards448_projective
                 (group_mul edwards448_group P
                   (if negw = word 0 then Q else group_inv edwards448_group Q))
                 t3)
     ==> edwards448_projective
          (group_zpow edwards448_group F_448 (edwards448_comb4_acc u i 0)) t3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `0`] EDWARDS448_COMB4_ACC_STEP_GROUP) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP EDWARDS448_COMB4_OPTNEG_COMB) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[EDWARDS448_COMB4_ZPOW_IN]);;

let EDWARDS448_COMB4_ADD_TOP = prove
 (`!u i t1 x2 y2 k2 (negw:int64) t3.
     i < 14 /\
     edwards448_exprojective
      (group_mul edwards448_group
        (group_zpow edwards448_group F_448 (edwards448_comb4_acc u (i + 1) 0))
        (group_zpow edwards448_group F_448 (edwards448_comb4_acc u (i + 1) 0)))
      t1 /\
     edwards448_niels
      (group_zpow edwards448_group F_448
        (edwards448_comb4_entry 3 (edwards448_comb4_idx u 3 i))) (x2,y2,k2) /\
     (negw = word 0 <=> ~edwards448_comb4_neg u 3 i) /\
     (!P Q. P IN group_carrier edwards448_group /\
            Q IN group_carrier edwards448_group /\
            edwards448_exprojective P t1 /\ edwards448_niels Q (x2,y2,k2)
            ==> edwards448_exprojective
                 (group_mul edwards448_group P
                   (if negw = word 0 then Q else group_inv edwards448_group Q))
                 t3)
     ==> edwards448_exprojective
          (group_zpow edwards448_group F_448 (edwards448_comb4_acc u i 3)) t3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`] EDWARDS448_COMB4_ACC_DOUBLE_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP EDWARDS448_COMB4_OPTNEG_COMB) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[EDWARDS448_COMB4_ZPOW_IN] THEN
  MATCH_MP_TAC GROUP_MUL THEN REWRITE_TAC[EDWARDS448_COMB4_ZPOW_IN]);;

let EDWARDS448_COMB4_DBL_STEP = prove
 (`!a t1 t3.
     edwards448_projective (group_zpow edwards448_group F_448 a) t1 /\
     (!P. P IN group_carrier edwards448_group /\ edwards448_projective P t1
          ==> edwards448_exprojective (group_mul edwards448_group P P) t3)
     ==> edwards448_exprojective
          (group_mul edwards448_group (group_zpow edwards448_group F_448 a)
                                      (group_zpow edwards448_group F_448 a))
          t3`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[EDWARDS448_COMB4_ZPOW_IN]);;

let EDWARDS448_COMB4_FIRST_STEP = prove
 (`!u x y k (negw:int64) X W.
     edwards448_niels
      (group_zpow edwards448_group F_448
        (edwards448_comb4_entry 3 (edwards448_comb4_idx u 3 14))) (x,y,k) /\
     (negw = word 0 <=> ~edwards448_comb4_neg u 3 14) /\
     (x < p_448 ==> X = if ~(negw = word 0) then (p_448 - x) MOD p_448 else x) /\
     W = (X * y) MOD p_448
     ==> edwards448_exprojective
          (group_zpow edwards448_group F_448 (edwards448_comb4_acc u 14 3))
          (X,y,1,W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[EDWARDS448_COMB4_ACC_FIRST] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP EDWARDS448_COMB4_OPTNEG_COMB) THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `W:num`)) THEN
  MATCH_MP_TAC EDWARDS448_CB_NIELS_EXPROJECTIVE THEN
  EXISTS_TAC `if (negw:int64) = word 0 then k else (p_448 - k) MOD p_448` THEN
  MATCH_MP_TAC EDWARDS448_COMB4_NIELS_OPTNEG THEN
  MAP_EVERY EXISTS_TAC [`x:num`; `k:num`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

(* The final conversions from a projective representation *)

let EDWARDS448_COMB4_AFFINE = prove
 (`!P X Y Z.
     edwards448_projective P (X,Y,Z)
     ==> paired (modular_encode (448,p_448)) P =
         ((X * (if p_448 divides Z then 0 else inverse_mod p_448 Z)) MOD p_448,
          (Y * (if p_448 divides Z then 0 else inverse_mod p_448 Z)) MOD p_448)`,
  REWRITE_TAC[FORALL_PAIR_THM; edwards448_projective; projective] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`; `X:num`; `Y:num`; `Z:num`] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INT_OF_NUM_EQ; INT_OF_NUM_LT;
              INT_POS; EDWARDS448_CB_P448_NZ] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check
   (fun th -> is_eq(concl th) && is_var(rhs(concl th))))) THEN
  ASM_SIMP_TAC[ring_div; EDWARDS448_CB_INVMOD] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; paired; modular_encode] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM; NUM_OF_INT_OF_NUM;
              MOD_MOD_REFL]);;

(* ========================================================================= *)
(* Part 7. The main code. The main code runs with RSP = stackpointer + 520   *)
(* (the routines use the 520 bytes below) and its frame (offsets from the    *)
(* main RSP): the accumulator at 0 (X, Y, Z, T), ZI at 224, res at 280, the  *)
(* index bytes of block m at 288 + 16 * m, its negation bytes at 352 + 16 m, *)
(* the pass buffer at 416 and the entries of block m at 928 + 2688 * m.      *)
(* The proof is a chain of segments between the mid states below, each a   *)
(* lemma: the scalar preparation and the digits, the lookups, the first     *)
(* entry, the 73 routine calls of the rounds and the final conversion.       *)
(* ========================================================================= *)

let e448c_num = mk_small_numeral;;

let e448c_clamp_tm = `2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4)`;;

(* Reads of the frame: the accumulator words and the bytes. *)

let e448c_rd k = subst [e448c_num k,`k:num`]
  `read (memory :> bytes(word_add stackpointer (word k),8 * 7)) s`;;

let e448c_tuple l = end_itlist (curry mk_pair) l;;

(* The facts every mid state after the lookups has. *)

let e448c_common tmc =
  [`read RSP s = word_add stackpointer (word 520)`;
   `read (memory :> bytes64 (word_add stackpointer (word 800))) s = res`] @
  map (fun m -> subst [e448c_num (1448 + 2688 * m),`k:num`; e448c_num m,`m:num`]
    `read (memory :> bytes(word_add stackpointer (word k),2688)) s =
     edwards448_comb4_blk u m`) (0--3) @
  map (fun m -> subst [e448c_num (872 + 16 * m),`k:num`; e448c_num m,`m:num`]
    `read (memory :> bytes(word_add stackpointer (word k),16)) s =
     edwards448_comb4_bseq (\j. if edwards448_comb4_neg u m j then 255 else 0) 16`)
   (0--3);;

(* The accumulator facts: an extended or a projective representation of a  *)
(* point P (a term). *)

let e448c_ex p =
  list_mk_comb(`edwards448_exprojective`,
               [p; e448c_tuple (map e448c_rd [520;576;632;688])]);;

let e448c_pr p =
  list_mk_comb(`edwards448_projective`,
               [p; e448c_tuple (map e448c_rd [520;576;632])]);;

let e448c_zpow a = mk_comb(`group_zpow edwards448_group F_448`,a);;

let e448c_acc i m =
  e448c_zpow (list_mk_comb(`edwards448_comb4_acc`,
                           [`u:num`; e448c_num i; e448c_num m]));;

let e448c_dblpt i =
  let a = e448c_acc (i + 1) 0 in
  list_mk_comb(`group_mul edwards448_group`,[a; a]);;

(* A mid state at offset off of the main code, with the common facts and   *)
(* the given extra facts. *)

let e448c_loaded tmc =
  subst [tmc,`tmc:num->num->byte list`]
   `bytes_loaded s (word pc) ((tmc:num->num->byte list) pc (tables:num))`;;

let e448c_mid tmc off facts =
  mk_abs(`s:x86state`,
    list_mk_conj(e448c_loaded tmc ::
                 subst [e448c_num off,`off:num`] `read RIP s = word(pc + off)` ::
                 e448c_common tmc @ facts));;

(* The frame of the segments: the frame of the main theorem with RSP. *)

(* The size of the output (112 for edwards448, 56 for x448), set by the     *)
(* proof file before its goals are built. *)

let e448c_ressize = ref 112;;

let e448c_frame () =
  subst [mk_small_numeral (!e448c_ressize),`rs:num`]
 `MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
  MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
             ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
  MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events] ,,
  MAYCHANGE [RBX; RBP; R12; R13; R14; R15] ,,
  MAYCHANGE [memory :> bytes(res:int64,rs);
             memory :> bytes(stackpointer:int64,12208)] ,,
  MAYCHANGE [RSP]`;;

let e448c_hyps len =
  subst [e448c_num len,`len:num`; mk_small_numeral (!e448c_ressize),`rs:num`]
   `nonoverlapping (stackpointer:int64,12208) (word pc,len) /\
    nonoverlapping (stackpointer:int64,12208) (word tables,86336) /\
    nonoverlapping (stackpointer:int64,12208) (res:int64,rs) /\
    nonoverlapping (res:int64,rs) (word pc,len)`;;

let e448c_seg_goal tmc len pre post =
  list_mk_forall([`res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
                  `u:num`],
   mk_imp(e448c_hyps len,
          list_mk_comb(`ensures x86`,[pre; post; e448c_frame()])));;

let EDWARDS448_COMB4_SEG_INTRO_TAC =
  MAP_EVERY X_GEN_TAC [`res:int64`; `tables:num`; `pc:num`;
                       `stackpointer:int64`; `u:num`] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0";;

(* ------------------------------------------------------------------------- *)
(* Facts about the frame used by the segments.                               *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_COMB4_VEC_BSEQ = prove
 (`!(a:int64) f s.
     read (memory :> bytes128 a) s = edwards448_comb4_vec f
     ==> read (memory :> bytes(a,16)) s = edwards448_comb4_bseq f 16`,
  REWRITE_TAC[EDWARDS448_COMB4_READ_BYTES128; edwards448_comb4_vec] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `val:int128->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_128] THEN
  MP_TAC(SPECL [`f:num->num`; `16`] EDWARDS448_COMB4_BSEQ_BOUND) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`a:int64`; `16`; `read memory s`] READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[MOD_LT]);;

let EDWARDS448_COMB4_IDXVEC_BOUND = prove
 (`!u m. !c. c < 16
             ==> val(word_subword
                      (edwards448_comb4_vec (\j. edwards448_comb4_idx u m j))
                      (8 * c,8):byte) < 128`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EDWARDS448_COMB4_VEC_SUBWORD] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `c:num`] EDWARDS448_COMB4_IDX_BOUND) THEN
  ARITH_TAC);;

(* The 16 lanes of a pass, as the pass routine leaves them, form the block  *)
(* of looked-up entries. *)

let EDWARDS448_COMB4_BLK_LANES = prove
 (`!(out:int64) u m s.
     m < 4 /\
     (!c. c < 16
          ==> read (memory :> bytes(word_add out (word(168 * c)),168)) s =
              edwards448_comb4_lane
               (num_of_bytelist
                 (edwards448_comb4_planes
                   (SUB_LIST(128 * m,128) edwards448_comb4_tab)))
               (val(word_subword
                     (edwards448_comb4_vec (\j. edwards448_comb4_idx u m j))
                     (8 * c,8):byte)))
     ==> read (memory :> bytes(out,2688)) s = edwards448_comb4_blk u m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. c < 16
        ==> read (memory :> bytes(word_add out (word(168 * c)),168)) s =
            edwards448_comb4_sel u m c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[EDWARDS448_COMB4_VEC_SUBWORD] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
    MP_TAC(SPECL [`u:num`; `m:num`; `c:num`] EDWARDS448_COMB4_IDX_BOUND) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `edwards448_comb4_idx u m c MOD 2 EXP 8 =
                  edwards448_comb4_idx u m c` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ASM_SIMP_TAC[EDWARDS448_COMB4_LANE_SEL]];
    ALL_TAC] THEN
  REWRITE_TAC[edwards448_comb4_blk; ARITH_RULE `2688 = 168 * 16`] THEN
  SUBGOAL_THEN
   `!n. n <= 16
        ==> read (memory :> bytes(out,168 * n)) s =
            edwards448_comb4_eseq (edwards448_comb4_sel u m) n`
  (fun th -> SIMP_TAC[th; LE_REFL]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[MULT_CLAUSES; edwards448_comb4_eseq; READ_COMPONENT_COMPOSE;
                READ_BYTES_TRIVIAL];
    DISCH_TAC THEN REWRITE_TAC[ADD1] THEN
    MATCH_MP_TAC EDWARDS448_COMB4_ESEQ_STEP THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

(* An entry of a block, with its fields and its point, and the negation    *)
(* byte of the round, as facts of a state. *)

let EDWARDS448_COMB4_ENTRY_READ = prove
 (`!(a:int64) u m i s.
     read (memory :> bytes(a,2688)) s = edwards448_comb4_blk u m /\
     m < 4 /\ i < 16
     ==> read (memory :> bytes(word_add a (word(168 * i)),8 * 7)) s =
         edwards448_comb4_tx (edwards448_comb4_sel u m i) /\
         read (memory :> bytes(word_add (word_add a (word(168 * i))) (word 56),
                               8 * 7)) s =
         edwards448_comb4_ty (edwards448_comb4_sel u m i) /\
         read (memory :> bytes(word_add (word_add a (word(168 * i))) (word 112),
                               8 * 7)) s =
         edwards448_comb4_tk (edwards448_comb4_sel u m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[edwards448_comb4_blk;
                              ARITH_RULE `2688 = 168 * 16`]) THEN
  MATCH_MP_TAC EDWARDS448_COMB4_ENTRY_FIELDS THEN
  MATCH_MP_TAC EDWARDS448_COMB4_ESEQ_READ THEN
  EXISTS_TAC `16` THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[EDWARDS448_COMB4_SEL_LT]);;

(* ------------------------------------------------------------------------- *)
(* The call tactics of the main code: the routines blob at offset roff of    *)
(* the main code (madd8 at 0, madd7 at 1600, dbl at 3200, pass at 4352 of   *)
(* the blob), and the local mul, sqr and inv at their offsets.               *)
(* ------------------------------------------------------------------------- *)

type e448c_calls =
  {cl_madd8 : int -> tactic; cl_madd7 : int -> tactic; cl_dbl : int -> tactic;
   cl_pass : int -> tactic; cl_mul : int -> tactic; cl_sqr : int -> tactic;
   cl_inv : int -> tactic};;

let e448c_mk_calls tmcth execth blob roff (madd8,madd7,dbl,pass)
                   (muloff,multmc,multh) (sqroff,sqrtmc,sqrth)
                   (invoff,invtmc,invth) =
  let tmc' = SPECL [`pc:num`; `tables:num`] tmcth in
  let pcr = mk_binop `(+):num->num->num` `pc:num` (e448c_num roff) in
  let ret = [`read RSP s`; `read (memory :> bytes64(read RSP s)) s`] in
  let rsim th args = X86_SUBROUTINE_SIM_TAC (tmc',execth,roff,blob,th)
                       (args @ [pcr] @ ret) in
  let rd k = subst [e448c_num k,`k:num`]
   `read(memory :> bytes(word_add (read RSP s) (word k),8 * 7)) s` in
  let maddargs = map rd [8;64;120;176] @
   [`read(memory :> bytes(read RBP s,8 * 7)) s`;
    `read(memory :> bytes(word_add (read RBP s) (word 56),8 * 7)) s`;
    `read(memory :> bytes(word_add (read RBP s) (word 112),8 * 7)) s`;
    `read RBP s`; `read RBX s`] in
  let passargs =
   [`read RSI s`; `read(memory :> bytes(read RSI s,21504)) s`;
    `read RDX s`; `read(memory :> bytes128(read RDX s)) s`;
    `read RDI s`; `read RAX s`] in
  let lsim (off,subtmc,th) args =
    X86_SUBROUTINE_SIM_TAC (tmc',execth,off,subtmc,th)
     (args @ [mk_binop `(+):num->num->num` `pc:num` (e448c_num off)] @ ret) in
  {cl_madd8 = rsim madd8 maddargs;
   cl_madd7 = rsim madd7 maddargs;
   cl_dbl = rsim dbl (map rd [8;64;120]);
   cl_pass = rsim pass passargs;
   cl_mul = lsim (muloff,multmc,multh)
     [`read RDI s`; `read RSI s`; `read RDX s`;
      `read(memory :> bytes(read RSI s,8 * 7)) s`;
      `read(memory :> bytes(read RDX s,8 * 7)) s`];
   cl_sqr = lsim (sqroff,sqrtmc,sqrth)
     [`read RDI s`; `read RSI s`; `read(memory :> bytes(read RSI s,8 * 7)) s`];
   cl_inv = lsim (invoff,invtmc,invth)
     [`read RDI s`; `read RSI s`; `read(memory :> bytes(read RSI s,8 * 7)) s`]};;

(* ------------------------------------------------------------------------- *)
(* The state after the digits (offset 759 in the edwards448 code): the       *)
(* index and negation vectors of the four blocks, and the table data.        *)
(* ------------------------------------------------------------------------- *)

let e448c_digits_facts datadef =
  [subst [lhs(concl datadef),`d:byte list`]
    `read (memory :> bytes(word tables,86336)) s = num_of_bytelist d`] @
  map (fun m -> subst [e448c_num (808 + 16 * m),`k:num`; e448c_num m,`m:num`]
    `read (memory :> bytes128 (word_add stackpointer (word k))) s =
     edwards448_comb4_vec (\j. edwards448_comb4_idx u m j)`) (0--3) @
  map (fun m -> subst [e448c_num (872 + 16 * m),`k:num`; e448c_num m,`m:num`]
    `read (memory :> bytes128 (word_add stackpointer (word k))) s =
     edwards448_comb4_vec (\j. if edwards448_comb4_neg u m j then 255 else 0)`)
   (0--3);;

let e448c_digits_mid tmc datadef off =
  mk_abs(`s:x86state`,
    list_mk_conj([e448c_loaded tmc;
                  subst [e448c_num off,`off:num`] `read RIP s = word(pc + off)`;
                  `read RSP s = word_add stackpointer (word 520)`;
                  `read (memory :> bytes64 (word_add stackpointer (word 800))) s =
                   res`] @
                 e448c_digits_facts datadef));;

(* The recoding and the digits, inline in the main proof (goal from the     *)
(* main precondition to the state above with u the recoded scalar), from    *)
(* the lemmas recth (E448C_RECODE) and loopth (E448C_DIGLOOP) and the bound  *)
(* of the scalar kt (n, or the clamped n for x448) given by kbound.          *)

let EDWARDS448_COMB4_INIT_A_TAC execth recth loopth kt kbound =
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS]
          (SPECL [`res:int64`; `scalar:int64`; `n:num`; `pc:num`; `tables:num`;
                  `stackpointer:int64`] recth)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[fst execth] THEN CONJ_TAC THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  X86_BIGSTEP_TAC execth "s1" THEN
  MP_TAC(REWRITE_RULE[SOME_FLAGS]
          (SPECL [`pc:num`; `tables:num`; `stackpointer:int64`;
                  mk_comb(`edwards448_comb4_u`,kt)] loopth)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC EDWARDS448_COMB4_U_BOUND THEN kbound;
      REWRITE_TAC[fst execth] THEN NONOVERLAPPING_TAC];
    ALL_TAC] THEN
  X86_BIGSTEP_TAC execth "s2" THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* The lookups (offset 759 to 905 in the edwards448 code): the table reads,  *)
(* the RIP-relative table address, then 4 x (4 lea, the pass call), each     *)
(* pass leaving the block of its entries; vzeroupper. *)

let EDWARDS448_COMB4_INIT_B_TAC execth calls readsth =
  EDWARDS448_COMB4_SEG_INTRO_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP readsth) THEN
  X86_STEPS_TAC execth (1--1) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     lhand(concl th) = `read R15 s1`)) THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY (fun m ->
    let k = 7 + 6 * m in
    let sk = mk_var("s"^string_of_int k,`:x86state`) in
    let blk = subst [e448c_num (1448 + 2688 * m),`a:num`; e448c_num m,`m:num`;
                     sk,`s:x86state`]
     `read (memory :> bytes(word_add stackpointer (word a),2688)) s =
      edwards448_comb4_blk u m` in
    X86_STEPS_TAC execth ((k-5)--(k-1)) THEN
    ASSUME_TAC(SPECL [`u:num`; e448c_num m] EDWARDS448_COMB4_IDXVEC_BOUND) THEN
    calls.cl_pass k THEN
    SUBGOAL_THEN blk ASSUME_TAC THENL
     [MATCH_MP_TAC EDWARDS448_COMB4_BLK_LANES THEN
      CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      REWRITE_TAC[WORD_ADD_0] THEN ASM_REWRITE_TAC[];
      ALL_TAC]) (0--3) THEN
  X86_STEPS_TAC execth (26--26) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC EDWARDS448_COMB4_VEC_BSEQ THEN
  FIRST_ASSUM ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* The recoding (offset 17 to 192 in the edwards448 code): the scalar k in  *)
(* r8..r14 and u = 2^479 + (k + e * n_448) DIV 2 in r8..r15.                 *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_COMB4_RECODE_WORD = prove
 (`!V w. w <= 6
         ==> word((2 EXP 479 + V DIV 2) DIV 2 EXP (64 * w)):int64 =
             word(V DIV 2 EXP (64 * w + 1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP 479 = (2 EXP 64 * 2 EXP (415 - 64 * w)) * 2 EXP (64 * w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[DIV_DIV; GSYM(CONJUNCT2 EXP); ADD1] THEN
  REWRITE_TAC[WORD_EQ; DIMINDEX_64; CONG; GSYM MULT_ASSOC] THEN
  REWRITE_TAC[ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD] THEN
  REWRITE_TAC[ARITH_RULE `1 + 64 * w = 64 * w + 1`]);;

let EDWARDS448_COMB4_RECODE_TOP = prove
 (`!V. V < 2 EXP 449
       ==> word((2 EXP 479 + V DIV 2) DIV 2 EXP 448):int64 = word 2147483648`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP 479 = 2 EXP 31 * 2 EXP 448` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
  SUBGOAL_THEN `V DIV 2 DIV 2 EXP 448 = 0` SUBST1_TAC THENL
   [REWRITE_TAC[DIV_DIV; DIV_EQ_0; MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
    UNDISCH_TAC `V < 2 EXP 449` THEN ARITH_TAC;
    CONV_TAC NUM_REDUCE_CONV]);;

let EDWARDS448_COMB4_E_BIGNUM = prove
 (`!h t. edwards448_comb4_e (bignum_of_wordlist (CONS h t)) =
         if bit 0 h then 0 else 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards448_comb4_e; bignum_of_wordlist; BIT_LSB] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 * 2 EXP 63`; GSYM MULT_ASSOC] THEN
  REWRITE_TAC[ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD] THEN
  REWRITE_TAC[GSYM NOT_EVEN; EVEN_MOD] THEN
  MP_TAC(SPECL [`val(h:int64)`; `2`] MOD_LT_EQ) THEN
  ARITH_TAC);;

let EDWARDS448_COMB4_WORD_HEAD = prove
 (`!h t. word(bignum_of_wordlist (CONS h t)):int64 = h`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64; BIGNUM_OF_WORDLIST_MOD; WORD_VAL]);;

(* The recoding segment of the code tmc from off0 to off1 (the digits), for  *)
(* the recoded scalar kt (k, or the clamped k for x448). *)

let edwards448_comb4_recode_goal tmc (off0,off1) kt =
  let regs = list_mk_conj(map (fun w ->
    subst [mk_const("R"^string_of_int (8 + w),[]),`R:(x86state,int64)component`;
           mk_small_numeral (64 * w),`e:num`; kt,`kt:num`]
     `read (R:(x86state,int64)component) s = word(edwards448_comb4_u kt DIV 2 EXP e)`)
   (0--7)) in
  let tm =
   `!res scalar k pc tables stackpointer.
     nonoverlapping (word pc,LENGTH((tmc:num->num->byte list) pc tables))
                    (word_add stackpointer (word 800),8) /\
     nonoverlapping (scalar,56) (word_add stackpointer (word 800),8)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) (tmc pc tables) /\
           read RIP s = word(pc + off0) /\
           read RSP s = word_add stackpointer (word 520) /\
           C_ARGUMENTS [res; scalar] s /\
           bignum_from_memory (scalar,7) s = k)
      (\s. read RIP s = word(pc + off1) /\
           read RSP s = word_add stackpointer (word 520) /\
           read (memory :> bytes64 (word_add stackpointer (word 800))) s = res /\
           regs s)
      (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; RSI; RDI;
                  R8; R9; R10; R11; R12; R13; R14; R15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes64 (word_add stackpointer (word 800))])` in
  let vs,bod = strip_forall tm in
  let bod' = subst [tmc,`tmc:num->num->byte list`; mk_small_numeral off0,`off0:num`;
                    mk_small_numeral off1,`off1:num`;
                    mk_abs(`s:x86state`,regs),`regs:x86state->bool`] bod in
  list_mk_forall(vs,rhs(concl(TOP_DEPTH_CONV BETA_CONV bod')));;

let EDWARDS448_COMB4_RECODE_TAC execth =
  REWRITE_TAC[fst execth] THEN
  MAP_EVERY X_GEN_TAC [`res:int64`; `scalar:int64`; `k:num`; `pc:num`; `tables:num`;
                       `stackpointer:int64`] THEN
  STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "k_" `read (memory :> bytes (scalar,8 * 7)) s0` THEN
  X86_ACCSTEPS_TAC execth (24--30) (1--39) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    let l,r = dest_eq(concl th) in
    if l <> `read RCX s39` then failwith "" else
    MP_TAC(BITBLAST_RULE(mk_eq(r,
     `if bit 0 (k_0:int64) then word 0 else word 18446744073709551615:int64`)))) THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s24; sum_s25; sum_s26; sum_s27; sum_s28; sum_s29;
                        sum_s30; word(bitval carry_s30)] =
    k + edwards448_comb4_e k * n_448`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `bit 0 (k_0:int64)` THEN
    (POP_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_RED_CONV)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; VAL_WORD; DIMINDEX_64]) THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    EXPAND_TAC "k" THEN REWRITE_TAC[EDWARDS448_COMB4_E_BIGNUM] THEN
    POP_ASSUM(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`512`; `&0:real`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; VAL_WORD_BITVAL] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0];
      REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
      MP_TAC(ISPECL [`[k_0; k_1; k_2; k_3; k_4; k_5; k_6]:int64 list`; `7`]
             BIGNUM_OF_WORDLIST_BOUND) THEN
      REWRITE_TAC[LENGTH; n_448] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; VAL_WORD_BITVAL;
                  n_448] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC]);
    ALL_TAC] THEN
  ABBREV_TAC
   `V = bignum_of_wordlist [sum_s24; sum_s25; sum_s26; sum_s27; sum_s28; sum_s29;
                            sum_s30; word(bitval carry_s30)]` THEN
  SUBGOAL_THEN `V < 2 EXP 449` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "k" THEN
    MP_TAC(ISPECL [`[k_0; k_1; k_2; k_3; k_4; k_5; k_6]:int64 list`; `7`]
         BIGNUM_OF_WORDLIST_BOUND) THEN
    REWRITE_TAC[EDWARDS448_COMB4_E_BIGNUM; LENGTH] THEN
    COND_CASES_TAC THEN REWRITE_TAC[n_448] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[edwards448_comb4_u] THEN
  REWRITE_TAC[GSYM(ASSUME `V = k + edwards448_comb4_e k * n_448`)] THEN
  REWRITE_TAC(map (fun w -> CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV THENC
                                     ONCE_DEPTH_CONV NUM_ADD_CONV)
                    (MP (SPECL [`V:num`; mk_small_numeral w] EDWARDS448_COMB4_RECODE_WORD)
                        (EQT_ELIM(NUM_LE_CONV(mk_binop `(<=):num->num->bool`
                              (mk_small_numeral w) `6`))))) (0--6)) THEN
  REWRITE_TAC[MATCH_MP EDWARDS448_COMB4_RECODE_TOP (ASSUME `V < 2 EXP 449`)] THEN
  MAP_EVERY (fun (w,s) ->
    SUBGOAL_THEN (mk_eq(s, subst [mk_small_numeral (64 * w),`e:num`]
                                 `word(V DIV 2 EXP e):int64`)) SUBST1_TAC THENL
     [EXPAND_TAC "V" THEN CONV_TAC(RAND_CONV(RAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
      REWRITE_TAC[EDWARDS448_COMB4_WORD_HEAD; WORD_VAL];
      ALL_TAC])
   (zip (0--7) [`sum_s24:int64`; `sum_s25:int64`; `sum_s26:int64`; `sum_s27:int64`;
                `sum_s28:int64`; `sum_s29:int64`; `sum_s30:int64`;
                `word(bitval carry_s30):int64`]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC EDWARDS448_COMB4_SHRD THEN ARITH_TAC;;

(* The x448 recoding: the scalar clamped (and r8,-4; bts r14,63) first, so   *)
(* the recoded scalar is that of the clamped k (EDWARDS448_CB_CLAMP), which  *)
(* is even: e = 1 and n_448 is always added.                                 *)

let EDWARDS448_COMB4_RECODE_X448_TAC execth =
  let kws = `[word_and k_0 (word 18446744073709551612); k_1; k_2; k_3; k_4; k_5;
              word_or k_6 (word 9223372036854775808)]:int64 list` in
  let kc = mk_comb(`bignum_of_wordlist`,kws) in
  REWRITE_TAC[fst execth] THEN
  MAP_EVERY X_GEN_TAC [`res:int64`; `scalar:int64`; `k:num`; `pc:num`; `tables:num`;
                       `stackpointer:int64`] THEN
  STRIP_TAC THEN REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "k_" `read (memory :> bytes (scalar,8 * 7)) s0` THEN
  X86_ACCSTEPS_TAC execth (26--32) (1--41) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    let l,r = dest_eq(concl th) in
    if l <> `read RCX s41` then failwith "" else
    MP_TAC(BITBLAST_RULE(mk_eq(r,`word 18446744073709551615:int64`)))) THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV WORD_RED_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; VAL_WORD; DIMINDEX_64]) THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
  SUBGOAL_THEN (mk_eq(`2 EXP 447 + (k MOD 2 EXP 447 - k MOD 4)`,kc))
  SUBST1_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[EDWARDS448_CB_CLAMP]; ALL_TAC] THEN
  REWRITE_TAC[edwards448_comb4_u] THEN
  SUBGOAL_THEN (mk_eq(mk_comb(`edwards448_comb4_e`,kc),`1`)) SUBST1_TAC THENL
   [REWRITE_TAC[EDWARDS448_COMB4_E_BIGNUM] THEN
    SUBGOAL_THEN `~bit 0 (word_and k_0 (word 18446744073709551612):int64)`
     (fun th -> REWRITE_TAC[th]) THEN BITBLAST_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(`bignum_of_wordlist [sum_s26; sum_s27; sum_s28; sum_s29; sum_s30; sum_s31;
                               sum_s32; word(bitval carry_s32)]`,
          mk_binop `(+):num->num->num` kc `1 * n_448`))
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`512`; `&0:real`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_POS];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; VAL_WORD_BITVAL] THEN
      BOUNDER_TAC[];
      REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0];
      REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
      MP_TAC(ISPECL [kws; `7`] BIGNUM_OF_WORDLIST_BOUND) THEN
      REWRITE_TAC[LENGTH; n_448] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED];
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; VAL_WORD_BITVAL;
                  n_448] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    ALL_TAC] THEN
  ABBREV_TAC
   `V = bignum_of_wordlist [sum_s26; sum_s27; sum_s28; sum_s29; sum_s30; sum_s31;
                            sum_s32; word(bitval carry_s32)]` THEN
  SUBGOAL_THEN `V < 2 EXP 449` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [kws; `7`] BIGNUM_OF_WORDLIST_BOUND) THEN
    REWRITE_TAC[LENGTH; n_448] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `V:num`
                          then REWRITE_TAC[GSYM th] else failwith "") THEN
  REWRITE_TAC(map (fun w -> CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV THENC
                                     ONCE_DEPTH_CONV NUM_ADD_CONV)
                    (MP (SPECL [`V:num`; mk_small_numeral w] EDWARDS448_COMB4_RECODE_WORD)
                        (EQT_ELIM(NUM_LE_CONV(mk_binop `(<=):num->num->bool`
                              (mk_small_numeral w) `6`))))) (0--6)) THEN
  REWRITE_TAC[MATCH_MP EDWARDS448_COMB4_RECODE_TOP (ASSUME `V < 2 EXP 449`)] THEN
  MAP_EVERY (fun (w,s) ->
    SUBGOAL_THEN (mk_eq(s, subst [mk_small_numeral (64 * w),`e:num`]
                                 `word(V DIV 2 EXP e):int64`)) SUBST1_TAC THENL
     [EXPAND_TAC "V" THEN CONV_TAC(RAND_CONV(RAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
      REWRITE_TAC[EDWARDS448_COMB4_WORD_HEAD; WORD_VAL];
      ALL_TAC])
   (zip (0--7) [`sum_s26:int64`; `sum_s27:int64`; `sum_s28:int64`; `sum_s29:int64`;
                `sum_s30:int64`; `sum_s31:int64`; `sum_s32:int64`;
                `word(bitval carry_s32):int64`]) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC EDWARDS448_COMB4_SHRD THEN ARITH_TAC;;

(* ========================================================================= *)
(* Part 7b. The segments of the rounds (need the points of the entries).     *)
(* ========================================================================= *)

(* The points of the looked-up entries (needs EDWARDS448_COMB4_TAB_NIELS). *)

let EDWARDS448_COMB4_SEL_NIELS = prove
 (`!u m i.
     m < 4
     ==> edwards448_niels
          (group_zpow edwards448_group F_448
            (edwards448_comb4_entry m (edwards448_comb4_idx u m i)))
          (edwards448_comb4_tx (edwards448_comb4_sel u m i),
           edwards448_comb4_ty (edwards448_comb4_sel u m i),
           edwards448_comb4_tk (edwards448_comb4_sel u m i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards448_comb4_sel] THEN
  MATCH_MP_TAC EDWARDS448_COMB4_TAB_NIELS THEN
  ASM_REWRITE_TAC[EDWARDS448_COMB4_IDX_BOUND]);;

(* The facts of the entry (m,i) and of its negation byte in state sv, with  *)
(* the block at stackpointer + 1448 + 2688 * m and the negation bytes at    *)
(* stackpointer + 872 + 16 * m: the three field reads of the entry, its     *)
(* point (EDWARDS448_COMB4_SEL_NIELS) and the negation byte read. *)

let EDWARDS448_COMB4_ENTRY_FACTS_TAC sv m i =
  let ka = 1448 + 2688 * m and kn = 872 + 16 * m in
  let blk = subst [e448c_num ka,`k:num`; e448c_num m,`m:num`; sv,`s:x86state`]
    `read (memory :> bytes(word_add stackpointer (word k),2688)) s =
     edwards448_comb4_blk u m`
  and ngt = subst [e448c_num kn,`k:num`; e448c_num m,`m:num`; sv,`s:x86state`]
    `read (memory :> bytes(word_add stackpointer (word k),16)) s =
     edwards448_comb4_bseq (\j. if edwards448_comb4_neg u m j then 255 else 0) 16` in
  let lt n k = EQT_ELIM(NUM_LT_CONV(mk_binop `(<):num->num->bool`
                                     (e448c_num n) (e448c_num k))) in
  let mulc = NUM_MULT_CONV(mk_binop `( * ):num->num->num` `168` (e448c_num i)) in
  let tidy = CONV_RULE(REPEATC(CHANGED_CONV
                (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) o
             REWRITE_RULE[mulc] in
  let ath = subst [e448c_num ka,`k:num`] `word_add stackpointer (word k):int64`
  and nath = subst [e448c_num kn,`k:num`] `word_add stackpointer (word k):int64` in
  let fth = mk_abs(`j:num`,subst [e448c_num m,`m:num`]
                     `if edwards448_comb4_neg u m j then 255 else 0`) in
  FIRST_ASSUM(fun bth ->
    if concl bth <> blk then failwith "" else
    STRIP_ASSUME_TAC(tidy(MP (SPECL [ath; `u:num`; e448c_num m; e448c_num i; sv]
                                    EDWARDS448_COMB4_ENTRY_READ)
                             (CONJ bth (CONJ (lt m 4) (lt i 16)))))) THEN
  FIRST_ASSUM(fun nth ->
    if concl nth <> ngt then failwith "" else
    ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                (BETA_RULE(MP (SPECL [nath; fth; `16`; e448c_num i; sv]
                                     EDWARDS448_COMB4_BSEQ_BYTE)
                              (CONJ nth (lt i 16)))))) THEN
  ASSUME_TAC(MP (SPECL [`u:num`; e448c_num m; e448c_num i]
                       EDWARDS448_COMB4_SEL_NIELS) (lt m 4));;

(* The negation flag: (negw = word 0 <=> ~neg u m i) for the value negw of  *)
(* RBX (or RSI) in state sv after the movzx of the negation byte. *)

let EDWARDS448_COMB4_NEGFLAG_TAC reg sv m i =
  let negt = list_mk_comb(`edwards448_comb4_neg`,[`u:num`; e448c_num m; e448c_num i]) in
  let rd = list_mk_comb(`read:(x86state,int64)component->x86state->int64`,[reg; sv]) in
  FIRST_ASSUM(fun th ->
    if not(is_eq(concl th)) || lhs(concl th) <> rd then failwith "" else
    let v = rhs(concl th) in
    let gl = mk_eq(mk_eq(v,`word 0:int64`),mk_neg negt) in
    ASSUME_TAC(prove(gl, ASM_CASES_TAC negt THEN ASM_REWRITE_TAC[] THEN
                         CONV_TAC WORD_REDUCE_CONV)));;

(* Abbreviations of accumulator reads in state sv. *)

let EDWARDS448_COMB4_ABBREV_ACC_TAC sv names =
  MAP_EVERY (fun (v,a) ->
    ABBREV_TAC(mk_eq(mk_var(v,`:num`),
      subst [e448c_num a,`a:num`; sv,`s:x86state`]
       `read (memory :> bytes(word_add stackpointer (word a),8 * 7)) s`)))
   (zip names (fst(chop_list (length names) [520;576;632;688])));;

(* ------------------------------------------------------------------------- *)
(* The mixed addition segments (21 bytes: lea rbp; movzx ebx; call) and the  *)
(* doubling segments (5 bytes: call).                                        *)
(* ------------------------------------------------------------------------- *)

(* The routine's postcondition fact (the implication over the points). *)

let e448c_is_post th =
  let c = concl th in is_forall c && is_imp(snd(strip_forall c));;

let EDWARDS448_COMB4_STEP_RULE th args =
  REWRITE_RULE[] (CONV_RULE(DEPTH_CONV NUM_RED_CONV) (SPECL args th));;

let EDWARDS448_COMB4_MADD_SEG_TAC execth calls i m =
  let kind = if m = 0 then 7 else 8 in
  let stepth =
    if m = 0 then EDWARDS448_COMB4_STEP_RULE EDWARDS448_COMB4_ADD7_STEP
                    [`u:num`; e448c_num i]
    else if m = 3 then EDWARDS448_COMB4_STEP_RULE EDWARDS448_COMB4_ADD_TOP
                    [`u:num`; e448c_num i]
    else EDWARDS448_COMB4_STEP_RULE EDWARDS448_COMB4_ADD_STEP
                    [`u:num`; e448c_num i; e448c_num m] in
  EDWARDS448_COMB4_SEG_INTRO_TAC THEN
  EDWARDS448_COMB4_ABBREV_ACC_TAC `s0:x86state` ["xa";"ya";"za";"wa"] THEN
  EDWARDS448_COMB4_ENTRY_FACTS_TAC `s0:x86state` m i THEN
  X86_STEPS_TAC execth (1--3) THEN
  (if kind = 8 then calls.cl_madd8 4 else calls.cl_madd7 4) THEN
  EDWARDS448_COMB4_NEGFLAG_TAC `RBX` `s4:x86state` m i THEN
  W(fun (asl,w) ->
    let ths = map snd asl in
    let post = find e448c_is_post ths in
    let acc = find (fun th -> can (term_match [] `edwards448_exprojective P (x,y,z,w)`)
                                  (concl th)) ths in
    let niels = find (fun th -> can (term_match [] `edwards448_niels P (x,y,k)`)
                                    (concl th)) ths in
    let neg = find (fun th -> can (term_match [] `(w:int64 = word 0) <=> ~b`)
                                  (concl th)) ths in
    ASSUME_TAC(MATCH_MP stepth (end_itlist CONJ [acc; niels; neg; post]))) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let EDWARDS448_COMB4_DBL_SEG_TAC execth calls i =
  let stepth = SPEC (list_mk_comb(`edwards448_comb4_acc`,
                       [`u:num`; e448c_num (i + 1); `0`])) EDWARDS448_COMB4_DBL_STEP in
  EDWARDS448_COMB4_SEG_INTRO_TAC THEN
  EDWARDS448_COMB4_ABBREV_ACC_TAC `s0:x86state` ["xa";"ya";"za"] THEN
  X86_STEPS_TAC execth (1--1) THEN
  calls.cl_dbl 2 THEN
  W(fun (asl,w) ->
    let ths = map snd asl in
    let post = find e448c_is_post ths in
    let acc = find (fun th -> can (term_match [] `edwards448_projective P (x,y,z)`)
                                  (concl th)) ths in
    ASSUME_TAC(MATCH_MP stepth (CONJ acc post))) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The first entry (offset off0, 905 in the edwards448 code): X = the        *)
(* optional negation of x of entry (3,14) (inline, 3 setup instructions and *)
(* the body at off0 + 20), Y = y (14 moves), Z = 1 (8 instructions) and      *)
(* T = X * Y (3 lea and the call of the local mul).                          *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_COMB4_START_SEG_TAC tmcth execth calls off0 =
  let tmc' = SPECL [`pc:num`; `tables:num`] tmcth in
  EDWARDS448_COMB4_SEG_INTRO_TAC THEN
  EDWARDS448_COMB4_ENTRY_FACTS_TAC `s0:x86state` 3 14 THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `read (memory :> bytes(word_add stackpointer (word 11920),8 * 7)) s0` THEN
  X86_STEPS_TAC execth (1--3) THEN
  EDWARDS448_COMB4_NEGFLAG_TAC `RSI` `s3:x86state` 3 14 THEN
  EDWARDS448_CB_INLINE_OPTNEG_TAC (tmc',execth) (off0 + 20) 4 THEN
  ABBREV_TAC `xo = read (memory :> bytes(word_add stackpointer (word 520),8 * 7)) s4` THEN
  X86_STEPS_TAC execth (5--26) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 576),8 * 7)) s26 =
    edwards448_comb4_ty (edwards448_comb4_sel u 3 14) /\
    read (memory :> bytes(word_add stackpointer (word 632),8 * 7)) s26 = 1`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[] THEN
    TRY(REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_REDUCE_CONV THEN
        CONV_TAC NUM_REDUCE_CONV THEN NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if can (term_match [] `bignum_of_wordlist l = edwards448_comb4_ty x`)
             (concl th) then ACCEPT_TAC th else NO_TAC);
    ALL_TAC] THEN
  X86_STEPS_TAC execth (27--30) THEN
  calls.cl_mul 31 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EDWARDS448_COMB4_FIRST_STEP THEN
  W(fun (asl,w) ->
    let neg = snd(find (fun (_,th) ->
      can (term_match [] `(w:int64 = word 0) <=> ~b`) (concl th)) asl) in
    MAP_EVERY EXISTS_TAC
     [`edwards448_comb4_tx (edwards448_comb4_sel u 3 14)`;
      `edwards448_comb4_tk (edwards448_comb4_sel u 3 14)`;
      lhand(lhand(concl neg))]) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The final conversion (offset off0, 2532 in the edwards448 code): ZI = the *)
(* inverse of Z, res = (X * ZI, Y * ZI).                                     *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_COMB4_FINAL_SEG_TAC execth calls x448final =
  let x448 = (x448final <> None) in
  MAP_EVERY X_GEN_TAC [`res:int64`; `tables:num`; `pc:num`;
                       `stackpointer:int64`; `u:num`; `n:num`] THEN
  STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_COMB4_ABBREV_ACC_TAC `s0:x86state` ["xa";"ya";"za"] THEN
  (if x448 then
     X86_STEPS_TAC execth (1--3) THEN calls.cl_inv 4 THEN
     X86_STEPS_TAC execth (5--8) THEN calls.cl_mul 9 THEN
     X86_STEPS_TAC execth (10--12) THEN calls.cl_sqr 13
   else
     X86_STEPS_TAC execth (1--3) THEN calls.cl_inv 4 THEN
     X86_STEPS_TAC execth (5--8) THEN calls.cl_mul 9 THEN
     X86_STEPS_TAC execth (10--14) THEN calls.cl_mul 15) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `u:num`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `edwards448_projective P (x,y,z)`) (concl th))) THEN
  (if x448 then
     MP_TAC(SPEC e448c_clamp_tm EDWARDS448_COMB4_FINAL_GROUP) THEN
     ANTS_TAC THENL
      [MP_TAC(SPECL [`n:num`; `2 EXP 447`] MOD_LT_EQ) THEN
       CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
       DISCH_THEN SUBST1_TAC] THEN
     DISCH_THEN(SUBST1_TAC o MATCH_MP (match x448final with Some th -> th
                                       | None -> failwith "x448")) THEN
     REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[]
   else
     ASM_SIMP_TAC[EDWARDS448_COMB4_FINAL_GROUP] THEN
     DISCH_THEN(SUBST1_TAC o MATCH_MP EDWARDS448_COMB4_AFFINE) THEN
     REWRITE_TAC[bignum_pair_from_memory] THEN
     CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
     REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Part 7c. The segment lemmas and the main theorem.                         *)
(* ========================================================================= *)

(* The segments of the rounds from offset off0 (the first call of round 14):  *)
(* (offset, `D i` or `M (i,m)`), the doubling 5 bytes, a mixed addition 21.  *)

type e448c_seg = E448c_dbl of int | E448c_madd of int * int;;

let e448c_round_segs off0 =
  [off0,E448c_madd(14,2); off0 + 21,E448c_madd(14,1); off0 + 42,E448c_madd(14,0)] @
  flat(map (fun i ->
    let b = off0 + 63 + 89 * (13 - i) in
    [b,E448c_dbl i; b + 5,E448c_madd(i,3); b + 26,E448c_madd(i,2);
     b + 47,E448c_madd(i,1); b + 68,E448c_madd(i,0)]) (rev(0--13)));;

let e448c_seg_pre seg =
  match seg with
    E448c_dbl i -> e448c_pr (e448c_acc (i + 1) 0)
  | E448c_madd(i,3) -> e448c_ex (e448c_dblpt i)
  | E448c_madd(i,m) -> e448c_ex (e448c_acc i (m + 1));;

let e448c_seg_post seg =
  match seg with
    E448c_dbl i -> e448c_ex (e448c_dblpt i)
  | E448c_madd(i,0) -> e448c_pr (e448c_acc i 0)
  | E448c_madd(i,m) -> e448c_ex (e448c_acc i m);;

let e448c_seg_len seg = match seg with E448c_dbl _ -> 5 | _ -> 21;;

let e448c_round_goal tmc len (off,seg) =
  e448c_seg_goal tmc len (e448c_mid tmc off [e448c_seg_pre seg])
                 (e448c_mid tmc (off + e448c_seg_len seg) [e448c_seg_post seg]);;

let e448c_start_goal tmc len off0 off1 =
  e448c_seg_goal tmc len (e448c_mid tmc off0 [])
                 (e448c_mid tmc off1 [e448c_ex (e448c_acc 14 3)]);;

let e448c_lookup_goal tmc len datadef off0 off1 offr =
  list_mk_forall([`res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`; `u:num`],
   mk_imp(mk_conj(subst [e448c_num offr,`r:num`]
                   `riprel32_within_bounds tables (pc + r)`, e448c_hyps len),
     list_mk_comb(`ensures x86`,
       [e448c_digits_mid tmc datadef off0; e448c_mid tmc off1 []; e448c_frame()])));;

(* The final segment: the edwards448 affine result for u the recoded n, or   *)
(* the x448 result for u the recoded clamped n.                              *)

let e448c_final_goal tmc len off0 off1 x448 =
  let res =
    if x448 then `bignum_from_memory(res,7) s = rfcx448(n,5)`
    else `bignum_pair_from_memory(res,7) s =
          paired (modular_encode (448,p_448)) (group_pow edwards448_group F_448 n)` in
  let uh = if x448 then mk_eq(`u:num`,mk_comb(`edwards448_comb4_u`,e448c_clamp_tm))
           else `n < 2 EXP 448 /\ u = edwards448_comb4_u n` in
  let post = mk_abs(`s:x86state`,
    list_mk_conj [subst [e448c_num off1,`k:num`] `read RIP s = word(pc + k)`; res;
                  `read RSP s = word_add stackpointer (word 520)`]) in
  list_mk_forall([`res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`; `u:num`;
                  `n:num`],
   mk_imp(mk_conj(uh,e448c_hyps len),
          list_mk_comb(`ensures x86`,
            [e448c_mid tmc off0 [e448c_pr (e448c_acc 0 0)]; post; e448c_frame()])));;

(* The chain of segment lemmas (offset, lemma) for the goal ensures x86 P Q C *)
(* from the first segment's state to the last's, with u := uterm. *)

let EDWARDS448_COMB4_CHAIN_TAC uterm segs =
  let args = [`res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`; uterm] in
  let inst th = SPECL args th in
  let rec chain l =
    match l with
      [] -> ALL_TAC
    | [(_,th)] -> MATCH_MP_TAC (inst th) THEN ASM_REWRITE_TAC[]
    | (_,th)::((off',_)::_ as rest) ->
        let q = rand(rator(rand(concl(inst th)))) in
        let v,bod = dest_abs q in
        let q' = mk_abs(v,rand(rand bod)) in
        ENSURES_SEQUENCE_TAC (mk_binop `(+):num->num->num` `pc:num` (e448c_num off'))
                             q' THEN
        CONJ_TAC THENL [MATCH_MP_TAC (inst th) THEN ASM_REWRITE_TAC[]; chain rest] in
  chain segs;;

(* ========================================================================= *)
(* Part 8. Constant-time and memory safety. The routines are simulated       *)
(* instruction by instruction from entry to return (the pass with its loops  *)
(* unrolled, since their counters are constants), the calls of the local     *)
(* field operations by their safety theorems; the main code likewise, with   *)
(* the digit loop by ENSURES_EVENTS_WHILE_UP2_TAC. No address and no branch  *)
(* depends on the scalar: the passes read every byte plane of the table and  *)
(* the index and negation bytes only enter vpshufb controls and masks.       *)
(* ========================================================================= *)

(* The mixed additions: the entry pointer is public, the negation flag not.  *)

let edwards448_comb4_madd_safe_goal mc off =
  edwards448_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
 `exists f_events.
    forall e ent neg pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 512),744))
         [(word pc,LENGTH (mc:byte list)); (ent,168)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RBP s = ent /\ read RBX s = (neg:int64) /\
               read events s = e)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events ent pc stackpointer returnaddress /\
                  memaccess_inbounds e2
                   [(word_sub stackpointer (word 512),744); (ent,168)]
                   [(word_sub stackpointer (word 512),512);
                    (word_add stackpointer (word 8),224)]))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(word_add stackpointer (word 8),224);
             memory :> bytes(word_sub stackpointer (word 512),512)])`);;

(* The pass, at offset off of the blob mc. *)

let edwards448_comb4_pass_safe_goal mc off =
  subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
 `exists f_events.
    forall e tab ctlp out cst pc stackpointer returnaddress.
     nonoverlapping (word pc,LENGTH (mc:byte list))
                    (word_add stackpointer (word 424),512) /\
     nonoverlapping (word pc,LENGTH (mc:byte list)) (out,2688) /\
     nonoverlapping (word_add stackpointer (word 424),512) (out,2688) /\
     nonoverlapping (cst,320) (word_add stackpointer (word 424),512) /\
     nonoverlapping (cst,320) (out,2688) /\
     nonoverlapping (tab,21504) (word_add stackpointer (word 424),512) /\
     nonoverlapping (tab,21504) (out,2688) /\
     nonoverlapping (stackpointer,8) (out,2688) /\
     nonoverlapping (ctlp,16) (word_add stackpointer (word 424),512)
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           read RSI s = tab /\ read RDX s = ctlp /\
           read RDI s = out /\ read RAX s = cst /\
           read events s = e)
      (\s. read RIP s = returnaddress /\
           read RSP s = word_add stackpointer (word 8) /\
           (exists e2.
              read events s = APPEND e2 e /\
              e2 = f_events tab ctlp out cst pc stackpointer returnaddress /\
              memaccess_inbounds e2
               [(tab,21504); (ctlp,16); (cst,320); (out,2688);
                (word_add stackpointer (word 424),512); (stackpointer,8)]
               [(out,2688); (word_add stackpointer (word 424),512)]))
      (MAYCHANGE [RSP; RIP; RCX; RSI; RDI; R9; R11] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8; ZMM9;
                  ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
       MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
       MAYCHANGE [memory :> bytes(word_add stackpointer (word 424),512)] ,,
       MAYCHANGE [memory :> bytes(out,2688)])`;;

(* Run instructions until RIP = stop, the calls (entry,tactic) simulated    *)
(* when RIP reaches their entries.                                           *)

let EDWARDS448_COMB4_SAFE_RUN_TAC exec calls stop =
  let ripof (asl,w) =
    let th = snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl) in
    rand(concl th) in
  let rec loop (asl,w) =
    let r = ripof (asl,w) in
    if r = stop then ALL_TAC (asl,w) else
    let n = edwards448_cb_state_num (asl,w) in
    let tac = match List.filter (fun (r',_) -> r' = r) calls with
        (_,t)::_ -> t (n+1)
      | [] -> X86_STEPS_TAC exec [n+1] in
    (tac THEN loop) (asl,w) in
  loop;;

(* A routine of the blob (mc,exec) with a frame below the return address,     *)
(* calling the local multiplication and squaring, as                         *)
(* EDWARDS448_CB_SAFE_ROUTINE_TAC but with the preserved registers given     *)
(* (the mixed additions read RBX and RBP).                                    *)

let EDWARDS448_COMB4_SAFE_ROUTINE_TAC (mc,exec) (muloff,multmc,multh)
                                      (sqroff,sqrtmc,sqrth) vars frame preserved =
  let allowed = vars @ [`pc:num`; `stackpointer:int64`;
                        `returnaddress:int64`] in
  let calls =
   [edwards448_cb_entry muloff,
    EDWARDS448_CB_SAFE_CALL_TAC (mc,exec) (muloff,multmc)
      [`read RDI s`; `read RSI s`; `read RDX s`] "H_MUL_SAFE" allowed;
    edwards448_cb_entry sqroff,
    EDWARDS448_CB_SAFE_CALL_TAC (mc,exec) (sqroff,sqrtmc)
      [`read RDI s`; `read RSI s`] "H_SQR_SAFE" allowed]
  and callees = [multh,"H_MUL_SAFE"; sqrth,"H_SQR_SAFE"] in
  let fv = mk_var("f_ev_body",
             itlist mk_fun_ty (map type_of allowed) `:(uarch_event)list`) in
  let body = list_mk_comb(fv, vars @
               [`pc:num`;
                subst [mk_small_numeral frame,`n:num`]
                 `word_sub stackpointer (word n):int64`;
                `returnaddress:int64`]) in
  MAP_EVERY (fun (th,nm) -> ASSUME_CALLEE_SAFETY_TAILED_TAC th nm) callees THEN
  CONCRETIZE_F_EVENTS_TAC (list_mk_abs(allowed,body)) THEN
  META_EXISTS_TAC THEN
  REPEAT(W(fun (asl,w) ->
    if name_of(fst(dest_forall w)) = "stackpointer" then NO_TAC
    else GEN_TAC)) THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   preserved THEN
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_SAFE_RUN_TAC exec calls `returnaddress:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* The pass: no frame, no calls. *)

let EDWARDS448_COMB4_SAFE_PASS_TAC (mc,exec) =
  CONCRETIZE_F_EVENTS_TAC
   `\(tab:int64) (ctlp:int64) (out:int64) (cst:int64) (pc:num)
     (stackpointer:int64) (returnaddress:int64).
      f_ev_pass tab ctlp out cst pc stackpointer returnaddress
      :(uarch_event)list` THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_COMB4_SAFE_RUN_TAC exec [] `returnaddress:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* ------------------------------------------------------------------------- *)
(* The main code: before the digit loop (the recoding), the loop body (the   *)
(* digits of one round), after it (the lookups, the 74 routine calls and     *)
(* the final conversion), with the RIP-relative address of the table folded. *)
(* ------------------------------------------------------------------------- *)

let edwards448_comb4_safe_inv =
 `\i s. read RSP s = word_add stackpointer (word 520) /\
        read RDI s = word_add stackpointer (word (808 + i)) /\
        read RCX s = word i /\
        read (memory :> bytes64 (word_add stackpointer (word 800))) s = res`;;

let edwards448_comb4_f_events =
 `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
    APPEND (f_ev_post scalar res tables pc stackpointer)
     (APPEND
       (ENUMERATEL 16 (\i. f_ev_body scalar res tables pc stackpointer i))
       (f_ev_pre scalar res tables pc stackpointer))
    :(uarch_event)list`;;

let edwards448_comb4_safe_main_allowed_body =
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `i:num`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`];;

let edwards448_comb4_safe_main_allowed =
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`];;

(* The loop condition after the jne (from the x86 P-384 proof) and the       *)
(* counter and pointer updates. *)

let EDWARDS448_COMB4_LOOP_COND_TAC k =
  let kn = mk_small_numeral k in
  W(fun (asl,w) ->
    let tm = find_term (fun t ->
      is_eq t && rand t = `0` &&
      (match lhand t with
         Comb(Const("val",_),Comb(Comb(Const(f,_),_),_)) ->
           f = "word_sub" || f = "word_add"
       | _ -> false)) w in
    let gl = subst [kn,`k:num`; tm,`t:bool`] `i < k ==> (t <=> i + 1 = k)` in
    let th = prove(mk_forall(`i:num`,gl),
      CONV_TAC EXPAND_CASES_CONV THEN
      CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV) in
    REWRITE_TAC[MP (SPEC `i:num` th)
                   (ASSUME(mk_binop `(<):num->num->bool` `i:num` kn))] THEN
    ASM_SIMP_TAC[ARITH_RULE(subst [kn,`k:num`]
      `i < k ==> (~(i + 1 = k) <=> i + 1 < k)`)]);;

let EDWARDS448_COMB4_SAFE_COUNTER_TAC k =
  UNDISCH_TAC (mk_binop `(<):num->num->bool` `i:num` (mk_small_numeral k)) THEN
  SPEC_TAC(`i:num`,`i:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV;;

let EDWARDS448_COMB4_SAFE_BODY_FINISH_TAC k =
  REPEAT CONJ_TAC THEN
  FIRST [COND_CASES_TAC THEN REWRITE_TAC[] THEN NO_TAC;
         CONV_TAC WORD_RULE;
         EDWARDS448_COMB4_SAFE_COUNTER_TAC k THEN NO_TAC;
         DISCHARGE_SAFETY_PROPERTY_TAC];;

(* The main safety tactic: the code (tmcth,execth), the blob (mc) at roff    *)
(* with the safety theorems of madd8, madd7, dbl and pass at their offsets,  *)
(* the local mul, sqr and inv (offset, trimmed code, safety theorem), the    *)
(* offsets of the loop head, the loop exit, the lea of the table and the end, *)
(* and the bytes-loaded lemma of the table data. *)

let EDWARDS448_COMB4_MAIN_SAFE_TAC (tmcth,execth) (blob,roff)
     ((o8,madd8th),(o7,madd7th),(od,dblth),(op,passth))
     ((muloff,multmc,mulsafe),(sqroff,sqrtmc,sqrsafe),(invoff,invtmc,invsafe))
     (loophead,loopexit,leaoff,endoff) bldth =
  let tmc' = SPECL [`pc:num`; `tables:num`] tmcth in
  let rcall off nm args allowed =
    edwards448_cb_entry(roff + off),
    EDWARDS448_CB_SAFE_CALL_TAC (tmc',execth) (roff,blob) args nm allowed in
  let lcall (off,tmc) nm args allowed =
    edwards448_cb_entry off,
    EDWARDS448_CB_SAFE_CALL_TAC (tmc',execth) (off,tmc) args nm allowed in
  let calls allowed =
   [rcall o8 "H_MADD8_SAFE" [`read RBP s`; `read RBX s`] allowed;
    rcall o7 "H_MADD7_SAFE" [`read RBP s`; `read RBX s`] allowed;
    rcall od "H_DBL_SAFE" [] allowed;
    rcall op "H_PASS_SAFE" [`read RSI s`; `read RDX s`; `read RDI s`; `read RAX s`]
      allowed;
    lcall (muloff,multmc) "H_MUL_SAFE" [`read RDI s`; `read RSI s`; `read RDX s`]
      allowed;
    lcall (sqroff,sqrtmc) "H_SQR_SAFE" [`read RDI s`; `read RSI s`] allowed;
    lcall (invoff,invtmc) "H_INV_SAFE" [`read RDI s`; `read RSI s`] allowed] in
  let pcp = edwards448_cb_pcp in
  ASSUME_CALLEE_SAFETY_TAILED_TAC madd8th "H_MADD8_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC madd7th "H_MADD7_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC dblth "H_DBL_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC passth "H_PASS_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC mulsafe "H_MUL_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC sqrsafe "H_SQR_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC invsafe "H_INV_SAFE" THEN
  CONCRETIZE_F_EVENTS_TAC edwards448_comb4_f_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; ALL; fst execth] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; bldth] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `16` (pcp loophead) (pcp loopexit)
    edwards448_comb4_safe_inv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Before the loop: the recoding ***)

    ENSURES_INIT_TAC "s0" THEN
    EDWARDS448_CB_SAFE_RUN_TAC execth (calls edwards448_comb4_safe_main_allowed)
     (edwards448_cb_entry loophead) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The loop body: the digits of round i ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    EDWARDS448_CB_SAFE_RUN_TAC execth
     (calls edwards448_comb4_safe_main_allowed_body)
     (edwards448_cb_entry (loopexit - 6)) THEN
    W(fun (asl,w) ->
      X86_STEPS_TAC execth [edwards448_cb_state_num (asl,w) + 1]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    EDWARDS448_COMB4_LOOP_COND_TAC 16 THEN
    EDWARDS448_COMB4_SAFE_BODY_FINISH_TAC 16;

    (*** After the loop: lookups, rounds, final conversion ***)

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    X86_STEPS_TAC execth [1] THEN
    FIRST_X_ASSUM(fun th ->
      if can (term_match [] `read R15 s1 = a`) (concl th)
      then MP_TAC th else NO_TAC) THEN
    IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    EDWARDS448_CB_SAFE_RUN_TAC execth (calls edwards448_comb4_safe_main_allowed)
     (edwards448_cb_entry endoff) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC];;

(* ------------------------------------------------------------------------- *)
(* The Windows entries: as EDWARDS448_CB_WINDOWS_CORRECT_TAC and             *)
(* EDWARDS448_CB_WINDOWS_SAFE_TAC, with the offset off of the standard code *)
(* in the trimmed Windows code (after the alignment to 4 mod 64).            *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_COMB4_WINDOWS_CORRECT_TAC off (wtmc,wexec) (tmc,execth,th) bldth
                                         frame =
  let n1 = 17 and n2 = 31 in
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  REWRITE_TAC[bldth; fst wexec] THEN
  REPLICATE_TAC 5 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  EDWARDS448_CB_WINDOWS_PRESERVE_TAC THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  X86_SUBROUTINE_SIM_TAC (wtmc,wexec,off,tmc,REWRITE_RULE[bldth] th)
    [`read RDI s`; `read RSI s`;
     `read (memory :> bytes (read RSI s,8 * 7)) s`; `tables:num`;
     pcoff; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] n1 THEN
  EDWARDS448_CB_WINDOWS_TAIL_TAC wexec (n1,n2) THEN CONV_TAC WORD_BLAST;;

let EDWARDS448_COMB4_WINDOWS_SAFE_TAC off (wtmc,wexec) (tmc,execth,th) bldth frame =
  let n1 = 17 and n2 = 31 in
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[bldth; fst execth] th) "H_CALLEE" THEN
  META_EXISTS_TAC THEN GEN_TAC THEN
  REWRITE_TAC[bldth; fst wexec] THEN
  REPLICATE_TAC 4 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  EDWARDS448_CB_WINDOWS_PRESERVE_TAC THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  REMOVE_THEN "H_CALLEE" (fun subth ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (wtmc,wexec,off,tmc,subth)
      [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `tables:num`;
       pcoff; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
      n1) THENL
   [EXISTS_E2_TAC(ref [`tables:num`; `pc:num`; `stackpointer:int64`]);
    ALL_TAC] THEN
  EDWARDS448_CB_WINDOWS_TAIL_TAC wexec (n1,n2) THEN TRY(CONV_TAC WORD_BLAST) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;
