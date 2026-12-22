(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Mathematics of the folded signed multi-comb ("Hamburg comb") for NIST     *)
(* P-256 fixed-base scalar multiplication, the counterpart of                *)
(* common/p384_signed_comb.ml and common/p521_signed_comb.ml.                *)
(* Architecture-independent: it uses only the HOL Light libraries and is     *)
(* meant to be loaded after arm/proofs/base.ml or x86/proofs/base.ml. All    *)
(* names are p256_hmb_* (definitions, OCaml values) or P256_HMB_* (theorems, *)
(* rules and conversions).                                                   *)
(*                                                                           *)
(* This is a direct P-256 instance rather than a development parametrized    *)
(* by the group order and the comb shape, like the P-521 file: with fixed    *)
(* parameters every statement carries the literal numerals (28, 4, 2^255,    *)
(* ...) that program proofs compute with. The names are the P-384 ones with  *)
(* p256_ or P256_ in front and 384 replaced by 256 (HMB_P384_CURVE becomes   *)
(* P256_HMB_P256_CURVE), so the three files load together and a P-384 or     *)
(* P-521 proof script ports by renaming.                                     *)
(*                                                                           *)
(* The comb has spacing 4 and 9 blocks: blocks 0..7 have 7 teeth and the top *)
(* block 8 has 8 (p256_hmb_teeth), 64 teeth recoding D = 256 bits. Unlike    *)
(* P-384, whose top block is smaller, here the top block is the larger one.  *)
(* The algorithm, for an input scalar s (any natural number):                *)
(*                                                                           *)
(*   k  = s MOD n_256          (one conditional subtraction if s < 2^256,    *)
(*                              P256_HMB_MOD_REDUCE)                         *)
(*   f  = p256_hmb_fold s      (k > (n_256 - 1) / 2)                         *)
(*   kf = p256_hmb_kf s        (if f then n_256 - k else k)                  *)
(*   e  = p256_hmb_even s      (kf is even)                                  *)
(*   k' = p256_hmb_kodd s      (kf OR 1 = 2 * (kf DIV 2) + 1)                *)
(*   u  = p256_hmb_u s         (kf DIV 2 + 2^255 = (k' - 1)/2 + 2^255)       *)
(*                                                                           *)
(* so that k' = sum_{p<256} (2 * u_p - 1) * 2^p where p256_hmb_sbit u p is   *)
(* the signed digit 2 * u_p - 1. Bit p = 28 * m + 4 * t + i (m <= 8,         *)
(* t < p256_hmb_teeth m, i < 4) of u is tooth t of block m in round i. The   *)
(* eighth tooth of the top block is at p = 252 + i, so the block of a        *)
(* position p is MIN (p DIV 28) 8 rather than p DIV 28.                      *)
(*                                                                           *)
(*   p256_hmb_comb u m i = sum_t (2 u_{28m+4t+i} - 1) 2^(28m+4t), "d(m,i)"   *)
(*   p256_hmb_acc u i m  = the accumulator scalar just after block m has     *)
(*                         been added in round i                             *)
(*                                                                           *)
(* The order of operations (as in BoringSSL's P-384 comb) is, for            *)
(* i = 3 downto 0:                                                           *)
(*                                                                           *)
(*   i = 3: acc := d(8,3)              (a copy: P256_HMB_ACC_FIRST)          *)
(*   i < 3: acc := 2 * acc + d(8,i)    (double, add: P256_HMB_ACC_DOUBLE)    *)
(*   then for m = 7 downto 0: acc := acc + d(m,i)   (P256_HMB_ACC_STEP)      *)
(*                                                                           *)
(* ending with acc = p256_hmb_acc u 0 0 = k' (P256_HMB_ACC_FINAL). Then      *)
(* acc + (-G) is computed and taken if e (P256_HMB_FIXUP_GROUP), and the     *)
(* result is negated if f (P256_HMB_FOLD_GROUP), giving s * G even for       *)
(* unreduced s.                                                              *)
(*                                                                           *)
(* No addition is ever a doubling or involves equal points. Every            *)
(* accumulator lies in (0,2^255), and for every addition A + B above,        *)
(* including the fixup, 0 < A - B <= 2^255 < n_256, so A <> B (mod n_256)    *)
(* (the P256_HMB_NO_DOUBLING_* theorems), which is the side condition        *)
(* ~(P1 = P2) of a mixed addition that allows infinity and P1 = -P2. The     *)
(* latter happens only in the fixup, when s MOD n_256 = 0.                   *)
(*                                                                           *)
(* Digit selection: the T = p256_hmb_teeth m tooth bits of block m in round  *)
(* i form v = p256_hmb_window u m i; the entry is negated iff the top tooth  *)
(* is 0 (p256_hmb_neg u m i, i.e. v < 2^(T-1)), and the index is             *)
(* p256_hmb_idx u m i (v - 2^(T-1), or its complement 2^(T-1) - 1 - v when   *)
(* negating), so that                                                        *)
(*                                                                           *)
(*   d(m,i) = +/- p256_hmb_entry m (p256_hmb_idx u m i)                      *)
(*                                                  (P256_HMB_COMB_ENTRY)    *)
(*                                                                           *)
(* where p256_hmb_entry m idx = 2^(28m) * (2^(4(T-1)) + sum_{t<T-1}          *)
(* (2 b_t - 1) 2^(4t)), b_t the bits of idx. The table point for (m,idx) is  *)
(* the group element group_zpow p256_group G_256 (p256_hmb_entry m idx);     *)
(* P256_HMB_ENTRY_THM m idx proves its affine coordinates by explicit        *)
(* tangents and chords (lazily, with caching).                               *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Interface. Nothing below is architecture-specific: points are elements    *)
(* of p256_group, group_zpow p256_group G_256 c is c * G for an integer c,   *)
(* and affine points are SOME(&x,&y) with numerals x, y < p_256 (plain, not  *)
(* Montgomery). Each port relates its own point representations, table       *)
(* layout and digit-extraction code to these. In the list, G stands for      *)
(* G_256, zpow c for group_zpow p256_group G_256 c, "u ok" for               *)
(* 2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254 (true of p256_hmb_u s,        *)
(* P256_HMB_U_BOUNDS) and T for p256_hmb_teeth m. The exact statements are   *)
(* the prove terms below.                                                    *)
(*                                                                           *)
(* 1. Scalar preparation (s is any natural number):                          *)
(*    P256_HMB_MOD_REDUCE    s < 2^256 ==> s MOD n_256 =                     *)
(*                           if s < n_256 then s else s - n_256              *)
(*    P256_HMB_MOD_INVARIANT fold, kf, even, kodd and u are the same for     *)
(*                           s MOD n_256 as for s                            *)
(*    P256_HMB_N256_HALF     (n_256 - 1) DIV 2 as a numeral, and             *)
(*                           2^255 < n_256 < 2^256, (n_256 - 1) DIV 2 <      *)
(*                           2^255                                           *)
(*    P256_HMB_KF_BOUND, P256_HMB_KF_LT, P256_HMB_KF_EQ_0                    *)
(*                           kf <= (n-1)/2 < 2^255; kf = 0 <=>               *)
(*                           s MOD n_256 = 0                                 *)
(*    P256_HMB_KODD_ALT      k' = kf + (if e then 1 else 0)                  *)
(*    P256_HMB_U_BOUNDS      2^255 <= u < 2^255 + 2^254, i.e. "u ok"         *)
(*    P256_HMB_U_KODD        2 * (u - 2^255) + 1 = k'                        *)
(*    P256_HMB_U_TOPBITS     u ok ==> digit 255 is +1 and digit 254 is -1    *)
(*    P256_HMB_FOLD_CONG     (if f then -- &kf else &kf) == &s (mod &n_256)  *)
(*                                                                           *)
(* 2. Comb decomposition and the accumulator, in the order of the code:      *)
(*    P256_HMB_ACC_FIRST     p256_hmb_acc u 3 8 = p256_hmb_comb u 8 3        *)
(*    P256_HMB_ACC_DOUBLE    i < 3 ==> p256_hmb_acc u i 8 =                  *)
(*                           &2 * p256_hmb_acc u (i + 1) 0 +                 *)
(*                           p256_hmb_comb u 8 i                             *)
(*    P256_HMB_ACC_STEP      i < 4 /\ m < 8 ==> p256_hmb_acc u i m =         *)
(*                           p256_hmb_acc u i (m + 1) + p256_hmb_comb u m i  *)
(*    P256_HMB_ACC_FINAL     p256_hmb_acc (p256_hmb_u s) 0 0 =               *)
(*                           &(p256_hmb_kodd s)                              *)
(*    P256_HMB_ACC_FINAL_GEN u < 2^256 ==> p256_hmb_acc u 0 0 =              *)
(*                           2u - (2^256 - 1)                                *)
(*    P256_HMB_ACC_RANGE     u ok /\ i < 4 /\ m <= 8 ==>                     *)
(*                           0 < p256_hmb_acc u i m < 2^255                  *)
(*    Group forms: P256_HMB_ACC_FIRST_GROUP, P256_HMB_ACC_STEP_GROUP         *)
(*    (group_mul of zpow (p256_hmb_acc u i (m+1)) and                        *)
(*    zpow (p256_hmb_comb u m i) is zpow (p256_hmb_acc u i m)),              *)
(*    P256_HMB_ACC_DOUBLE_GROUP (the same with the doubling group_mul P P    *)
(*    of P = zpow (p256_hmb_acc u (i+1) 0)), and the general                 *)
(*    P256_HMB_ZPOW_ADD, P256_HMB_ZPOW_DOUBLE, P256_HMB_ZPOW_NEG and         *)
(*    P256_HMB_ZPOW_EQ (zpow a = zpow b <=> (a == b) (mod &n_256)).          *)
(*                                                                           *)
(* 3. Fixup and folding, giving s * G for unreduced s:                       *)
(*    P256_HMB_FIXUP_SCALAR  (if e then acc + -- &1 else acc) = &kf, with    *)
(*                           acc = p256_hmb_acc (p256_hmb_u s) 0 0           *)
(*    P256_HMB_FIXUP_GROUP   (if e then group_mul (zpow acc) (zpow (-- &1))  *)
(*                           else zpow acc) = zpow (&kf)                     *)
(*    P256_HMB_FOLD_GROUP    (if f then group_inv (zpow (&kf))               *)
(*                           else zpow (&kf)) = group_pow p256_group G_256 s *)
(*    P256_HMB_FINAL_GROUP   the two combined                                *)
(*                                                                           *)
(* 4. No doubling. Each addition A + B of the code has A <> B as points,     *)
(*    which is the side condition ~(P1 = P2) of a mixed addition that        *)
(*    allows infinity and P1 = -P2; the doubling has no side condition.      *)
(*    P256_HMB_NO_DOUBLING_STEP_GROUP    u ok /\ i < 4 /\ m < 8 ==>          *)
(*      ~(zpow (p256_hmb_acc u i (m + 1)) = zpow (p256_hmb_comb u m i))      *)
(*    P256_HMB_NO_DOUBLING_DOUBLE_GROUP  u ok /\ i < 3 ==>                   *)
(*      ~(zpow (&2 * p256_hmb_acc u (i + 1) 0) = zpow (p256_hmb_comb u 8 i)) *)
(*    P256_HMB_NO_DOUBLING_FIXUP_GROUP   u ok ==>                            *)
(*      ~(zpow (p256_hmb_acc u 0 0) = zpow (-- &1))                          *)
(*    and the scalar versions P256_HMB_NO_DOUBLING_STEP/_DOUBLE/_FIXUP (not  *)
(*    congruent mod &n_256). The fixup is covered whatever e is.             *)
(*                                                                           *)
(* 5. Digits and selection, from the tooth bits of u:                        *)
(*    P256_HMB_COMB_ENTRY    p256_hmb_comb u m i = if p256_hmb_neg u m i     *)
(*                           then --(p256_hmb_entry m (p256_hmb_idx u m i))  *)
(*                           else p256_hmb_entry m (p256_hmb_idx u m i)      *)
(*    P256_HMB_COMB_GROUP    the same with group_inv on points               *)
(*    P256_HMB_COMB_AFFINE   zpow (p256_hmb_entry m (p256_hmb_idx u m i)) =  *)
(*                           SOME(&x,&y) ==> zpow (p256_hmb_comb u m i) =    *)
(*                           SOME(&x,&(if p256_hmb_neg u m i                 *)
(*                                     then p_256 - y else y))               *)
(*    P256_HMB_WINDOW_BOUND  p256_hmb_window u m i < 2^T                     *)
(*    P256_HMB_IDX_BOUND     p256_hmb_idx u m i < 2^(T-1)                    *)
(*    P256_HMB_DIGIT_DECODE  the bit-level identity behind                   *)
(*                           P256_HMB_COMB_ENTRY                             *)
(*    Each port proves that its digit computation gives p256_hmb_neg u m i   *)
(*    and p256_hmb_idx u m i; any encoding of them (such as bf = idx + 1)    *)
(*    belongs to the port.                                                   *)
(*                                                                           *)
(* 6. Affine points:                                                         *)
(*    P256_HMB_P256_CURVE    SOME(x,y) IN group_carrier p256_group <=>       *)
(*                           0 <= x < p, 0 <= y < p and                      *)
(*                           y^2 == x^3 - 3x + b (mod p)                     *)
(*    P256_HMB_P256_Y_NONZERO, P256_HMB_P256_2Y_NONZERO                      *)
(*                           no point has y = 0                              *)
(*    P256_HMB_P256_NEG      zpow a = SOME(&x,&y) ==>                        *)
(*                           zpow (--a) = SOME(&x,&(p_256 - y))              *)
(*    P256_HMB_P256_CHORD, P256_HMB_P256_TANGENT                             *)
(*                           zpow (a + b) and zpow (&2 * a) from explicit    *)
(*                           slopes and congruences                          *)
(*                                                                           *)
(* 7. Table entries. The point of entry (m,idx), m <= 8, idx < 2^(T-1), is   *)
(*    zpow (p256_hmb_entry m idx). ML functions (computed lazily, cached):   *)
(*    P256_HMB_ENTRY_THM m idx : thm                                         *)
(*                           |- zpow (p256_hmb_entry m idx) = SOME(&x,&y)    *)
(*                           (numerals x, y < p_256; 640 entries, from 252   *)
(*                           doublings and 768 chords)                       *)
(*    P256_HMB_NEG_G_THM     |- zpow (-- &1) = SOME(&gx,&gy') with numerals  *)
(*    P256_HMB_G_THM, P256_HMB_CHORD_RULE, P256_HMB_TANGENT_RULE,            *)
(*    P256_HMB_NEG_RULE      the building blocks, for other fixed points     *)
(*                           (such as the odd multiples of G of a            *)
(*                           double-scalar multiplication).                  *)
(*                                                                           *)
(* Helper lemmas (P256_HMB_SBIT_*, P256_HMB_POS_*, P256_HMB_COND_SPLIT*,     *)
(* P256_HMB_COMB_FLAT, P256_HMB_ISUM_POW2_BOUND, P256_HMB_RANGE_GEN,         *)
(* P256_HMB_FLIP*, P256_HMB_NOT_CONG, ...) are also exported but are not     *)
(* meant as the interface.                                                   *)
(* ------------------------------------------------------------------------- *)

needs "EC/nistp256.ml";;
needs "Library/isum.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Scalar preparation: reduction, folding, forcing odd and the encoding.    *)
(* ------------------------------------------------------------------------- *)

let p256_hmb_fold = new_definition
 `p256_hmb_fold s <=> (n_256 - 1) DIV 2 < s MOD n_256`;;

let p256_hmb_kf = new_definition
 `p256_hmb_kf s =
    if p256_hmb_fold s then n_256 - s MOD n_256 else s MOD n_256`;;

let p256_hmb_even = new_definition
 `p256_hmb_even s <=> EVEN(p256_hmb_kf s)`;;

let p256_hmb_kodd = new_definition
 `p256_hmb_kodd s = 2 * (p256_hmb_kf s DIV 2) + 1`;;

let p256_hmb_u = new_definition
 `p256_hmb_u s = p256_hmb_kf s DIV 2 + 2 EXP 255`;;

(* The two constants as numerals, and n_256 = 2 * (n_256 - 1) / 2 + 1. *)

let P256_HMB_N256_HALF = prove
 (`(n_256 - 1) DIV 2 =
   0x7fffffff800000007fffffffffffffffde737d56d38bcf4279dce5617e3192a8 /\
   n_256 = 2 * (n_256 - 1) DIV 2 + 1 /\
   2 EXP 255 < n_256 /\ n_256 < 2 EXP 256 /\
   (n_256 - 1) DIV 2 < 2 EXP 255`,
  REWRITE_TAC[n_256] THEN CONV_TAC NUM_REDUCE_CONV);;

(* One conditional subtraction reduces any 256-bit scalar mod n_256;
   everything below depends only on s MOD n_256
   (P256_HMB_MOD_INVARIANT). *)

let P256_HMB_MOD_REDUCE = prove
 (`!s. s < 2 EXP 256 ==> s MOD n_256 = if s < n_256 then s else s - n_256`,
  GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[MOD_LT] THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
  MP_TAC P256_HMB_N256_HALF THEN ASM_ARITH_TAC);;

let P256_HMB_MOD_INVARIANT = prove
 (`!s. p256_hmb_fold (s MOD n_256) = p256_hmb_fold s /\
       p256_hmb_kf (s MOD n_256) = p256_hmb_kf s /\
       p256_hmb_even (s MOD n_256) = p256_hmb_even s /\
       p256_hmb_kodd (s MOD n_256) = p256_hmb_kodd s /\
       p256_hmb_u (s MOD n_256) = p256_hmb_u s`,
  REWRITE_TAC[p256_hmb_u; p256_hmb_kodd; p256_hmb_even; p256_hmb_kf;
              p256_hmb_fold; MOD_MOD_REFL]);;

let P256_HMB_KF_BOUND,P256_HMB_KF_EQ_0 =
  let tac =
    GEN_TAC THEN REWRITE_TAC[p256_hmb_kf; p256_hmb_fold] THEN
    MP_TAC(SPECL [`s:num`; `n_256`] MOD_LT_EQ) THEN
    MP_TAC P256_HMB_N256_HALF THEN
    SPEC_TAC(`(n_256 - 1) DIV 2`,`h:num`) THEN
    SPEC_TAC(`s MOD n_256`,`k:num`) THEN REPEAT GEN_TAC THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC in
  prove(`!s. p256_hmb_kf s <= (n_256 - 1) DIV 2`,tac),
  prove(`!s. p256_hmb_kf s = 0 <=> s MOD n_256 = 0`,tac);;

let P256_HMB_KF_LT = prove
 (`!s. p256_hmb_kf s < 2 EXP 255`,
  MESON_TAC[P256_HMB_KF_BOUND; P256_HMB_N256_HALF; LET_TRANS]);;

let P256_HMB_KODD_ALT = prove
 (`!s. p256_hmb_kodd s = p256_hmb_kf s + (if p256_hmb_even s then 1 else 0)`,
  GEN_TAC THEN REWRITE_TAC[p256_hmb_kodd; p256_hmb_even] THEN
  MP_TAC(SPECL [`p256_hmb_kf s`; `2`] DIVISION) THEN
  REWRITE_TAC[ARITH_EQ; MOD_2_CASES] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let P256_HMB_U_BOUNDS = prove
 (`!s. 2 EXP 255 <= p256_hmb_u s /\ p256_hmb_u s < 2 EXP 255 + 2 EXP 254`,
  GEN_TAC THEN REWRITE_TAC[p256_hmb_u] THEN
  MP_TAC(SPEC `s:num` P256_HMB_KF_LT) THEN
  MP_TAC(SPECL [`p256_hmb_kf s`; `2`] DIVISION) THEN
  REWRITE_TAC[ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let P256_HMB_U_KODD = prove
 (`!s. 2 * (p256_hmb_u s - 2 EXP 255) + 1 = p256_hmb_kodd s`,
  REWRITE_TAC[p256_hmb_u; p256_hmb_kodd; ADD_SUB]);;

(* The scalar actually multiplied, kf negated if folded, is s mod n_256. *)

let P256_HMB_FOLD_CONG = prove
 (`!s. ((if p256_hmb_fold s then --(&(p256_hmb_kf s):int)
         else &(p256_hmb_kf s)) == &s) (mod &n_256)`,
  GEN_TAC THEN REWRITE_TAC[p256_hmb_kf] THEN
  SUBGOAL_THEN `s MOD n_256 <= n_256` ASSUME_TAC THENL
   [MESON_TAC[MOD_LT_EQ; P256_HMB_N256_HALF; LT_IMP_LE; ARITH_RULE
     `2 EXP 255 < n ==> ~(n = 0)`];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_NEG_SUB; INTEGER_RULE `(a - n:int == b) (mod n) <=>
                                          (a == b) (mod n)`] THEN
  REWRITE_TAC[INT_CONG_LREM; INT_CONG_RREM; INT_CONG_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The signed digits, the comb values and the accumulator.                  *)
(* ------------------------------------------------------------------------- *)

let p256_hmb_sbit = new_definition
 `p256_hmb_sbit u p:int = &2 * &((u DIV 2 EXP p) MOD 2) - &1`;;

let p256_hmb_teeth = new_definition
 `p256_hmb_teeth m = if m = 8 then 8 else 7`;;

(* d(m,i): the signed comb value of block m at round i *)

let p256_hmb_comb = new_definition
 `p256_hmb_comb u m i =
    isum (0..p256_hmb_teeth m - 1)
         (\t. p256_hmb_sbit u (28 * m + 4 * t + i) *
              &2 pow (28 * m + 4 * t))`;;

(* The accumulator just after block m of round i has been added. The
   positions 252..255 of the eighth tooth of block 8 have p DIV 28 = 9,
   which is >= m for every m <= 8, as it should be. *)

let p256_hmb_acc = new_definition
 `p256_hmb_acc u i m =
    isum (0..255)
     (\p. if i < p MOD 4 \/ p MOD 4 = i /\ m <= p DIV 28
          then p256_hmb_sbit u p * &2 pow (p - i) else &0)`;;

let P256_HMB_SBIT_CASES = prove
 (`!u p. p256_hmb_sbit u p = &1 \/ p256_hmb_sbit u p = -- &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_hmb_sbit; MOD_2_CASES] THEN
  COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV);;

(* Sums of terms bounded by distinct powers of 2. *)

let P256_HMB_ISUM_POW2_BOUND = prove
 (`!g n. (!p. p <= n ==> abs(g p) <= &2 pow p)
         ==> abs(isum (0..n) g) <= &2 pow (n + 1) - &1`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL; ADD_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[];
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `p <= n ==> p <= SUC n`]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL] THEN
    REWRITE_TAC[ADD1; INT_POW_ADD; INT_POW_1] THEN INT_ARITH_TAC]);;

(* The signed-digit value of the low n + 1 bits of u. *)

let P256_HMB_SBIT_SUM = prove
 (`!u n. isum (0..n) (\p. p256_hmb_sbit u p * &2 pow p) =
         &2 * &(u MOD 2 EXP (n + 1)) - (&2 pow (n + 1) - &1)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THENL
   [REWRITE_TAC[p256_hmb_sbit] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[DIV_1] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `u MOD 2 EXP (SUC n + 1) =
                  2 EXP (n + 1) * (u DIV 2 EXP (n + 1)) MOD 2 +
                  u MOD 2 EXP (n + 1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM MOD_MULT_MOD] THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXP_ADD; EXP_1; ADD1];
      ALL_TAC] THEN
    REWRITE_TAC[p256_hmb_sbit; ADD1; GSYM INT_OF_NUM_CLAUSES; INT_POW_ADD;
                INT_POW_1] THEN
    CONV_TAC INT_RING]);;

(* Position p = 28 * (p DIV 28) + 4 * t + p MOD 4 with t < 7, uniquely; for
   the positions p < 256 the block is MIN (p DIV 28) 8 and the tooth
   (p - 28 * MIN (p DIV 28) 8) DIV 4, which is 7 just for p = 252..255. *)

let P256_HMB_POS_DECOMP = prove
 (`!p. p = 28 * p DIV 28 + 4 * (p MOD 28) DIV 4 + p MOD 4 /\
       (p MOD 28) DIV 4 < 7 /\ p MOD 4 < 4 /\ p MOD 4 <= p`,
  GEN_TAC THEN
  MP_TAC(SPECL [`p:num`; `28`] DIVISION) THEN
  MP_TAC(SPECL [`p MOD 28`; `4`] DIVISION) THEN
  SUBGOAL_THEN `(p MOD 28) MOD 4 = p MOD 4` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `28 = 4 * 7`; MOD_MOD]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC);;

let P256_HMB_POS_UNIQUE = prove
 (`!m t i. t < 7 /\ i < 4
           ==> (28 * m + 4 * t + i) MOD 4 = i /\
               (28 * m + 4 * t + i) DIV 28 = m /\
               ((28 * m + 4 * t + i) MOD 28) DIV 4 = t`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `7 * m + t` THEN ASM_ARITH_TAC;
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `4 * t + i` THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `(28 * m + 4 * t + i) MOD 28 = 4 * t + i` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `m:num` THEN ASM_ARITH_TAC;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `i:num` THEN ASM_ARITH_TAC]]);;

let P256_HMB_POS_TOP = prove
 (`!i. i < 4 ==> (252 + i) MOD 4 = i /\ (252 + i) DIV 28 = 9`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `63` THEN ASM_ARITH_TAC;
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `i:num` THEN ASM_ARITH_TAC]);;

let P256_HMB_POS_BLOCK = prove
 (`!p. p <= 255 ==> p DIV 28 <= 9 /\ (p DIV 28 = 9 ==> p = 252 + p MOD 4)`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `28`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  STRIP_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `p MOD 4 = p - 252` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `63` THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* The comb value as a sum over all positions. *)

let P256_HMB_COMB_FLAT = prove
 (`!u m i. m <= 8 /\ i < 4
           ==> p256_hmb_comb u m i =
               isum (0..255)
                (\p. if p MOD 4 = i /\ MIN (p DIV 28) 8 = m
                     then p256_hmb_sbit u p * &2 pow (p - i) else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ISUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{p | p IN 0..255 /\ p MOD 4 = i /\ MIN (p DIV 28) 8 = m} =
    IMAGE (\t. 28 * m + 4 * t + i) (0..p256_hmb_teeth m - 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `p:num` THEN REWRITE_TAC[p256_hmb_teeth; MIN] THEN
    EQ_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(SPEC `p:num` P256_HMB_POS_DECOMP) THEN
      MP_TAC(SPEC `p:num` P256_HMB_POS_BLOCK) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN STRIP_TAC THEN
      ASM_CASES_TAC `p DIV 28 = 9` THENL
       [EXISTS_TAC `7` THEN
        UNDISCH_TAC `(if p DIV 28 <= 8 then p DIV 28 else 8) = m` THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
        DISCH_THEN(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[] THEN
        ASM_ARITH_TAC;
        EXISTS_TAC `(p MOD 28) DIV 4` THEN
        UNDISCH_TAC `(if p DIV 28 <= 8 then p DIV 28 else 8) = m` THEN
        COND_CASES_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
        DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
        COND_CASES_TAC THEN ASM_ARITH_TAC];
      DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
      ASM_CASES_TAC `t < 7` THENL
       [ASM_SIMP_TAC[P256_HMB_POS_UNIQUE] THEN ASM_ARITH_TAC;
        SUBGOAL_THEN `m = 8 /\ t = 7` (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
         [UNDISCH_TAC `t <= (if m = 8 then 8 else 7) - 1` THEN
          COND_CASES_TAC THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[ARITH_RULE `28 * 8 + 4 * 7 + i = 252 + i`] THEN
        ASM_SIMP_TAC[P256_HMB_POS_TOP] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ASM_ARITH_TAC]];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[p256_hmb_comb; o_DEF] THEN
  REWRITE_TAC[ARITH_RULE `(28 * m + 4 * t + i) - i = 28 * m + 4 * t`]);;

(* Pointwise splitting of conditional terms. *)

let P256_HMB_COND_SPLIT = prove
 (`!P Q R (x:int).
        ~(Q /\ R) /\ (P <=> Q \/ R)
        ==> (if P then x else &0) =
            (if Q then x else &0) + (if R then x else &0)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`P:bool`; `Q:bool`; `R:bool`] THEN
  REWRITE_TAC[] THEN INT_ARITH_TAC);;

let P256_HMB_COND_SPLIT2 = prove
 (`!P Q R (x:int) y.
        ~(Q /\ R) /\ (P <=> Q \/ R) /\ (Q ==> x = &2 * y)
        ==> (if P then x else &0) =
            &2 * (if Q then y else &0) + (if R then x else &0)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`P:bool`; `Q:bool`; `R:bool`] THEN
  REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* The accumulator recurrences, in the order of the code. *)

let P256_HMB_ACC_FIRST = prove
 (`!u. p256_hmb_acc u 3 8 = p256_hmb_comb u 8 3`,
  GEN_TAC THEN SIMP_TAC[P256_HMB_COMB_FLAT; ARITH] THEN
  REWRITE_TAC[p256_hmb_acc] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[MIN] THEN
  MP_TAC(SPEC `p:num` P256_HMB_POS_DECOMP) THEN
  MP_TAC(SPEC `p:num` P256_HMB_POS_BLOCK) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let P256_HMB_ACC_STEP = prove
 (`!u i m. i < 4 /\ m < 8
           ==> p256_hmb_acc u i m =
               p256_hmb_acc u i (m + 1) + p256_hmb_comb u m i`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P256_HMB_COMB_FLAT; LT_IMP_LE] THEN
  REWRITE_TAC[p256_hmb_acc; GSYM ISUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC P256_HMB_COND_SPLIT THEN
  REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

let P256_HMB_ACC_DOUBLE = prove
 (`!u i. i < 3
         ==> p256_hmb_acc u i 8 =
             &2 * p256_hmb_acc u (i + 1) 0 + p256_hmb_comb u 8 i`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[P256_HMB_COMB_FLAT; ARITH_RULE `i < 3 ==> i < 4`;
               LE_REFL] THEN
  REWRITE_TAC[p256_hmb_acc; GSYM ISUM_LMUL; GSYM ISUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC P256_HMB_COND_SPLIT2 THEN
  MP_TAC(SPEC `p:num` P256_HMB_POS_DECOMP) THEN
  MP_TAC(SPEC `p:num` P256_HMB_POS_BLOCK) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MIN] THEN REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_ARITH_TAC;
    COND_CASES_TAC THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN `p - i = SUC(p - (i + 1))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[INT_POW] THEN CONV_TAC INT_RING]);;

(* The final accumulator is the signed-digit value of all 256 digits. *)

let P256_HMB_ACC_FINAL_GEN = prove
 (`!u. u < 2 EXP 256 ==> p256_hmb_acc u 0 0 = &2 * &u - (&2 pow 256 - &1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[p256_hmb_acc; LE_0; SUB_0; ARITH_RULE `0 < a \/ a = 0`] THEN
  REWRITE_TAC[P256_HMB_SBIT_SUM] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN ASM_SIMP_TAC[MOD_LT]);;

let P256_HMB_ACC_FINAL = prove
 (`!s. p256_hmb_acc (p256_hmb_u s) 0 0 = &(p256_hmb_kodd s)`,
  GEN_TAC THEN MP_TAC(SPEC `s:num` P256_HMB_U_BOUNDS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `p256_hmb_u s < 2 EXP 256` ASSUME_TAC THENL
   [UNDISCH_TAC `p256_hmb_u s < 2 EXP 255 + 2 EXP 254` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[P256_HMB_ACC_FINAL_GEN]] THEN
  REWRITE_TAC[GSYM P256_HMB_U_KODD] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Bounds on +/-1-digit sums over the positions of an accumulator.          *)
(* ------------------------------------------------------------------------- *)

let P256_HMB_POW2_SPLIT = prove
 (`!i p. i <= p ==> (&2:int) pow i * &2 pow (p - i) = &2 pow p`,
  SIMP_TAC[GSYM INT_POW_ADD; ARITH_RULE `i <= p ==> i + (p - i) = p`]);;

(* Any accumulator-shaped sum with digits +/-1, the top digit (position
   255, which is in every accumulator) equal to +1 and, for i = 0, the
   digit at 254 equal to -1, lies strictly between 0 and 2^255. For
   i >= 1 the scaling by 2^i alone gives the upper bound. *)

let P256_HMB_RANGE_GEN = prove
 (`!e i m.
     (!p. p <= 255 ==> e p = &1 \/ e p = -- &1) /\
     e 255 = &1 /\ (i = 0 ==> e 254 = -- &1) /\
     i <= 3 /\ m <= 8
     ==> &0 < isum (0..255)
               (\p. if i < p MOD 4 \/ p MOD 4 = i /\ m <= p DIV 28
                    then e p * &2 pow (p - i) else &0) /\
         isum (0..255)
          (\p. if i < p MOD 4 \/ p MOD 4 = i /\ m <= p DIV 28
               then e p * &2 pow (p - i) else &0) < &2 pow 255`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = isum (0..255)
    (\p. if i < p MOD 4 \/ p MOD 4 = i /\ m <= p DIV 28
         then e p * &2 pow (p - i) else &0)` THEN
  ABBREV_TAC `g = \p. if i < p MOD 4 \/ p MOD 4 = i /\ m <= p DIV 28
                      then (e:num->int) p * &2 pow p else &0` THEN
  SUBGOAL_THEN `&2 pow i * S = isum (0..255) g` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S"; "g"] THEN REWRITE_TAC[GSYM ISUM_LMUL] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_RZERO] THEN
    SUBGOAL_THEN `i <= p` ASSUME_TAC THENL
     [MP_TAC(SPEC `p:num` P256_HMB_POS_DECOMP) THEN ASM_ARITH_TAC;
      MP_TAC(SPECL [`i:num`; `p:num`] P256_HMB_POW2_SPLIT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC INT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p <= 255 ==> abs((g:num->int) p) <= &2 pow p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[INT_ABS_0; INT_POW_LE; INT_POS] THEN
    FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC o C MATCH_MP
     (ASSUME `p <= 255`)) THEN
    REWRITE_TAC[INT_ABS_MUL; INT_ABS_NEG; INT_ABS_NUM; INT_ABS_POW] THEN
    REWRITE_TAC[INT_MUL_LID; INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p <= 255 /\ i < p MOD 4 ==> (g:num->int) p = e p * &2 pow p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:num->int) 255 = &2 pow 255` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `i < 3 \/ 3 = i /\ m <= 9` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[INT_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `isum (0..255) g = isum (0..254) g + &2 pow 255`
  SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `255 = SUC 254`; ISUM_CLAUSES_NUMSEG; LE_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:num->int`; `254`] P256_HMB_ISUM_POW2_BOUND) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `p <= 254 ==> p <= 255`]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0:int < S` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2:int pow i`; `S:int`] (CONJUNCT1 INT_LT_MUL_EQ)) THEN
    SIMP_TAC[INT_POW_LT; INT_ARITH `&0:int < &2`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `1 <= i` THENL
   [SUBGOAL_THEN `(&2:int) pow 1 * S <= &2 pow i * S` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_RMUL THEN ASM_SIMP_TAC[INT_LT_IMP_LE] THEN
      MATCH_MP_TAC INT_POW_MONO THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC
       `abs(isum (0..254) g) <= &2 pow 255 - &1` THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `i = 0` (fun th -> SUBST_ALL_TAC th THEN
    FIRST_X_ASSUM(ASSUME_TAC o C MATCH_MP (REFL `0`))) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `isum (0..254) g = isum (0..253) g - &2 pow 254`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[ARITH_RULE `254 = SUC 253`; ISUM_CLAUSES_NUMSEG; LE_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `(g:num->int) 254 = e 254 * &2 pow 254`
     (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:num->int`; `253`] P256_HMB_ISUM_POW2_BOUND) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `p <= 253 ==> p <= 255`]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN DISCH_TAC THEN
  UNDISCH_TAC `&2 pow 0 * S = isum (0..253) g - &2 pow 254 + &2 pow 255` THEN
  UNDISCH_TAC `abs(isum (0..253) g) <= &2 pow 254 - &1` THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The no-doubling property at every mixed addition of the code.            *)
(* ------------------------------------------------------------------------- *)

let P256_HMB_N256_GT = prove
 (`&2 pow 255 < &n_256:int`,
  REWRITE_TAC[n_256] THEN CONV_TAC INT_REDUCE_CONV);;

let P256_HMB_NOT_CONG = prove
 (`!a b:int. &0 < a - b /\ a - b <= &2 pow 255 ==> ~((a == b) (mod &n_256))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `a:int = b` MP_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&n_256:int` THEN
    ASM_REWRITE_TAC[] THEN MP_TAC P256_HMB_N256_GT THEN ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC]);;

(* The top two digits of any valid encoding are +1, -1. *)

let P256_HMB_U_TOPBITS = prove
 (`!u. 2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254
       ==> p256_hmb_sbit u 255 = &1 /\ p256_hmb_sbit u 254 = -- &1`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p256_hmb_sbit] THEN
  SUBGOAL_THEN `u DIV 2 EXP 255 = 1 /\ u DIV 2 EXP 254 = 2`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `u - 2 EXP 255` THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV]);;

(* Subtracting twice a comb value from an accumulator containing it gives
   the accumulator-shaped sum with that block's digits negated. *)

let P256_HMB_FLIP = prove
 (`!u i m. i < 4 /\ m <= 8
           ==> p256_hmb_acc u i m - &2 * p256_hmb_comb u m i =
               isum (0..255)
                (\p. if i < p MOD 4 \/ p MOD 4 = i /\ m <= p DIV 28
                     then (if p MOD 4 = i /\ MIN (p DIV 28) 8 = m
                           then --(p256_hmb_sbit u p)
                           else p256_hmb_sbit u p) *
                          &2 pow (p - i)
                     else &0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P256_HMB_COMB_FLAT] THEN
  REWRITE_TAC[p256_hmb_acc; GSYM ISUM_LMUL; GSYM ISUM_SUB_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC `p MOD 4 = i /\ MIN (p DIV 28) 8 = m` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `m <= p DIV 28` (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `p MOD 4 = i /\ MIN (p DIV 28) 8 = m` THEN
      REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
      CONV_TAC INT_RING];
    COND_CASES_TAC THEN CONV_TAC INT_RING]);;

let P256_HMB_FLIP_RANGE = prove
 (`!u i m. 2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254 /\
           i < 4 /\ m <= 8 /\ ~(i = 3 /\ m = 8)
           ==> &0 < p256_hmb_acc u i m - &2 * p256_hmb_comb u m i /\
               p256_hmb_acc u i m - &2 * p256_hmb_comb u m i < &2 pow 255`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[P256_HMB_FLIP] THEN
  MP_TAC(SPECL
   [`\p. if p MOD 4 = i /\ MIN (p DIV 28) 8 = m then --(p256_hmb_sbit u p)
         else p256_hmb_sbit u p`; `i:num`; `m:num`] P256_HMB_RANGE_GEN) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPEC `u:num` P256_HMB_U_TOPBITS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    DISJ_CASES_THEN SUBST1_TAC (SPECL [`u:num`; `p:num`] P256_HMB_SBIT_CASES)
    THEN INT_ARITH_TAC;
    SUBGOAL_THEN `~(3 = i /\ 8 = m)` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN `~(2 = i)` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* Mixed addition of block m < 8 in round i (acc + d(m,i)). *)

let P256_HMB_NO_DOUBLING_STEP = prove
 (`!u i m. 2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254 /\ i < 4 /\ m < 8
           ==> ~((p256_hmb_acc u i (m + 1) == p256_hmb_comb u m i)
                 (mod &n_256))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC P256_HMB_NOT_CONG THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `m:num`] P256_HMB_FLIP_RANGE) THEN
  ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `m < 8 ==> ~(m = 8)`;
               P256_HMB_ACC_STEP] THEN
  REWRITE_TAC[INT_ARITH `(a + b) - &2 * b:int = a - b`] THEN
  INT_ARITH_TAC);;

(* Mixed addition of the top block after the doubling (2 * acc + d(8,i)). *)

let P256_HMB_NO_DOUBLING_DOUBLE = prove
 (`!u i. 2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254 /\ i < 3
         ==> ~((&2 * p256_hmb_acc u (i + 1) 0 == p256_hmb_comb u 8 i)
               (mod &n_256))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC P256_HMB_NOT_CONG THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `8`] P256_HMB_FLIP_RANGE) THEN
  ASM_SIMP_TAC[LE_REFL; ARITH_RULE `i < 3 ==> i < 4 /\ ~(i = 3)`;
               P256_HMB_ACC_DOUBLE] THEN
  REWRITE_TAC[INT_ARITH `(a + b) - &2 * b:int = a - b`] THEN
  INT_ARITH_TAC);;

(* The final mixed addition of -G (k' + (-1)), done whatever e is. *)

let P256_HMB_NO_DOUBLING_FIXUP = prove
 (`!u. 2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254
       ==> ~((p256_hmb_acc u 0 0 == -- &1) (mod &n_256))`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC P256_HMB_NOT_CONG THEN
  SUBGOAL_THEN `u < 2 EXP 256` ASSUME_TAC THENL
   [UNDISCH_TAC `u < 2 EXP 255 + 2 EXP 254` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[P256_HMB_ACC_FINAL_GEN]] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_LT;
              GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

(* Every accumulator value itself is in (0,2^255), so never the identity. *)

let P256_HMB_ACC_RANGE = prove
 (`!u i m. 2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254 /\ i < 4 /\ m <= 8
           ==> &0 < p256_hmb_acc u i m /\ p256_hmb_acc u i m < &2 pow 255`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p256_hmb_acc] THEN
  MATCH_MP_TAC P256_HMB_RANGE_GEN THEN
  MP_TAC(SPEC `u:num` P256_HMB_U_TOPBITS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[P256_HMB_SBIT_CASES] THEN ASM_ARITH_TAC);;

(* The same statements about the points. *)

let P256_HMB_ZPOW_EQ = prove
 (`!a b. group_zpow p256_group G_256 a = group_zpow p256_group G_256 b <=>
         (a == b) (mod &n_256)`,
  SIMP_TAC[GROUP_ZPOW_EQ; GENERATOR_IN_GROUP_CARRIER_256;
           GROUP_ELEMENT_ORDER_G256]);;

let P256_HMB_NO_DOUBLING_STEP_GROUP = prove
 (`!u i m. 2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254 /\ i < 4 /\ m < 8
           ==> ~(group_zpow p256_group G_256 (p256_hmb_acc u i (m + 1)) =
                 group_zpow p256_group G_256 (p256_hmb_comb u m i))`,
  REWRITE_TAC[P256_HMB_ZPOW_EQ; P256_HMB_NO_DOUBLING_STEP]);;

let P256_HMB_NO_DOUBLING_DOUBLE_GROUP = prove
 (`!u i. 2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254 /\ i < 3
         ==> ~(group_zpow p256_group G_256 (&2 * p256_hmb_acc u (i + 1) 0) =
               group_zpow p256_group G_256 (p256_hmb_comb u 8 i))`,
  REWRITE_TAC[P256_HMB_ZPOW_EQ; P256_HMB_NO_DOUBLING_DOUBLE]);;

let P256_HMB_NO_DOUBLING_FIXUP_GROUP = prove
 (`!u. 2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254
       ==> ~(group_zpow p256_group G_256 (p256_hmb_acc u 0 0) =
             group_zpow p256_group G_256 (-- &1))`,
  REWRITE_TAC[P256_HMB_ZPOW_EQ; P256_HMB_NO_DOUBLING_FIXUP]);;

(* ------------------------------------------------------------------------- *)
(* Table entries and the signed lookups.                                     *)
(* ------------------------------------------------------------------------- *)

(* The T-bit index v gathered for block m at round i: bit t of v is      *)
(* tooth t, i.e. bit 28 * m + 4 * t + i of u.                            *)

let p256_hmb_window = new_definition
 `p256_hmb_window u m i =
    nsum (0..p256_hmb_teeth m - 1)
         (\t. ((u DIV 2 EXP (28 * m + 4 * t + i)) MOD 2) * 2 EXP t)`;;

(* The scalar of table entry idx of row m (block m, shift 2^(28 * m)).   *)

let p256_hmb_entry = new_definition
 `p256_hmb_entry m idx =
    &2 pow (28 * m) *
    (&2 pow (4 * (p256_hmb_teeth m - 1)) +
     isum (0..p256_hmb_teeth m - 2)
          (\t. (&2 * &((idx DIV 2 EXP t) MOD 2) - &1) * &2 pow (4 * t)))`;;

(* Negate iff the top tooth is 0; the index is then the complement.      *)

let p256_hmb_neg = new_definition
 `p256_hmb_neg u m i <=>
    p256_hmb_window u m i < 2 EXP (p256_hmb_teeth m - 1)`;;

let p256_hmb_idx = new_definition
 `p256_hmb_idx u m i =
    if p256_hmb_neg u m i
    then 2 EXP (p256_hmb_teeth m - 1) - 1 - p256_hmb_window u m i
    else p256_hmb_window u m i - 2 EXP (p256_hmb_teeth m - 1)`;;

(* The decoding identity on T arbitrary bits, by enumeration. *)

let P256_HMB_DIGIT_DECODE = prove
 (`!nt b. (nt = 7 \/ nt = 8) /\ (!t. t < nt ==> b t < 2)
         ==> isum (0..nt-1) (\t. (&2 * &(b t) - &1) * &2 pow (4 * t)) =
             (if nsum (0..nt-1) (\t. b t * 2 EXP t) < 2 EXP (nt - 1)
              then --(&2 pow (4 * (nt - 1)) +
                      isum (0..nt-2)
                       (\t. (&2 * &(((2 EXP (nt - 1) - 1 -
                                      nsum (0..nt-1) (\t. b t * 2 EXP t))
                                     DIV 2 EXP t) MOD 2) - &1) *
                            &2 pow (4 * t)))
              else &2 pow (4 * (nt - 1)) +
                   isum (0..nt-2)
                    (\t. (&2 * &(((nsum (0..nt-1) (\t. b t * 2 EXP t) -
                                   2 EXP (nt - 1)) DIV 2 EXP t) MOD 2) - &1) *
                         &2 pow (4 * t)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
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

let P256_HMB_COMB_ENTRY = prove
 (`!u m i. p256_hmb_comb u m i =
           if p256_hmb_neg u m i
           then --(p256_hmb_entry m (p256_hmb_idx u m i))
           else p256_hmb_entry m (p256_hmb_idx u m i)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `p256_hmb_teeth m = 7 \/ p256_hmb_teeth m = 8` ASSUME_TAC THENL
   [REWRITE_TAC[p256_hmb_teeth] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p256_hmb_teeth m`;
                 `\t. (u DIV 2 EXP (28 * m + 4 * t + i)) MOD 2`]
    P256_HMB_DIGIT_DECODE) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
  REWRITE_TAC[p256_hmb_comb; p256_hmb_neg; p256_hmb_idx; p256_hmb_entry;
              p256_hmb_window; p256_hmb_sbit] THEN
  DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `&2 pow (28 * m) *
    isum (0..p256_hmb_teeth m - 1)
     (\t. (&2 * &((u DIV 2 EXP (28 * m + 4 * t + i)) MOD 2) - &1) *
          &2 pow (4 * t))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    REWRITE_TAC[INT_POW_ADD] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC INT_RING;
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_RING]);;

let P256_HMB_NSUM_BITS_BOUND = prove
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

let P256_HMB_TEETH_CASES = prove
 (`!m. p256_hmb_teeth m - 1 + 1 = p256_hmb_teeth m /\
       2 EXP p256_hmb_teeth m = 2 * 2 EXP (p256_hmb_teeth m - 1) /\
       (p256_hmb_teeth m = 7 \/ p256_hmb_teeth m = 8)`,
  GEN_TAC THEN REWRITE_TAC[p256_hmb_teeth] THEN COND_CASES_TAC THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* Ranges of the window and of the index. *)

let P256_HMB_WINDOW_BOUND = prove
 (`!u m i. p256_hmb_window u m i < 2 EXP (p256_hmb_teeth m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_hmb_window] THEN
  MP_TAC(ISPECL [`\t. (u DIV 2 EXP (28 * m + 4 * t + i)) MOD 2`;
                 `p256_hmb_teeth m - 1`] P256_HMB_NSUM_BITS_BOUND) THEN
  REWRITE_TAC[MOD_LT_EQ; ARITH_EQ; P256_HMB_TEETH_CASES]);;

let P256_HMB_IDX_BOUND = prove
 (`!u m i. p256_hmb_idx u m i < 2 EXP (p256_hmb_teeth m - 1)`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] P256_HMB_WINDOW_BOUND) THEN
  MP_TAC(SPEC `m:num` P256_HMB_TEETH_CASES) THEN
  REWRITE_TAC[p256_hmb_idx; p256_hmb_neg] THEN
  SUBGOAL_THEN `~(2 EXP (p256_hmb_teeth m - 1) = 0)` MP_TAC THENL
   [REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The group-level invariants, in the order of the code.                     *)
(* ------------------------------------------------------------------------- *)

let P256_HMB_ZPOW_ADD = prove
 (`!a b. group_mul p256_group (group_zpow p256_group G_256 a)
                              (group_zpow p256_group G_256 b) =
         group_zpow p256_group G_256 (a + b)`,
  SIMP_TAC[GROUP_ZPOW_ADD; GENERATOR_IN_GROUP_CARRIER_256]);;

let P256_HMB_ZPOW_DOUBLE = prove
 (`!a. group_mul p256_group (group_zpow p256_group G_256 a)
                            (group_zpow p256_group G_256 a) =
       group_zpow p256_group G_256 (&2 * a)`,
  REWRITE_TAC[P256_HMB_ZPOW_ADD; INT_ARITH `a + a:int = &2 * a`]);;

let P256_HMB_ZPOW_NEG = prove
 (`!a. group_zpow p256_group G_256 (--a) =
       group_inv p256_group (group_zpow p256_group G_256 a)`,
  SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_256]);;

let P256_HMB_ACC_FIRST_GROUP = prove
 (`!u. group_zpow p256_group G_256 (p256_hmb_acc u 3 8) =
       group_zpow p256_group G_256 (p256_hmb_comb u 8 3)`,
  REWRITE_TAC[P256_HMB_ACC_FIRST]);;

let P256_HMB_ACC_STEP_GROUP = prove
 (`!u i m. i < 4 /\ m < 8
           ==> group_mul p256_group
                 (group_zpow p256_group G_256 (p256_hmb_acc u i (m + 1)))
                 (group_zpow p256_group G_256 (p256_hmb_comb u m i)) =
               group_zpow p256_group G_256 (p256_hmb_acc u i m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[P256_HMB_ZPOW_ADD] THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC P256_HMB_ACC_STEP THEN
  ASM_REWRITE_TAC[]);;

let P256_HMB_ACC_DOUBLE_GROUP = prove
 (`!u i. i < 3
         ==> group_mul p256_group
               (group_mul p256_group
                 (group_zpow p256_group G_256 (p256_hmb_acc u (i + 1) 0))
                 (group_zpow p256_group G_256 (p256_hmb_acc u (i + 1) 0)))
               (group_zpow p256_group G_256 (p256_hmb_comb u 8 i)) =
             group_zpow p256_group G_256 (p256_hmb_acc u i 8)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P256_HMB_ACC_DOUBLE] THEN
  REWRITE_TAC[P256_HMB_ZPOW_ADD] THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let P256_HMB_COMB_GROUP = prove
 (`!u m i. group_zpow p256_group G_256 (p256_hmb_comb u m i) =
           if p256_hmb_neg u m i
           then group_inv p256_group
                 (group_zpow p256_group G_256
                    (p256_hmb_entry m (p256_hmb_idx u m i)))
           else group_zpow p256_group G_256
                  (p256_hmb_entry m (p256_hmb_idx u m i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P256_HMB_COMB_ENTRY] THEN
  COND_CASES_TAC THEN REWRITE_TAC[P256_HMB_ZPOW_NEG]);;

(* The fixup: acc + (-G) taken iff kf is even, giving kf. *)

let P256_HMB_FIXUP_SCALAR = prove
 (`!s. (if p256_hmb_even s then p256_hmb_acc (p256_hmb_u s) 0 0 + -- &1
        else p256_hmb_acc (p256_hmb_u s) 0 0) = &(p256_hmb_kf s)`,
  GEN_TAC THEN REWRITE_TAC[P256_HMB_ACC_FINAL; P256_HMB_KODD_ALT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let P256_HMB_FIXUP_GROUP = prove
 (`!s. (if p256_hmb_even s
        then group_mul p256_group
               (group_zpow p256_group G_256 (p256_hmb_acc (p256_hmb_u s) 0 0))
               (group_zpow p256_group G_256 (-- &1))
        else group_zpow p256_group G_256 (p256_hmb_acc (p256_hmb_u s) 0 0)) =
       group_zpow p256_group G_256 (&(p256_hmb_kf s))`,
  GEN_TAC THEN REWRITE_TAC[GSYM P256_HMB_FIXUP_SCALAR] THEN
  COND_CASES_TAC THEN REWRITE_TAC[P256_HMB_ZPOW_ADD]);;

(* The fold: negating iff folded gives s * G. *)

let P256_HMB_FOLD_GROUP = prove
 (`!s. (if p256_hmb_fold s
        then group_inv p256_group
               (group_zpow p256_group G_256 (&(p256_hmb_kf s)))
        else group_zpow p256_group G_256 (&(p256_hmb_kf s))) =
       group_pow p256_group G_256 s`,
  GEN_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  MP_TAC(SPEC `s:num` P256_HMB_FOLD_CONG) THEN
  REWRITE_TAC[GSYM P256_HMB_ZPOW_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN COND_CASES_TAC THEN
  REWRITE_TAC[P256_HMB_ZPOW_NEG]);;

(* The whole computation, from the final accumulator to s * G. *)

let P256_HMB_FINAL_GROUP = prove
 (`!s. (if p256_hmb_fold s
        then group_inv p256_group
              (if p256_hmb_even s
               then group_mul p256_group
                     (group_zpow p256_group G_256
                        (p256_hmb_acc (p256_hmb_u s) 0 0))
                     (group_zpow p256_group G_256 (-- &1))
               else group_zpow p256_group G_256
                      (p256_hmb_acc (p256_hmb_u s) 0 0))
        else if p256_hmb_even s
        then group_mul p256_group
              (group_zpow p256_group G_256 (p256_hmb_acc (p256_hmb_u s) 0 0))
              (group_zpow p256_group G_256 (-- &1))
        else group_zpow p256_group G_256 (p256_hmb_acc (p256_hmb_u s) 0 0)) =
       group_pow p256_group G_256 s`,
  REWRITE_TAC[P256_HMB_FIXUP_GROUP; P256_HMB_FOLD_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Affine points of P-256: curve, negation, chord and tangent.               *)
(* ------------------------------------------------------------------------- *)

let P256_HMB_P256_NZ = prove
 (`~(&p_256:int = &0) /\ ~(p_256 = 0) /\ ODD p_256`,
  REWRITE_TAC[INT_OF_NUM_EQ; p_256] THEN CONV_TAC NUM_REDUCE_CONV);;

let P256_HMB_REM_EQ_NUM = prove
 (`!a:int z p. z < p ==> (a rem &p = &z <=> (a == &z) (mod &p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&z:int = &z rem &p`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
    ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT];
    REWRITE_TAC[INT_REM_EQ]]);;

(* Membership of an affine point in the group. *)

let P256_HMB_P256_CURVE = prove
 (`!x y. SOME(x,y) IN group_carrier p256_group <=>
         &0 <= x /\ x < &p_256 /\ &0 <= y /\ y < &p_256 /\
         (y pow 2 == x pow 3 - &3 * x + &b_256) (mod &p_256)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P256_GROUP] THEN
  GEN_REWRITE_TAC LAND_CONV [IN] THEN
  REWRITE_TAC[weierstrass_curve; IN_INTEGER_MOD_RING_CARRIER;
              INTEGER_MOD_RING_CLAUSES; P256_HMB_P256_NZ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[INT_ARITH `x pow 3 + -- &3 * x + b:int = x pow 3 - &3 * x + b`;
              GSYM CONJ_ASSOC]);;

let P256_HMB_P256_Y_NONZERO = prove
 (`!x y. SOME(x,y) IN group_carrier p256_group ==> ~(y = &0)`,
  REWRITE_TAC[P256_HMB_P256_CURVE] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  MP_TAC(SPEC `x:int` NO_ROOTS_P256) THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> ~q ==> p ==> F`) THEN
  CONV_TAC INTEGER_RULE);;

let P256_HMB_P256_2Y_NONZERO = prove
 (`!x y. SOME(x,y) IN group_carrier p256_group
         ==> ~((&2 * y) rem &p_256 = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P256_HMB_P256_Y_NONZERO) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[P256_HMB_P256_CURVE]) THEN
  REWRITE_TAC[INT_REM_EQ_0] THEN STRIP_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (INTEGER_RULE
     `p divides (a * b:int) ==> coprime(a,p) ==> p divides b`)) THEN
  REWRITE_TAC[GSYM num_coprime; COPRIME_2; P256_HMB_P256_NZ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN ASM_INT_ARITH_TAC);;

let P256_HMB_WEIERSTRASS_CHORD = prove
 (`!f a (b:A) x1 y1 x2 y2 l.
        field f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\
        x2 IN ring_carrier f /\ y2 IN ring_carrier f /\
        l IN ring_carrier f /\ ~(x1 = x2) /\
        ring_mul f l (ring_sub f x2 x1) = ring_sub f y2 y1
        ==> weierstrass_add (f,a,b) (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME(ring_sub f (ring_pow f l 2) (ring_add f x1 x2),
                 ring_sub f (ring_mul f l (ring_sub f x1
                   (ring_sub f (ring_pow f l 2) (ring_add f x1 x2)))) y1)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[weierstrass_add] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `ring_div f (ring_sub f y2 y1) (ring_sub f x2 x1):A = l`
   (fun th -> REWRITE_TAC[th]) THEN
  FIELD_TAC);;

let P256_HMB_WEIERSTRASS_TANGENT = prove
 (`!f a (b:A) x1 y1 l.
        field f /\
        x1 IN ring_carrier f /\ y1 IN ring_carrier f /\ a IN ring_carrier f /\
        l IN ring_carrier f /\ ~(y1 = ring_0 f) /\
        ~(ring_mul f (ring_of_num f 2) y1 = ring_0 f) /\
        ring_mul f l (ring_mul f (ring_of_num f 2) y1) =
        ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)) a
        ==> weierstrass_add (f,a,b) (SOME(x1,y1)) (SOME(x1,y1)) =
            SOME(ring_sub f (ring_pow f l 2) (ring_mul f (ring_of_num f 2) x1),
                 ring_sub f (ring_mul f l (ring_sub f x1
                   (ring_sub f (ring_pow f l 2)
                      (ring_mul f (ring_of_num f 2) x1)))) y1)`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[weierstrass_add] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `ring_div f
     (ring_add f (ring_mul f (ring_of_num f 3) (ring_pow f x1 2)) a)
     (ring_mul f (ring_of_num f 2) y1):A = l`
   (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  SUBGOAL_THEN `ring_mul f (ring_of_num f 2) (y1:A) IN ring_carrier f`
  MP_TAC THENL [ASM_SIMP_TAC[RING_MUL; RING_OF_NUM]; ALL_TAC] THEN
  UNDISCH_TAC `~(ring_mul f (ring_of_num f 2) (y1:A) = ring_0 f)` THEN
  SPEC_TAC(`ring_mul f (ring_of_num f 2) (y1:A)`,`d:A`) THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ring_div; GSYM RING_MUL_ASSOC; RING_INV; FIELD_MUL_RINV;
               RING_MUL_RID]);;

(* Chord and tangent steps on affine multiples of G. *)

let P256_HMB_P256_CHORD = prove
 (`!a b x1 y1 x2 y2 x3 y3 (l:int).
        group_zpow p256_group G_256 a = SOME(&x1,&y1) /\
        group_zpow p256_group G_256 b = SOME(&x2,&y2) /\
        x3 < p_256 /\ y3 < p_256 /\ ~(x1 = x2) /\
        (l * (&x2 - &x1) == &y2 - &y1) (mod &p_256) /\
        (&x3 == l pow 2 - &x1 - &x2) (mod &p_256) /\
        (&y3 == l * (&x1 - &x3) - &y1) (mod &p_256)
        ==> group_zpow p256_group G_256 (a + b) = SOME(&x3,&y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM P256_HMB_ZPOW_ADD] THEN
  SUBGOAL_THEN
   `SOME(&x1:int,&y1:int) IN group_carrier p256_group /\
    SOME(&x2:int,&y2:int) IN group_carrier p256_group`
  MP_TAC THENL
   [ASM_MESON_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_256]; ALL_TAC] THEN
  REWRITE_TAC[P256_HMB_P256_CURVE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[P256_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_256`; `ring_neg (integer_mod_ring p_256) (&3)`;
    `&b_256:int`; `&x1:int`; `&y1:int`; `&x2:int`; `&y2:int`;
    `l rem &p_256`] P256_HMB_WEIERSTRASS_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256;
              IN_INTEGER_MOD_RING_CARRIER; P256_HMB_P256_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN ASM_REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[P256_HMB_P256_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[P256_HMB_REM_EQ_NUM] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&y3 == (l:int) * (&x1 - &x3) - &y1) (mod &p_256)`;
    `(&x3 == (l:int) pow 2 - &x1 - &x2) (mod &p_256)`] THEN
  CONV_TAC INTEGER_RULE);;

let P256_HMB_P256_TANGENT = prove
 (`!a x1 y1 x3 y3 (l:int).
        group_zpow p256_group G_256 a = SOME(&x1,&y1) /\
        x3 < p_256 /\ y3 < p_256 /\
        (l * (&2 * &y1) == &3 * &x1 pow 2 - &3) (mod &p_256) /\
        (&x3 == l pow 2 - &2 * &x1) (mod &p_256) /\
        (&y3 == l * (&x1 - &x3) - &y1) (mod &p_256)
        ==> group_zpow p256_group G_256 (&2 * a) = SOME(&x3,&y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM P256_HMB_ZPOW_DOUBLE] THEN
  SUBGOAL_THEN `SOME(&x1:int,&y1:int) IN group_carrier p256_group`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_256]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P256_HMB_P256_Y_NONZERO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P256_HMB_P256_2Y_NONZERO) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [P256_HMB_P256_CURVE]) THEN
  ASM_REWRITE_TAC[P256_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_256`; `ring_neg (integer_mod_ring p_256) (&3)`;
    `&b_256:int`; `&x1:int`; `&y1:int`; `l rem &p_256`]
   P256_HMB_WEIERSTRASS_TANGENT) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256;
              IN_INTEGER_MOD_RING_CARRIER; P256_HMB_P256_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_REM_EQ] THEN
  REWRITE_TAC[P256_HMB_P256_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `((l:int) * (&2 * &y1) == &3 * &x1 pow 2 - &3) (mod &p_256)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[P256_HMB_REM_EQ_NUM] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&y3 == (l:int) * (&x1 - &x3) - &y1) (mod &p_256)`;
    `(&x3 == (l:int) pow 2 - &2 * &x1) (mod &p_256)`] THEN
  CONV_TAC INTEGER_RULE);;

(* Negation of an affine multiple of G. *)

let P256_HMB_P256_NEG = prove
 (`!a x y. group_zpow p256_group G_256 a = SOME(&x,&y)
           ==> group_zpow p256_group G_256 (--a) = SOME(&x,&(p_256 - y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[P256_HMB_ZPOW_NEG] THEN
  SUBGOAL_THEN `SOME(&x:int,&y:int) IN group_carrier p256_group`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_256]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P256_HMB_P256_Y_NONZERO) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [P256_HMB_P256_CURVE]) THEN
  ASM_REWRITE_TAC[P256_GROUP; weierstrass_neg; option_INJ; PAIR_EQ;
                  INTEGER_MOD_RING_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT; INT_OF_NUM_EQ]) THEN
  SUBGOAL_THEN `p_256 - y < p_256 /\ y <= p_256` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[P256_HMB_REM_EQ_NUM] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  CONV_TAC INTEGER_RULE);;

(* The signed selection on affine coordinates. *)

let P256_HMB_COMB_AFFINE = prove
 (`!u m i x y.
        group_zpow p256_group G_256 (p256_hmb_entry m (p256_hmb_idx u m i)) =
        SOME(&x,&y)
        ==> group_zpow p256_group G_256 (p256_hmb_comb u m i) =
            SOME(&x,&(if p256_hmb_neg u m i then p_256 - y else y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[P256_HMB_COMB_ENTRY] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[P256_HMB_P256_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Proving the coordinates of the table entries.                             *)
(* ------------------------------------------------------------------------- *)

let p256_hmb_p = dest_numeral(rand(concl p_256));;

let p256_hmb_mod a =
  let r = mod_num a p256_hmb_p in if r </ num 0 then r +/ p256_hmb_p else r;;

let p256_hmb_inv a =
  let rec egcd a b =
    if b =/ num 0 then (a,num 1,num 0) else
    let q = quo_num a b in
    let (g,s,t) = egcd b (a -/ q */ b) in (g,t,s -/ q */ t) in
  let (g,s,_) = egcd (p256_hmb_mod a) p256_hmb_p in
  if g =/ num 1 then p256_hmb_mod s else failwith "p256_hmb_inv";;

let p256_hmb_int_tm n =
  if n </ num 0
  then mk_comb(`(--):int->int`,mk_comb(`(&):num->int`,mk_numeral(minus_num n)))
  else mk_comb(`(&):num->int`,mk_numeral n);;

let p256_hmb_isub = mk_binop `(-):int->int->int`
and p256_hmb_imul = mk_binop `( * ):int->int->int`
and p256_hmb_ipow2 t = mk_binop `(pow):int->num->int` t `2`;;

let rec p256_hmb_eval tm =
  match tm with
    Comb(Const("int_of_num",_),n) -> dest_numeral n
  | Comb(Const("int_neg",_),x) -> minus_num(p256_hmb_eval x)
  | Comb(Comb(Const("int_add",_),x),y) -> p256_hmb_eval x +/ p256_hmb_eval y
  | Comb(Comb(Const("int_sub",_),x),y) -> p256_hmb_eval x -/ p256_hmb_eval y
  | Comb(Comb(Const("int_mul",_),x),y) -> p256_hmb_eval x */ p256_hmb_eval y
  | Comb(Comb(Const("int_pow",_),x),n) ->
        power_num (p256_hmb_eval x) (dest_numeral n)
  | _ -> failwith "p256_hmb_eval";;

let P256_HMB_CONG_WITNESS = prove
 (vsubst [mk_numeral p256_hmb_p,`P:num`]
   `!a b d:int. a - b = &P * d ==> (a == b) (mod &p_256)`,
  REWRITE_TAC[int_congruent; p_256] THEN MESON_TAC[]);;

let p256_hmb_cong_prove a b =
  let df = p256_hmb_eval a -/ p256_hmb_eval b in
  let d = quo_num df p256_hmb_p in
  if not (df =/ d */ p256_hmb_p) then failwith "p256_hmb_cong_prove" else
  let tm = mk_eq(p256_hmb_isub a b,
                 p256_hmb_imul (mk_comb(`(&):num->int`,mk_numeral p256_hmb_p))
                               (p256_hmb_int_tm d)) in
  MATCH_MP P256_HMB_CONG_WITNESS (EQT_ELIM(INT_REDUCE_CONV tm));;

let p256_hmb_lt_p n =
  EQT_ELIM((REWRITE_CONV[p_256] THENC NUM_REDUCE_CONV)
           (mk_binop `(<):num->num->bool` (mk_numeral n) `p_256`));;

let p256_hmb_dest_pt th =
  let l,r = dest_eq(concl th) in
  let x,y = dest_pair(rand r) in
  (rand l,dest_numeral(rand x),dest_numeral(rand y));;

let p256_hmb_mk_num n = mk_comb(`(&):num->int`,mk_numeral n);;

let P256_HMB_CHORD_RULE th1 th2 =
  let _,x1,y1 = p256_hmb_dest_pt th1 and _,x2,y2 = p256_hmb_dest_pt th2 in
  if x1 =/ x2 then failwith "P256_HMB_CHORD_RULE: equal x coordinates" else
  let l = p256_hmb_mod ((y2 -/ y1) */ p256_hmb_inv (x2 -/ x1)) in
  let x3 = p256_hmb_mod (l */ l -/ x1 -/ x2) in
  let y3 = p256_hmb_mod (l */ (x1 -/ x3) -/ y1) in
  let tl = p256_hmb_int_tm l
  and tx1 = p256_hmb_mk_num x1 and ty1 = p256_hmb_mk_num y1
  and tx2 = p256_hmb_mk_num x2 and ty2 = p256_hmb_mk_num y2
  and tx3 = p256_hmb_mk_num x3 and ty3 = p256_hmb_mk_num y3 in
  let c1 = p256_hmb_cong_prove (p256_hmb_imul tl (p256_hmb_isub tx2 tx1))
                               (p256_hmb_isub ty2 ty1)
  and c2 = p256_hmb_cong_prove tx3
             (p256_hmb_isub (p256_hmb_isub (p256_hmb_ipow2 tl) tx1) tx2)
  and c3 = p256_hmb_cong_prove ty3
             (p256_hmb_isub (p256_hmb_imul tl (p256_hmb_isub tx1 tx3)) ty1)
  and ne = EQF_ELIM(NUM_EQ_CONV(mk_eq(mk_numeral x1,mk_numeral x2))) in
  let th = MATCH_MP P256_HMB_P256_CHORD
    (end_itlist CONJ
      [th1;th2;p256_hmb_lt_p x3;p256_hmb_lt_p y3;ne;c1;c2;c3]) in
  CONV_RULE(LAND_CONV(RAND_CONV INT_ADD_CONV)) th;;

let P256_HMB_TANGENT_RULE th1 =
  let _,x1,y1 = p256_hmb_dest_pt th1 in
  let l = p256_hmb_mod
    ((num 3 */ x1 */ x1 -/ num 3) */ p256_hmb_inv (num 2 */ y1)) in
  let x3 = p256_hmb_mod (l */ l -/ num 2 */ x1) in
  let y3 = p256_hmb_mod (l */ (x1 -/ x3) -/ y1) in
  let tl = p256_hmb_int_tm l
  and tx1 = p256_hmb_mk_num x1 and ty1 = p256_hmb_mk_num y1
  and tx3 = p256_hmb_mk_num x3 and ty3 = p256_hmb_mk_num y3
  and two = p256_hmb_mk_num (num 2) and three = p256_hmb_mk_num (num 3) in
  let c1 = p256_hmb_cong_prove (p256_hmb_imul tl (p256_hmb_imul two ty1))
             (p256_hmb_isub (p256_hmb_imul three (p256_hmb_ipow2 tx1)) three)
  and c2 = p256_hmb_cong_prove tx3
             (p256_hmb_isub (p256_hmb_ipow2 tl) (p256_hmb_imul two tx1))
  and c3 = p256_hmb_cong_prove ty3
             (p256_hmb_isub (p256_hmb_imul tl (p256_hmb_isub tx1 tx3)) ty1) in
  let th = MATCH_MP P256_HMB_P256_TANGENT
    (end_itlist CONJ [th1;p256_hmb_lt_p x3;p256_hmb_lt_p y3;c1;c2;c3]) in
  CONV_RULE(LAND_CONV(RAND_CONV INT_MUL_CONV)) th;;

let P256_HMB_NEG_RULE th =
  CONV_RULE(LAND_CONV(RAND_CONV INT_REDUCE_CONV) THENC
            RAND_CONV(RAND_CONV(RAND_CONV(RAND_CONV
             (LAND_CONV(REWR_CONV p_256) THENC NUM_SUB_CONV)))))
           (MATCH_MP P256_HMB_P256_NEG th);;

let P256_HMB_G_THM = prove
 (mk_eq(`group_zpow p256_group G_256 (&1)`,rand(concl G_256)),
  SIMP_TAC[GROUP_ZPOW_1; GENERATOR_IN_GROUP_CARRIER_256] THEN
  REWRITE_TAC[G_256]);;

let P256_HMB_NEG_G_THM = P256_HMB_NEG_RULE P256_HMB_G_THM;;

(* 2^k * G for k <= 252, by repeated tangents. *)

let p256_hmb_pow2 =
  let arr = Array.make 253 P256_HMB_G_THM and n = ref 1 in
  fun k ->
    if k < 0 || k > 252 then failwith "p256_hmb_pow2: out of range" else
    (while !n <= k do
       arr.(!n) <- P256_HMB_TANGENT_RULE arr.(!n - 1); n := !n + 1
     done;
     arr.(k));;

let p256_hmb_teeth_ml m = if m = 8 then 8 else 7;;

let rec p256_hmb_lowbit i =
  if i land 1 = 1 then 0 else 1 + p256_hmb_lowbit (i lsr 1);;

(* The entries of row m: entry 0 is 2^(4(T-1)) - sum_{t<T-1} 2^(4t) times
   2^(28m), and entry idx is entry (idx - 2^t0) plus 2 * 2^(28m + 4 t0)
   for the lowest set bit t0 of idx. *)

let p256_hmb_row =
  let cache = Array.make 9 [||] in
  fun m ->
    if m < 0 || m > 8 then failwith "p256_hmb_row: out of range" else
    if Array.length cache.(m) > 0 then cache.(m) else
    let tt = p256_hmb_teeth_ml m and b = 28 * m in
    let e0 = itlist
     (fun t th ->
        P256_HMB_CHORD_RULE th
         (P256_HMB_NEG_RULE (p256_hmb_pow2 (b + 4 * t))))
     (rev(0--(tt-2))) (p256_hmb_pow2 (b + 4 * (tt - 1))) in
    let n = 1 lsl (tt - 1) in
    let arr = Array.make n e0 in
    for idx = 1 to n - 1 do
      let t0 = p256_hmb_lowbit idx in
      arr.(idx) <- P256_HMB_CHORD_RULE arr.(idx - 1 lsl t0)
                                       (p256_hmb_pow2 (b + 4 * t0 + 1))
    done;
    cache.(m) <- arr; arr;;

let P256_HMB_ENTRY_EVAL_CONV =
  REWRITE_CONV[p256_hmb_entry; p256_hmb_teeth] THENC
  DEPTH_CONV NUM_RED_CONV THENC REWRITE_CONV[] THENC
  DEPTH_CONV NUM_RED_CONV THENC
  ONCE_DEPTH_CONV EXPAND_ISUM_CONV THENC
  DEPTH_CONV NUM_RED_CONV THENC INT_REDUCE_CONV;;

let P256_HMB_ENTRY_THM =
  let cache = Hashtbl.create 700 in
  fun m idx ->
    try Hashtbl.find cache (m,idx) with Not_found ->
    if m < 0 || m > 8 || idx < 0 || idx >= 1 lsl (p256_hmb_teeth_ml m - 1)
    then failwith "P256_HMB_ENTRY_THM: out of range" else
    let th = (p256_hmb_row m).(idx) in
    let eth = P256_HMB_ENTRY_EVAL_CONV
     (list_mk_comb(`p256_hmb_entry`,
                   [mk_small_numeral m; mk_small_numeral idx])) in
    let th' = CONV_RULE(LAND_CONV(RAND_CONV(REWR_CONV(SYM eth)))) th in
    Hashtbl.add cache (m,idx) th'; th';;
