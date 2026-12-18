(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Mathematics of the folded signed multi-comb ("Hamburg comb") for NIST     *)
(* P-521 fixed-base scalar multiplication, the counterpart of                *)
(* common/p384_signed_comb.ml. Architecture-independent: it uses only the    *)
(* HOL Light libraries and is meant to be loaded after arm/proofs/base.ml    *)
(* or x86/proofs/base.ml. All names are p521_hmb_* (definitions, OCaml       *)
(* values) or P521_HMB_* (theorems, rules and conversions).                  *)
(*                                                                           *)
(* This is a direct P-521 instance rather than a development parametrized    *)
(* by the group order and the comb shape: the P-384 file, which is left      *)
(* unchanged, would stay a separate copy anyway, and with fixed parameters   *)
(* every statement carries the literal numerals (105, 15, 2^520, ...) that   *)
(* program proofs compute with, with no parameters to instantiate and no     *)
(* side conditions about them. The names are the P-384 ones with p521_ or    *)
(* P521_ in front and 384 replaced by 521 (HMB_P384_CURVE becomes            *)
(* P521_HMB_P521_CURVE), so the two files load together and a P-384 proof    *)
(* script ports by renaming.                                                 *)
(*                                                                           *)
(* The comb has 5 blocks of 7 teeth with spacing 15, recoding D = 525        *)
(* bits; unlike P-384, every block has 7 teeth, the top one included. The    *)
(* algorithm, for an input scalar s (any natural number, e.g. 576 bits):     *)
(*                                                                           *)
(*   k  = s MOD n_521          (any reduction; one conditional subtraction   *)
(*                              if s < 2^521, P521_HMB_MOD_REDUCE)           *)
(*   f  = p521_hmb_fold s      (k > (n_521 - 1) / 2)                         *)
(*   kf = p521_hmb_kf s        (if f then n_521 - k else k)                  *)
(*   e  = p521_hmb_even s      (kf is even)                                  *)
(*   k' = p521_hmb_kodd s      (kf OR 1 = 2 * (kf DIV 2) + 1)                *)
(*   u  = p521_hmb_u s         (kf DIV 2 + 2^524 = (k' - 1)/2 + 2^524)       *)
(*                                                                           *)
(* so that k' = sum_{p<525} (2 * u_p - 1) * 2^p where p521_hmb_sbit u p is   *)
(* the signed digit 2 * u_p - 1. Bit p = 105 * m + 15 * t + i (m < 5,        *)
(* t < 7, i < 15) of u is tooth t of block m in round i.                     *)
(*                                                                           *)
(*   p521_hmb_comb u m i = sum_{t<7} (2 u_{105m+15t+i} - 1) 2^(105m+15t),    *)
(*                         "d(m,i)"                                          *)
(*   p521_hmb_acc u i m  = the accumulator scalar just after block m has     *)
(*                         been added in round i                             *)
(*                                                                           *)
(* The order of operations (as in BoringSSL's P-384 comb) is, for            *)
(* i = 14 downto 0:                                                          *)
(*                                                                           *)
(*   i = 14: acc := d(4,14)            (a copy: P521_HMB_ACC_FIRST)          *)
(*   i < 14: acc := 2 * acc + d(4,i)   (double, add: P521_HMB_ACC_DOUBLE)    *)
(*   then for m = 3 downto 0: acc := acc + d(m,i)   (P521_HMB_ACC_STEP)      *)
(*                                                                           *)
(* ending with acc = p521_hmb_acc u 0 0 = k' (P521_HMB_ACC_FINAL). Then      *)
(* acc + (-G) is computed and taken if e (P521_HMB_FIXUP_GROUP), and the     *)
(* result is negated if f (P521_HMB_FOLD_GROUP), giving s * G even for       *)
(* unreduced s.                                                              *)
(*                                                                           *)
(* No addition is ever a doubling or involves equal points. Every            *)
(* accumulator lies in (0,2^520), and for every addition A + B above,        *)
(* including the fixup, 0 < A - B <= 2^520 < n_521, so A <> B (mod n_521)    *)
(* (the P521_HMB_NO_DOUBLING_* theorems), which is the side condition        *)
(* ~(P1 = P2) of a mixed addition that allows infinity and P1 = -P2. The     *)
(* latter happens only in the fixup, when s MOD n_521 = 0.                   *)
(*                                                                           *)
(* Digit selection: the 7 tooth bits of block m in round i form              *)
(* v = p521_hmb_window u m i; the entry is negated iff the top tooth is 0    *)
(* (p521_hmb_neg u m i, i.e. v < 64), and the index is p521_hmb_idx u m i    *)
(* (v - 64, or its complement 63 - v when negating), so that                 *)
(*                                                                           *)
(*   d(m,i) = +/- p521_hmb_entry m (p521_hmb_idx u m i)                      *)
(*                                                  (P521_HMB_COMB_ENTRY)    *)
(*                                                                           *)
(* where p521_hmb_entry m idx = 2^(105m) * (2^90 + sum_{t<6} (2 b_t - 1)     *)
(* 2^(15t)), b_t the bits of idx. The table point for (m,idx) is the group   *)
(* element group_zpow p521_group G_521 (p521_hmb_entry m idx);               *)
(* P521_HMB_ENTRY_THM m idx proves its affine coordinates by explicit        *)
(* tangents and chords (lazily, with caching; about 50 seconds natively      *)
(* for all 320 entries).                                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Interface. Nothing below is architecture-specific: points are elements    *)
(* of p521_group, group_zpow p521_group G_521 c is c * G for an integer c,   *)
(* and affine points are SOME(&x,&y) with numerals x, y < p_521. Each port   *)
(* relates its own point representations, table layout and                   *)
(* digit-extraction code to these. In the list, G stands for G_521, zpow c   *)
(* for group_zpow p521_group G_521 c and "u ok" for                          *)
(* 2 EXP 524 <= u /\ u < 2 EXP 524 + 2 EXP 519 (true of p521_hmb_u s,        *)
(* P521_HMB_U_BOUNDS). The exact statements are the prove terms below.       *)
(*                                                                           *)
(* 1. Scalar preparation (s is any natural number):                          *)
(*    P521_HMB_MOD_REDUCE    s < 2^521 ==> s MOD n_521 =                     *)
(*                           if s < n_521 then s else s - n_521              *)
(*    P521_HMB_MOD_INVARIANT fold, kf, even, kodd and u are the same for     *)
(*                           s MOD n_521 as for s                            *)
(*    P521_HMB_N521_HALF     (n_521 - 1) DIV 2 as a numeral, and             *)
(*                           2^520 < n_521 < 2^521, (n_521 - 1) DIV 2 <      *)
(*                           2^520                                           *)
(*    P521_HMB_KF_BOUND, P521_HMB_KF_LT, P521_HMB_KF_EQ_0                    *)
(*                           kf <= (n-1)/2 < 2^520; kf = 0 <=>               *)
(*                           s MOD n_521 = 0                                 *)
(*    P521_HMB_KODD_ALT      k' = kf + (if e then 1 else 0)                  *)
(*    P521_HMB_U_BOUNDS      2^524 <= u < 2^524 + 2^519, i.e. "u ok"         *)
(*    P521_HMB_U_KODD        2 * (u - 2^524) + 1 = k'                        *)
(*    P521_HMB_U_TOPBITS     u ok ==> digit 524 is +1 and digits 523, 522,   *)
(*                           521, 520 and 519 are -1                         *)
(*    P521_HMB_FOLD_CONG     (if f then -- &kf else &kf) == &s (mod &n_521)  *)
(*                                                                           *)
(* 2. Comb decomposition and the accumulator, in the order of the code:      *)
(*    P521_HMB_ACC_FIRST     p521_hmb_acc u 14 4 = p521_hmb_comb u 4 14      *)
(*    P521_HMB_ACC_DOUBLE    i < 14 ==> p521_hmb_acc u i 4 =                 *)
(*                           &2 * p521_hmb_acc u (i + 1) 0 +                 *)
(*                           p521_hmb_comb u 4 i                             *)
(*    P521_HMB_ACC_STEP      i < 15 /\ m < 4 ==> p521_hmb_acc u i m =        *)
(*                           p521_hmb_acc u i (m + 1) + p521_hmb_comb u m i  *)
(*    P521_HMB_ACC_FINAL     p521_hmb_acc (p521_hmb_u s) 0 0 =               *)
(*                           &(p521_hmb_kodd s)                              *)
(*    P521_HMB_ACC_FINAL_GEN u < 2^525 ==> p521_hmb_acc u 0 0 =              *)
(*                           2u - (2^525 - 1)                                *)
(*    P521_HMB_ACC_RANGE     u ok /\ i < 15 /\ m <= 4 ==>                    *)
(*                           0 < p521_hmb_acc u i m < 2^520                  *)
(*    Group forms: P521_HMB_ACC_FIRST_GROUP, P521_HMB_ACC_STEP_GROUP         *)
(*    (group_mul of zpow (p521_hmb_acc u i (m+1)) and                        *)
(*    zpow (p521_hmb_comb u m i) is zpow (p521_hmb_acc u i m)),              *)
(*    P521_HMB_ACC_DOUBLE_GROUP (the same with the doubling group_mul P P    *)
(*    of P = zpow (p521_hmb_acc u (i+1) 0)), and the general                 *)
(*    P521_HMB_ZPOW_ADD, P521_HMB_ZPOW_DOUBLE, P521_HMB_ZPOW_NEG and         *)
(*    P521_HMB_ZPOW_EQ (zpow a = zpow b <=> (a == b) (mod &n_521)).          *)
(*                                                                           *)
(* 3. Fixup and folding, giving s * G for unreduced s:                       *)
(*    P521_HMB_FIXUP_SCALAR  (if e then acc + -- &1 else acc) = &kf, with    *)
(*                           acc = p521_hmb_acc (p521_hmb_u s) 0 0           *)
(*    P521_HMB_FIXUP_GROUP   (if e then group_mul (zpow acc) (zpow (-- &1))  *)
(*                           else zpow acc) = zpow (&kf)                     *)
(*    P521_HMB_FOLD_GROUP    (if f then group_inv (zpow (&kf))               *)
(*                           else zpow (&kf)) = group_pow p521_group G_521 s *)
(*    P521_HMB_FINAL_GROUP   the two combined                                *)
(*                                                                           *)
(* 4. No doubling. Each addition A + B of the code has A <> B as points,     *)
(*    which is the side condition ~(P1 = P2) of a mixed addition that        *)
(*    allows infinity and P1 = -P2; the doubling has no side condition.      *)
(*    P521_HMB_NO_DOUBLING_STEP_GROUP    u ok /\ i < 15 /\ m < 4 ==>         *)
(*      ~(zpow (p521_hmb_acc u i (m + 1)) = zpow (p521_hmb_comb u m i))      *)
(*    P521_HMB_NO_DOUBLING_DOUBLE_GROUP  u ok /\ i < 14 ==>                  *)
(*      ~(zpow (&2 * p521_hmb_acc u (i + 1) 0) = zpow (p521_hmb_comb u 4 i)) *)
(*    P521_HMB_NO_DOUBLING_FIXUP_GROUP   u ok ==>                            *)
(*      ~(zpow (p521_hmb_acc u 0 0) = zpow (-- &1))                          *)
(*    and the scalar versions P521_HMB_NO_DOUBLING_STEP/_DOUBLE/_FIXUP (not  *)
(*    congruent mod &n_521). The fixup is covered whatever e is.             *)
(*                                                                           *)
(* 5. Digits and selection, from the tooth bits of u:                        *)
(*    P521_HMB_COMB_ENTRY    p521_hmb_comb u m i = if p521_hmb_neg u m i     *)
(*                           then --(p521_hmb_entry m (p521_hmb_idx u m i))  *)
(*                           else p521_hmb_entry m (p521_hmb_idx u m i)      *)
(*    P521_HMB_COMB_GROUP    the same with group_inv on points               *)
(*    P521_HMB_COMB_AFFINE   zpow (p521_hmb_entry m (p521_hmb_idx u m i)) =  *)
(*                           SOME(&x,&y) ==> zpow (p521_hmb_comb u m i) =    *)
(*                           SOME(&x,&(if p521_hmb_neg u m i                 *)
(*                                     then p_521 - y else y))               *)
(*    P521_HMB_WINDOW_BOUND  p521_hmb_window u m i < 128                     *)
(*    P521_HMB_IDX_BOUND     p521_hmb_idx u m i < 64                         *)
(*    P521_HMB_DIGIT_DECODE  the bit-level identity behind                   *)
(*                           P521_HMB_COMB_ENTRY                             *)
(*    Each port proves that its digit computation gives p521_hmb_neg u m i   *)
(*    and p521_hmb_idx u m i; any encoding of them (such as ARM's            *)
(*    bf = idx + 1 for P-384) belongs to the port.                           *)
(*                                                                           *)
(* 6. Affine points:                                                         *)
(*    P521_HMB_P521_CURVE    SOME(x,y) IN group_carrier p521_group <=>       *)
(*                           0 <= x < p, 0 <= y < p and                      *)
(*                           y^2 == x^3 - 3x + b (mod p)                     *)
(*    P521_HMB_P521_Y_NONZERO, P521_HMB_P521_2Y_NONZERO                      *)
(*                           no point has y = 0                              *)
(*    P521_HMB_P521_NEG      zpow a = SOME(&x,&y) ==>                        *)
(*                           zpow (--a) = SOME(&x,&(p_521 - y))              *)
(*    P521_HMB_P521_CHORD, P521_HMB_P521_TANGENT                             *)
(*                           zpow (a + b) and zpow (&2 * a) from explicit    *)
(*                           slopes and congruences                          *)
(*                                                                           *)
(* 7. Table entries. The point of entry (m,idx), m <= 4, idx < 64, is        *)
(*    zpow (p521_hmb_entry m idx). ML functions (computed lazily, cached):   *)
(*    P521_HMB_ENTRY_THM m idx : thm                                         *)
(*                           |- zpow (p521_hmb_entry m idx) = SOME(&x,&y)    *)
(*                           (numerals x, y < p_521; about 50 seconds        *)
(*                           natively for the 320 entries, most of it the    *)
(*                           510 doublings)                                  *)
(*    P521_HMB_NEG_G_THM     |- zpow (-- &1) = SOME(&gx,&gy') with numerals  *)
(*    P521_HMB_G_THM, P521_HMB_CHORD_RULE, P521_HMB_TANGENT_RULE,            *)
(*    P521_HMB_NEG_RULE      the building blocks, for other fixed points.    *)
(*                                                                           *)
(* Helper lemmas (P521_HMB_SBIT_*, P521_HMB_POS_*, P521_HMB_COND_SPLIT*,     *)
(* P521_HMB_COMB_FLAT, P521_HMB_ISUM_POW2_BOUND, P521_HMB_RANGE_GEN,         *)
(* P521_HMB_FLIP*, P521_HMB_NOT_CONG, ...) are also exported but are not     *)
(* meant as the interface. Unlike the P-384 file there is no teeth           *)
(* function (every block has 7 teeth, so the bounds are the numerals 128     *)
(* and 64), and P521_HMB_MOD_REDUCE covers s < 2^521, not all 9-word         *)
(* inputs.                                                                   *)
(* ------------------------------------------------------------------------- *)

needs "EC/nistp521.ml";;
needs "Library/isum.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* Scalar preparation: reduction, folding, forcing odd and the encoding.    *)
(* ------------------------------------------------------------------------- *)

let p521_hmb_fold = new_definition
 `p521_hmb_fold s <=> (n_521 - 1) DIV 2 < s MOD n_521`;;

let p521_hmb_kf = new_definition
 `p521_hmb_kf s =
    if p521_hmb_fold s then n_521 - s MOD n_521 else s MOD n_521`;;

let p521_hmb_even = new_definition
 `p521_hmb_even s <=> EVEN(p521_hmb_kf s)`;;

let p521_hmb_kodd = new_definition
 `p521_hmb_kodd s = 2 * (p521_hmb_kf s DIV 2) + 1`;;

let p521_hmb_u = new_definition
 `p521_hmb_u s = p521_hmb_kf s DIV 2 + 2 EXP 524`;;

(* The two constants as numerals, and n_521 = 2 * (n_521 - 1) / 2 + 1. *)

let P521_HMB_N521_HALF = prove
 (`(n_521 - 1) DIV 2 =
   0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffd28c343c1df97cb35bfe600a47b84d2e81ddae4dc44ce23d75db7db8f489c3204 /\
   n_521 = 2 * (n_521 - 1) DIV 2 + 1 /\
   2 EXP 520 < n_521 /\ n_521 < 2 EXP 521 /\
   (n_521 - 1) DIV 2 < 2 EXP 520`,
  REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV);;

(* One conditional subtraction reduces any 521-bit scalar mod n_521.
   Wider scalars, such as 9-word inputs, need a full reduction (as by
   bignum_mod_n521_9); everything below depends only on s MOD n_521
   (P521_HMB_MOD_INVARIANT). *)

let P521_HMB_MOD_REDUCE = prove
 (`!s. s < 2 EXP 521 ==> s MOD n_521 = if s < n_521 then s else s - n_521`,
  GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[MOD_LT] THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN
  MP_TAC P521_HMB_N521_HALF THEN ASM_ARITH_TAC);;

let P521_HMB_MOD_INVARIANT = prove
 (`!s. p521_hmb_fold (s MOD n_521) = p521_hmb_fold s /\
       p521_hmb_kf (s MOD n_521) = p521_hmb_kf s /\
       p521_hmb_even (s MOD n_521) = p521_hmb_even s /\
       p521_hmb_kodd (s MOD n_521) = p521_hmb_kodd s /\
       p521_hmb_u (s MOD n_521) = p521_hmb_u s`,
  REWRITE_TAC[p521_hmb_u; p521_hmb_kodd; p521_hmb_even; p521_hmb_kf;
              p521_hmb_fold; MOD_MOD_REFL]);;

let P521_HMB_KF_BOUND,P521_HMB_KF_EQ_0 =
  let tac =
    GEN_TAC THEN REWRITE_TAC[p521_hmb_kf; p521_hmb_fold] THEN
    MP_TAC(SPECL [`s:num`; `n_521`] MOD_LT_EQ) THEN
    MP_TAC P521_HMB_N521_HALF THEN
    SPEC_TAC(`(n_521 - 1) DIV 2`,`h:num`) THEN
    SPEC_TAC(`s MOD n_521`,`k:num`) THEN REPEAT GEN_TAC THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC in
  prove(`!s. p521_hmb_kf s <= (n_521 - 1) DIV 2`,tac),
  prove(`!s. p521_hmb_kf s = 0 <=> s MOD n_521 = 0`,tac);;

let P521_HMB_KF_LT = prove
 (`!s. p521_hmb_kf s < 2 EXP 520`,
  MESON_TAC[P521_HMB_KF_BOUND; P521_HMB_N521_HALF; LET_TRANS]);;

let P521_HMB_KODD_ALT = prove
 (`!s. p521_hmb_kodd s = p521_hmb_kf s + (if p521_hmb_even s then 1 else 0)`,
  GEN_TAC THEN REWRITE_TAC[p521_hmb_kodd; p521_hmb_even] THEN
  MP_TAC(SPECL [`p521_hmb_kf s`; `2`] DIVISION) THEN
  REWRITE_TAC[ARITH_EQ; MOD_2_CASES] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let P521_HMB_U_BOUNDS = prove
 (`!s. 2 EXP 524 <= p521_hmb_u s /\ p521_hmb_u s < 2 EXP 524 + 2 EXP 519`,
  GEN_TAC THEN REWRITE_TAC[p521_hmb_u] THEN
  MP_TAC(SPEC `s:num` P521_HMB_KF_LT) THEN
  MP_TAC(SPECL [`p521_hmb_kf s`; `2`] DIVISION) THEN
  REWRITE_TAC[ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let P521_HMB_U_KODD = prove
 (`!s. 2 * (p521_hmb_u s - 2 EXP 524) + 1 = p521_hmb_kodd s`,
  REWRITE_TAC[p521_hmb_u; p521_hmb_kodd; ADD_SUB]);;

(* The scalar actually multiplied, kf negated if folded, is s mod n_521. *)

let P521_HMB_FOLD_CONG = prove
 (`!s. ((if p521_hmb_fold s then --(&(p521_hmb_kf s):int)
         else &(p521_hmb_kf s)) == &s) (mod &n_521)`,
  GEN_TAC THEN REWRITE_TAC[p521_hmb_kf] THEN
  SUBGOAL_THEN `s MOD n_521 <= n_521` ASSUME_TAC THENL
   [MESON_TAC[MOD_LT_EQ; P521_HMB_N521_HALF; LT_IMP_LE; ARITH_RULE
     `2 EXP 520 < n ==> ~(n = 0)`];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_NEG_SUB; INTEGER_RULE `(a - n:int == b) (mod n) <=>
                                          (a == b) (mod n)`] THEN
  REWRITE_TAC[INT_CONG_LREM; INT_CONG_RREM; INT_CONG_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The signed digits, the comb values and the accumulator.                  *)
(* ------------------------------------------------------------------------- *)

let p521_hmb_sbit = new_definition
 `p521_hmb_sbit u p:int = &2 * &((u DIV 2 EXP p) MOD 2) - &1`;;

(* d(m,i): the signed comb value of block m at round i *)

let p521_hmb_comb = new_definition
 `p521_hmb_comb u m i =
    isum (0..6)
         (\t. p521_hmb_sbit u (105 * m + 15 * t + i) *
              &2 pow (105 * m + 15 * t))`;;

(* The accumulator just after block m of round i has been added *)

let p521_hmb_acc = new_definition
 `p521_hmb_acc u i m =
    isum (0..524)
     (\p. if i < p MOD 15 \/ p MOD 15 = i /\ m <= p DIV 105
          then p521_hmb_sbit u p * &2 pow (p - i) else &0)`;;

let P521_HMB_SBIT_CASES = prove
 (`!u p. p521_hmb_sbit u p = &1 \/ p521_hmb_sbit u p = -- &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_hmb_sbit; MOD_2_CASES] THEN
  COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV);;

(* Sums of terms bounded by distinct powers of 2. *)

let P521_HMB_ISUM_POW2_BOUND = prove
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

let P521_HMB_SBIT_SUM = prove
 (`!u n. isum (0..n) (\p. p521_hmb_sbit u p * &2 pow p) =
         &2 * &(u MOD 2 EXP (n + 1)) - (&2 pow (n + 1) - &1)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THENL
   [REWRITE_TAC[p521_hmb_sbit] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[DIV_1] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `u MOD 2 EXP (SUC n + 1) =
                  2 EXP (n + 1) * (u DIV 2 EXP (n + 1)) MOD 2 +
                  u MOD 2 EXP (n + 1)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM MOD_MULT_MOD] THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXP_ADD; EXP_1; ADD1];
      ALL_TAC] THEN
    REWRITE_TAC[p521_hmb_sbit; ADD1; GSYM INT_OF_NUM_CLAUSES; INT_POW_ADD;
                INT_POW_1] THEN
    CONV_TAC INT_RING]);;

(* Position p = 105 * (p DIV 105) + 15 * t + p MOD 15 with t < 7,
   uniquely. *)

let P521_HMB_POS_DECOMP = prove
 (`!p. p = 105 * p DIV 105 + 15 * (p MOD 105) DIV 15 + p MOD 15 /\
       (p MOD 105) DIV 15 < 7 /\ p MOD 15 < 15 /\ p MOD 15 <= p`,
  GEN_TAC THEN
  MP_TAC(SPECL [`p:num`; `105`] DIVISION) THEN
  MP_TAC(SPECL [`p MOD 105`; `15`] DIVISION) THEN
  SUBGOAL_THEN `(p MOD 105) MOD 15 = p MOD 15` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `105 = 15 * 7`; MOD_MOD]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC);;

let P521_HMB_POS_UNIQUE = prove
 (`!m t i. t < 7 /\ i < 15
           ==> (105 * m + 15 * t + i) MOD 15 = i /\
               (105 * m + 15 * t + i) DIV 105 = m /\
               ((105 * m + 15 * t + i) MOD 105) DIV 15 = t`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `7 * m + t` THEN ASM_ARITH_TAC;
    MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `15 * t + i` THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `(105 * m + 15 * t + i) MOD 105 = 15 * t + i`
    SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `m:num` THEN ASM_ARITH_TAC;
      MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `i:num` THEN ASM_ARITH_TAC]]);;

let P521_HMB_POS_BLOCK = prove
 (`!p. p <= 524 ==> p DIV 105 <= 4`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`p:num`; `105`] DIVISION) THEN ASM_ARITH_TAC);;

(* The comb value as a sum over all positions. *)

let P521_HMB_COMB_FLAT = prove
 (`!u m i. m <= 4 /\ i < 15
           ==> p521_hmb_comb u m i =
               isum (0..524)
                (\p. if p MOD 15 = i /\ p DIV 105 = m
                     then p521_hmb_sbit u p * &2 pow (p - i) else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ISUM_RESTRICT_SET] THEN
  SUBGOAL_THEN
   `{p | p IN 0..524 /\ p MOD 15 = i /\ p DIV 105 = m} =
    IMAGE (\t. 105 * m + 15 * t + i) (0..6)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_NUMSEG; LE_0] THEN
    X_GEN_TAC `p:num` THEN EQ_TAC THENL
     [STRIP_TAC THEN EXISTS_TAC `(p MOD 105) DIV 15` THEN
      MP_TAC(SPEC `p:num` P521_HMB_POS_DECOMP) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `t < 7` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[P521_HMB_POS_UNIQUE] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_IMAGE o rand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[p521_hmb_comb; o_DEF] THEN
  REWRITE_TAC[ARITH_RULE `(105 * m + 15 * t + i) - i = 105 * m + 15 * t`]);;

(* Pointwise splitting of conditional terms. *)

let P521_HMB_COND_SPLIT = prove
 (`!P Q R (x:int).
        ~(Q /\ R) /\ (P <=> Q \/ R)
        ==> (if P then x else &0) =
            (if Q then x else &0) + (if R then x else &0)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`P:bool`; `Q:bool`; `R:bool`] THEN
  REWRITE_TAC[] THEN INT_ARITH_TAC);;

let P521_HMB_COND_SPLIT2 = prove
 (`!P Q R (x:int) y.
        ~(Q /\ R) /\ (P <=> Q \/ R) /\ (Q ==> x = &2 * y)
        ==> (if P then x else &0) =
            &2 * (if Q then y else &0) + (if R then x else &0)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`P:bool`; `Q:bool`; `R:bool`] THEN
  REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* The accumulator recurrences, in the order of the code. *)

let P521_HMB_ACC_FIRST = prove
 (`!u. p521_hmb_acc u 14 4 = p521_hmb_comb u 4 14`,
  GEN_TAC THEN SIMP_TAC[P521_HMB_COMB_FLAT; ARITH] THEN
  REWRITE_TAC[p521_hmb_acc] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPEC `p:num` P521_HMB_POS_DECOMP) THEN
  MP_TAC(SPEC `p:num` P521_HMB_POS_BLOCK) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let P521_HMB_ACC_STEP = prove
 (`!u i m. i < 15 /\ m < 4
           ==> p521_hmb_acc u i m =
               p521_hmb_acc u i (m + 1) + p521_hmb_comb u m i`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P521_HMB_COMB_FLAT; LT_IMP_LE] THEN
  REWRITE_TAC[p521_hmb_acc; GSYM ISUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC P521_HMB_COND_SPLIT THEN ARITH_TAC);;

let P521_HMB_ACC_DOUBLE = prove
 (`!u i. i < 14
         ==> p521_hmb_acc u i 4 =
             &2 * p521_hmb_acc u (i + 1) 0 + p521_hmb_comb u 4 i`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[P521_HMB_COMB_FLAT; ARITH_RULE `i < 14 ==> i < 15`;
               LE_REFL] THEN
  REWRITE_TAC[p521_hmb_acc; GSYM ISUM_LMUL; GSYM ISUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC P521_HMB_COND_SPLIT2 THEN
  MP_TAC(SPEC `p:num` P521_HMB_POS_DECOMP) THEN
  MP_TAC(SPEC `p:num` P521_HMB_POS_BLOCK) THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `p - i = SUC(p - (i + 1))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[INT_POW] THEN CONV_TAC INT_RING]);;

(* The final accumulator is the signed-digit value of all 525 digits. *)

let P521_HMB_ACC_FINAL_GEN = prove
 (`!u. u < 2 EXP 525 ==> p521_hmb_acc u 0 0 = &2 * &u - (&2 pow 525 - &1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[p521_hmb_acc; LE_0; SUB_0; ARITH_RULE `0 < a \/ a = 0`] THEN
  REWRITE_TAC[P521_HMB_SBIT_SUM] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN ASM_SIMP_TAC[MOD_LT]);;

let P521_HMB_ACC_FINAL = prove
 (`!s. p521_hmb_acc (p521_hmb_u s) 0 0 = &(p521_hmb_kodd s)`,
  GEN_TAC THEN MP_TAC(SPEC `s:num` P521_HMB_U_BOUNDS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `p521_hmb_u s < 2 EXP 525` ASSUME_TAC THENL
   [UNDISCH_TAC `p521_hmb_u s < 2 EXP 524 + 2 EXP 519` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[P521_HMB_ACC_FINAL_GEN]] THEN
  REWRITE_TAC[GSYM P521_HMB_U_KODD] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Bounds on +/-1-digit sums over the positions of an accumulator.          *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_POW2_SPLIT = prove
 (`!i p. i <= p ==> (&2:int) pow i * &2 pow (p - i) = &2 pow p`,
  SIMP_TAC[GSYM INT_POW_ADD; ARITH_RULE `i <= p ==> i + (p - i) = p`]);;

(* Any accumulator-shaped sum with digits +/-1, the top digit (position
   524, which is in every accumulator) equal to +1 and, for i <= 4, the
   digits at 523, 522, 521, 520 and 519 equal to -1, lies strictly
   between 0 and 2^520. For i >= 5 the scaling by 2^i alone gives the
   upper bound. *)

let P521_HMB_RANGE_GEN = prove
 (`!e i m.
     (!p. p <= 524 ==> e p = &1 \/ e p = -- &1) /\
     e 524 = &1 /\
     (i <= 4 ==> e 523 = -- &1 /\ e 522 = -- &1 /\ e 521 = -- &1 /\
                 e 520 = -- &1 /\ e 519 = -- &1) /\
     i <= 14 /\ m <= 4
     ==> &0 < isum (0..524)
               (\p. if i < p MOD 15 \/ p MOD 15 = i /\ m <= p DIV 105
                    then e p * &2 pow (p - i) else &0) /\
         isum (0..524)
          (\p. if i < p MOD 15 \/ p MOD 15 = i /\ m <= p DIV 105
               then e p * &2 pow (p - i) else &0) < &2 pow 520`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = isum (0..524)
    (\p. if i < p MOD 15 \/ p MOD 15 = i /\ m <= p DIV 105
         then e p * &2 pow (p - i) else &0)` THEN
  ABBREV_TAC `g = \p. if i < p MOD 15 \/ p MOD 15 = i /\ m <= p DIV 105
                      then (e:num->int) p * &2 pow p else &0` THEN
  SUBGOAL_THEN `&2 pow i * S = isum (0..524) g` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S"; "g"] THEN REWRITE_TAC[GSYM ISUM_LMUL] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[INT_MUL_RZERO] THEN
    SUBGOAL_THEN `i <= p` ASSUME_TAC THENL
     [MP_TAC(SPEC `p:num` P521_HMB_POS_DECOMP) THEN ASM_ARITH_TAC;
      MP_TAC(SPECL [`i:num`; `p:num`] P521_HMB_POW2_SPLIT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC INT_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p <= 524 ==> abs((g:num->int) p) <= &2 pow p`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN EXPAND_TAC "g" THEN
    REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[INT_ABS_0; INT_POW_LE; INT_POS] THEN
    FIRST_ASSUM(DISJ_CASES_THEN SUBST1_TAC o C MATCH_MP
     (ASSUME `p <= 524`)) THEN
    REWRITE_TAC[INT_ABS_MUL; INT_ABS_NEG; INT_ABS_NUM; INT_ABS_POW] THEN
    REWRITE_TAC[INT_MUL_LID; INT_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p <= 524 /\ i < p MOD 15 ==> (g:num->int) p = e p * &2 pow p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:num->int) 524 = &2 pow 524` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `i < 14 \/ 14 = i /\ m <= 4` (fun th -> REWRITE_TAC[th])
    THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[INT_MUL_LID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `isum (0..524) g = isum (0..523) g + &2 pow 524`
  SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[ARITH_RULE `524 = SUC 523`; ISUM_CLAUSES_NUMSEG; LE_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:num->int`; `523`] P521_HMB_ISUM_POW2_BOUND) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `p <= 523 ==> p <= 524`]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0:int < S` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&2:int pow i`; `S:int`] (CONJUNCT1 INT_LT_MUL_EQ)) THEN
    SIMP_TAC[INT_POW_LT; INT_ARITH `&0:int < &2`] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `5 <= i` THENL
   [SUBGOAL_THEN `(&2:int) pow 5 * S <= &2 pow i * S` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_RMUL THEN ASM_SIMP_TAC[INT_LT_IMP_LE] THEN
      MATCH_MP_TAC INT_POW_MONO THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC
       `abs(isum (0..523) g) <= &2 pow 524 - &1` THEN
      CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `i <= 4` (fun th -> FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    C MATCH_MP th)) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `isum (0..523) g =
    isum (0..518) g - &2 pow 519 - &2 pow 520 - &2 pow 521 - &2 pow 522 -
    &2 pow 523`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[ARITH_RULE `523 = SUC(SUC(SUC(SUC(SUC 518))))`;
                ISUM_CLAUSES_NUMSEG; LE_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `(g:num->int) 519 = e 519 * &2 pow 519 /\
                  (g:num->int) 520 = e 520 * &2 pow 520 /\
                  (g:num->int) 521 = e 521 * &2 pow 521 /\
                  (g:num->int) 522 = e 522 * &2 pow 522 /\
                  (g:num->int) 523 = e 523 * &2 pow 523`
     (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`g:num->int`; `518`] P521_HMB_ISUM_POW2_BOUND) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `p <= 518 ==> p <= 524`]; ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(&1:int) * S <= &2 pow i * S` MP_TAC THENL
   [MATCH_MP_TAC INT_LE_RMUL THEN ASM_SIMP_TAC[INT_LT_IMP_LE] THEN
    MATCH_MP_TAC INT_POW_LE_1 THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC
     `abs(isum (0..518) g) <= &2 pow 519 - &1` THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The no-doubling property at every mixed addition of the code.            *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_N521_GT = prove
 (`&2 pow 520 < &n_521:int`,
  REWRITE_TAC[n_521] THEN CONV_TAC INT_REDUCE_CONV);;

let P521_HMB_NOT_CONG = prove
 (`!a b:int. &0 < a - b /\ a - b <= &2 pow 520 ==> ~((a == b) (mod &n_521))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `a:int = b` MP_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&n_521:int` THEN
    ASM_REWRITE_TAC[] THEN MP_TAC P521_HMB_N521_GT THEN ASM_INT_ARITH_TAC;
    ASM_INT_ARITH_TAC]);;

(* The top six digits of any valid encoding are +1, -1, -1, -1, -1, -1. *)

let P521_HMB_U_TOPBITS = prove
 (`!u. 2 EXP 524 <= u /\ u < 2 EXP 524 + 2 EXP 519
       ==> p521_hmb_sbit u 524 = &1 /\ p521_hmb_sbit u 523 = -- &1 /\
           p521_hmb_sbit u 522 = -- &1 /\ p521_hmb_sbit u 521 = -- &1 /\
           p521_hmb_sbit u 520 = -- &1 /\ p521_hmb_sbit u 519 = -- &1`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p521_hmb_sbit] THEN
  SUBGOAL_THEN `u DIV 2 EXP 524 = 1 /\ u DIV 2 EXP 523 = 2 /\
                u DIV 2 EXP 522 = 4 /\ u DIV 2 EXP 521 = 8 /\
                u DIV 2 EXP 520 = 16 /\ u DIV 2 EXP 519 = 32`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `u - 2 EXP 524` THEN
    POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV]);;

(* Subtracting twice a comb value from an accumulator containing it gives
   the accumulator-shaped sum with that block's digits negated. *)

let P521_HMB_FLIP = prove
 (`!u i m. i < 15 /\ m <= 4
           ==> p521_hmb_acc u i m - &2 * p521_hmb_comb u m i =
               isum (0..524)
                (\p. if i < p MOD 15 \/ p MOD 15 = i /\ m <= p DIV 105
                     then (if p MOD 15 = i /\ p DIV 105 = m
                           then --(p521_hmb_sbit u p)
                           else p521_hmb_sbit u p) *
                          &2 pow (p - i)
                     else &0)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P521_HMB_COMB_FLAT] THEN
  REWRITE_TAC[p521_hmb_acc; GSYM ISUM_LMUL; GSYM ISUM_SUB_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  ASM_CASES_TAC `p MOD 15 = i /\ p DIV 105 = m` THEN ASM_REWRITE_TAC[] THENL
   [ASM_REWRITE_TAC[LT_REFL; LE_REFL] THEN CONV_TAC INT_RING;
    COND_CASES_TAC THEN CONV_TAC INT_RING]);;

let P521_HMB_FLIP_RANGE = prove
 (`!u i m. 2 EXP 524 <= u /\ u < 2 EXP 524 + 2 EXP 519 /\
           i < 15 /\ m <= 4 /\ ~(i = 14 /\ m = 4)
           ==> &0 < p521_hmb_acc u i m - &2 * p521_hmb_comb u m i /\
               p521_hmb_acc u i m - &2 * p521_hmb_comb u m i < &2 pow 520`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[P521_HMB_FLIP] THEN
  MP_TAC(SPECL
   [`\p. if p MOD 15 = i /\ p DIV 105 = m then --(p521_hmb_sbit u p)
         else p521_hmb_sbit u p`; `i:num`; `m:num`] P521_HMB_RANGE_GEN) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPEC `u:num` P521_HMB_U_TOPBITS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    DISJ_CASES_THEN SUBST1_TAC (SPECL [`u:num`; `p:num`] P521_HMB_SBIT_CASES)
    THEN INT_ARITH_TAC;
    SUBGOAL_THEN `~(14 = i /\ 4 = m)` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    DISCH_TAC THEN
    SUBGOAL_THEN `~(13 = i /\ 4 = m) /\ ~(12 = i /\ 4 = m) /\
                  ~(11 = i /\ 4 = m) /\ ~(10 = i /\ 4 = m) /\
                  ~(9 = i /\ 4 = m)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* Mixed addition of block m < 4 in round i (acc + d(m,i)). *)

let P521_HMB_NO_DOUBLING_STEP = prove
 (`!u i m. 2 EXP 524 <= u /\ u < 2 EXP 524 + 2 EXP 519 /\ i < 15 /\ m < 4
           ==> ~((p521_hmb_acc u i (m + 1) == p521_hmb_comb u m i)
                 (mod &n_521))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC P521_HMB_NOT_CONG THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `m:num`] P521_HMB_FLIP_RANGE) THEN
  ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `m < 4 ==> ~(m = 4)`;
               P521_HMB_ACC_STEP] THEN
  REWRITE_TAC[INT_ARITH `(a + b) - &2 * b:int = a - b`] THEN
  INT_ARITH_TAC);;

(* Mixed addition of the top block after the doubling (2 * acc + d(4,i)). *)

let P521_HMB_NO_DOUBLING_DOUBLE = prove
 (`!u i. 2 EXP 524 <= u /\ u < 2 EXP 524 + 2 EXP 519 /\ i < 14
         ==> ~((&2 * p521_hmb_acc u (i + 1) 0 == p521_hmb_comb u 4 i)
               (mod &n_521))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC P521_HMB_NOT_CONG THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `4`] P521_HMB_FLIP_RANGE) THEN
  ASM_SIMP_TAC[LE_REFL; ARITH_RULE `i < 14 ==> i < 15 /\ ~(i = 14)`;
               P521_HMB_ACC_DOUBLE] THEN
  REWRITE_TAC[INT_ARITH `(a + b) - &2 * b:int = a - b`] THEN
  INT_ARITH_TAC);;

(* The final mixed addition of -G (k' + (-1)), done whatever e is. *)

let P521_HMB_NO_DOUBLING_FIXUP = prove
 (`!u. 2 EXP 524 <= u /\ u < 2 EXP 524 + 2 EXP 519
       ==> ~((p521_hmb_acc u 0 0 == -- &1) (mod &n_521))`,
  GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC P521_HMB_NOT_CONG THEN
  SUBGOAL_THEN `u < 2 EXP 525` ASSUME_TAC THENL
   [UNDISCH_TAC `u < 2 EXP 524 + 2 EXP 519` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ASM_SIMP_TAC[P521_HMB_ACC_FINAL_GEN]] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_LT;
              GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

(* Every accumulator value itself is in (0,2^520), so never the identity. *)

let P521_HMB_ACC_RANGE = prove
 (`!u i m. 2 EXP 524 <= u /\ u < 2 EXP 524 + 2 EXP 519 /\ i < 15 /\ m <= 4
           ==> &0 < p521_hmb_acc u i m /\ p521_hmb_acc u i m < &2 pow 520`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p521_hmb_acc] THEN
  MATCH_MP_TAC P521_HMB_RANGE_GEN THEN
  MP_TAC(SPEC `u:num` P521_HMB_U_TOPBITS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[P521_HMB_SBIT_CASES] THEN ASM_ARITH_TAC);;

(* The same statements about the points. *)

let P521_HMB_ZPOW_EQ = prove
 (`!a b. group_zpow p521_group G_521 a = group_zpow p521_group G_521 b <=>
         (a == b) (mod &n_521)`,
  SIMP_TAC[GROUP_ZPOW_EQ; GENERATOR_IN_GROUP_CARRIER_521;
           GROUP_ELEMENT_ORDER_G521]);;

let P521_HMB_NO_DOUBLING_STEP_GROUP = prove
 (`!u i m. 2 EXP 524 <= u /\ u < 2 EXP 524 + 2 EXP 519 /\ i < 15 /\ m < 4
           ==> ~(group_zpow p521_group G_521 (p521_hmb_acc u i (m + 1)) =
                 group_zpow p521_group G_521 (p521_hmb_comb u m i))`,
  REWRITE_TAC[P521_HMB_ZPOW_EQ; P521_HMB_NO_DOUBLING_STEP]);;

let P521_HMB_NO_DOUBLING_DOUBLE_GROUP = prove
 (`!u i. 2 EXP 524 <= u /\ u < 2 EXP 524 + 2 EXP 519 /\ i < 14
         ==> ~(group_zpow p521_group G_521 (&2 * p521_hmb_acc u (i + 1) 0) =
               group_zpow p521_group G_521 (p521_hmb_comb u 4 i))`,
  REWRITE_TAC[P521_HMB_ZPOW_EQ; P521_HMB_NO_DOUBLING_DOUBLE]);;

let P521_HMB_NO_DOUBLING_FIXUP_GROUP = prove
 (`!u. 2 EXP 524 <= u /\ u < 2 EXP 524 + 2 EXP 519
       ==> ~(group_zpow p521_group G_521 (p521_hmb_acc u 0 0) =
             group_zpow p521_group G_521 (-- &1))`,
  REWRITE_TAC[P521_HMB_ZPOW_EQ; P521_HMB_NO_DOUBLING_FIXUP]);;

(* ------------------------------------------------------------------------- *)
(* Table entries and the signed lookups.                                     *)
(* ------------------------------------------------------------------------- *)

(* The 7-bit index v gathered for block m at round i: bit t of v is      *)
(* tooth t, i.e. bit 105 * m + 15 * t + i of u.                          *)

let p521_hmb_window = new_definition
 `p521_hmb_window u m i =
    nsum (0..6) (\t. ((u DIV 2 EXP (105 * m + 15 * t + i)) MOD 2) * 2 EXP t)`;;

(* The scalar of table entry idx of row m (block m, shift 2^(105 * m)).  *)

let p521_hmb_entry = new_definition
 `p521_hmb_entry m idx =
    &2 pow (105 * m) *
    (&2 pow 90 +
     isum (0..5)
          (\t. (&2 * &((idx DIV 2 EXP t) MOD 2) - &1) * &2 pow (15 * t)))`;;

(* Negate iff the top tooth is 0; the index is then the complement.      *)

let p521_hmb_neg = new_definition
 `p521_hmb_neg u m i <=> p521_hmb_window u m i < 64`;;

let p521_hmb_idx = new_definition
 `p521_hmb_idx u m i =
    if p521_hmb_neg u m i then 63 - p521_hmb_window u m i
    else p521_hmb_window u m i - 64`;;

(* The decoding identity on 7 arbitrary bits, by enumeration. *)

let P521_HMB_DIGIT_DECODE = prove
 (`!b. (!t. t < 7 ==> b t < 2)
       ==> isum (0..6) (\t. (&2 * &(b t) - &1) * &2 pow (15 * t)) =
           (if nsum (0..6) (\t. b t * 2 EXP t) < 64
            then --(&2 pow 90 +
                    isum (0..5)
                     (\t. (&2 * &(((63 - nsum (0..6) (\t. b t * 2 EXP t))
                                   DIV 2 EXP t) MOD 2) - &1) *
                          &2 pow (15 * t)))
            else &2 pow 90 +
                 isum (0..5)
                  (\t. (&2 * &(((nsum (0..6) (\t. b t * 2 EXP t) - 64)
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

let P521_HMB_COMB_ENTRY = prove
 (`!u m i. p521_hmb_comb u m i =
           if p521_hmb_neg u m i
           then --(p521_hmb_entry m (p521_hmb_idx u m i))
           else p521_hmb_entry m (p521_hmb_idx u m i)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `\t. (u DIV 2 EXP (105 * m + 15 * t + i)) MOD 2`
    P521_HMB_DIGIT_DECODE) THEN
  REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
  REWRITE_TAC[p521_hmb_comb; p521_hmb_neg; p521_hmb_idx; p521_hmb_entry;
              p521_hmb_window; p521_hmb_sbit] THEN
  DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `&2 pow (105 * m) *
    isum (0..6)
     (\t. (&2 * &((u DIV 2 EXP (105 * m + 15 * t + i)) MOD 2) - &1) *
          &2 pow (15 * t))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ THEN
    REWRITE_TAC[INT_POW_ADD] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC INT_RING;
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_RING]);;

let P521_HMB_NSUM_BITS_BOUND = prove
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

let P521_HMB_WINDOW_BOUND = prove
 (`!u m i. p521_hmb_window u m i < 128`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_hmb_window] THEN
  MP_TAC(ISPECL [`\t. (u DIV 2 EXP (105 * m + 15 * t + i)) MOD 2`; `6`]
    P521_HMB_NSUM_BITS_BOUND) THEN
  REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let P521_HMB_IDX_BOUND = prove
 (`!u m i. p521_hmb_idx u m i < 64`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `i:num`] P521_HMB_WINDOW_BOUND) THEN
  REWRITE_TAC[p521_hmb_idx; p521_hmb_neg] THEN
  COND_CASES_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The group-level invariants, in the order of the code.                     *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_ZPOW_ADD = prove
 (`!a b. group_mul p521_group (group_zpow p521_group G_521 a)
                              (group_zpow p521_group G_521 b) =
         group_zpow p521_group G_521 (a + b)`,
  SIMP_TAC[GROUP_ZPOW_ADD; GENERATOR_IN_GROUP_CARRIER_521]);;

let P521_HMB_ZPOW_DOUBLE = prove
 (`!a. group_mul p521_group (group_zpow p521_group G_521 a)
                            (group_zpow p521_group G_521 a) =
       group_zpow p521_group G_521 (&2 * a)`,
  REWRITE_TAC[P521_HMB_ZPOW_ADD; INT_ARITH `a + a:int = &2 * a`]);;

let P521_HMB_ZPOW_NEG = prove
 (`!a. group_zpow p521_group G_521 (--a) =
       group_inv p521_group (group_zpow p521_group G_521 a)`,
  SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_521]);;

let P521_HMB_ACC_FIRST_GROUP = prove
 (`!u. group_zpow p521_group G_521 (p521_hmb_acc u 14 4) =
       group_zpow p521_group G_521 (p521_hmb_comb u 4 14)`,
  REWRITE_TAC[P521_HMB_ACC_FIRST]);;

let P521_HMB_ACC_STEP_GROUP = prove
 (`!u i m. i < 15 /\ m < 4
           ==> group_mul p521_group
                 (group_zpow p521_group G_521 (p521_hmb_acc u i (m + 1)))
                 (group_zpow p521_group G_521 (p521_hmb_comb u m i)) =
               group_zpow p521_group G_521 (p521_hmb_acc u i m)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[P521_HMB_ZPOW_ADD] THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC P521_HMB_ACC_STEP THEN
  ASM_REWRITE_TAC[]);;

let P521_HMB_ACC_DOUBLE_GROUP = prove
 (`!u i. i < 14
         ==> group_mul p521_group
               (group_mul p521_group
                 (group_zpow p521_group G_521 (p521_hmb_acc u (i + 1) 0))
                 (group_zpow p521_group G_521 (p521_hmb_acc u (i + 1) 0)))
               (group_zpow p521_group G_521 (p521_hmb_comb u 4 i)) =
             group_zpow p521_group G_521 (p521_hmb_acc u i 4)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P521_HMB_ACC_DOUBLE] THEN
  REWRITE_TAC[P521_HMB_ZPOW_ADD] THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let P521_HMB_COMB_GROUP = prove
 (`!u m i. group_zpow p521_group G_521 (p521_hmb_comb u m i) =
           if p521_hmb_neg u m i
           then group_inv p521_group
                 (group_zpow p521_group G_521
                    (p521_hmb_entry m (p521_hmb_idx u m i)))
           else group_zpow p521_group G_521
                  (p521_hmb_entry m (p521_hmb_idx u m i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P521_HMB_COMB_ENTRY] THEN
  COND_CASES_TAC THEN REWRITE_TAC[P521_HMB_ZPOW_NEG]);;

(* The fixup: acc + (-G) taken iff kf is even, giving kf. *)

let P521_HMB_FIXUP_SCALAR = prove
 (`!s. (if p521_hmb_even s then p521_hmb_acc (p521_hmb_u s) 0 0 + -- &1
        else p521_hmb_acc (p521_hmb_u s) 0 0) = &(p521_hmb_kf s)`,
  GEN_TAC THEN REWRITE_TAC[P521_HMB_ACC_FINAL; P521_HMB_KODD_ALT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let P521_HMB_FIXUP_GROUP = prove
 (`!s. (if p521_hmb_even s
        then group_mul p521_group
               (group_zpow p521_group G_521 (p521_hmb_acc (p521_hmb_u s) 0 0))
               (group_zpow p521_group G_521 (-- &1))
        else group_zpow p521_group G_521 (p521_hmb_acc (p521_hmb_u s) 0 0)) =
       group_zpow p521_group G_521 (&(p521_hmb_kf s))`,
  GEN_TAC THEN REWRITE_TAC[GSYM P521_HMB_FIXUP_SCALAR] THEN
  COND_CASES_TAC THEN REWRITE_TAC[P521_HMB_ZPOW_ADD]);;

(* The fold: negating iff folded gives s * G. *)

let P521_HMB_FOLD_GROUP = prove
 (`!s. (if p521_hmb_fold s
        then group_inv p521_group
               (group_zpow p521_group G_521 (&(p521_hmb_kf s)))
        else group_zpow p521_group G_521 (&(p521_hmb_kf s))) =
       group_pow p521_group G_521 s`,
  GEN_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 GROUP_ZPOW_POW)] THEN
  MP_TAC(SPEC `s:num` P521_HMB_FOLD_CONG) THEN
  REWRITE_TAC[GSYM P521_HMB_ZPOW_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN COND_CASES_TAC THEN
  REWRITE_TAC[P521_HMB_ZPOW_NEG]);;

(* The whole computation, from the final accumulator to s * G. *)

let P521_HMB_FINAL_GROUP = prove
 (`!s. (if p521_hmb_fold s
        then group_inv p521_group
              (if p521_hmb_even s
               then group_mul p521_group
                     (group_zpow p521_group G_521
                        (p521_hmb_acc (p521_hmb_u s) 0 0))
                     (group_zpow p521_group G_521 (-- &1))
               else group_zpow p521_group G_521
                      (p521_hmb_acc (p521_hmb_u s) 0 0))
        else if p521_hmb_even s
        then group_mul p521_group
              (group_zpow p521_group G_521 (p521_hmb_acc (p521_hmb_u s) 0 0))
              (group_zpow p521_group G_521 (-- &1))
        else group_zpow p521_group G_521 (p521_hmb_acc (p521_hmb_u s) 0 0)) =
       group_pow p521_group G_521 s`,
  REWRITE_TAC[P521_HMB_FIXUP_GROUP; P521_HMB_FOLD_GROUP]);;

(* ------------------------------------------------------------------------- *)
(* Affine points of P-521: curve, negation, chord and tangent.               *)
(* ------------------------------------------------------------------------- *)

let P521_HMB_P521_NZ = prove
 (`~(&p_521:int = &0) /\ ~(p_521 = 0) /\ ODD p_521`,
  REWRITE_TAC[INT_OF_NUM_EQ; p_521] THEN CONV_TAC NUM_REDUCE_CONV);;

let P521_HMB_REM_EQ_NUM = prove
 (`!a:int z p. z < p ==> (a rem &p = &z <=> (a == &z) (mod &p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&z:int = &z rem &p`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_LT THEN
    ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT];
    REWRITE_TAC[INT_REM_EQ]]);;

(* Membership of an affine point in the group. *)

let P521_HMB_P521_CURVE = prove
 (`!x y. SOME(x,y) IN group_carrier p521_group <=>
         &0 <= x /\ x < &p_521 /\ &0 <= y /\ y < &p_521 /\
         (y pow 2 == x pow 3 - &3 * x + &b_521) (mod &p_521)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P521_GROUP] THEN
  GEN_REWRITE_TAC LAND_CONV [IN] THEN
  REWRITE_TAC[weierstrass_curve; IN_INTEGER_MOD_RING_CARRIER;
              INTEGER_MOD_RING_CLAUSES; P521_HMB_P521_NZ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[INT_ARITH `x pow 3 + -- &3 * x + b:int = x pow 3 - &3 * x + b`;
              GSYM CONJ_ASSOC]);;

let P521_HMB_P521_Y_NONZERO = prove
 (`!x y. SOME(x,y) IN group_carrier p521_group ==> ~(y = &0)`,
  REWRITE_TAC[P521_HMB_P521_CURVE] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN POP_ASSUM MP_TAC THEN
  MP_TAC(SPEC `x:int` NO_ROOTS_P521) THEN
  MATCH_MP_TAC(TAUT `(p ==> q) ==> ~q ==> p ==> F`) THEN
  CONV_TAC INTEGER_RULE);;

let P521_HMB_P521_2Y_NONZERO = prove
 (`!x y. SOME(x,y) IN group_carrier p521_group
         ==> ~((&2 * y) rem &p_521 = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P521_HMB_P521_Y_NONZERO) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[P521_HMB_P521_CURVE]) THEN
  REWRITE_TAC[INT_REM_EQ_0] THEN STRIP_TAC THEN
  DISCH_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (INTEGER_RULE
     `p divides (a * b:int) ==> coprime(a,p) ==> p divides b`)) THEN
  REWRITE_TAC[GSYM num_coprime; COPRIME_2; P521_HMB_P521_NZ] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INT_DIVIDES_LE) THEN ASM_INT_ARITH_TAC);;

let P521_HMB_WEIERSTRASS_CHORD = prove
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

let P521_HMB_WEIERSTRASS_TANGENT = prove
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

let P521_HMB_P521_CHORD = prove
 (`!a b x1 y1 x2 y2 x3 y3 (l:int).
        group_zpow p521_group G_521 a = SOME(&x1,&y1) /\
        group_zpow p521_group G_521 b = SOME(&x2,&y2) /\
        x3 < p_521 /\ y3 < p_521 /\ ~(x1 = x2) /\
        (l * (&x2 - &x1) == &y2 - &y1) (mod &p_521) /\
        (&x3 == l pow 2 - &x1 - &x2) (mod &p_521) /\
        (&y3 == l * (&x1 - &x3) - &y1) (mod &p_521)
        ==> group_zpow p521_group G_521 (a + b) = SOME(&x3,&y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM P521_HMB_ZPOW_ADD] THEN
  SUBGOAL_THEN
   `SOME(&x1:int,&y1:int) IN group_carrier p521_group /\
    SOME(&x2:int,&y2:int) IN group_carrier p521_group`
  MP_TAC THENL
   [ASM_MESON_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_521]; ALL_TAC] THEN
  REWRITE_TAC[P521_HMB_P521_CURVE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[P521_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_521`; `ring_neg (integer_mod_ring p_521) (&3)`;
    `&b_521:int`; `&x1:int`; `&y1:int`; `&x2:int`; `&y2:int`;
    `l rem &p_521`] P521_HMB_WEIERSTRASS_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P521;
              IN_INTEGER_MOD_RING_CARRIER; P521_HMB_P521_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN ASM_REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[P521_HMB_P521_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[P521_HMB_REM_EQ_NUM] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&y3 == (l:int) * (&x1 - &x3) - &y1) (mod &p_521)`;
    `(&x3 == (l:int) pow 2 - &x1 - &x2) (mod &p_521)`] THEN
  CONV_TAC INTEGER_RULE);;

let P521_HMB_P521_TANGENT = prove
 (`!a x1 y1 x3 y3 (l:int).
        group_zpow p521_group G_521 a = SOME(&x1,&y1) /\
        x3 < p_521 /\ y3 < p_521 /\
        (l * (&2 * &y1) == &3 * &x1 pow 2 - &3) (mod &p_521) /\
        (&x3 == l pow 2 - &2 * &x1) (mod &p_521) /\
        (&y3 == l * (&x1 - &x3) - &y1) (mod &p_521)
        ==> group_zpow p521_group G_521 (&2 * a) = SOME(&x3,&y3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM P521_HMB_ZPOW_DOUBLE] THEN
  SUBGOAL_THEN `SOME(&x1:int,&y1:int) IN group_carrier p521_group`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_521]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_HMB_P521_Y_NONZERO) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_HMB_P521_2Y_NONZERO) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [P521_HMB_P521_CURVE]) THEN
  ASM_REWRITE_TAC[P521_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_521`; `ring_neg (integer_mod_ring p_521) (&3)`;
    `&b_521:int`; `&x1:int`; `&y1:int`; `l rem &p_521`]
   P521_HMB_WEIERSTRASS_TANGENT) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P521;
              IN_INTEGER_MOD_RING_CARRIER; P521_HMB_P521_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_REM_EQ] THEN
  REWRITE_TAC[P521_HMB_P521_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC
     `((l:int) * (&2 * &y1) == &3 * &x1 pow 2 - &3) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  ASM_SIMP_TAC[P521_HMB_REM_EQ_NUM] THEN
  MAP_EVERY UNDISCH_TAC
   [`(&y3 == (l:int) * (&x1 - &x3) - &y1) (mod &p_521)`;
    `(&x3 == (l:int) pow 2 - &2 * &x1) (mod &p_521)`] THEN
  CONV_TAC INTEGER_RULE);;

(* Negation of an affine multiple of G. *)

let P521_HMB_P521_NEG = prove
 (`!a x y. group_zpow p521_group G_521 a = SOME(&x,&y)
           ==> group_zpow p521_group G_521 (--a) = SOME(&x,&(p_521 - y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[P521_HMB_ZPOW_NEG] THEN
  SUBGOAL_THEN `SOME(&x:int,&y:int) IN group_carrier p521_group`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_521]; ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_HMB_P521_Y_NONZERO) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [P521_HMB_P521_CURVE]) THEN
  ASM_REWRITE_TAC[P521_GROUP; weierstrass_neg; option_INJ; PAIR_EQ;
                  INTEGER_MOD_RING_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_LT; INT_OF_NUM_EQ]) THEN
  SUBGOAL_THEN `p_521 - y < p_521 /\ y <= p_521` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[P521_HMB_REM_EQ_NUM] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  CONV_TAC INTEGER_RULE);;

(* The signed selection on affine coordinates. *)

let P521_HMB_COMB_AFFINE = prove
 (`!u m i x y.
        group_zpow p521_group G_521 (p521_hmb_entry m (p521_hmb_idx u m i)) =
        SOME(&x,&y)
        ==> group_zpow p521_group G_521 (p521_hmb_comb u m i) =
            SOME(&x,&(if p521_hmb_neg u m i then p_521 - y else y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[P521_HMB_COMB_ENTRY] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[P521_HMB_P521_NEG]);;

(* ------------------------------------------------------------------------- *)
(* Proving the coordinates of the table entries.                             *)
(* ------------------------------------------------------------------------- *)

let p521_hmb_p = dest_numeral(rand(concl p_521));;

let p521_hmb_mod a =
  let r = mod_num a p521_hmb_p in if r </ num 0 then r +/ p521_hmb_p else r;;

let p521_hmb_inv a =
  let rec egcd a b =
    if b =/ num 0 then (a,num 1,num 0) else
    let q = quo_num a b in
    let (g,s,t) = egcd b (a -/ q */ b) in (g,t,s -/ q */ t) in
  let (g,s,_) = egcd (p521_hmb_mod a) p521_hmb_p in
  if g =/ num 1 then p521_hmb_mod s else failwith "p521_hmb_inv";;

let p521_hmb_int_tm n =
  if n </ num 0
  then mk_comb(`(--):int->int`,mk_comb(`(&):num->int`,mk_numeral(minus_num n)))
  else mk_comb(`(&):num->int`,mk_numeral n);;

let p521_hmb_isub = mk_binop `(-):int->int->int`
and p521_hmb_imul = mk_binop `( * ):int->int->int`
and p521_hmb_ipow2 t = mk_binop `(pow):int->num->int` t `2`;;

let rec p521_hmb_eval tm =
  match tm with
    Comb(Const("int_of_num",_),n) -> dest_numeral n
  | Comb(Const("int_neg",_),x) -> minus_num(p521_hmb_eval x)
  | Comb(Comb(Const("int_add",_),x),y) -> p521_hmb_eval x +/ p521_hmb_eval y
  | Comb(Comb(Const("int_sub",_),x),y) -> p521_hmb_eval x -/ p521_hmb_eval y
  | Comb(Comb(Const("int_mul",_),x),y) -> p521_hmb_eval x */ p521_hmb_eval y
  | Comb(Comb(Const("int_pow",_),x),n) ->
        power_num (p521_hmb_eval x) (dest_numeral n)
  | _ -> failwith "p521_hmb_eval";;

let P521_HMB_CONG_WITNESS = prove
 (vsubst [mk_numeral p521_hmb_p,`P:num`]
   `!a b d:int. a - b = &P * d ==> (a == b) (mod &p_521)`,
  REWRITE_TAC[int_congruent; p_521] THEN MESON_TAC[]);;

let p521_hmb_cong_prove a b =
  let df = p521_hmb_eval a -/ p521_hmb_eval b in
  let d = quo_num df p521_hmb_p in
  if not (df =/ d */ p521_hmb_p) then failwith "p521_hmb_cong_prove" else
  let tm = mk_eq(p521_hmb_isub a b,
                 p521_hmb_imul (mk_comb(`(&):num->int`,mk_numeral p521_hmb_p))
                               (p521_hmb_int_tm d)) in
  MATCH_MP P521_HMB_CONG_WITNESS (EQT_ELIM(INT_REDUCE_CONV tm));;

let p521_hmb_lt_p n =
  EQT_ELIM((REWRITE_CONV[p_521] THENC NUM_REDUCE_CONV)
           (mk_binop `(<):num->num->bool` (mk_numeral n) `p_521`));;

let p521_hmb_dest_pt th =
  let l,r = dest_eq(concl th) in
  let x,y = dest_pair(rand r) in
  (rand l,dest_numeral(rand x),dest_numeral(rand y));;

let p521_hmb_mk_num n = mk_comb(`(&):num->int`,mk_numeral n);;

let P521_HMB_CHORD_RULE th1 th2 =
  let _,x1,y1 = p521_hmb_dest_pt th1 and _,x2,y2 = p521_hmb_dest_pt th2 in
  if x1 =/ x2 then failwith "P521_HMB_CHORD_RULE: equal x coordinates" else
  let l = p521_hmb_mod ((y2 -/ y1) */ p521_hmb_inv (x2 -/ x1)) in
  let x3 = p521_hmb_mod (l */ l -/ x1 -/ x2) in
  let y3 = p521_hmb_mod (l */ (x1 -/ x3) -/ y1) in
  let tl = p521_hmb_int_tm l
  and tx1 = p521_hmb_mk_num x1 and ty1 = p521_hmb_mk_num y1
  and tx2 = p521_hmb_mk_num x2 and ty2 = p521_hmb_mk_num y2
  and tx3 = p521_hmb_mk_num x3 and ty3 = p521_hmb_mk_num y3 in
  let c1 = p521_hmb_cong_prove (p521_hmb_imul tl (p521_hmb_isub tx2 tx1))
                               (p521_hmb_isub ty2 ty1)
  and c2 = p521_hmb_cong_prove tx3
             (p521_hmb_isub (p521_hmb_isub (p521_hmb_ipow2 tl) tx1) tx2)
  and c3 = p521_hmb_cong_prove ty3
             (p521_hmb_isub (p521_hmb_imul tl (p521_hmb_isub tx1 tx3)) ty1)
  and ne = EQF_ELIM(NUM_EQ_CONV(mk_eq(mk_numeral x1,mk_numeral x2))) in
  let th = MATCH_MP P521_HMB_P521_CHORD
    (end_itlist CONJ
      [th1;th2;p521_hmb_lt_p x3;p521_hmb_lt_p y3;ne;c1;c2;c3]) in
  CONV_RULE(LAND_CONV(RAND_CONV INT_ADD_CONV)) th;;

let P521_HMB_TANGENT_RULE th1 =
  let _,x1,y1 = p521_hmb_dest_pt th1 in
  let l = p521_hmb_mod
    ((num 3 */ x1 */ x1 -/ num 3) */ p521_hmb_inv (num 2 */ y1)) in
  let x3 = p521_hmb_mod (l */ l -/ num 2 */ x1) in
  let y3 = p521_hmb_mod (l */ (x1 -/ x3) -/ y1) in
  let tl = p521_hmb_int_tm l
  and tx1 = p521_hmb_mk_num x1 and ty1 = p521_hmb_mk_num y1
  and tx3 = p521_hmb_mk_num x3 and ty3 = p521_hmb_mk_num y3
  and two = p521_hmb_mk_num (num 2) and three = p521_hmb_mk_num (num 3) in
  let c1 = p521_hmb_cong_prove (p521_hmb_imul tl (p521_hmb_imul two ty1))
             (p521_hmb_isub (p521_hmb_imul three (p521_hmb_ipow2 tx1)) three)
  and c2 = p521_hmb_cong_prove tx3
             (p521_hmb_isub (p521_hmb_ipow2 tl) (p521_hmb_imul two tx1))
  and c3 = p521_hmb_cong_prove ty3
             (p521_hmb_isub (p521_hmb_imul tl (p521_hmb_isub tx1 tx3)) ty1) in
  let th = MATCH_MP P521_HMB_P521_TANGENT
    (end_itlist CONJ [th1;p521_hmb_lt_p x3;p521_hmb_lt_p y3;c1;c2;c3]) in
  CONV_RULE(LAND_CONV(RAND_CONV INT_MUL_CONV)) th;;

let P521_HMB_NEG_RULE th =
  CONV_RULE(LAND_CONV(RAND_CONV INT_REDUCE_CONV) THENC
            RAND_CONV(RAND_CONV(RAND_CONV(RAND_CONV
             (LAND_CONV(REWR_CONV p_521) THENC NUM_SUB_CONV)))))
           (MATCH_MP P521_HMB_P521_NEG th);;

let P521_HMB_G_THM = prove
 (mk_eq(`group_zpow p521_group G_521 (&1)`,rand(concl G_521)),
  SIMP_TAC[GROUP_ZPOW_1; GENERATOR_IN_GROUP_CARRIER_521] THEN
  REWRITE_TAC[G_521]);;

let P521_HMB_NEG_G_THM = P521_HMB_NEG_RULE P521_HMB_G_THM;;

let p521_hmb_pow2 =
  let arr = Array.make 511 P521_HMB_G_THM and n = ref 1 in
  fun k ->
    if k < 0 || k > 510 then failwith "p521_hmb_pow2: out of range" else
    (while !n <= k do
       arr.(!n) <- P521_HMB_TANGENT_RULE arr.(!n - 1); n := !n + 1
     done;
     arr.(k));;

let rec p521_hmb_lowbit i =
  if i land 1 = 1 then 0 else 1 + p521_hmb_lowbit (i lsr 1);;

let p521_hmb_row =
  let cache = Array.make 5 [||] in
  fun m ->
    if m < 0 || m > 4 then failwith "p521_hmb_row: out of range" else
    if Array.length cache.(m) > 0 then cache.(m) else
    let b = 105 * m in
    let e0 = itlist
     (fun t th ->
        P521_HMB_CHORD_RULE th
         (P521_HMB_NEG_RULE (p521_hmb_pow2 (b + 15 * t))))
     (rev(0--5)) (p521_hmb_pow2 (b + 90)) in
    let arr = Array.make 64 e0 in
    for idx = 1 to 63 do
      let t0 = p521_hmb_lowbit idx in
      arr.(idx) <- P521_HMB_CHORD_RULE arr.(idx - 1 lsl t0)
                                       (p521_hmb_pow2 (b + 15 * t0 + 1))
    done;
    cache.(m) <- arr; arr;;

let P521_HMB_ENTRY_EVAL_CONV =
  REWRITE_CONV[p521_hmb_entry] THENC
  DEPTH_CONV NUM_RED_CONV THENC
  ONCE_DEPTH_CONV EXPAND_ISUM_CONV THENC
  DEPTH_CONV NUM_RED_CONV THENC INT_REDUCE_CONV;;

let P521_HMB_ENTRY_THM =
  let cache = Hashtbl.create 400 in
  fun m idx ->
    try Hashtbl.find cache (m,idx) with Not_found ->
    if m < 0 || m > 4 || idx < 0 || idx >= 64
    then failwith "P521_HMB_ENTRY_THM: out of range" else
    let th = (p521_hmb_row m).(idx) in
    let eth = P521_HMB_ENTRY_EVAL_CONV
     (list_mk_comb(`p521_hmb_entry`,
                   [mk_small_numeral m; mk_small_numeral idx])) in
    let th' = CONV_RULE(LAND_CONV(RAND_CONV(REWR_CONV(SYM eth)))) th in
    Hashtbl.add cache (m,idx) th'; th';;
