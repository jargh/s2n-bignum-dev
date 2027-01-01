(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The mathematics of x86 p521_jscalarmuldouble_VARIABLE_TIME                *)
(* (machine-independent): one doubling chain in the slope coordinates of the *)
(* previous p521_jscalarmul (v5j_state, the routines dbl and add, in         *)
(* x86/proofs/utils/p521_jscalarmuldouble_routines.ml) for                   *)
(* n * P + m * G, with the wNAF digits of common/p521_scalarmuldouble.ml     *)
(* (width 7 for n', 10 for m', each multiplied by (-1)^i and by the sign of  *)
(* its flip) stored as signed 16-bit halves of one dword per position, the   *)
(* table of P at the common scale F and the static table of G brought to F.  *)
(* Every point of the chain is a multiple of the generator G_521 (the group  *)
(* is cyclic); an exceptional addition (equal or opposite points) gives a z  *)
(* coordinate zero, and so does every later operation (z = 0 is absorbing).  *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp521.ml";;
needs "Library/isum.ml";;
needs "common/p521_scalarmuldouble.ml";;
needs "x86/proofs/utils/p521_jscalarmuldouble_routines.ml";;

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* The stored digits and the exponent of the accumulator.                    *)
(* ------------------------------------------------------------------------- *)

(* the sign of the stored digit at position i: negated iff i is odd xor the
   flip f *)
let v5d_sgn = new_definition
 `v5d_sgn (f:bool) (i:num) = if ODD i <=> f then &1 else -- &1:int`;;

let v5d_digit = new_definition
 `v5d_digit w k f i = v5d_sgn f i * p521_wnaf_digit w k i`;;

(* the exponent (of G_521) of the accumulator after the positions i .. 521,
   for P = G_521^kp: the chain doubles with negation, so position j counts
   with the factor (-2)^(j - i) *)
let v5d_exp = new_definition
 `v5d_exp kp np fp mp fg i =
    isum (i..521)
     (\j. (-- &2) pow (j - i) *
          (kp * v5d_digit 7 np fp j + v5d_digit 10 mp fg j))`;;

let V5D_EXP_522 = prove
 (`!kp np fp mp fg. v5d_exp kp np fp mp fg 522 = &0`,
  REWRITE_TAC[v5d_exp] THEN SIMP_TAC[ISUM_TRIV_NUMSEG; ARITH]);;

let V5D_EXP_STEP = prove
 (`!kp np fp mp fg i.
     i <= 521
     ==> v5d_exp kp np fp mp fg i =
         -- &2 * v5d_exp kp np fp mp fg (i + 1) +
         (kp * v5d_digit 7 np fp i + v5d_digit 10 mp fg i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[v5d_exp] THEN
  ASM_SIMP_TAC[ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_LID; GSYM ISUM_LMUL] THEN
  GEN_REWRITE_TAC LAND_CONV [INT_ADD_SYM] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `j - i = SUC(j - (i + 1))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[INT_POW] THEN INT_ARITH_TAC]);;

(* all digits above t zero: the exponent after position t + 1 is zero *)
let V5D_EXP_ZERO_ABOVE = prove
 (`!kp np fp mp fg t.
     (!j. t < j /\ j <= 521
          ==> v5d_digit 7 np fp j = &0 /\ v5d_digit 10 mp fg j = &0)
     ==> v5d_exp kp np fp mp fg (t + 1) = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[v5d_exp] THEN
  MATCH_MP_TAC ISUM_EQ_0_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]] THEN INT_ARITH_TAC);;

(* the start: all digits above t zero *)
let V5D_EXP_TOP = prove
 (`!kp np fp mp fg t.
     t <= 521 /\
     (!j. t < j /\ j <= 521
          ==> v5d_digit 7 np fp j = &0 /\ v5d_digit 10 mp fg j = &0)
     ==> v5d_exp kp np fp mp fg t =
         kp * v5d_digit 7 np fp t + v5d_digit 10 mp fg t`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[V5D_EXP_STEP] THEN
  ASM_SIMP_TAC[V5D_EXP_ZERO_ABOVE] THEN INT_ARITH_TAC);;

let V5D_SGN_POW = prove
 (`!f j. (-- &2) pow j * v5d_sgn f j = (if f then -- &1 else &1) * &2 pow j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[v5d_sgn] THEN
  REWRITE_TAC[INT_POW_NEG] THEN
  ASM_CASES_TAC `EVEN j` THEN ASM_REWRITE_TAC[GSYM NOT_EVEN] THEN
  BOOL_CASES_TAC `f:bool` THEN REWRITE_TAC[] THEN INT_ARITH_TAC);;

(* the value of the exponent after the whole chain *)
let V5D_EXP_0 = prove
 (`!kp np fp mp fg.
     np < 2 EXP 521 /\ mp < 2 EXP 521
     ==> v5d_exp kp np fp mp fg 0 =
         kp * (if fp then -- &1 else &1) * &np +
         (if fg then -- &1 else &1) * &mp`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[v5d_exp; v5d_digit; SUB_0] THEN
  TRANS_TAC EQ_TRANS
   `isum (0..521)
     (\j. (kp * (if fp then -- &1 else &1)) * (p521_wnaf_digit 7 np j * &2 pow j) +
          (if fg then -- &1 else &1) * (p521_wnaf_digit 10 mp j * &2 pow j))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(SPECL [`fp:bool`; `j:num`] V5D_SGN_POW) THEN
    MP_TAC(SPECL [`fg:bool`; `j:num`] V5D_SGN_POW) THEN
    CONV_TAC INT_RING;
    REWRITE_TAC[ISUM_ADD_NUMSEG; ISUM_LMUL] THEN
    MP_TAC(SPECL [`7`; `np:num`] P521_WNAF_VALUE) THEN
    MP_TAC(SPECL [`10`; `mp:num`] P521_WNAF_VALUE) THEN
    ASM_REWRITE_TAC[ARITH] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The digits: small, odd or zero, the digit at position 0.                  *)
(* ------------------------------------------------------------------------- *)

let V5D_SGN_CASES = prove
 (`!f i. v5d_sgn f i = &1 \/ v5d_sgn f i = -- &1`,
  REWRITE_TAC[v5d_sgn] THEN MESON_TAC[]);;

let V5D_DIGIT_BOUND = prove
 (`!w k f i. 2 <= w ==> abs(v5d_digit w k f i) < &2 pow (w - 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[v5d_digit] THEN
  DISJ_CASES_THEN SUBST1_TAC (SPECL [`f:bool`; `i:num`] V5D_SGN_CASES) THEN
  REWRITE_TAC[INT_MUL_LID; INT_MUL_LNEG; INT_ABS_NEG] THEN
  ASM_SIMP_TAC[P521_WNAF_DIGIT_BOUND]);;

let V5D_DIGIT_ZERO = prove
 (`!w k f i. v5d_digit w k f i = &0 <=> p521_wnaf_digit w k i = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[v5d_digit] THEN
  DISJ_CASES_THEN SUBST1_TAC (SPECL [`f:bool`; `i:num`] V5D_SGN_CASES) THEN
  INT_ARITH_TAC);;

let V5D_DIGIT_CASES = prove
 (`!w k f i.
     2 <= w /\ ~(v5d_digit w k f i = &0)
     ==> ?e. e < 2 EXP (w - 2) /\
             (v5d_digit w k f i = &(2 * e + 1) \/
              v5d_digit w k f i = --(&(2 * e + 1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[V5D_DIGIT_ZERO] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P521_WNAF_DIGIT_CASES) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  REWRITE_TAC[v5d_digit] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISJ_CASES_THEN SUBST1_TAC (SPECL [`f:bool`; `i:num`] V5D_SGN_CASES) THEN
  INT_ARITH_TAC);;

let V5D_WNAF_DIGIT_0 = prove
 (`!w k. 2 <= w ==> (p521_wnaf_digit w k 0 = &0 <=> EVEN k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p521_wnaf_digit; p521_wnaf_win] THEN
  SUBGOAL_THEN `ODD(k MOD 2 EXP w) <=> ODD k` SUBST1_TAC THENL
   [SUBGOAL_THEN `w = SUC(w - 1)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ODD_MOD_POW2; NOT_SUC]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM NOT_ODD] THEN ASM_CASES_TAC `ODD k` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `0`] P521_WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[p521_wnaf_win] THEN
  SUBGOAL_THEN `ODD(k MOD 2 EXP w)` ASSUME_TAC THENL
   [SUBGOAL_THEN `w = SUC(w - 1)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[ODD_MOD_POW2; NOT_SUC]];
    ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN COND_CASES_TAC THENL
   [REWRITE_TAC[INT_ARITH `a - b:int = &0 <=> a = b`; INT_OF_NUM_POW;
                INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
    REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_MESON_TAC[ODD]]);;

(* ------------------------------------------------------------------------- *)
(* The group: every point a multiple of G_521; the final exponent.           *)
(* ------------------------------------------------------------------------- *)

let V5D_CYCLIC = prove
 (`!P. P IN group_carrier p521_group
       ==> ?kp. P = group_zpow p521_group G_521 kp`,
  GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
   [GSYM GENERATED_P521_GROUP] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING; GENERATOR_IN_GROUP_CARRIER_521;
           IN_ELIM_THM] THEN
  MESON_TAC[]);;

let V5D_ZPOW_CONG = prove
 (`!a b. (a == b) (mod &n_521)
         ==> group_zpow p521_group G_521 a = group_zpow p521_group G_521 b`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_ZPOW_EQ; GENERATOR_IN_GROUP_CARRIER_521;
               GROUP_ELEMENT_ORDER_G521]);;

(* n' the odd one of k and n_521 - k (flip iff k is even), m' the even one of
   l and n_521 - l (flip iff l is odd): the exponent after the chain is that
   of n * P + m * G *)
let V5D_EXP_FINAL = prove
 (`!kp n m.
     group_zpow p521_group G_521
      (v5d_exp kp (if EVEN(n MOD n_521) then n_521 - n MOD n_521 else n MOD n_521)
                  (EVEN(n MOD n_521))
                  (if ODD(m MOD n_521) then n_521 - m MOD n_521 else m MOD n_521)
                  (ODD(m MOD n_521)) 0) =
     group_mul p521_group
      (group_pow p521_group (group_zpow p521_group G_521 kp) n)
      (group_pow p521_group G_521 m)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `n MOD n_521 < n_521 /\ m MOD n_521 < n_521` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; n_521] THEN ARITH_TAC; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) V5D_EXP_0 o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN COND_CASES_TAC THEN
    MAP_EVERY UNDISCH_TAC [`n MOD n_521 < n_521`; `m MOD n_521 < n_521`] THEN
    REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[GSYM GROUP_ZPOW_POW; GROUP_ZPOW_MUL; GENERATOR_IN_GROUP_CARRIER_521;
           GROUP_ZPOW] THEN
  SIMP_TAC[GSYM GROUP_ZPOW_MUL; GSYM GROUP_ZPOW_ADD;
           GENERATOR_IN_GROUP_CARRIER_521] THEN
  MATCH_MP_TAC V5D_ZPOW_CONG THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(a:int == n) (mod p) /\ (b == m) (mod p)
    ==> (kp * a + b == kp * n + m) (mod p)`) THEN
  CONJ_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE; GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_MUL_LID; INT_CONG_LREM; INT_CONG_REFL] THEN
  REWRITE_TAC[INT_ARITH `--(&1) * (a - b):int = b - a`] THEN
  MATCH_MP_TAC(INTEGER_RULE `(a:int == x) (mod p) ==> (a - p == x) (mod p)`) THEN
  REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL]);;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The dword of a position: the 16-bit two's complement digit of n' (width   *)
(* 7) plus 2^16 times that of m' (width 10); the 522 dwords as a number.     *)
(* ------------------------------------------------------------------------- *)

let v5d_w16 = new_definition
 `v5d_w16 (d:int) = val(iword d:int16)`;;

let v5d_dw = new_definition
 `v5d_dw dp dg = v5d_w16 dp + 65536 * v5d_w16 dg`;;

let v5d_dwords = define
 `(v5d_dwords np fp mp fg 0 = 0) /\
  (v5d_dwords np fp mp fg (SUC i) =
     v5d_dwords np fp mp fg i +
     2 EXP (32 * i) * v5d_dw (v5d_digit 7 np fp i) (v5d_digit 10 mp fg i))`;;

(* ------------------------------------------------------------------------- *)
(* The let-chain of the routine j2s (the Jacobian point (X, Y, Z) at the     *)
(* scale f plus an entry, then the chain state of the sum), as computed from *)
(* its code by the generator.                                                *)
(* ------------------------------------------------------------------------- *)

let v5d_chain_j2s = new_definition
 `v5d_chain_j2s (w_JX_0:int) (w_Yst_0:int) (w_Zst_0:int) (w_x2_0:int) (w_y2_0:int) =
    let w_s_1_0 = (w_Zst_0 pow 2) rem &p_521 in
    let w_m_2_0 = (w_x2_0 * w_s_1_0 - w_JX_0) rem &p_521 in
    let w_m_3_0 = (w_y2_0 * w_Zst_0) rem &p_521 in
    let w_m_4_0 = (w_m_3_0 * w_s_1_0 - w_Yst_0) rem &p_521 in
    let w_s_5_0 = (w_m_2_0 pow 2) rem &p_521 in
    let w_m_6_0 = (w_m_2_0 * w_s_5_0) rem &p_521 in
    let w_m_7_0 = (w_JX_0 * w_s_5_0) rem &p_521 in
    let w_s_8_0 = (w_m_4_0 pow 2 - w_m_6_0 - &2 * w_m_7_0) rem &p_521 in
    let w_l_9_0 = (w_m_7_0 - w_s_8_0) rem &p_521 in
    let w_m_10_0 = (w_Yst_0 * w_m_6_0) rem &p_521 in
    let w_Y_0 = (w_m_4_0 * w_l_9_0 - w_m_10_0) rem &p_521 in
    let w_Z_0 = (w_m_2_0 * w_Zst_0) rem &p_521 in
    let w_l_11_0 = (w_l_9_0 + w_m_6_0) rem &p_521 in
    let w_m_12_0 = (w_l_9_0 * w_l_11_0) rem &p_521 in
    let w_l_13_0 = (w_m_4_0 + w_Y_0) rem &p_521 in
    let w_k_0 = (w_Y_0 pow 2) rem &p_521 in
    let w_s_14_0 = (w_l_13_0 pow 2 - w_s_8_0 - w_m_6_0 - &2 * w_m_7_0 - w_k_0 - w_m_12_0) rem &p_521 in
    let w_nu_0 = (w_s_14_0 * &3432398830065304857490950399540696608634717650071652704697231729592771591698828026061279820330727277488648155695740429018560993999858321906287014145557528576) rem &p_521 in
    let w_m_0 = (w_nu_0 pow 2) rem &p_521 in
    let w_Un_0 = (&6 * w_s_8_0 * w_k_0 - &2 * w_m_0) rem &p_521 in
    (w_nu_0,w_m_0,w_Un_0,w_k_0,w_Y_0,w_Z_0)`;;

(* ------------------------------------------------------------------------- *)
(* The routine j2s: a Jacobian point Q = (X, Y, Z) at the scale f plus an    *)
(* entry T = (xe, ye) at the scale f (the mixed addition 8M + 3S), then the  *)
(* chain state of Q + T by the tangent identity (as the second half of the   *)
(* merged addition of p521_jscalarmul, V5J_ADD_CORE, with R = Q unscaled).   *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;

let V5D_J2S_CORE = prove
 (`!xr yr xt yt lam x3 y3 s f X Y Z xe ye zz h yz r hh J V X3 Dn YJ Y3 Z3
    DJn w rY k3 q nu3.
     (lam * (xt - xr) == yt - yr) (mod &p_521) /\
     (x3 == lam pow 2 - xr - xt) (mod &p_521) /\
     (y3 == lam * (xr - x3) - yr) (mod &p_521) /\
     (&3 * x3 pow 2 - &3 == &2 * lam * --y3 + (x3 - xr) * (x3 - xt))
     (mod &p_521) /\
     (X == xr * s pow 2) (mod &p_521) /\ (Y == yr * s pow 3) (mod &p_521) /\
     (s == f * Z) (mod &p_521) /\
     (xe == xt * f pow 2) (mod &p_521) /\ (ye == yt * f pow 3) (mod &p_521) /\
     (zz == Z pow 2) (mod &p_521) /\
     (h == xe * zz - X) (mod &p_521) /\
     (yz == ye * Z) (mod &p_521) /\
     (r == yz * zz - Y) (mod &p_521) /\
     (hh == h pow 2) (mod &p_521) /\
     (J == h * hh) (mod &p_521) /\
     (V == X * hh) (mod &p_521) /\
     (X3 == r pow 2 - J - &2 * V) (mod &p_521) /\
     (Dn == V - X3) (mod &p_521) /\
     (YJ == Y * J) (mod &p_521) /\
     (Y3 == r * Dn - YJ) (mod &p_521) /\
     (Z3 == h * Z) (mod &p_521) /\
     (DJn == Dn + J) (mod &p_521) /\
     (w == Dn * DJn) (mod &p_521) /\
     (rY == r + Y3) (mod &p_521) /\
     (k3 == Y3 pow 2) (mod &p_521) /\
     (q == rY pow 2 - X3 - J - &2 * V - k3 - w) (mod &p_521) /\
     (&2 * nu3 == q) (mod &p_521)
     ==> (h == (xt - xr) * s pow 2) (mod &p_521) /\
         (X3 == x3 * (f * Z3) pow 2) (mod &p_521) /\
         (Y3 == y3 * (f * Z3) pow 3) (mod &p_521) /\
         (&2 * nu3 == &3 * (f * Z3) pow 4 - &3 * X3 pow 2) (mod &p_521)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(xe * zz == xt * s pow 2) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`xe:int`; `zz:int`; `s:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(h == (xt - xr) * s pow 2) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`h:int`; `xe * zz`; `X:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(yz * zz == yt * s pow 3) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`yz:int`; `ye:int`; `zz:int`; `s:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(r == (yt - yr) * s pow 3) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`r:int`; `yz * zz`; `Y:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(r == lam * s * h) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`r:int`; `lam * (xt - xr)`; `h:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(q == &2 * r * Y3 - w) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`q:int`; `rY:int`; `k3:int`; `X3:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(V == xr * (s * h) pow 2) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`V:int`; `X:int`; `hh:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(J == h pow 3) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`J:int`; `hh:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(YJ == yr * s pow 3 * h pow 3) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`YJ:int`; `Y:int`; `J:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(J == (xt - xr) * (s * h) pow 2) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`J:int`; `h:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(r pow 2 == lam pow 2 * (s * h) pow 2) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`r:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(X3 == x3 * (s * h) pow 2) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`X3:int`; `r pow 2`; `V:int`; `J:int`; `x3:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Dn == (xr - x3) * (s * h) pow 2) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`Dn:int`; `V:int`; `X3:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(Y3 == y3 * (s * h) pow 3) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`Y3:int`; `r:int`; `Dn:int`; `YJ:int`; `y3:int`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(DJn == (xt - x3) * (s * h) pow 2) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`DJn:int`; `Dn:int`; `J:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(w == (x3 - xr) * (x3 - xt) * (s * h) pow 4) (mod &p_521)`
  ASSUME_TAC THENL
   [V5J_ICONG_TAC [`w:int`; `Dn:int`; `DJn:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(q == (&2 * lam * y3 - (x3 - xr) * (x3 - xt)) * (s * h) pow 4)
                (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`q:int`; `r:int`; `Y3:int`; `w:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(f * Z3 == s * h) (mod &p_521)` ASSUME_TAC THENL
   [V5J_ICONG_TAC [`Z3:int`; `s:int`]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [V5J_ICONG_TAC [`X3:int`; `f * Z3`];
    V5J_ICONG_TAC [`Y3:int`; `f * Z3`];
    V5J_ICONG_TAC [`&2 * nu3`; `q:int`; `X3:int`; `f * Z3`;
                   `&3 * x3 pow 2 - &3`]]);;

(* The routine j2s: Q (X, Y at the scale f Z) plus T (at the scale f), with
   distinct x, gives the state of Q + T at the scale f. *)
let V5D_STATE_J2S = prove
 (`!f Q R X Y Z xe ye nu3 m3 un3 k3 y3 z3.
     Q IN group_carrier p521_group /\ R IN group_carrier p521_group /\
     v5j_pt (f * Z) Q (X,Y) /\ v5j_pt f R (xe,ye) /\
     ~(Q = R) /\ ~(Q = group_inv p521_group R) /\
     v5d_chain_j2s X Y Z xe ye = (nu3,m3,un3,k3,y3,z3)
     ==> v5j_state f (group_mul p521_group Q R) (nu3,m3,un3,k3,y3,z3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  V5J_UNFOLD_TAC v5d_chain_j2s `v5d_chain_j2s X Y Z xe ye` THEN
  V5J_OUTPUTS_TAC THEN V5J_REMCONGS_TAC THEN
  V5J_PT_CHOOSE_TAC `Q:(int#int)option` `xr:int` `yr:int` THEN
  V5J_PT_CHOOSE_TAC `R:(int#int)option` `xt:int` `yt:int` THEN
  SUBGOAL_THEN `~(xr:int = xt)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`xr:int`; `yr:int`; `xt:int`; `yt:int`] V5J_P521_SAME_X) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `SOME(xr:int,yr:int) IN group_carrier p521_group /\
                SOME(xt:int,yt:int) IN group_carrier p521_group`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`xr:int`; `yr:int`; `xt:int`; `yt:int`] V5J_P521_ADD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `lam:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x3a:int` (X_CHOOSE_THEN `y3a:int` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `~((xt - xr == &0) (mod &p_521))` ASSUME_TAC THENL
   [UNDISCH_TAC `~(xr:int = xt)` THEN
    MP_TAC(SPECL [`xr:int`; `xt:int`] V5J_REDUCED_CONG) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[P521_HMB_P521_CURVE]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[INTEGER_RULE `(xt - xr == &0) (mod p) <=> (xr == xt) (mod p)`] THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(SPECL [`xr:int`; `yr:int`; `xt:int`; `yt:int`; `lam:int`; `x3a:int`;
                `y3a:int`] V5J_CHORD_TAN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SOME(xr:int,yr:int) IN group_carrier p521_group` THEN
    UNDISCH_TAC `SOME(xt:int,yt:int) IN group_carrier p521_group` THEN
    REWRITE_TAC[P521_HMB_P521_CURVE] THEN MESON_TAC[];
    DISCH_TAC] THEN
  MP_TAC(SPECL
   [`xr:int`; `yr:int`; `xt:int`; `yt:int`; `lam:int`; `x3a:int`; `y3a:int`;
    `f * Z:int`; `f:int`; `X:int`; `Y:int`; `Z:int`; `xe:int`; `ye:int`;
    `w_s_1_0:int`; `w_m_2_0:int`; `w_m_3_0:int`; `w_m_4_0:int`; `w_s_5_0:int`;
    `w_m_6_0:int`; `w_m_7_0:int`; `w_s_8_0:int`; `w_l_9_0:int`; `w_m_10_0:int`;
    `w_Y_0:int`; `w_Z_0:int`; `w_l_11_0:int`; `w_m_12_0:int`; `w_l_13_0:int`;
    `w_k_0:int`; `w_s_14_0:int`; `w_nu_0:int`] V5D_J2S_CORE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INT_CONG_REFL] THEN
    MATCH_MP_TAC V5J_HALF_CONG THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  SUBGOAL_THEN `group_mul p521_group Q R = SOME(x3a,y3a)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `SOME(x3a:int,y3a) IN group_carrier p521_group` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `SOME(x3a:int,y3a:int)`)) THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  REWRITE_TAC[v5j_state] THEN EXISTS_TAC `w_s_8_0:int` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[v5j_pt] THEN CONJ_TAC THENL
     [ALL_TAC; MAP_EVERY EXISTS_TAC [`x3a:int`; `y3a:int`] THEN ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `~((w_m_2_0 == &0) (mod &p_521))` ASSUME_TAC THENL
     [MATCH_MP_TAC V5J_NZ_CONG THEN
      EXISTS_TAC `(xt - xr) * (f * Z) pow 2` THEN
      ASM_REWRITE_TAC[] THEN V5J_NZ_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC V5J_NZ_CONG THEN
    EXISTS_TAC `(f * Z) * w_m_2_0:int` THEN
    CONJ_TAC THENL [V5J_ICONG_TAC [`w_Z_0:int`]; ALL_TAC] THEN
    V5J_NZ_TAC;
    ASM_REWRITE_TAC[];
    V5J_ICONG_TAC [`w_m_0:int`];
    V5J_ICONG_TAC [`w_k_0:int`];
    V5J_ICONG_TAC [`w_Un_0:int`]]);;

(* ------------------------------------------------------------------------- *)
(* z = 0 is absorbing: the doubling (Z' = 2 Y Z), the merged addition        *)
(* (Z3 = h * 6 Y Z) and j2s (Z3 = h * Z) keep a zero z.                      *)
(* ------------------------------------------------------------------------- *)

let V5D_DBL_Z0 = prove
 (`!nu m un k y z nu' m' un' k' y' z'.
     (z == &0) (mod &p_521) /\
     v5j_chain_dbl nu m un k y z = (nu',m',un',k',y',z')
     ==> (z' == &0) (mod &p_521)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  V5J_UNFOLD_TAC v5j_chain_dbl `v5j_chain_dbl nu m un k y z` THEN
  V5J_OUTPUTS_TAC THEN V5J_REMCONGS_TAC THEN
  V5J_ICONG_TAC [`w_Z_1:int`; `z:int`]);;

let V5D_ADD_Z0 = prove
 (`!nu m un k y z xe ye nu3 m3 un3 k3 y3 z3 x3.
     (z == &0) (mod &p_521) /\
     v5j_chain_add nu m un k y z xe ye = (nu3,m3,un3,k3,y3,z3,x3)
     ==> (z3 == &0) (mod &p_521)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  V5J_UNFOLD_TAC v5j_chain_add `v5j_chain_add nu m un k y z xe ye` THEN
  V5J_OUTPUTS_TAC THEN V5J_REMCONGS_TAC THEN
  V5J_ICONG_TAC [`w_Z_1:int`; `w_m_5_0:int`; `z:int`]);;

let V5D_J2S_Z0 = prove
 (`!X Y Z xe ye nu3 m3 un3 k3 y3 z3.
     (Z == &0) (mod &p_521) /\
     v5d_chain_j2s X Y Z xe ye = (nu3,m3,un3,k3,y3,z3)
     ==> (z3 == &0) (mod &p_521)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  V5J_UNFOLD_TAC v5d_chain_j2s `v5d_chain_j2s X Y Z xe ye` THEN
  V5J_OUTPUTS_TAC THEN V5J_REMCONGS_TAC THEN
  V5J_ICONG_TAC [`w_Z_0:int`; `Z:int`]);;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* An exceptional addition (the two points with equal x: equal or opposite)  *)
(* gives z = 0: in the merged addition h = (xt - xr) s^2 with R = -2Q, and   *)
(* Z3 = h * ZR; in j2s h = (xt - xq) (f Z)^2 and Z3 = h * Z.                 *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;

let V5D_SAME_X = prove
 (`!Q R xq yq xt yt.
     Q = SOME(xq,yq) /\ R = SOME(xt,yt) /\
     (Q = R \/ Q = group_inv p521_group R)
     ==> xq = xt`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[V5J_P521_INV; option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let V5D_ZPOW_EXC = prove
 (`!a b. ((a - b == &0) (mod &n_521) \/ (a + b == &0) (mod &n_521))
         ==> group_zpow p521_group G_521 a = group_zpow p521_group G_521 b \/
             group_zpow p521_group G_521 a =
             group_inv p521_group (group_zpow p521_group G_521 b)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[GSYM GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_521] THEN
  STRIP_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN MATCH_MP_TAC V5D_ZPOW_CONG THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

let V5D_ADD_EXC = prove
 (`!f a b nu m un k y z xe ye nu3 m3 un3 k3 y3 z3 x3.
     v5j_state f (group_zpow p521_group G_521 a) (nu,m,un,k,y,z) /\
     v5j_pt f (group_zpow p521_group G_521 b) (xe,ye) /\
     ((-- &2 * a - b == &0) (mod &n_521) \/ (-- &2 * a + b == &0) (mod &n_521)) /\
     v5j_chain_add nu m un k y z xe ye = (nu3,m3,un3,k3,y3,z3,x3)
     ==> (z3 == &0) (mod &p_521)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[v5j_state] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:int` STRIP_ASSUME_TAC o
    check (is_exists o concl)) THEN
  V5J_UNFOLD_TAC v5j_chain_add `v5j_chain_add nu m un k y z xe ye` THEN
  V5J_OUTPUTS_TAC THEN V5J_REMCONGS_TAC THEN
  SUBGOAL_THEN
   `v5j_pt (&2 * y * (f * z)) (group_zpow p521_group G_521 (-- &2 * a))
           (&4 * m - &8 * x * k,&8 * k pow 2 + &4 * un * nu)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `group_zpow p521_group G_521 (-- &2 * a) =
      group_inv p521_group
       (group_mul p521_group (group_zpow p521_group G_521 a)
                             (group_zpow p521_group G_521 a))`
    SUBST1_TAC THENL
     [SIMP_TAC[GSYM GROUP_ZPOW_ADD; GSYM GROUP_ZPOW_NEG;
               GENERATOR_IN_GROUP_CARRIER_521] THEN
      AP_TERM_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC V5J_PT_DOUBLE THEN
    MAP_EVERY EXISTS_TAC [`x:int`; `nu:int`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN V5J_ICONG_TAC [`m:int`; `k:int`; `un:int`];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP V5J_PT_RESCALE3) THEN DISCH_TAC THEN
  V5J_PT_CHOOSE_TAC `group_zpow p521_group G_521 (-- &2 * a)` `xr:int` `yr:int` THEN
  V5J_PT_CHOOSE_TAC `group_zpow p521_group G_521 b` `xt:int` `yt:int` THEN
  SUBGOAL_THEN `xr:int = xt` ASSUME_TAC THENL
   [MATCH_MP_TAC V5D_SAME_X THEN
    MAP_EVERY EXISTS_TAC
     [`group_zpow p521_group G_521 (-- &2 * a)`;
      `group_zpow p521_group G_521 b`; `yr:int`; `yt:int`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
      MATCH_MP_TAC V5D_ZPOW_EXC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(w_m_7_0 == (xt - xr) * (&3 * &2 * y * (f * z)) pow 2) (mod &p_521)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(&12 * w_l_1_0 == xr * (&3 * &2 * y * (f * z)) pow 2) (mod &p_521)`
    ASSUME_TAC THENL
     [V5J_ICONG_TAC [`&9 * (&4 * m - &8 * x * k)`; `w_l_1_0:int`; `un:int`];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&3 * &2 * y * (f * z) == f * w_m_5_0) (mod &p_521)`
    ASSUME_TAC THENL [V5J_ICONG_TAC [`w_m_5_0:int`; `w_l_4_0:int`]; ALL_TAC] THEN
    V5J_ICONG_TAC [`w_m_7_0:int`; `w_s_6_0:int`; `&12 * w_l_1_0`; `xe:int`;
                   `&3 * &2 * y * (f * z)`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `xr:int = xt`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_SUB_REFL; INT_MUL_LZERO]) THEN
  V5J_ICONG_TAC [`w_Z_1:int`; `w_m_7_0:int`]);;

let V5D_J2S_EXC = prove
 (`!f Q R X Y Z xe ye nu3 m3 un3 k3 y3 z3.
     v5j_pt (f * Z) Q (X,Y) /\ v5j_pt f R (xe,ye) /\
     (Q = R \/ Q = group_inv p521_group R) /\
     v5d_chain_j2s X Y Z xe ye = (nu3,m3,un3,k3,y3,z3)
     ==> (z3 == &0) (mod &p_521)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  V5J_UNFOLD_TAC v5d_chain_j2s `v5d_chain_j2s X Y Z xe ye` THEN
  V5J_OUTPUTS_TAC THEN V5J_REMCONGS_TAC THEN
  V5J_PT_CHOOSE_TAC `Q:(int#int)option` `xr:int` `yr:int` THEN
  V5J_PT_CHOOSE_TAC `R:(int#int)option` `xt:int` `yt:int` THEN
  SUBGOAL_THEN `xr:int = xt` ASSUME_TAC THENL
   [MATCH_MP_TAC V5D_SAME_X THEN
    MAP_EVERY EXISTS_TAC [`Q:(int#int)option`; `R:(int#int)option`;
                          `yr:int`; `yt:int`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w_m_2_0 == (xt - xr) * (f * Z) pow 2) (mod &p_521)`
  ASSUME_TAC THENL
   [V5J_ICONG_TAC [`w_m_2_0:int`; `w_s_1_0:int`; `X:int`; `xe:int`];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `xr:int = xt`)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_SUB_REFL; INT_MUL_LZERO]) THEN
  V5J_ICONG_TAC [`w_Z_0:int`; `w_m_2_0:int`]);;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The invariant of the chain: the state is that of G_521^e at the scale f,  *)
(* or its z is zero (an exceptional addition happened, or the result is the  *)
(* point at infinity). Its steps: the doubling, the merged addition of an    *)
(* entry, j2s on the Jacobian result of an addition, the start.              *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;

let v5d_inv = new_definition
 `v5d_inv f e (nu:int,m:int,un:int,k:int,y:int,z:int) <=>
    (z == &0) (mod &p_521) \/
    v5j_state f (group_zpow p521_group G_521 e) (nu,m,un,k,y,z)`;;

let V5D_G521_NZ = prove
 (`~(G_521 = group_id p521_group)`,
  REWRITE_TAC[P521_GROUP; G_521; option_DISTINCT]);;

let V5D_INV_DBL = prove
 (`!f e nu m un k y z nu' m' un' k' y' z'.
     v5d_inv f e (nu,m,un,k,y,z) /\
     v5j_chain_dbl nu m un k y z = (nu',m',un',k',y',z')
     ==> v5d_inv f (-- &2 * e) (nu',m',un',k',y',z')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[v5d_inv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC) THENL
   [DISJ1_TAC THEN MATCH_MP_TAC V5D_DBL_Z0 THEN ASM_MESON_TAC[];
    DISJ2_TAC THEN MATCH_MP_TAC V5J_STATE_DBL THEN
    MAP_EVERY EXISTS_TAC [`nu:int`; `m:int`; `un:int`; `k:int`; `y:int`; `z:int`] THEN
    ASM_REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_521]]);;

(* the merged addition of the entry T = G^b at the scale f: the invariant for
   -2e + b, and the Jacobian form of the result (X3, Y3, Z3) *)
let V5D_INV_ADD = prove
 (`!f e b nu m un k y z xe ye nu3 m3 un3 k3 y3 z3 x3.
     v5d_inv f e (nu,m,un,k,y,z) /\
     v5j_pt f (group_zpow p521_group G_521 b) (xe,ye) /\
     v5j_chain_add nu m un k y z xe ye = (nu3,m3,un3,k3,y3,z3,x3)
     ==> v5d_inv f (-- &2 * e + b) (nu3,m3,un3,k3,y3,z3) /\
         ((z3 == &0) (mod &p_521) \/
          v5j_pt (f * z3) (group_zpow p521_group G_521 (-- &2 * e + b)) (x3,y3))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[v5d_inv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `(z3 == &0) (mod &p_521)` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC V5D_ADD_Z0 THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC
   `(-- &2 * e - b == &0) (mod &n_521) \/ (-- &2 * e + b == &0) (mod &n_521)`
  THENL
   [SUBGOAL_THEN `(z3 == &0) (mod &p_521)` (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC V5D_ADD_EXC THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM])] THEN
  MP_TAC(SPECL [`f:int`; `G_521`; `e:int`; `b:int`; `nu:int`; `m:int`; `un:int`;
                `k:int`; `y:int`; `z:int`; `xe:int`; `ye:int`; `nu3:int`; `m3:int`;
                `un3:int`; `k3:int`; `y3:int`; `z3:int`; `x3:int`] V5J_STATE_ADD) THEN
  ASM_REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_521; V5D_G521_NZ] THEN
  SIMP_TAC[]);;

(* j2s on the Jacobian result (X, Y, Z) of G^e at the scale f (or z = 0) and
   the entry T = G^b at the scale f: the invariant for e + b *)
let V5D_INV_J2S = prove
 (`!f e b X Y Z xe ye nu3 m3 un3 k3 y3 z3.
     ((Z == &0) (mod &p_521) \/
      v5j_pt (f * Z) (group_zpow p521_group G_521 e) (X,Y)) /\
     v5j_pt f (group_zpow p521_group G_521 b) (xe,ye) /\
     v5d_chain_j2s X Y Z xe ye = (nu3,m3,un3,k3,y3,z3)
     ==> v5d_inv f (e + b) (nu3,m3,un3,k3,y3,z3)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[v5d_inv] THEN
  DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC STRIP_ASSUME_TAC) THENL
   [DISJ1_TAC THEN MATCH_MP_TAC V5D_J2S_Z0 THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Q = group_zpow p521_group G_521 e` THEN
  ABBREV_TAC `R = group_zpow p521_group G_521 b` THEN
  ASM_CASES_TAC `Q:(int#int)option = R \/ Q = group_inv p521_group R` THENL
   [DISJ1_TAC THEN MATCH_MP_TAC V5D_J2S_EXC THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM])] THEN
  DISJ2_TAC THEN
  SUBGOAL_THEN `group_zpow p521_group G_521 (e + b) = group_mul p521_group Q R`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Q"; "R"] THEN
    SIMP_TAC[GROUP_ZPOW_ADD; GENERATOR_IN_GROUP_CARRIER_521];
    ALL_TAC] THEN
  MATCH_MP_TAC V5D_STATE_J2S THEN
  MAP_EVERY EXISTS_TAC [`X:int`; `Y:int`; `Z:int`; `xe:int`; `ye:int`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXPAND_TAC ["Q"; "R"] THEN
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_521]);;

(* the start from an entry G^b at the scale f (the routine start) *)
let V5D_INV_START = prove
 (`!f b x y c nu m un k yy.
     v5j_pt f (group_zpow p521_group G_521 b) (x,y) /\
     (c == f pow 2) (mod &p_521) /\
     v5j_chain_start x y c = (nu,m,un,k,yy)
     ==> v5d_inv f b (nu,m,un,k,yy,&2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[v5d_inv] THEN DISJ2_TAC THEN
  MATCH_MP_TAC V5J_STATE_START THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `y:int`; `c:int`] THEN ASM_REWRITE_TAC[]);;

(* an entry at the scale f is the Jacobian point (x, y, 1) at the scale f *)
let V5D_PT_ONE = prove
 (`!f Q x y. v5j_pt f Q (x,y) ==> v5j_pt (f * &1) Q (x,y)`,
  REWRITE_TAC[INT_MUL_RID]);;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The digits and exponents of the inputs n and m: n' = v5d_np n (odd, flip  *)
(* EVEN(n MOD n_521)) and m' = v5d_mp m (even, flip ODD(m MOD n_521)), their *)
(* stored digits v5d_dp n i (width 7) and v5d_dg m i (width 10), and the     *)
(* dwords of the 522 positions.                                              *)
(* ------------------------------------------------------------------------- *)

let v5d_np = new_definition
 `v5d_np n = if EVEN(n MOD n_521) then n_521 - n MOD n_521 else n MOD n_521`;;

let v5d_mp = new_definition
 `v5d_mp m = if ODD(m MOD n_521) then n_521 - m MOD n_521 else m MOD n_521`;;

let v5d_dp = new_definition
 `v5d_dp n i = v5d_digit 7 (v5d_np n) (EVEN(n MOD n_521)) i`;;

let v5d_dg = new_definition
 `v5d_dg m i = v5d_digit 10 (v5d_mp m) (ODD(m MOD n_521)) i`;;

let v5d_e = new_definition
 `v5d_e kp n m i =
    v5d_exp kp (v5d_np n) (EVEN(n MOD n_521)) (v5d_mp m) (ODD(m MOD n_521)) i`;;

let v5d_dws = new_definition
 `v5d_dws n m =
    v5d_dwords (v5d_np n) (EVEN(n MOD n_521)) (v5d_mp m) (ODD(m MOD n_521)) 522`;;

let V5D_NM_MOD_LT = prove
 (`!n. n MOD n_521 < n_521`,
  REWRITE_TAC[MOD_LT_EQ; n_521] THEN ARITH_TAC);;

let V5D_NP_LT = prove
 (`!n. v5d_np n < 2 EXP 521`,
  GEN_TAC THEN MP_TAC(SPEC `n:num` V5D_NM_MOD_LT) THEN
  REWRITE_TAC[v5d_np; n_521] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let V5D_MP_LT = prove
 (`!m. v5d_mp m < 2 EXP 521`,
  GEN_TAC THEN MP_TAC(SPEC `m:num` V5D_NM_MOD_LT) THEN
  REWRITE_TAC[v5d_mp; n_521] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let V5D_N521_ODD = prove
 (`ODD n_521`,
  REWRITE_TAC[n_521] THEN CONV_TAC NUM_REDUCE_CONV);;

let V5D_NP_ODD = prove
 (`!n. ODD(v5d_np n)`,
  GEN_TAC THEN REWRITE_TAC[v5d_np] THEN
  MP_TAC(SPEC `n:num` V5D_NM_MOD_LT) THEN MP_TAC V5D_N521_ODD THEN
  SPEC_TAC(`n MOD n_521`,`k:num`) THEN SPEC_TAC(`n_521`,`p:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_MESON_TAC[ODD_SUB; NOT_EVEN]);;

let V5D_MP_EVEN = prove
 (`!m. EVEN(v5d_mp m)`,
  GEN_TAC THEN REWRITE_TAC[v5d_mp] THEN
  MP_TAC(SPEC `m:num` V5D_NM_MOD_LT) THEN MP_TAC V5D_N521_ODD THEN
  SPEC_TAC(`m MOD n_521`,`k:num`) THEN SPEC_TAC(`n_521`,`p:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_MESON_TAC[EVEN_SUB; NOT_EVEN; NOT_ODD; LT_IMP_LE; NOT_LE]);;

prioritize_int();;

let V5D_DP_0 = prove
 (`!n. ~(v5d_dp n 0 = &0)`,
  GEN_TAC THEN REWRITE_TAC[v5d_dp; V5D_DIGIT_ZERO] THEN
  SIMP_TAC[V5D_WNAF_DIGIT_0; ARITH_RULE `2 <= 7`] THEN
  REWRITE_TAC[GSYM NOT_ODD; V5D_NP_ODD]);;

let V5D_DG_0 = prove
 (`!m. v5d_dg m 0 = &0`,
  GEN_TAC THEN REWRITE_TAC[v5d_dg; V5D_DIGIT_ZERO] THEN
  SIMP_TAC[V5D_WNAF_DIGIT_0; ARITH_RULE `2 <= 10`] THEN
  REWRITE_TAC[V5D_MP_EVEN]);;

let V5D_E_STEP = prove
 (`!kp n m i.
     i <= 521
     ==> v5d_e kp n m i =
         -- &2 * v5d_e kp n m (i + 1) + (kp * v5d_dp n i + v5d_dg m i)`,
  REWRITE_TAC[v5d_e; v5d_dp; v5d_dg] THEN SIMP_TAC[V5D_EXP_STEP]);;

let V5D_E_TOP = prove
 (`!kp n m t.
     t <= 521 /\
     (!j. t < j /\ j <= 521 ==> v5d_dp n j = &0 /\ v5d_dg m j = &0)
     ==> v5d_e kp n m t = kp * v5d_dp n t + v5d_dg m t`,
  REWRITE_TAC[v5d_e; v5d_dp; v5d_dg] THEN SIMP_TAC[V5D_EXP_TOP]);;

let V5D_E_FINAL = prove
 (`!kp n m.
     group_zpow p521_group G_521 (v5d_e kp n m 0) =
     group_mul p521_group
      (group_pow p521_group (group_zpow p521_group G_521 kp) n)
      (group_pow p521_group G_521 m)`,
  REWRITE_TAC[v5d_e; v5d_np; v5d_mp; V5D_EXP_FINAL]);;

let V5D_DP_BOUND = prove
 (`!n i. abs(v5d_dp n i) < &64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[v5d_dp] THEN
  MP_TAC(SPECL [`7`; `v5d_np n`; `EVEN(n MOD n_521)`; `i:num`] V5D_DIGIT_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let V5D_DG_BOUND = prove
 (`!m i. abs(v5d_dg m i) < &512`,
  REPEAT GEN_TAC THEN REWRITE_TAC[v5d_dg] THEN
  MP_TAC(SPECL [`10`; `v5d_mp m`; `ODD(m MOD n_521)`; `i:num`] V5D_DIGIT_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[]);;

let V5D_DP_CASES = prove
 (`!n i. ~(v5d_dp n i = &0)
         ==> ?e. e < 32 /\
                 (v5d_dp n i = &(2 * e + 1) \/ v5d_dp n i = --(&(2 * e + 1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[v5d_dp] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`7`; `v5d_np n`; `EVEN(n MOD n_521)`; `i:num`] V5D_DIGIT_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let V5D_DG_CASES = prove
 (`!m i. ~(v5d_dg m i = &0)
         ==> ?e. e < 256 /\
                 (v5d_dg m i = &(2 * e + 1) \/ v5d_dg m i = --(&(2 * e + 1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[v5d_dg] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`10`; `v5d_mp m`; `ODD(m MOD n_521)`; `i:num`] V5D_DIGIT_CASES) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

prioritize_num();;

(* the dwords *)

let V5D_W16_LT = prove
 (`!d. v5d_w16 d < 65536`,
  GEN_TAC THEN REWRITE_TAC[v5d_w16] THEN
  MP_TAC(ISPEC `iword d:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let V5D_DW_LT = prove
 (`!a b. v5d_dw a b < 2 EXP 32`,
  REPEAT GEN_TAC THEN REWRITE_TAC[v5d_dw] THEN
  MP_TAC(SPEC `a:int` V5D_W16_LT) THEN MP_TAC(SPEC `b:int` V5D_W16_LT) THEN
  ARITH_TAC);;

let V5D_DWORDS_BOUND = prove
 (`!np fp mp fg N. v5d_dwords np fp mp fg N < 2 EXP (32 * N)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[v5d_dwords; MULT_CLAUSES; EXP; ARITH] THEN
  REWRITE_TAC[EXP_ADD] THEN
  MATCH_MP_TAC(ARITH_RULE
   `a < e /\ e * (x + 1) <= e * y ==> a + e * x < y * e`) THEN
  ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN
  MP_TAC(SPECL [`v5d_digit 7 np fp N`; `v5d_digit 10 mp fg N`] V5D_DW_LT) THEN
  ARITH_TAC);;

let V5D_DWORDS_DIGIT = prove
 (`!np fp mp fg N i.
     i < N
     ==> (v5d_dwords np fp mp fg N DIV 2 EXP (32 * i)) MOD 2 EXP 32 =
         v5d_dw (v5d_digit 7 np fp i) (v5d_digit 10 mp fg i)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[LT] THEN X_GEN_TAC `i:num` THEN REWRITE_TAC[v5d_dwords] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    SIMP_TAC[DIV_LT; V5D_DWORDS_BOUND; ADD_CLAUSES] THEN
    MATCH_MP_TAC MOD_LT THEN REWRITE_TAC[V5D_DW_LT];
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `2 EXP (32 * N) = 2 EXP (32 * i) * 2 EXP 32 * 2 EXP (32 * (N - (i + 1)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
      UNDISCH_TAC `i < N` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM MULT_ASSOC] THEN
    SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[MOD_MULT_ADD]]);;

(* ------------------------------------------------------------------------- *)
(* One position of the chain: the invariant after the positions i + 1, ...,  *)
(* 521 and the operation at position i (doubling, one addition, the two      *)
(* additions) give the invariant after i, ..., 521.                          *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;

let V5D_STEP_DBL = prove
 (`!f kp n m i nu m0 un k y z nu' m' un' k' y' z'.
     i <= 521 /\ v5d_dp n i = &0 /\ v5d_dg m i = &0 /\
     v5d_inv f (v5d_e kp n m (i + 1)) (nu,m0,un,k,y,z) /\
     v5j_chain_dbl nu m0 un k y z = (nu',m',un',k',y',z')
     ==> v5d_inv f (v5d_e kp n m i) (nu',m',un',k',y',z')`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[V5D_E_STEP] THEN
  ASM_REWRITE_TAC[INT_MUL_RZERO; INT_ADD_RID] THEN
  MATCH_MP_TAC V5D_INV_DBL THEN
  MAP_EVERY EXISTS_TAC [`nu:int`; `m0:int`; `un:int`; `k:int`; `y:int`; `z:int`] THEN
  ASM_REWRITE_TAC[]);;

let V5D_STEP_ADD = prove
 (`!f kp n m i b nu m0 un k y z xe ye nu3 m3 un3 k3 y3 z3 x3.
     i <= 521 /\ b = kp * v5d_dp n i + v5d_dg m i /\
     v5d_inv f (v5d_e kp n m (i + 1)) (nu,m0,un,k,y,z) /\
     v5j_pt f (group_zpow p521_group G_521 b) (xe,ye) /\
     v5j_chain_add nu m0 un k y z xe ye = (nu3,m3,un3,k3,y3,z3,x3)
     ==> v5d_inv f (v5d_e kp n m i) (nu3,m3,un3,k3,y3,z3) /\
         ((z3 == &0) (mod &p_521) \/
          v5j_pt (f * z3) (group_zpow p521_group G_521 (v5d_e kp n m i)) (x3,y3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[V5D_E_STEP] THEN
  MATCH_MP_TAC V5D_INV_ADD THEN
  MAP_EVERY EXISTS_TAC [`nu:int`; `m0:int`; `un:int`; `k:int`; `y:int`; `z:int`;
                        `xe:int`; `ye:int`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* both digits: the addition of the P entry (exponent kp * dp), then j2s on
   its Jacobian result and the G entry (exponent dg) *)
let V5D_STEP_BOTH = prove
 (`!f kp n m i nu m0 un k y z xe ye nu3 m3 un3 k3 y3 z3 x3 xg yg
    nu4 m4 un4 k4 y4 z4.
     i <= 521 /\
     v5d_inv f (v5d_e kp n m (i + 1)) (nu,m0,un,k,y,z) /\
     v5j_pt f (group_zpow p521_group G_521 (kp * v5d_dp n i)) (xe,ye) /\
     v5j_chain_add nu m0 un k y z xe ye = (nu3,m3,un3,k3,y3,z3,x3) /\
     v5j_pt f (group_zpow p521_group G_521 (v5d_dg m i)) (xg,yg) /\
     v5d_chain_j2s x3 y3 z3 xg yg = (nu4,m4,un4,k4,y4,z4)
     ==> v5d_inv f (v5d_e kp n m i) (nu4,m4,un4,k4,y4,z4)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:int`; `v5d_e kp n m (i + 1)`; `kp * v5d_dp n i`;
                `nu:int`; `m0:int`; `un:int`; `k:int`; `y:int`; `z:int`;
                `xe:int`; `ye:int`; `nu3:int`; `m3:int`; `un3:int`; `k3:int`;
                `y3:int`; `z3:int`; `x3:int`] V5D_INV_ADD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[V5D_E_STEP] THEN
  REWRITE_TAC[INT_ARITH `-- &2 * e + (a + b):int = (-- &2 * e + a) + b`] THEN
  MATCH_MP_TAC V5D_INV_J2S THEN
  MAP_EVERY EXISTS_TAC [`x3:int`; `y3:int`; `z3:int`; `xg:int`; `yg:int`] THEN
  ASM_REWRITE_TAC[]);;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The entries as points at the scale f: an entry of the table of P (for     *)
(* P = G_521^kp) with its y negated for a negative digit, and an entry of    *)
(* the static table of G (affine) brought to the scale by F^2 and +/-F^3.    *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;

let V5D_POSD = prove
 (`!e. ~(&(2 * e + 1):int < &0)`,
  REWRITE_TAC[INT_NOT_LT; INT_POS]);;
let V5D_NEGD = prove
 (`!e. --(&(2 * e + 1)):int < &0`,
  REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT] THEN ARITH_TAC);;
let V5D_PENT = prove
 (`!f kp d e x ty ye.
     (d = &(2 * e + 1) \/ d = --(&(2 * e + 1))) /\
     v5j_pt f (group_zpow p521_group (group_zpow p521_group G_521 kp) (&(2 * e + 1)))
            (x, &ty rem &p_521) /\
     (&ye == (if d < &0 then -- &ty else &ty)) (mod &p_521)
     ==> v5j_pt f (group_zpow p521_group G_521 (kp * d)) (x, &ye rem &p_521)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THEN
  SIMP_TAC[GROUP_ZPOW_MUL; GENERATOR_IN_GROUP_CARRIER_521] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[V5D_POSD; V5D_NEGD]) THENL
   [MATCH_MP_TAC V5J_PT_CONG THEN
    MAP_EVERY EXISTS_TAC [`f:int`; `x:int`; `&ty rem &p_521:int`] THEN
    ASM_REWRITE_TAC[INT_CONG_REFL] THEN
    REWRITE_TAC[INT_CONG_LREM; INT_CONG_RREM] THEN
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN ASM_REWRITE_TAC[];
    SIMP_TAC[GROUP_ZPOW_NEG; GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_521] THEN
    MATCH_MP_TAC V5J_PT_NEG THEN EXISTS_TAC `&ty rem &p_521:int` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_CONG_LREM] THEN
    MP_TAC(ISPECL [`&ty:int`; `&p_521:int`] INT_REM_MOD_SELF) THEN
    UNDISCH_TAC `(&ye == -- &ty) (mod &p_521)` THEN
    CONV_TAC INTEGER_RULE]);;

let V5D_GENT_POS = prove
 (`!f ff cc f3 e gx gy X Y.
     ~((f == &0) (mod &p_521)) /\ (f == ff) (mod &p_521) /\
     (cc == ff pow 2) (mod &p_521) /\ (f3 == ff pow 3) (mod &p_521) /\
     group_pow p521_group G_521 ((2 * e + 1):num) = SOME(gx,gy) /\
     (X == gx * cc) (mod &p_521) /\ (Y == gy * f3) (mod &p_521)
     ==> v5j_pt f (group_zpow p521_group G_521 (&(2 * e + 1))) (X,Y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `SOME(gx:int,gy:int) IN group_carrier p521_group` ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      can (term_match [] `group_pow p521_group G_521 k = SOME(a:int,b:int)`) (concl th))) THEN
    SIMP_TAC[GROUP_POW; GENERATOR_IN_GROUP_CARRIER_521];
    ALL_TAC] THEN
  REWRITE_TAC[GROUP_ZPOW_POW; v5j_pt] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`gx:int`; `gy:int`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`(f == ff) (mod &p_521)`; `(cc == ff pow 2) (mod &p_521)`;
    `(f3 == ff pow 3) (mod &p_521)`; `(X == gx * cc) (mod &p_521)`;
    `(Y == gy * f3) (mod &p_521)`] THEN
  CONV_TAC INTEGER_RULE);;
let V5D_GENT_PT = prove
 (`!f ff cc f3 f3n d e gx gy X Y.
     ~((f == &0) (mod &p_521)) /\ (f == ff) (mod &p_521) /\
     (&cc == ff pow 2) (mod &p_521) /\
     (&(r58_value f3) == ff pow 3) (mod &p_521) /\
     (&(r58_value f3n) == --(ff pow 3)) (mod &p_521) /\
     (d = &(2 * e + 1) \/ d = --(&(2 * e + 1))) /\
     group_pow p521_group G_521 ((2 * e + 1):num) = SOME(gx,gy) /\
     (X == gx * &cc) (mod &p_521) /\
     (Y == gy * &(r58_value (if d < &0 then f3n else f3))) (mod &p_521)
     ==> v5j_pt f (group_zpow p521_group G_521 d) (X rem &p_521, Y rem &p_521)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[V5D_POSD; V5D_NEGD]) THENL
   [MATCH_MP_TAC V5D_GENT_POS THEN
    MAP_EVERY EXISTS_TAC [`ff:int`; `&cc:int`; `&(r58_value f3):int`; `gx:int`; `gy:int`] THEN
    ASM_REWRITE_TAC[INT_CONG_LREM];
    SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_521] THEN
    MATCH_MP_TAC V5J_PT_NEG THEN EXISTS_TAC `(gy * ff pow 3):int` THEN CONJ_TAC THENL
     [MATCH_MP_TAC V5D_GENT_POS THEN
      MAP_EVERY EXISTS_TAC [`ff:int`; `&cc:int`; `(ff pow 3):int`; `gx:int`; `gy:int`] THEN
      ASM_REWRITE_TAC[INT_CONG_LREM; INT_CONG_REFL];
      REWRITE_TAC[INT_CONG_LREM] THEN
      MAP_EVERY UNDISCH_TAC
       [`(&(r58_value f3n) == --(ff pow 3)) (mod &p_521)`;
        `(Y == gy * &(r58_value f3n)) (mod &p_521)`] THEN
      CONV_TAC INTEGER_RULE]]);;

prioritize_num();;
