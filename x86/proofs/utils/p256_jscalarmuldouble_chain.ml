(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The mathematics of x86 p256_montjscalarmuldouble_VARIABLE_TIME            *)
(* (machine-independent): one doubling chain in the tangent coordinates of   *)
(* x86/proofs/utils/p256_jscalarmul_tangent.ml for n * P + m * G, with the   *)
(* wNAF digits of common/p256_scalarmuldouble.ml (width 7 for n, 10 for m)   *)
(* stored as 16-bit words, the table of P at the common scale F and the      *)
(* static table of G rescaled to F, all in the Montgomery domain: the        *)
(* invariants are stated for the decoded values (p256_jsm_dec). Every point  *)
(* of the chain is written as a multiple of the generator G_256 (the group   *)
(* is cyclic), the doubling and mixed addition lemmas are those of the       *)
(* tangent mathematics, and an addition whose result has z nonzero is        *)
(* generic (JSM_STATE_MADD_NZ).                                              *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp256.ml";;
needs "Library/isum.ml";;
needs "common/p256_scalarmuldouble.ml";;
needs "x86/proofs/utils/p256_jscalarmul_tangent.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The wNAF partial sums from the top are the remainders of the recoding,    *)
(* hence nonnegative, so the top nonzero digit is positive.                  *)
(* ------------------------------------------------------------------------- *)

let P256_WNAF_TOP_REM = prove
 (`!w k j. 2 <= w /\ k < 2 EXP 256 /\ j <= 257
           ==> p256_wnaf_top w k j =
               &(p256_wnaf_win w k j + 2 EXP w * k DIV 2 EXP (j + w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!d. d <= 257
                    ==> p256_wnaf_top w k (257 - d) =
                        &(p256_wnaf_win w k (257 - d) +
                          2 EXP w * k DIV 2 EXP ((257 - d) + w))`
   (MP_TAC o SPEC `257 - j`) THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[SUB_0; P256_WNAF_TOP_257] THEN
      MP_TAC(SPECL [`w:num`; `k:num`; `256`; `257`] P256_WNAF_REM_ZERO) THEN
      ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
      SUBGOAL_THEN `257 - d = (257 - SUC d) + 1` (fun th ->
        RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`w:num`; `k:num`; `257 - SUC d`] P256_WNAF_TOP_STEP) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(SPECL [`w:num`; `k:num`; `257 - SUC d`] P256_WNAF_REM_STEP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[ARITH_RULE `j <= 257 ==> 257 - (257 - j) = j`;
                 ARITH_RULE `257 - j <= 257`]]);;

let P256_WNAF_TOP_POS = prove
 (`!w k j. 2 <= w /\ k < 2 EXP 256 /\ j <= 257 ==> &0 <= p256_wnaf_top w k j`,
  SIMP_TAC[P256_WNAF_TOP_REM; INT_POS]);;

let P256_WNAF_TOP_ZERO_ABOVE = prove
 (`!w k t. (!j. t < j /\ j <= 256 ==> p256_wnaf_digit w k j = &0)
           ==> p256_wnaf_top w k (t + 1) = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_wnaf_top] THEN
  MATCH_MP_TAC ISUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ENTIRE] THEN DISJ1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let P256_WNAF_TOP_AT_TOP = prove
 (`!w k t. t <= 256 /\ (!j. t < j /\ j <= 256 ==> p256_wnaf_digit w k j = &0)
           ==> p256_wnaf_top w k t = p256_wnaf_digit w k t`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[P256_WNAF_TOP_STEP; P256_WNAF_TOP_ZERO_ABOVE] THEN
  INT_ARITH_TAC);;

let P256_WNAF_TOP_DIGIT_POS = prove
 (`!w k t. 2 <= w /\ k < 2 EXP 256 /\ t <= 256 /\
           (!j. t < j /\ j <= 256 ==> p256_wnaf_digit w k j = &0) /\
           ~(p256_wnaf_digit w k t = &0)
           ==> &0 < p256_wnaf_digit w k t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `t:num`] P256_WNAF_TOP_POS) THEN
  ASM_SIMP_TAC[P256_WNAF_TOP_AT_TOP; ARITH_RULE `t <= 256 ==> t <= 257`] THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The group is cyclic: every point is a multiple of G_256.                  *)
(* ------------------------------------------------------------------------- *)

let DMULC_CYCLIC = prove
 (`!P. P IN group_carrier p256_group
       ==> ?kp. P = group_zpow p256_group G_256 kp`,
  GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
   [GSYM GENERATED_P256_GROUP] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING; GENERATOR_IN_GROUP_CARRIER_256;
           IN_ELIM_THM] THEN
  MESON_TAC[]);;

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* A mixed addition with the result's z nonzero is not exceptional (on the   *)
(* plain chain p256_jsmp_madd of the decoded values).                        *)
(* ------------------------------------------------------------------------- *)

let JSM_MADD_SAMEX = prove
 (`!fs Rp Tp x n z xe ne X' N' Z' L' G' xr yr yt.
     p256_jsm_pt (fs * z) Rp (x,n) /\ p256_jsm_pt fs Tp (xe,ne) /\
     Rp = SOME(xr,yr) /\ Tp = SOME(xr,yt) /\
     p256_jsmp_madd x n z xe ne = (X',N',Z',L',G')
     ==> (Z' == &0) (mod &p_256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  JSM_UNFOLD_TAC p256_jsmp_madd "" `p256_jsmp_madd x n z xe ne` THEN
  JSM_OUTPUTS_TAC THEN JSM_OPCONGS_TAC THEN
  JSM_PT_CHOOSE_TAC `Rp:(int#int)option` `xr':int` `yr':int` THEN
  JSM_PT_CHOOSE_TAC `Tp:(int#int)option` `xt':int` `yt':int` THEN
  SUBGOAL_THEN `xr':int = xt'` SUBST_ALL_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`Rp = SOME(xr':int,yr':int)`; `Tp = SOME(xt':int,yt':int)`] THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(mt1 == xt' * (fs * z) pow 2) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mt1:int`; `xe:int`; `mzz:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(mh == &0) (mod &p_256)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mh:int`; `mt1:int`; `x:int`]; ALL_TAC] THEN
  JSM_ICONG_TAC [`mZ:int`; `mh:int`]);;

let JSM_MADD_NZ = prove
 (`!fs a b x n z xe ne X' N' Z' L' G'.
     p256_jsm_pt (fs * z) (group_zpow p256_group G_256 a) (x,n) /\
     p256_jsm_pt fs (group_zpow p256_group G_256 b) (xe,ne) /\
     p256_jsmp_madd x n z xe ne = (X',N',Z',L',G') /\
     ~((Z' == &0) (mod &p_256))
     ==> ~((a - b == &0) (mod &n_256)) /\ ~((a + b == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?xt yt. group_zpow p256_group G_256 b = SOME(xt,yt)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p256_jsm_pt fs (group_zpow p256_group G_256 b) (xe,ne)` THEN
    REWRITE_TAC[p256_jsm_pt] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~((Z' == &0) (mod &p_256))` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC JSM_MADD_SAMEX THENL
   [MAP_EVERY EXISTS_TAC
     [`fs:int`; `group_zpow p256_group G_256 a`;
      `group_zpow p256_group G_256 b`; `x:int`; `n:int`; `z:int`;
      `xe:int`; `ne:int`; `X':int`; `N':int`; `L':int`; `G':int`;
      `xt:int`; `yt:int`; `yt:int`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_zpow p256_group G_256 a = group_zpow p256_group G_256 b`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[P256_HMB_ZPOW_EQ] THEN
    UNDISCH_TAC `(a - b == &0) (mod &n_256)` THEN CONV_TAC INTEGER_RULE;
    MAP_EVERY EXISTS_TAC
     [`fs:int`; `group_zpow p256_group G_256 a`;
      `group_zpow p256_group G_256 b`; `x:int`; `n:int`; `z:int`;
      `xe:int`; `ne:int`; `X':int`; `N':int`; `L':int`; `G':int`;
      `xt:int`; `(--yt) rem &p_256`; `yt:int`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_zpow p256_group G_256 a =
                  group_zpow p256_group G_256 (--b)`
    SUBST1_TAC THENL
     [REWRITE_TAC[P256_HMB_ZPOW_EQ] THEN
      UNDISCH_TAC `(a + b == &0) (mod &n_256)` THEN CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_256;
                   JSM_P256_INV]]]);;

let JSM_STATE_MADD_NZ = prove
 (`!fs a b x n z xe ne X' N' Z' L' G'.
     p256_jsm_pt (fs * z) (group_zpow p256_group G_256 a) (x,n) /\
     p256_jsm_pt fs (group_zpow p256_group G_256 b) (xe,ne) /\
     p256_jsmp_madd x n z xe ne = (X',N',Z',L',G') /\
     ~((Z' == &0) (mod &p_256))
     ==> p256_jsm_state fs (group_zpow p256_group G_256 (--(a + b)))
                        (X',N',Z',L',G')`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC JSM_STATE_MADD THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `n:int`; `z:int`; `xe:int`; `ne:int`] THEN
  ASM_REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_256] THEN CONJ_TAC THENL
   [REWRITE_TAC[G_256; P256_GROUP; option_DISTINCT];
    MATCH_MP_TAC JSM_MADD_NZ THEN
    MAP_EVERY EXISTS_TAC
     [`fs:int`; `x:int`; `n:int`; `z:int`; `xe:int`; `ne:int`;
      `X':int`; `N':int`; `Z':int`; `L':int`; `G':int`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A reduced number decodes to a multiple of p_256 iff it is zero.           *)
(* ------------------------------------------------------------------------- *)

let DMULC_DEC_CONG_ZERO = prove
 (`!z. z < p_256 ==> ((p256_jsm_dec(&z) == &0) (mod &p_256) <=> z = 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP JSM_DEC_ZERO th)]) THEN
  MP_TAC(SPEC `&z:int` JSM_DEC_RANGE) THEN
  SPEC_TAC(`p256_jsm_dec(&z)`,`d:int`) THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`d:int`; `&0:int`] JSM_REDUCED_CONG) THEN
  ASM_REWRITE_TAC[INT_LE_REFL] THEN
  ANTS_TAC THENL [REWRITE_TAC[INT_OF_NUM_LT; JSM_P256_NZ]; SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The table entries as multiples of G_256: an entry of the table of P (from *)
(* the table routine) with its 2y optionally negated, and an entry (x,y) of  *)
(* the static table of G (Montgomery) used at the scale f as (x f^2,         *)
(* +/-2 y f^3), all decoded.                                                 *)
(* ------------------------------------------------------------------------- *)

let DMULC_PENTRY = prove
 (`!f P kp e X N N' b.
     P = group_zpow p256_group G_256 kp /\
     p256_jsm_pt f (group_zpow p256_group P (&(2 * e + 1))) (X,N) /\
     (N' == (if b then --N else N)) (mod &p_256)
     ==> p256_jsm_pt f (group_zpow p256_group G_256
                    ((if b then -- &1 else &1) * kp * &(2 * e + 1))) (X,N')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(SIMP_RULE[GSYM GROUP_ZPOW_MUL;
                           GENERATOR_IN_GROUP_CARRIER_256]) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (term_match [] jsm_cong_pat) o concl)) THEN
  BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN DISCH_TAC THENL
   [REWRITE_TAC[INT_ARITH `-- &1 * x * y:int = --(x * y)`] THEN
    SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_256] THEN
    MATCH_MP_TAC JSM_PT_NEG THEN EXISTS_TAC `N:int` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[INT_MUL_LID] THEN MATCH_MP_TAC JSM_PT_CONG THEN
    MAP_EVERY EXISTS_TAC [`f:int`; `X:int`; `N:int`] THEN
    ASM_MESON_TAC[INT_CONG_REFL; INT_CONG_SYM]]);;

let DMULC_GENTRY = prove
 (`!f f2 f3x2 nf3x2 j gx gy X N b.
     represents2_p256 (group_pow p256_group G_256 (2 * j + 1)) (gx,gy) /\
     ~((p256_jsm_dec(&f) == &0) (mod &p_256)) /\
     (p256_jsm_dec(&f2) == p256_jsm_dec(&f) pow 2) (mod &p_256) /\
     (p256_jsm_dec(&f3x2) == &2 * p256_jsm_dec(&f) pow 3) (mod &p_256) /\
     (p256_jsm_dec(&nf3x2) == --(&2 * p256_jsm_dec(&f) pow 3)) (mod &p_256) /\
     (X == p256_jsm_dec(&gx) * p256_jsm_dec(&f2)) (mod &p_256) /\
     (N == p256_jsm_dec(&gy) *
           (if b then p256_jsm_dec(&nf3x2) else p256_jsm_dec(&f3x2)))
     (mod &p_256)
     ==> p256_jsm_pt (p256_jsm_dec(&f))
          (group_zpow p256_group G_256
            ((if b then -- &1 else &1) * &(2 * j + 1))) (X,N)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[represents2_p256; paired; JSM_MONTDEC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_zpow p256_group G_256 (&(2 * j + 1)) =
    SOME(p256_jsm_dec(&gx),p256_jsm_dec(&gy)) /\
    SOME(p256_jsm_dec(&gx),p256_jsm_dec(&gy)) IN group_carrier p256_group`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_ZPOW_POW] THEN
    FIRST_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_POW THEN
    REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_256];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `b:bool` (concl th))) THEN
  BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN DISCH_TAC THENL
   [REWRITE_TAC[INT_ARITH `-- &1 * x:int = --x`] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_256;
                 JSM_P256_INV] THEN
    REWRITE_TAC[p256_jsm_pt] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC
     [`p256_jsm_dec(&gx)`; `(--(p256_jsm_dec(&gy))) rem &p_256`] THEN
    REWRITE_TAC[GSYM JSM_P256_INV] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_POW; GENERATOR_IN_GROUP_CARRIER_256] THEN
    MP_TAC(SPEC `--(p256_jsm_dec(&gy)):int` JSM_CONG_REM);
    REWRITE_TAC[INT_MUL_LID] THEN ASM_REWRITE_TAC[p256_jsm_pt] THEN
    MAP_EVERY EXISTS_TAC [`p256_jsm_dec(&gx)`; `p256_jsm_dec(&gy)`] THEN
    ASM_SIMP_TAC[GROUP_POW; GENERATOR_IN_GROUP_CARRIER_256]] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `(a:int == b) (mod &p_256)`) (concl th)))) THEN
  CONV_TAC INTEGER_RULE);;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The digit arrays with one signed 16-bit word per digit (the recoding of   *)
(* this function stores 16-bit digits; widths above 8 need them).            *)
(* ------------------------------------------------------------------------- *)

let p256_wnaf_words = define
 `(p256_wnaf_words w k 0 = 0) /\
  (p256_wnaf_words w k (SUC j) =
     p256_wnaf_words w k j +
     2 EXP (16 * j) * val(word_zx(iword(p256_wnaf_digit w k j):int64):int16))`;;

let P256_WNAF_WORDS_BOUND = prove
 (`!w k n. p256_wnaf_words w k n < 2 EXP (16 * n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[p256_wnaf_words] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `16 * SUC n = 16 * n + 16`; EXP_ADD] THEN
  MP_TAC(ISPEC `word_zx(iword(p256_wnaf_digit w k n):int64):int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  TRANS_TAC LTE_TRANS
   `2 EXP (16 * n) *
    (val(word_zx(iword(p256_wnaf_digit w k n):int64):int16) + 1)` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

let P256_WNAF_WORDS_DIGIT = prove
 (`!w k n j.
        j < n
        ==> (p256_wnaf_words w k n DIV 2 EXP (16 * j)) MOD 65536 =
            val(word_zx(iword(p256_wnaf_digit w k j):int64):int16)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[p256_wnaf_words] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `n:num`] P256_WNAF_WORDS_BOUND) THEN
  MP_TAC(ISPEC `word_zx(iword(p256_wnaf_digit w k n):int64):int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT DISCH_TAC THEN FIRST_X_ASSUM(DISJ_CASES_THEN ASSUME_TAC) THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    ONCE_REWRITE_TAC[ARITH_RULE `a + e * b:num = b * e + a`] THEN
    SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    ASM_SIMP_TAC[DIV_LT; ADD_CLAUSES; MOD_LT];
    FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
     [GSYM(MATCH_MP th (ASSUME `j < n`))]) THEN
    SUBGOAL_THEN
     `2 EXP (16 * n) = 2 EXP (16 * j) * 65536 * 2 EXP (16 * (n - j - 1))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM(NUM_REDUCE_CONV `2 EXP 16`); GSYM EXP_ADD] THEN
      AP_TERM_TAC THEN UNDISCH_TAC `j < n` THEN ARITH_TAC;
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[ARITH_RULE
     `a + (e * f * g) * b:num = ((f * g) * b) * e + a`] THEN
    SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    ONCE_REWRITE_TAC[ARITH_RULE `((f * g) * b) + c:num = (g * b) * f + c`] THEN
    REWRITE_TAC[MOD_MULT_ADD]]);;

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* The steps of the chain. The accumulator after position i, for the point  *)
(* P = G_256^kp, is G_256^(kp * T_n(i) + T_m(i)) with T_k(i) =              *)
(* p256_wnaf_top of the digits of k from position i; the state holds (-1)^c *)
(* times it, c the parity of the number of operations so far (each one      *)
(* negates). The states are the decoded Montgomery values.                  *)
(* ------------------------------------------------------------------------- *)

let DMULC_SIGN_FLIP = prove
 (`!c a. c <= 1 ==> (-- &1) pow (1 - c) * a = --((-- &1) pow c * a)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (ARITH_RULE
   `c <= 1 ==> c = 0 \/ c = 1`)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let DMULC_EXP_STEP = prove
 (`!kp n m i. i <= 256
              ==> kp * p256_wnaf_top 7 n i + p256_wnaf_top 10 m i =
                  &2 * (kp * p256_wnaf_top 7 n (i + 1) +
                        p256_wnaf_top 10 m (i + 1)) +
                  kp * p256_wnaf_digit 7 n i + p256_wnaf_digit 10 m i`,
  SIMP_TAC[P256_WNAF_TOP_STEP] THEN INT_ARITH_TAC);;

let DMULC_STEP_DBLTAN = prove
 (`!f kp n m i c xs ns zs ls gs x' n' z' l' g'.
     i <= 256 /\ c <= 1 /\
     p256_wnaf_digit 7 n i = &0 /\ p256_wnaf_digit 10 m i = &0 /\
     p256_jsm_state (p256_jsm_dec(&f))
       (group_zpow p256_group G_256
         ((-- &1) pow c *
          (kp * p256_wnaf_top 7 n (i + 1) + p256_wnaf_top 10 m (i + 1))))
       (p256_jsm_dec(&xs),p256_jsm_dec(&ns),p256_jsm_dec(&zs),
        p256_jsm_dec(&ls),p256_jsm_dec(&gs)) /\
     p256_jsm_dbltan (&xs) (&ns) (&zs) (&ls) (&gs) = (&x',&n',&z',&l',&g')
     ==> p256_jsm_state (p256_jsm_dec(&f))
           (group_zpow p256_group G_256
             ((-- &1) pow (1 - c) *
              (kp * p256_wnaf_top 7 n i + p256_wnaf_top 10 m i)))
           (p256_jsm_dec(&x'),p256_jsm_dec(&n'),p256_jsm_dec(&z'),
            p256_jsm_dec(&l'),p256_jsm_dec(&g'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP JSM_TRANSFER_DBLTAN) THEN
  MP_TAC(SPECL [`p256_jsm_dec(&f)`; `G_256`;
                `(-- &1) pow c *
                 (kp * p256_wnaf_top 7 n (i + 1) + p256_wnaf_top 10 m (i + 1))`;
                `p256_jsm_dec(&xs)`; `p256_jsm_dec(&ns)`; `p256_jsm_dec(&zs)`;
                `p256_jsm_dec(&ls)`; `p256_jsm_dec(&gs)`;
                `p256_jsm_dec(&x')`; `p256_jsm_dec(&n')`; `p256_jsm_dec(&z')`;
                `p256_jsm_dec(&l')`; `p256_jsm_dec(&g')`]
    JSM_STATE_DBLTAN) THEN
  ASM_REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_256] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[DMULC_SIGN_FLIP; DMULC_EXP_STEP] THEN INT_ARITH_TAC);;

let DMULC_STEP_DBL = prove
 (`!f kp n m i c xs ns zs ls gs x' n' z'.
     c <= 1 /\
     p256_jsm_state (p256_jsm_dec(&f))
       (group_zpow p256_group G_256
         ((-- &1) pow c *
          (kp * p256_wnaf_top 7 n (i + 1) + p256_wnaf_top 10 m (i + 1))))
       (p256_jsm_dec(&xs),p256_jsm_dec(&ns),p256_jsm_dec(&zs),
        p256_jsm_dec(&ls),p256_jsm_dec(&gs)) /\
     p256_jsm_dbl (&xs) (&ns) (&zs) (&ls) (&gs) = (&x',&n',&z')
     ==> p256_jsm_pt (p256_jsm_dec(&f) * p256_jsm_dec(&z'))
           (group_zpow p256_group G_256
             ((-- &1) pow (1 - c) *
              (&2 * (kp * p256_wnaf_top 7 n (i + 1) +
                     p256_wnaf_top 10 m (i + 1)))))
           (p256_jsm_dec(&x'),p256_jsm_dec(&n'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP JSM_TRANSFER_DBL) THEN
  MP_TAC(SPECL [`p256_jsm_dec(&f)`; `G_256`;
                `(-- &1) pow c *
                 (kp * p256_wnaf_top 7 n (i + 1) + p256_wnaf_top 10 m (i + 1))`;
                `p256_jsm_dec(&xs)`; `p256_jsm_dec(&ns)`; `p256_jsm_dec(&zs)`;
                `p256_jsm_dec(&ls)`; `p256_jsm_dec(&gs)`;
                `p256_jsm_dec(&x')`; `p256_jsm_dec(&n')`; `p256_jsm_dec(&z')`]
    JSM_STATE_DBL) THEN
  ASM_REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_256] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[DMULC_SIGN_FLIP] THEN INT_ARITH_TAC);;

(* The addition of the entry of a nonzero digit d: an entry of a multiple
   G_256^(kp * |d|) (P = G_256^kp) or G_256^|d|, its 2y negated iff
   (d < 0) XOR (c = 1), so that it is G_256^((-1)^c * kp * d) or
   G_256^((-1)^c * d); the result's z is nonzero. *)

let DMULC_STEP_MADD = prove
 (`!f a b c xs ns zs xe ne X' N' Z' L' G'.
     c <= 1 /\
     p256_jsm_pt (p256_jsm_dec(&f) * p256_jsm_dec(&zs))
       (group_zpow p256_group G_256 ((-- &1) pow c * a))
       (p256_jsm_dec(&xs),p256_jsm_dec(&ns)) /\
     p256_jsm_pt (p256_jsm_dec(&f))
       (group_zpow p256_group G_256 ((-- &1) pow c * b))
       (p256_jsm_dec(&xe),p256_jsm_dec(&ne)) /\
     p256_jsm_madd (&xs) (&ns) (&zs) (&xe) (&ne) = (&X',&N',&Z',&L',&G') /\
     Z' < p_256 /\ ~(Z' = 0)
     ==> p256_jsm_state (p256_jsm_dec(&f))
          (group_zpow p256_group G_256 ((-- &1) pow (1 - c) * (a + b)))
          (p256_jsm_dec(&X'),p256_jsm_dec(&N'),p256_jsm_dec(&Z'),
           p256_jsm_dec(&L'),p256_jsm_dec(&G'))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP JSM_TRANSFER_MADD) THEN
  MP_TAC(SPECL [`p256_jsm_dec(&f)`; `(-- &1) pow c * a:int`;
                `(-- &1) pow c * b:int`;
                `p256_jsm_dec(&xs)`; `p256_jsm_dec(&ns)`; `p256_jsm_dec(&zs)`;
                `p256_jsm_dec(&xe)`; `p256_jsm_dec(&ne)`;
                `p256_jsm_dec(&X')`; `p256_jsm_dec(&N')`; `p256_jsm_dec(&Z')`;
                `p256_jsm_dec(&L')`; `p256_jsm_dec(&G')`]
    JSM_STATE_MADD_NZ) THEN
  ASM_SIMP_TAC[DMULC_DEC_CONG_ZERO] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[DMULC_SIGN_FLIP] THEN INT_ARITH_TAC);;

let DMULC_DIGIT_SIGN = prove
 (`!d e c. c <= 1 /\ (d = &(2 * e + 1) \/ d = --(&(2 * e + 1)))
           ==> (if (d < &0 <=> c = 0) then -- &1 else &1) * &(2 * e + 1):int =
               (-- &1) pow c * d`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (ARITH_RULE
     `c <= 1 ==> c = 0 \/ c = 1`))
   (DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; INT_ARITH `~(&n:int < &0)`;
              ARITH_RULE `0 < 2 * i + 1`] THEN
  INT_ARITH_TAC);;

let DMULC_PENTRY_SIGNED = prove
 (`!f P kp e X N N' d c.
     c <= 1 /\ P = group_zpow p256_group G_256 kp /\
     (d = &(2 * e + 1) \/ d = --(&(2 * e + 1))) /\
     p256_jsm_pt f (group_zpow p256_group P (&(2 * e + 1))) (X,N) /\
     (N' == (if (d < &0 <=> c = 0) then --N else N)) (mod &p_256)
     ==> p256_jsm_pt f (group_zpow p256_group G_256 ((-- &1) pow c * (kp * d)))
                     (X,N')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:int`; `P:(int#int)option`; `kp:int`; `e:num`; `X:int`;
                `N:int`; `N':int`; `(d:int) < &0 <=> (c:num) = 0`]
    DMULC_PENTRY) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`d:int`; `e:num`; `c:num`] DMULC_DIGIT_SIGN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[INT_ARITH `a * kp * x:int = kp * a * x`] THEN
  ASM_REWRITE_TAC[]);;

let DMULC_GENTRY_SIGNED = prove
 (`!f f2 f3x2 nf3x2 j gx gy X N d c.
     c <= 1 /\ (d = &(2 * j + 1) \/ d = --(&(2 * j + 1))) /\
     represents2_p256 (group_pow p256_group G_256 (2 * j + 1)) (gx,gy) /\
     ~((p256_jsm_dec(&f) == &0) (mod &p_256)) /\
     (p256_jsm_dec(&f2) == p256_jsm_dec(&f) pow 2) (mod &p_256) /\
     (p256_jsm_dec(&f3x2) == &2 * p256_jsm_dec(&f) pow 3) (mod &p_256) /\
     (p256_jsm_dec(&nf3x2) == --(&2 * p256_jsm_dec(&f) pow 3)) (mod &p_256) /\
     (X == p256_jsm_dec(&gx) * p256_jsm_dec(&f2)) (mod &p_256) /\
     (N == p256_jsm_dec(&gy) *
           (if (d < &0 <=> c = 0) then p256_jsm_dec(&nf3x2)
            else p256_jsm_dec(&f3x2))) (mod &p_256)
     ==> p256_jsm_pt (p256_jsm_dec(&f))
          (group_zpow p256_group G_256 ((-- &1) pow c * d)) (X,N)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:num`; `f2:num`; `f3x2:num`; `nf3x2:num`; `j:num`;
                `gx:num`; `gy:num`; `X:int`; `N:int`;
                `(d:int) < &0 <=> (c:num) = 0`]
    DMULC_GENTRY) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`d:int`; `j:num`; `c:num`] DMULC_DIGIT_SIGN) THEN
  ASM_REWRITE_TAC[]);;

(* The additions of the code: the entry of the bscalar digit d = +/-(2j+1)
   (x f^2, y (+/-2 f^3)) with 2y negated iff (d < 0) XOR (c = 1), and the
   entry of the scalar digit from the table of P with 2y negated likewise
   (bignum_optneg_p256 with a flag (d < 0) XOR (c = 1)). *)

let DMULC_FLAG_EQ = prove
 (`!d c. c <= 1 ==> (~(d < &0 <=> c = 1) <=> (d < &0 <=> c = 0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (ARITH_RULE
   `c <= 1 ==> c = 0 \/ c = 1`)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let DMULC_GADD_MATH = prove
 (`!f f2 f3x2 nf3x2 kp n m i c j gx gy xs ns zs xe ne X' N' Z' L' G'.
     c <= 1 /\ i <= 256 /\
     ~((p256_jsm_dec(&f) == &0) (mod &p_256)) /\
     (p256_jsm_dec(&f2) == p256_jsm_dec(&f) pow 2) (mod &p_256) /\
     (p256_jsm_dec(&f3x2) == &2 * p256_jsm_dec(&f) pow 3) (mod &p_256) /\
     (p256_jsm_dec(&nf3x2) == --(&2 * p256_jsm_dec(&f) pow 3)) (mod &p_256) /\
     (p256_wnaf_digit 10 m i = &(2 * j + 1) \/
      p256_wnaf_digit 10 m i = --(&(2 * j + 1))) /\
     represents2_p256 (group_pow p256_group G_256 (2 * j + 1)) (gx,gy) /\
     p256_jsm_pt (p256_jsm_dec(&f) * p256_jsm_dec(&zs))
      (group_zpow p256_group G_256
        ((-- &1) pow c *
         (&2 * (kp * p256_wnaf_top 7 n (i + 1) + p256_wnaf_top 10 m (i + 1)) +
          kp * p256_wnaf_digit 7 n i)))
      (p256_jsm_dec(&xs),p256_jsm_dec(&ns)) /\
     &xe = p256_jsm_mul (&gx) (&f2) /\
     &ne = p256_jsm_mul (&gy)
            (&(if ~(p256_wnaf_digit 10 m i < &0 <=> c = 1) then nf3x2
               else f3x2)) /\
     p256_jsm_madd (&xs) (&ns) (&zs) (&xe) (&ne) = (&X',&N',&Z',&L',&G') /\
     Z' < p_256 /\ ~(Z' = 0)
     ==> p256_jsm_state (p256_jsm_dec(&f))
          (group_zpow p256_group G_256
            ((-- &1) pow (1 - c) *
             (kp * p256_wnaf_top 7 n i + p256_wnaf_top 10 m i)))
          (p256_jsm_dec(&X'),p256_jsm_dec(&N'),p256_jsm_dec(&Z'),
           p256_jsm_dec(&L'),p256_jsm_dec(&G'))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[DMULC_EXP_STEP; INT_ARITH `a + b + c:int = (a + b) + c`] THEN
  MATCH_MP_TAC DMULC_STEP_MADD THEN
  MAP_EVERY EXISTS_TAC [`xs:num`; `ns:num`; `zs:num`; `xe:num`; `ne:num`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DMULC_GENTRY_SIGNED THEN
  MAP_EVERY EXISTS_TAC [`f2:num`; `f3x2:num`; `nf3x2:num`; `j:num`;
                        `gx:num`; `gy:num`] THEN
  ASM_REWRITE_TAC[JSM_DEC_OPS] THEN
  ASM_SIMP_TAC[GSYM DMULC_FLAG_EQ] THEN
  CONJ_TAC THENL [ALL_TAC; COND_CASES_TAC] THEN
  REWRITE_TAC[JSM_DEC_OPS; CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2
    JSM_OP_CONGS)))]);;

(* The output of bignum_optneg_p256 on a reduced input, negated: the
   Montgomery negation. *)

let DMULC_NEG_INT = prove
 (`!n. n <= p_256 ==> &((p_256 - n) MOD p_256):int = p256_jsm_neg (&n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_jsm_neg; GSYM INT_OF_NUM_REM] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB]);;

let DMULC_PADD_MATH = prove
 (`!f P kp n m i c e xs ns zs xe ne q X' N' Z' L' G'.
     c <= 1 /\ P = group_zpow p256_group G_256 kp /\ ne < p_256 /\
     (p256_wnaf_digit 7 n i = &(2 * e + 1) \/
      p256_wnaf_digit 7 n i = --(&(2 * e + 1))) /\
     p256_jsm_pt (p256_jsm_dec(&f))
      (group_zpow p256_group P (&(2 * e + 1)))
      (p256_jsm_dec(&xe),p256_jsm_dec(&ne)) /\
     (q = word 0 <=> (p256_wnaf_digit 7 n i < &0 <=> c = 1)) /\
     p256_jsm_pt (p256_jsm_dec(&f) * p256_jsm_dec(&zs))
      (group_zpow p256_group G_256
        ((-- &1) pow c *
         (&2 * (kp * p256_wnaf_top 7 n (i + 1) +
                p256_wnaf_top 10 m (i + 1)))))
      (p256_jsm_dec(&xs),p256_jsm_dec(&ns)) /\
     p256_jsm_madd (&xs) (&ns) (&zs) (&xe)
       (&(if ~(q:int64 = word 0) then (p_256 - ne) MOD p_256 else ne)) =
     (&X',&N',&Z',&L',&G') /\
     Z' < p_256 /\ ~(Z' = 0)
     ==> p256_jsm_state (p256_jsm_dec(&f))
          (group_zpow p256_group G_256
            ((-- &1) pow (1 - c) *
             (&2 * (kp * p256_wnaf_top 7 n (i + 1) +
                    p256_wnaf_top 10 m (i + 1)) +
              kp * p256_wnaf_digit 7 n i)))
          (p256_jsm_dec(&X'),p256_jsm_dec(&N'),p256_jsm_dec(&Z'),
           p256_jsm_dec(&L'),p256_jsm_dec(&G'))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC DMULC_STEP_MADD THEN
  MAP_EVERY EXISTS_TAC
   [`xs:num`; `ns:num`; `zs:num`; `xe:num`;
    `if ~(q:int64 = word 0) then (p_256 - ne) MOD p_256 else ne`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DMULC_PENTRY_SIGNED THEN
  MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `e:num`;
                        `p256_jsm_dec(&ne)`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM DMULC_FLAG_EQ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_CONG_REFL] THEN
  ASM_SIMP_TAC[LT_IMP_LE; DMULC_NEG_INT] THEN
  REWRITE_TAC[JSM_DEC_OPS] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2 JSM_OP_CONGS))]);;

(* The end: the state of (-1)^c times the result, output as (X, +/-N/2, Z F),
   represents n * P + m * G_256. *)

let DMULC_FINAL = prove
 (`!f P kp n m c xs ns zs ls gs yo zo.
     P IN group_carrier p256_group /\ P = group_zpow p256_group G_256 kp /\
     c <= 1 /\ n < 2 EXP 256 /\ m < 2 EXP 256 /\
     p256_jsm_state (p256_jsm_dec(&f))
      (group_zpow p256_group G_256
        ((-- &1) pow c * (kp * p256_wnaf_top 7 n 0 + p256_wnaf_top 10 m 0)))
      (p256_jsm_dec(&xs),p256_jsm_dec(&ns),p256_jsm_dec(&zs),
       p256_jsm_dec(&ls),p256_jsm_dec(&gs)) /\
     xs < p_256 /\ yo < p_256 /\ zo < p_256 /\
     &yo = (if c = 0 then p256_jsm_half (&ns)
            else p256_jsm_neg (p256_jsm_half (&ns))) /\
     &zo = p256_jsm_mul (&zs) (&f)
     ==> represents_p256
          (group_mul p256_group (group_pow p256_group P n)
                                (group_pow p256_group G_256 m))
          (xs,yo,zo)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_mul p256_group (group_pow p256_group P n)
                         (group_pow p256_group G_256 m) =
    group_zpow p256_group G_256 (kp * &n + &m)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[GSYM GROUP_ZPOW_POW] THEN
    SIMP_TAC[GSYM GROUP_ZPOW_MUL; GROUP_ZPOW_ADD;
             GENERATOR_IN_GROUP_CARRIER_256];
    ALL_TAC] THEN
  SUBGOAL_THEN `p256_wnaf_top 7 n 0 = &n /\ p256_wnaf_top 10 m 0 = &m`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [CONJ_TAC THEN MATCH_MP_TAC P256_WNAF_TOP_0 THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p256_jsm_state]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  JSM_PT_CHOOSE_TAC
   `group_zpow p256_group G_256 ((-- &1) pow c * (kp * &n + &m))`
   `xq:int` `yq:int` THEN
  SUBGOAL_THEN
   `(&2 * p256_jsmp_half (p256_jsm_dec(&ns)) == p256_jsm_dec(&ns))
    (mod &p_256)`
  ASSUME_TAC THENL [REWRITE_TAC[JSM_OP_CONGS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(p256_jsmp_half (p256_jsm_dec(&ns)) ==
     yq * (p256_jsm_dec(&f) * p256_jsm_dec(&zs)) pow 3) (mod &p_256)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p256_jsmp_half (p256_jsm_dec(&ns))`;
                  `yq * (p256_jsm_dec(&f) * p256_jsm_dec(&zs)) pow 3`;
                  `&2:int`] JSM_CANCEL) THEN
    ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV JSM_NUMCONG_CONV) THEN REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MAP_EVERY UNDISCH_TAC
     [`(&2 * p256_jsmp_half (p256_jsm_dec(&ns)) == p256_jsm_dec(&ns))
       (mod &p_256)`;
      `(p256_jsm_dec(&ns) ==
        &2 * yq * (p256_jsm_dec(&f) * p256_jsm_dec(&zs)) pow 3)
       (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(p256_jsm_dec(&zo) == p256_jsm_dec(&f) * p256_jsm_dec(&zs)) (mod &p_256)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `&zo = p256_jsm_mul (&zs) (&f)`; JSM_DEC_OPS] THEN
    MP_TAC(SPECL [`p256_jsm_dec(&zs)`; `p256_jsm_dec(&f)`]
      (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 JSM_OP_CONGS))))) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `SOME(xq:int,yq:int) IN group_carrier p256_group`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP (ARITH_RULE
   `c <= 1 ==> c = 0 \/ c = 1`)) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW; INT_POW_1; INT_MUL_LID; INT_MUL_RID;
                              INT_ARITH `-- &1 * x:int = --x`]) THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC JSM_REPRESENTS_OUT THEN
    MAP_EVERY EXISTS_TAC
     [`p256_jsm_dec(&xs)`; `p256_jsm_dec(&yo)`;
      `p256_jsm_dec(&f) * p256_jsm_dec(&zs):int`] THEN
    ASM_REWRITE_TAC[INT_CONG_REFL] THEN
    REWRITE_TAC[ASSUME `&yo = p256_jsm_half (&ns)`; JSM_DEC_OPS] THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `group_zpow p256_group G_256 (kp * &n + &m) =
                  group_inv p256_group (SOME(xq,yq))` SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        rand(concl th) = `SOME(xq:int,yq:int)` then SUBST1_TAC(SYM th)
        else NO_TAC) THEN
      SIMP_TAC[GSYM GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_256] THEN
      AP_TERM_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[JSM_P256_INV] THEN
    MATCH_MP_TAC JSM_REPRESENTS_OUT THEN
    MAP_EVERY EXISTS_TAC
     [`p256_jsm_dec(&xs)`; `p256_jsm_dec(&yo)`;
      `p256_jsm_dec(&f) * p256_jsm_dec(&zs):int`] THEN
    ASM_REWRITE_TAC[INT_CONG_REFL] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM JSM_P256_INV] THEN ASM_SIMP_TAC[GROUP_INV];
      REWRITE_TAC[ASSUME `&yo = p256_jsm_neg (p256_jsm_half (&ns))`;
                  JSM_DEC_OPS] THEN
      MP_TAC(SPEC `--yq:int` JSM_CONG_REM) THEN
      MP_TAC(SPEC `p256_jsmp_half (p256_jsm_dec(&ns))`
        (CONJUNCT1(CONJUNCT2(CONJUNCT2 JSM_OP_CONGS)))) THEN
      UNDISCH_TAC
       `(p256_jsmp_half (p256_jsm_dec(&ns)) ==
         yq * (p256_jsm_dec(&f) * p256_jsm_dec(&zs)) pow 3) (mod &p_256)` THEN
      CONV_TAC INTEGER_RULE]]);;

prioritize_num();;

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* The start at the top position t (all digits above t zero): the state of   *)
(* the entry of the scalar digit (positive) or, if that is zero, of the      *)
(* scaled entry of the bscalar digit (positive). z1 is the Montgomery one.   *)
(* ------------------------------------------------------------------------- *)

let DMULC_START_P_MATH = prove
 (`!f P kp n m t e xe ne l g z1.
     P = group_zpow p256_group G_256 kp /\ t <= 256 /\
     (!j. t < j /\ j <= 256
          ==> p256_wnaf_digit 7 n j = &0 /\ p256_wnaf_digit 10 m j = &0) /\
     p256_wnaf_digit 7 n t = &(2 * e + 1) /\
     p256_jsm_pt (p256_jsm_dec(&f)) (group_zpow p256_group P (&(2 * e + 1)))
                 (p256_jsm_dec(&xe),p256_jsm_dec(&ne)) /\
     p256_jsm_start (&xe) (&ne) (&f) = (&l,&g) /\
     p256_jsm_dec(&z1) = &1
     ==> p256_jsm_state (p256_jsm_dec(&f))
          (group_zpow p256_group G_256
            ((-- &1) pow 0 *
             (&2 * (kp * p256_wnaf_top 7 n (t + 1) +
                    p256_wnaf_top 10 m (t + 1)) +
              kp * p256_wnaf_digit 7 n t)))
          (p256_jsm_dec(&xe),p256_jsm_dec(&ne),p256_jsm_dec(&z1),
           p256_jsm_dec(&l),p256_jsm_dec(&g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p256_wnaf_top 7 n (t + 1) = &0 /\
                p256_wnaf_top 10 m (t + 1) = &0`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC P256_WNAF_TOP_ZERO_ABOVE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `p256_wnaf_digit 7 n t = &(2 * e + 1)`;
              ASSUME `p256_jsm_dec(&z1) = &1`] THEN
  REWRITE_TAC[INT_POW; INT_MUL_RZERO; INT_ADD_LID; INT_MUL_LID] THEN
  MATCH_MP_TAC JSM_STATE_START THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`p256_jsm_dec(&f)`; `P:(int#int)option`; `kp:int`; `e:num`;
                  `p256_jsm_dec(&xe)`; `p256_jsm_dec(&ne)`; `p256_jsm_dec(&ne)`;
                  `F`] DMULC_PENTRY) THEN
    ASM_REWRITE_TAC[INT_CONG_REFL; INT_MUL_LID];
    MATCH_MP_TAC JSM_TRANSFER_START THEN FIRST_ASSUM ACCEPT_TAC]);;

let DMULC_START_G_MATH = prove
 (`!f f2 f3x2 nf3x2 kp n m t j gx gy xe ne l g z1.
     t <= 256 /\
     (!i. t < i /\ i <= 256
          ==> p256_wnaf_digit 7 n i = &0 /\ p256_wnaf_digit 10 m i = &0) /\
     p256_wnaf_digit 7 n t = &0 /\ p256_wnaf_digit 10 m t = &(2 * j + 1) /\
     represents2_p256 (group_pow p256_group G_256 (2 * j + 1)) (gx,gy) /\
     ~((p256_jsm_dec(&f) == &0) (mod &p_256)) /\
     (p256_jsm_dec(&f2) == p256_jsm_dec(&f) pow 2) (mod &p_256) /\
     (p256_jsm_dec(&f3x2) == &2 * p256_jsm_dec(&f) pow 3) (mod &p_256) /\
     (p256_jsm_dec(&nf3x2) == --(&2 * p256_jsm_dec(&f) pow 3)) (mod &p_256) /\
     &xe = p256_jsm_mul (&gx) (&f2) /\ &ne = p256_jsm_mul (&gy) (&f3x2) /\
     p256_jsm_start (&xe) (&ne) (&f) = (&l,&g) /\
     p256_jsm_dec(&z1) = &1
     ==> p256_jsm_state (p256_jsm_dec(&f))
          (group_zpow p256_group G_256
            ((-- &1) pow 0 *
             (kp * p256_wnaf_top 7 n t + p256_wnaf_top 10 m t)))
          (p256_jsm_dec(&xe),p256_jsm_dec(&ne),p256_jsm_dec(&z1),
           p256_jsm_dec(&l),p256_jsm_dec(&g))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p256_wnaf_top 7 n t = p256_wnaf_digit 7 n t /\
                p256_wnaf_top 10 m t = p256_wnaf_digit 10 m t`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC P256_WNAF_TOP_AT_TOP THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `p256_wnaf_digit 7 n t = &0`;
              ASSUME `p256_wnaf_digit 10 m t = &(2 * j + 1)`;
              ASSUME `p256_jsm_dec(&z1) = &1`] THEN
  REWRITE_TAC[INT_POW; INT_MUL_RZERO; INT_ADD_LID; INT_MUL_LID] THEN
  MATCH_MP_TAC JSM_STATE_START THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`f:num`; `f2:num`; `f3x2:num`; `nf3x2:num`; `j:num`;
                  `gx:num`; `gy:num`; `p256_jsm_dec(&xe)`; `p256_jsm_dec(&ne)`;
                  `F`] DMULC_GENTRY) THEN
    REWRITE_TAC[INT_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[JSM_DEC_OPS; CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2
      JSM_OP_CONGS)))];
    MATCH_MP_TAC JSM_TRANSFER_START THEN FIRST_ASSUM ACCEPT_TAC]);;

(* The table of P at the scale f from the table routine, for z nonzero. *)

let DMULC_TABLE_MATH = prove
 (parse_term("!x y z TA f.
     ~(z = 0) /\\
     p256_jsm_table (&x) (&y) (&z) = " ^ jsm_table_tuple_mont ^ "
     ==> !P. P IN group_carrier p256_group /\\ represents_p256 P (x,y,z)
             ==> ~((p256_jsm_dec(&f) == &0) (mod &p_256)) /\\
                 !e. e < 32
                     ==> p256_jsm_pt (p256_jsm_dec(&f))
                          (group_zpow p256_group P (&(2 * e + 1)))
                          (p256_jsm_dec(&(p256_jsm_ent_x TA e)),
                           p256_jsm_dec(&(p256_jsm_ent_n TA e)))"),
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `P:(int#int)option` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP JSM_TRANSFER_TABLE) THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP JSM_REPRESENTS_IN) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    is_neg(lhand(concl th)))) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xa:int`; `ya:int`] THEN STRIP_TAC THEN
  MATCH_MP_TAC JSM_TABLE_ENTRIES THEN
  MAP_EVERY EXISTS_TAC [`xa:int`; `ya:int`; `p256_jsm_dec(&x)`;
                        `p256_jsm_dec(&y)`; `p256_jsm_dec(&z)`] THEN
  ASM_SIMP_TAC[DMULC_DEC_CONG_ZERO]);;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The odd multiples G, 3 * G, ..., 511 * G of the generator (the static     *)
(* table of 256 entries), as in P256_DMUL_GPOWS: one tangent and 255 chords, *)
(* as represents2_p256 facts with the numerals of the table.                 *)
(* ------------------------------------------------------------------------- *)

let DMULC_GPOWS =
  let g2 = P256_HMB_TANGENT_RULE P256_HMB_G_THM in
  let rec loop i acc =
    if i >= 256 then rev acc
    else loop (i + 1) (P256_HMB_CHORD_RULE (hd acc) g2 :: acc) in
  map (REWRITE_RULE[CONJUNCT1 GROUP_ZPOW_POW]) (loop 1 [P256_HMB_G_THM]);;

let DMULC_GTABLE_POINTS = map P256_DMUL_MONT_REPRESENTS2_RULE DMULC_GPOWS;;
