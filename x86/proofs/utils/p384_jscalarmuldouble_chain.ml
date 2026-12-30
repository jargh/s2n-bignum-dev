(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The mathematics of x86 p384_jscalarmuldouble_VARIABLE_TIME                *)
(* (machine-independent): one doubling chain in the tangent coordinates of   *)
(* x86/proofs/utils/p384_jscalarmul_tangent.ml for n * P + m * G, with the   *)
(* wNAF digits of common/p384_scalarmuldouble.ml (width 7 for n, 10 for m)   *)
(* stored as 16-bit words, the table of P at the common scale F and the      *)
(* static table of G rescaled to F. Every point of the chain is written as   *)
(* a multiple of the generator G_384 (the group is cyclic), the doubling and *)
(* mixed addition lemmas are those of the tangent mathematics, and an        *)
(* addition whose result has z nonzero is generic (JSM_STATE_MADD_NZ).       *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;
needs "Library/isum.ml";;
needs "common/p384_scalarmuldouble.ml";;
needs "x86/proofs/utils/p384_jscalarmul_tangent.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The wNAF partial sums from the top are the remainders of the recoding,    *)
(* hence nonnegative, so the top nonzero digit is positive.                  *)
(* ------------------------------------------------------------------------- *)

let WNAF_TOP_REM = prove
 (`!w k j. 2 <= w /\ k < 2 EXP 384 /\ j <= 385
           ==> wnaf_top w k j =
               &(wnaf_win w k j + 2 EXP w * k DIV 2 EXP (j + w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!d. d <= 385
                    ==> wnaf_top w k (385 - d) =
                        &(wnaf_win w k (385 - d) +
                          2 EXP w * k DIV 2 EXP ((385 - d) + w))`
   (MP_TAC o SPEC `385 - j`) THENL
   [INDUCT_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[SUB_0; WNAF_TOP_385] THEN
      MP_TAC(SPECL [`w:num`; `k:num`; `384`; `385`] WNAF_REM_ZERO) THEN
      ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[];
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
      SUBGOAL_THEN `385 - d = (385 - SUC d) + 1` (fun th ->
        RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`w:num`; `k:num`; `385 - SUC d`] WNAF_TOP_STEP) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(SPECL [`w:num`; `k:num`; `385 - SUC d`] WNAF_REM_STEP) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[]];
    ASM_SIMP_TAC[ARITH_RULE `j <= 385 ==> 385 - (385 - j) = j`;
                 ARITH_RULE `385 - j <= 385`]]);;

let WNAF_TOP_POS = prove
 (`!w k j. 2 <= w /\ k < 2 EXP 384 /\ j <= 385 ==> &0 <= wnaf_top w k j`,
  SIMP_TAC[WNAF_TOP_REM; INT_POS]);;

let WNAF_TOP_ZERO_ABOVE = prove
 (`!w k t. (!j. t < j /\ j <= 384 ==> wnaf_digit w k j = &0)
           ==> wnaf_top w k (t + 1) = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[wnaf_top] THEN
  MATCH_MP_TAC ISUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_ENTIRE] THEN DISJ1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let WNAF_TOP_AT_TOP = prove
 (`!w k t. t <= 384 /\ (!j. t < j /\ j <= 384 ==> wnaf_digit w k j = &0)
           ==> wnaf_top w k t = wnaf_digit w k t`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[WNAF_TOP_STEP; WNAF_TOP_ZERO_ABOVE] THEN
  INT_ARITH_TAC);;

let WNAF_TOP_DIGIT_POS = prove
 (`!w k t. 2 <= w /\ k < 2 EXP 384 /\ t <= 384 /\
           (!j. t < j /\ j <= 384 ==> wnaf_digit w k j = &0) /\
           ~(wnaf_digit w k t = &0)
           ==> &0 < wnaf_digit w k t`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `t:num`] WNAF_TOP_POS) THEN
  ASM_SIMP_TAC[WNAF_TOP_AT_TOP; ARITH_RULE `t <= 384 ==> t <= 385`] THEN
  ASM_INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The group is cyclic: every point is a multiple of G_384.                  *)
(* ------------------------------------------------------------------------- *)

let DMULC_CYCLIC = prove
 (`!P. P IN group_carrier p384_group
       ==> ?kp. P = group_zpow p384_group G_384 kp`,
  GEN_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV)
   [GSYM GENERATED_P384_GROUP] THEN
  SIMP_TAC[CARRIER_SUBGROUP_GENERATED_BY_SING; GENERATOR_IN_GROUP_CARRIER_384;
           IN_ELIM_THM] THEN
  MESON_TAC[]);;

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* A mixed addition with the result's z nonzero is not exceptional.          *)
(* ------------------------------------------------------------------------- *)

let JSM_MADD_SAMEX = prove
 (`!fs Rp Tp x n z xe ne X' N' Z' L' G' xr yr yt.
     jsm_pt (fs * z) Rp (x,n) /\ jsm_pt fs Tp (xe,ne) /\
     Rp = SOME(xr,yr) /\ Tp = SOME(xr,yt) /\
     p384_jsm_madd x n z xe ne = (X',N',Z',L',G')
     ==> (Z' == &0) (mod &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  JSM_UNFOLD_TAC p384_jsm_madd "" `p384_jsm_madd x n z xe ne` THEN
  JSM_OUTPUTS_TAC THEN JSM_OPCONGS_TAC THEN
  JSM_PT_CHOOSE_TAC `Rp:(int#int)option` `xr':int` `yr':int` THEN
  JSM_PT_CHOOSE_TAC `Tp:(int#int)option` `xt':int` `yt':int` THEN
  SUBGOAL_THEN `xr':int = xt'` SUBST_ALL_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`Rp = SOME(xr':int,yr':int)`; `Tp = SOME(xt':int,yt':int)`] THEN
    ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(mt1 == xt' * (fs * z) pow 2) (mod &p_384)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mt1:int`; `xe:int`; `mzz:int`]; ALL_TAC] THEN
  SUBGOAL_THEN `(mh == &0) (mod &p_384)` ASSUME_TAC THENL
   [JSM_ICONG_TAC [`mh:int`; `mt1:int`; `x:int`]; ALL_TAC] THEN
  JSM_ICONG_TAC [`mZ:int`; `mh:int`]);;

let JSM_MADD_NZ = prove
 (`!fs a b x n z xe ne X' N' Z' L' G'.
     jsm_pt (fs * z) (group_zpow p384_group G_384 a) (x,n) /\
     jsm_pt fs (group_zpow p384_group G_384 b) (xe,ne) /\
     p384_jsm_madd x n z xe ne = (X',N',Z',L',G') /\
     ~((Z' == &0) (mod &p_384))
     ==> ~((a - b == &0) (mod &n_384)) /\ ~((a + b == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?xt yt. group_zpow p384_group G_384 b = SOME(xt,yt)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `jsm_pt fs (group_zpow p384_group G_384 b) (xe,ne)` THEN
    REWRITE_TAC[jsm_pt] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `~((Z' == &0) (mod &p_384))` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC JSM_MADD_SAMEX THENL
   [MAP_EVERY EXISTS_TAC
     [`fs:int`; `group_zpow p384_group G_384 a`;
      `group_zpow p384_group G_384 b`; `x:int`; `n:int`; `z:int`;
      `xe:int`; `ne:int`; `X':int`; `N':int`; `L':int`; `G':int`;
      `xt:int`; `yt:int`; `yt:int`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_zpow p384_group G_384 a = group_zpow p384_group G_384 b`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[HMB_ZPOW_EQ] THEN
    UNDISCH_TAC `(a - b == &0) (mod &n_384)` THEN CONV_TAC INTEGER_RULE;
    MAP_EVERY EXISTS_TAC
     [`fs:int`; `group_zpow p384_group G_384 a`;
      `group_zpow p384_group G_384 b`; `x:int`; `n:int`; `z:int`;
      `xe:int`; `ne:int`; `X':int`; `N':int`; `L':int`; `G':int`;
      `xt:int`; `(--yt) rem &p_384`; `yt:int`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `group_zpow p384_group G_384 a =
                  group_zpow p384_group G_384 (--b)`
    SUBST1_TAC THENL
     [REWRITE_TAC[HMB_ZPOW_EQ] THEN
      UNDISCH_TAC `(a + b == &0) (mod &n_384)` THEN CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_384;
                   JSM_P384_INV]]]);;

let JSM_STATE_MADD_NZ = prove
 (`!fs a b x n z xe ne X' N' Z' L' G'.
     jsm_pt (fs * z) (group_zpow p384_group G_384 a) (x,n) /\
     jsm_pt fs (group_zpow p384_group G_384 b) (xe,ne) /\
     p384_jsm_madd x n z xe ne = (X',N',Z',L',G') /\
     ~((Z' == &0) (mod &p_384))
     ==> jsm_state fs (group_zpow p384_group G_384 (--(a + b)))
                  (X',N',Z',L',G')`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC JSM_STATE_MADD THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `n:int`; `z:int`; `xe:int`; `ne:int`] THEN
  ASM_REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_384] THEN CONJ_TAC THENL
   [REWRITE_TAC[G_384; P384_GROUP; option_DISTINCT];
    MATCH_MP_TAC JSM_MADD_NZ THEN
    MAP_EVERY EXISTS_TAC
     [`fs:int`; `x:int`; `n:int`; `z:int`; `xe:int`; `ne:int`;
      `X':int`; `N':int`; `Z':int`; `L':int`; `G':int`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The table entries as multiples of G_384: an entry of the table of P (from *)
(* JSM_TABLE_ENTRIES) with its 2y optionally negated, and an entry (x,y) of  *)
(* the static table of G used at the scale f as (x f^2, +/-2 y f^3).         *)
(* ------------------------------------------------------------------------- *)

let DMULC_PENTRY = prove
 (`!f P kp e X N N' b.
     P = group_zpow p384_group G_384 kp /\
     jsm_pt f (group_zpow p384_group P (&(2 * e + 1))) (X,N) /\
     (N' == (if b then --N else N)) (mod &p_384)
     ==> jsm_pt f (group_zpow p384_group G_384
                    ((if b then -- &1 else &1) * kp * &(2 * e + 1))) (X,N')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(SIMP_RULE[GSYM GROUP_ZPOW_MUL;
                           GENERATOR_IN_GROUP_CARRIER_384]) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (term_match [] jsm_cong_pat) o concl)) THEN
  BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN DISCH_TAC THENL
   [REWRITE_TAC[INT_ARITH `-- &1 * x * y:int = --(x * y)`] THEN
    SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_384] THEN
    MATCH_MP_TAC JSM_PT_NEG THEN EXISTS_TAC `N:int` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[INT_MUL_LID] THEN MATCH_MP_TAC JSM_PT_CONG THEN
    MAP_EVERY EXISTS_TAC [`f:int`; `X:int`; `N:int`] THEN
    ASM_MESON_TAC[INT_CONG_REFL; INT_CONG_SYM]]);;

let DMULC_GENTRY = prove
 (`!f f2 f3x2 nf3x2 j gx gy X N b.
     represents2_plain_p384 (group_pow p384_group G_384 (2 * j + 1)) (gx,gy) /\
     ~((&f == &0) (mod &p_384)) /\
     (&f2 == &f pow 2) (mod &p_384) /\
     (&f3x2 == &2 * &f pow 3) (mod &p_384) /\
     (&nf3x2 == --(&2 * &f pow 3)) (mod &p_384) /\
     (X == &gx * &f2) (mod &p_384) /\
     (N == &gy * (if b then &nf3x2 else &f3x2)) (mod &p_384)
     ==> jsm_pt (&f) (group_zpow p384_group G_384
                       ((if b then -- &1 else &1) * &(2 * j + 1))) (X,N)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[represents2_plain_p384; paired; modular_decode] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&gx rem &p_384 = &gx /\ &gy rem &p_384 = &gy`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [CONJ_TAC THEN MATCH_MP_TAC INT_REM_LT THEN
    ASM_REWRITE_TAC[INT_POS; INT_OF_NUM_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `group_zpow p384_group G_384 (&(2 * j + 1)) = SOME(&gx,&gy) /\
                SOME(&gx:int,&gy:int) IN group_carrier p384_group`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GROUP_ZPOW_POW] THEN
    FIRST_ASSUM(SUBST1_TAC o check (is_eq o concl)) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC GROUP_POW THEN
    REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_384];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> free_in `b:bool` (concl th))) THEN
  BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN DISCH_TAC THENL
   [REWRITE_TAC[INT_ARITH `-- &1 * x:int = --x`] THEN
    ASM_SIMP_TAC[GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_384;
                 JSM_P384_INV] THEN
    REWRITE_TAC[jsm_pt] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`&gx:int`; `(--(&gy)) rem &p_384`] THEN
    REWRITE_TAC[GSYM JSM_P384_INV] THEN
    ASM_SIMP_TAC[GROUP_INV; GROUP_POW; GENERATOR_IN_GROUP_CARRIER_384] THEN
    MP_TAC(SPEC `--(&gy):int` JSM_CONG_REM);
    REWRITE_TAC[INT_MUL_LID] THEN ASM_REWRITE_TAC[jsm_pt] THEN
    MAP_EVERY EXISTS_TAC [`&gx:int`; `&gy:int`] THEN
    ASM_SIMP_TAC[GROUP_POW; GENERATOR_IN_GROUP_CARRIER_384]] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `(a:int == b) (mod &p_384)`) (concl th)))) THEN
  CONV_TAC INTEGER_RULE);;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The digit arrays with one signed 16-bit word per digit (the recoding of   *)
(* this function stores 16-bit digits; widths above 8 need them).            *)
(* ------------------------------------------------------------------------- *)

let wnaf_words = define
 `(wnaf_words w k 0 = 0) /\
  (wnaf_words w k (SUC j) =
     wnaf_words w k j +
     2 EXP (16 * j) * val(word_zx(iword(wnaf_digit w k j):int64):int16))`;;

let WNAF_WORDS_BOUND = prove
 (`!w k n. wnaf_words w k n < 2 EXP (16 * n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[wnaf_words] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `16 * SUC n = 16 * n + 16`; EXP_ADD] THEN
  MP_TAC(ISPEC `word_zx(iword(wnaf_digit w k n):int64):int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  TRANS_TAC LTE_TRANS
   `2 EXP (16 * n) *
    (val(word_zx(iword(wnaf_digit w k n):int64):int16) + 1)` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC);;

let WNAF_WORDS_DIGIT = prove
 (`!w k n j.
        j < n
        ==> (wnaf_words w k n DIV 2 EXP (16 * j)) MOD 65536 =
            val(word_zx(iword(wnaf_digit w k j):int64):int16)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT] THEN
  X_GEN_TAC `j:num` THEN REWRITE_TAC[wnaf_words] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `n:num`] WNAF_WORDS_BOUND) THEN
  MP_TAC(ISPEC `word_zx(iword(wnaf_digit w k n):int64):int16` VAL_BOUND) THEN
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
(* P = G_384^kp, is G_384^(kp * T_n(i) + T_m(i)) with T_k(i) = wnaf_top of  *)
(* the digits of k from position i; the state holds (-1)^c times it, c the  *)
(* parity of the number of operations so far (each one negates).           *)
(* ------------------------------------------------------------------------- *)

let DMULC_SIGN_FLIP = prove
 (`!c a. c <= 1 ==> (-- &1) pow (1 - c) * a = --((-- &1) pow c * a)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (ARITH_RULE
   `c <= 1 ==> c = 0 \/ c = 1`)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC);;

let DMULC_EXP_STEP = prove
 (`!kp n m i. i <= 384
              ==> kp * wnaf_top 7 n i + wnaf_top 10 m i =
                  &2 * (kp * wnaf_top 7 n (i + 1) + wnaf_top 10 m (i + 1)) +
                  kp * wnaf_digit 7 n i + wnaf_digit 10 m i`,
  SIMP_TAC[WNAF_TOP_STEP] THEN INT_ARITH_TAC);;

let DMULC_STEP_DBLTAN = prove
 (`!f kp n m i c xs ns zs ls gs x' n' z' l' g'.
     i <= 384 /\ c <= 1 /\
     wnaf_digit 7 n i = &0 /\ wnaf_digit 10 m i = &0 /\
     jsm_state f (group_zpow p384_group G_384
       ((-- &1) pow c *
        (kp * wnaf_top 7 n (i + 1) + wnaf_top 10 m (i + 1))))
       (xs,ns,zs,ls,gs) /\
     p384_jsm_dbltan xs ns zs ls gs = (x',n',z',l',g')
     ==> jsm_state f (group_zpow p384_group G_384
           ((-- &1) pow (1 - c) * (kp * wnaf_top 7 n i + wnaf_top 10 m i)))
           (x',n',z',l',g')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:int`; `G_384`;
                `(-- &1) pow c *
                 (kp * wnaf_top 7 n (i + 1) + wnaf_top 10 m (i + 1))`;
                `xs:int`; `ns:int`; `zs:int`; `ls:int`; `gs:int`;
                `x':int`; `n':int`; `z':int`; `l':int`; `g':int`]
    JSM_STATE_DBLTAN) THEN
  ASM_REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_384] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[DMULC_SIGN_FLIP; DMULC_EXP_STEP] THEN INT_ARITH_TAC);;

let DMULC_STEP_DBL = prove
 (`!f kp n m i c xs ns zs ls gs x' n' z'.
     c <= 1 /\
     jsm_state f (group_zpow p384_group G_384
       ((-- &1) pow c *
        (kp * wnaf_top 7 n (i + 1) + wnaf_top 10 m (i + 1))))
       (xs,ns,zs,ls,gs) /\
     p384_jsm_dbl xs ns zs ls gs = (x',n',z')
     ==> jsm_pt (f * z') (group_zpow p384_group G_384
           ((-- &1) pow (1 - c) *
            (&2 * (kp * wnaf_top 7 n (i + 1) + wnaf_top 10 m (i + 1)))))
           (x',n')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:int`; `G_384`;
                `(-- &1) pow c *
                 (kp * wnaf_top 7 n (i + 1) + wnaf_top 10 m (i + 1))`;
                `xs:int`; `ns:int`; `zs:int`; `ls:int`; `gs:int`;
                `x':int`; `n':int`; `z':int`]
    JSM_STATE_DBL) THEN
  ASM_REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_384] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[DMULC_SIGN_FLIP] THEN INT_ARITH_TAC);;

(* The addition of the entry of a nonzero digit d: an entry of a multiple
   G_384^(kp * |d|) (P = G_384^kp) or G_384^|d|, its 2y negated iff
   (d < 0) XOR (c = 1), so that it is G_384^((-1)^c * kp * d) or
   G_384^((-1)^c * d); the result's z is nonzero. *)

let DMULC_STEP_MADD = prove
 (`!f a b c xs ns zs xe ne X' N' Z' L' G'.
     c <= 1 /\
     jsm_pt (f * zs) (group_zpow p384_group G_384 ((-- &1) pow c * a))
            (xs,ns) /\
     jsm_pt f (group_zpow p384_group G_384 ((-- &1) pow c * b)) (xe,ne) /\
     p384_jsm_madd xs ns zs xe ne = (X',N',Z',L',G') /\
     ~((Z' == &0) (mod &p_384))
     ==> jsm_state f
          (group_zpow p384_group G_384 ((-- &1) pow (1 - c) * (a + b)))
                   (X',N',Z',L',G')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`f:int`; `(-- &1) pow c * a:int`; `(-- &1) pow c * b:int`;
                `xs:int`; `ns:int`; `zs:int`; `xe:int`; `ne:int`;
                `X':int`; `N':int`; `Z':int`; `L':int`; `G':int`]
    JSM_STATE_MADD_NZ) THEN
  ASM_REWRITE_TAC[] THEN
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
     c <= 1 /\ P = group_zpow p384_group G_384 kp /\
     (d = &(2 * e + 1) \/ d = --(&(2 * e + 1))) /\
     jsm_pt f (group_zpow p384_group P (&(2 * e + 1))) (X,N) /\
     (N' == (if (d < &0 <=> c = 0) then --N else N)) (mod &p_384)
     ==> jsm_pt f (group_zpow p384_group G_384 ((-- &1) pow c * (kp * d)))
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
     represents2_plain_p384 (group_pow p384_group G_384 (2 * j + 1)) (gx,gy) /\
     ~((&f == &0) (mod &p_384)) /\
     (&f2 == &f pow 2) (mod &p_384) /\
     (&f3x2 == &2 * &f pow 3) (mod &p_384) /\
     (&nf3x2 == --(&2 * &f pow 3)) (mod &p_384) /\
     (X == &gx * &f2) (mod &p_384) /\
     (N == &gy * (if (d < &0 <=> c = 0) then &nf3x2 else &f3x2)) (mod &p_384)
     ==> jsm_pt (&f) (group_zpow p384_group G_384 ((-- &1) pow c * d)) (X,N)`,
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
   (bignum_optneg_p384 with a flag (d < 0) XOR (c = 1)). *)

let DMULC_FLAG_EQ = prove
 (`!d c. c <= 1 ==> (~(d < &0 <=> c = 1) <=> (d < &0 <=> c = 0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC o MATCH_MP (ARITH_RULE
   `c <= 1 ==> c = 0 \/ c = 1`)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let DMULC_GADD_MATH = prove
 (`!f f2 f3x2 nf3x2 kp n m i c j gx gy xs ns zs X' N' Z' L' G'.
     c <= 1 /\ i <= 384 /\
     ~((&f == &0) (mod &p_384)) /\
     (&f2 == &f pow 2) (mod &p_384) /\
     (&f3x2 == &2 * &f pow 3) (mod &p_384) /\
     (&nf3x2 == --(&2 * &f pow 3)) (mod &p_384) /\
     (wnaf_digit 10 m i = &(2 * j + 1) \/
      wnaf_digit 10 m i = --(&(2 * j + 1))) /\
     represents2_plain_p384 (group_pow p384_group G_384 (2 * j + 1)) (gx,gy) /\
     jsm_pt (&f * &zs)
      (group_zpow p384_group G_384
        ((-- &1) pow c *
         (&2 * (kp * wnaf_top 7 n (i + 1) + wnaf_top 10 m (i + 1)) +
          kp * wnaf_digit 7 n i)))
      (&xs,&ns) /\
     p384_jsm_madd (&xs) (&ns) (&zs) (&((gx * f2) MOD p_384))
       (&((gy * (if ~(wnaf_digit 10 m i < &0 <=> c = 1) then nf3x2 else f3x2))
          MOD p_384)) = (X',N',Z',L',G') /\
     ~((Z' == &0) (mod &p_384))
     ==> jsm_state (&f)
          (group_zpow p384_group G_384
            ((-- &1) pow (1 - c) * (kp * wnaf_top 7 n i + wnaf_top 10 m i)))
          (X',N',Z',L',G')`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_SIMP_TAC[DMULC_EXP_STEP; INT_ARITH `a + b + c:int = (a + b) + c`] THEN
  MATCH_MP_TAC DMULC_STEP_MADD THEN
  MAP_EVERY EXISTS_TAC
   [`&xs:int`; `&ns:int`; `&zs:int`; `&((gx * f2) MOD p_384):int`;
    `&((gy * (if ~(wnaf_digit 10 m i < &0 <=> c = 1) then nf3x2 else f3x2))
       MOD p_384):int`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DMULC_GENTRY_SIGNED THEN
  MAP_EVERY EXISTS_TAC [`f2:num`; `f3x2:num`; `nf3x2:num`; `j:num`;
                        `gx:num`; `gy:num`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM DMULC_FLAG_EQ] THEN
  CONJ_TAC THENL [ALL_TAC; COND_CASES_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; INT_CONG_LREM; GSYM INT_OF_NUM_MUL;
              INT_CONG_REFL]);;

let DMULC_PADD_MATH = prove
 (`!f P kp n m i c e xs ns zs xe ne q X' N' Z' L' G'.
     c <= 1 /\ P = group_zpow p384_group G_384 kp /\ ne < p_384 /\
     (wnaf_digit 7 n i = &(2 * e + 1) \/ wnaf_digit 7 n i = --(&(2 * e + 1))) /\
     jsm_pt (&f) (group_zpow p384_group P (&(2 * e + 1))) (&xe,&ne) /\
     (q = word 0 <=> (wnaf_digit 7 n i < &0 <=> c = 1)) /\
     jsm_pt (&f * &zs)
      (group_zpow p384_group G_384
        ((-- &1) pow c *
         (&2 * (kp * wnaf_top 7 n (i + 1) + wnaf_top 10 m (i + 1)))))
      (&xs,&ns) /\
     p384_jsm_madd (&xs) (&ns) (&zs) (&xe)
       (&(if ~(q:int64 = word 0) then (p_384 - ne) MOD p_384 else ne)) =
     (X',N',Z',L',G') /\
     ~((Z' == &0) (mod &p_384))
     ==> jsm_state (&f)
          (group_zpow p384_group G_384
            ((-- &1) pow (1 - c) *
             (&2 * (kp * wnaf_top 7 n (i + 1) + wnaf_top 10 m (i + 1)) +
              kp * wnaf_digit 7 n i)))
          (X',N',Z',L',G')`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC DMULC_STEP_MADD THEN
  MAP_EVERY EXISTS_TAC
   [`&xs:int`; `&ns:int`; `&zs:int`; `&xe:int`;
    `&(if ~(q:int64 = word 0) then (p_384 - ne) MOD p_384 else ne):int`] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC DMULC_PENTRY_SIGNED THEN
  MAP_EVERY EXISTS_TAC [`P:(int#int)option`; `e:num`; `&ne:int`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM DMULC_FLAG_EQ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[INT_CONG_REFL] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
  REWRITE_TAC[INT_CONG_LREM] THEN CONV_TAC INTEGER_RULE);;

(* The end: the state of (-1)^c times the result, output as (X, +/-N/2, Z F),
   represents n * P + m * G_384. *)

let DMULC_FINAL = prove
 (`!f P kp n m c xs ns zs ls gs yo zo.
     P IN group_carrier p384_group /\ P = group_zpow p384_group G_384 kp /\
     c <= 1 /\ n < 2 EXP 384 /\ m < 2 EXP 384 /\
     jsm_state (&f)
      (group_zpow p384_group G_384
        ((-- &1) pow c * (kp * wnaf_top 7 n 0 + wnaf_top 10 m 0)))
      (&xs,&ns,&zs,&ls,&gs) /\
     xs < p_384 /\ yo < p_384 /\ zo < p_384 /\
     &yo = (if c = 0 then p384_jsm_half (&ns)
            else p384_jsm_neg (p384_jsm_half (&ns))) /\
     &zo = p384_jsm_mul (&zs) (&f)
     ==> represents_plain_p384
          (group_mul p384_group (group_pow p384_group P n)
                                (group_pow p384_group G_384 m))
          (xs,yo,zo)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN
   `group_mul p384_group (group_pow p384_group P n)
                         (group_pow p384_group G_384 m) =
    group_zpow p384_group G_384 (kp * &n + &m)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[GSYM GROUP_ZPOW_POW] THEN
    SIMP_TAC[GSYM GROUP_ZPOW_MUL; GROUP_ZPOW_ADD;
             GENERATOR_IN_GROUP_CARRIER_384];
    ALL_TAC] THEN
  SUBGOAL_THEN `wnaf_top 7 n 0 = &n /\ wnaf_top 10 m 0 = &m`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [CONJ_TAC THEN MATCH_MP_TAC WNAF_TOP_0 THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[jsm_state]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_conj o concl)) THEN
  JSM_PT_CHOOSE_TAC
   `group_zpow p384_group G_384 ((-- &1) pow c * (kp * &n + &m))`
   `xq:int` `yq:int` THEN
  SUBGOAL_THEN `(&2 * p384_jsm_half (&ns) == &ns) (mod &p_384)` ASSUME_TAC THENL
   [REWRITE_TAC[JSM_OP_CONGS]; ALL_TAC] THEN
  SUBGOAL_THEN `(p384_jsm_half (&ns) == yq * (&f * &zs) pow 3) (mod &p_384)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`p384_jsm_half (&ns)`; `yq * (&f * &zs) pow 3`; `&2:int`]
      JSM_CANCEL) THEN
    ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV JSM_NUMCONG_CONV) THEN REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MAP_EVERY UNDISCH_TAC
     [`(&2 * p384_jsm_half (&ns) == &ns) (mod &p_384)`;
      `(&ns == &2 * yq * (&f * &zs) pow 3) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&zo == &f * &zs) (mod &p_384)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`&zs:int`; `&f:int`]
      (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 JSM_OP_CONGS))))) THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `SOME(xq:int,yq:int) IN group_carrier p384_group`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP (ARITH_RULE
   `c <= 1 ==> c = 0 \/ c = 1`)) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_REDUCE_CONV)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW; INT_MUL_LID; INT_MUL_RID;
                              INT_ARITH `-- &1 * x:int = --x`]) THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC JSM_REPRESENTS_OUT THEN
    MAP_EVERY EXISTS_TAC [`&xs:int`; `&yo:int`; `&f * &zs:int`] THEN
    ASM_REWRITE_TAC[INT_CONG_REFL];
    SUBGOAL_THEN `group_zpow p384_group G_384 (kp * &n + &m) =
                  group_inv p384_group (SOME(xq,yq))` SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
        rand(concl th) = `SOME(xq:int,yq:int)` then SUBST1_TAC(SYM th)
        else NO_TAC) THEN
      SIMP_TAC[GSYM GROUP_ZPOW_NEG; GENERATOR_IN_GROUP_CARRIER_384] THEN
      AP_TERM_TAC THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[JSM_P384_INV] THEN
    MATCH_MP_TAC JSM_REPRESENTS_OUT THEN
    MAP_EVERY EXISTS_TAC [`&xs:int`; `&yo:int`; `&f * &zs:int`] THEN
    ASM_REWRITE_TAC[INT_CONG_REFL] THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM JSM_P384_INV] THEN ASM_SIMP_TAC[GROUP_INV];
      MP_TAC(SPEC `--yq:int` JSM_CONG_REM) THEN
      MP_TAC(SPEC `p384_jsm_half (&ns)`
        (CONJUNCT1(CONJUNCT2(CONJUNCT2 JSM_OP_CONGS)))) THEN
      UNDISCH_TAC
       `(p384_jsm_half (&ns) == yq * (&f * &zs) pow 3) (mod &p_384)` THEN
      CONV_TAC INTEGER_RULE]]);;

prioritize_num();;

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* The start at the top position t (all digits above t zero): the state of   *)
(* the entry of the scalar digit (positive) or, if that is zero, of the      *)
(* scaled entry of the bscalar digit (positive).                             *)
(* ------------------------------------------------------------------------- *)

let DMULC_START_P_MATH = prove
 (`!f P kp n m t e xe ne l g.
     P = group_zpow p384_group G_384 kp /\ t <= 384 /\
     (!j. t < j /\ j <= 384
          ==> wnaf_digit 7 n j = &0 /\ wnaf_digit 10 m j = &0) /\
     wnaf_digit 7 n t = &(2 * e + 1) /\
     jsm_pt (&f) (group_zpow p384_group P (&(2 * e + 1))) (&xe,&ne) /\
     p384_jsm_start (&xe) (&ne) (&f) = (&l,&g)
     ==> jsm_state (&f)
          (group_zpow p384_group G_384
            ((-- &1) pow 0 *
             (&2 * (kp * wnaf_top 7 n (t + 1) + wnaf_top 10 m (t + 1)) +
              kp * wnaf_digit 7 n t)))
          (&xe,&ne,&1,&l,&g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `wnaf_top 7 n (t + 1) = &0 /\ wnaf_top 10 m (t + 1) = &0`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC WNAF_TOP_ZERO_ABOVE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_POW; INT_MUL_RZERO; INT_ADD_LID; INT_MUL_LID] THEN
  MATCH_MP_TAC JSM_STATE_START THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`&f:int`; `P:(int#int)option`; `kp:int`; `e:num`; `&xe:int`;
                `&ne:int`; `&ne:int`; `F`] DMULC_PENTRY) THEN
  ASM_REWRITE_TAC[INT_CONG_REFL; INT_MUL_LID]);;

let DMULC_START_G_MATH = prove
 (`!f f2 f3x2 nf3x2 kp n m t j gx gy l g.
     t <= 384 /\
     (!i. t < i /\ i <= 384
          ==> wnaf_digit 7 n i = &0 /\ wnaf_digit 10 m i = &0) /\
     wnaf_digit 7 n t = &0 /\ wnaf_digit 10 m t = &(2 * j + 1) /\
     represents2_plain_p384 (group_pow p384_group G_384 (2 * j + 1)) (gx,gy) /\
     ~((&f == &0) (mod &p_384)) /\
     (&f2 == &f pow 2) (mod &p_384) /\
     (&f3x2 == &2 * &f pow 3) (mod &p_384) /\
     (&nf3x2 == --(&2 * &f pow 3)) (mod &p_384) /\
     p384_jsm_start (&((gx * f2) MOD p_384)) (&((gy * f3x2) MOD p_384)) (&f) =
     (&l,&g)
     ==> jsm_state (&f)
          (group_zpow p384_group G_384
            ((-- &1) pow 0 * (kp * wnaf_top 7 n t + wnaf_top 10 m t)))
          (&((gx * f2) MOD p_384),&((gy * f3x2) MOD p_384),&1,&l,&g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `wnaf_top 7 n t = wnaf_digit 7 n t /\
                wnaf_top 10 m t = wnaf_digit 10 m t`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC WNAF_TOP_AT_TOP THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_POW; INT_MUL_RZERO; INT_ADD_LID; INT_MUL_LID] THEN
  MATCH_MP_TAC JSM_STATE_START THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`f:num`; `f2:num`; `f3x2:num`; `nf3x2:num`; `j:num`;
                `gx:num`; `gy:num`; `&((gx * f2) MOD p_384):int`;
                `&((gy * f3x2) MOD p_384):int`; `F`] DMULC_GENTRY) THEN
  ASM_REWRITE_TAC[INT_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; INT_CONG_LREM; GSYM INT_OF_NUM_MUL;
              INT_CONG_REFL]);;

(* The table of P at the scale f from the table routine, for z nonzero. *)

let DMULC_TABLE_MATH = prove
 (parse_term("!x y z TA f.
     ~(z = 0) /\\
     p384_jsm_table (&x) (&y) (&z) = " ^ jsm_table_tuple_tm ^ "
     ==> !P. P IN group_carrier p384_group /\\ represents_plain_p384 P (x,y,z)
             ==> ~((&f == &0) (mod &p_384)) /\\
                 !e. e < 32
                     ==> jsm_pt (&f) (group_zpow p384_group P (&(2 * e + 1)))
                                (&(jsm_ent_x TA e),&(jsm_ent_n TA e))"),
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `P:(int#int)option` THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP JSM_REPRESENTS_IN) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
                                is_exists(rand(concl th)))) THEN
  ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xa:int`; `ya:int`] THEN STRIP_TAC THEN
  MATCH_MP_TAC JSM_TABLE_ENTRIES THEN
  MAP_EVERY EXISTS_TAC [`xa:int`; `ya:int`; `x:num`; `y:num`; `z:num`] THEN
  ASM_SIMP_TAC[JSM_NUM_CONG_ZERO]);;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The odd multiples G, 3 * G, ..., 511 * G of the generator (the static     *)
(* table of 256 entries), as in DMUL_GPOWS: one tangent and 255 chords.      *)
(* ------------------------------------------------------------------------- *)

let DMULC_GPOWS =
  let g2 = HMB_TANGENT_RULE HMB_G_THM in
  let rec loop i acc =
    if i >= 256 then rev acc
    else loop (i + 1) (HMB_CHORD_RULE (hd acc) g2 :: acc) in
  map (REWRITE_RULE[CONJUNCT1 GROUP_ZPOW_POW]) (loop 1 [HMB_G_THM]);;

let DMULC_GTABLE_POINTS = map DMUL_PLAIN_REPRESENTS2_RULE DMULC_GPOWS;;
