(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The mathematics of the four-table comb p384_jscalarmulbase_alt: the       *)
(* looked-up entries are reduced, every table entry encodes its point (with  *)
(* the machinery of common/p384_signed_comb.ml), the comb states represent   *)
(* the intended multiples and no addition before the last is exceptional, so *)
(* that p384_comb_result n represents n * G_384 in plain Jacobian            *)
(* coordinates (P384_COMB_RESULT). Then the glue: COMB_LET_MATCH, which      *)
(* proves an equation p384_comb_<f> args = (outputs) from the node facts of  *)
(* a region proof, and the unfolding lemmas of the composition.              *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp384.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "common/p384_signed_comb.ml";;
needs "arm/proofs/utils/p384_comb4_spec.ml";;

(* ========================================================================= *)
(* The mathematics of the four-table comb p384_jscalarmulbase_alt, on the    *)
(* exact integer functions of its field operations (no machine code is       *)
(* involved here).                                                           *)
(*                                                                           *)
(* Main results:                                                             *)
(*   P384_COMB_ENT_BOUNDS  (the looked-up entries are reduced mod p_384)     *)
(*   P384_COMB_TAB_ENC     (every table entry encodes its point; also        *)
(*                          P384_COMB_TAB_POINTS)                            *)
(*   P384_COMB_RESULT      (p384_comb_result n represents n * G_384 in       *)
(*                          plain Jacobian coordinates)                      *)
(* and the parts: P384_COMB_LOOKUP, P384_COMB_COLUMN, P384_COMB_BEGIN,       *)
(* P384_COMB_LAST, P384_COMB_NEG_WEIER, P384_COMB_ST_INV, the recoding       *)
(* lemmas (P384_COMB_R_0, P384_COMB_UV_SUM, ...) and the no-exception facts  *)
(* P384_COMB_NONDEG_*.                                                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The x part and the (possibly complemented) y part of every looked-up      *)
(* table entry are reduced mod p_384.                                        *)
(* ------------------------------------------------------------------------- *)

let P384_COMB_TAB_LENGTH = prove
 (`LENGTH p384_comb_tab = 512`,
  REWRITE_TAC[p384_comb_tab] THEN CONV_TAC(LAND_CONV LENGTH_CONV) THEN
  REFL_TAC);;

let P384_COMB_TAB_REDUCED = prove
 (`ALL (\e. FST e < p_384 /\ SND e < p_384 /\ 2 EXP 384 - 1 - SND e < p_384)
       p384_comb_tab`,
  REWRITE_TAC[p384_comb_tab; ALL] THEN REWRITE_TAC[p_384] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P384_COMB_IDX_BOUND = prove
 (`!n j s. p384_comb_idx n j s < 128`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p384_comb_idx] THEN
  COND_CASES_TAC THEN REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC);;

let P384_COMB_TAB_EL_REDUCED = prove
 (`!k. k < 512
       ==> FST(EL k p384_comb_tab) < p_384 /\
           SND(EL k p384_comb_tab) < p_384 /\
           2 EXP 384 - 1 - SND(EL k p384_comb_tab) < p_384`,
  MP_TAC(ISPECL
   [`\e:num#num. FST e < p_384 /\ SND e < p_384 /\
                 2 EXP 384 - 1 - SND e < p_384`;
    `p384_comb_tab`] ALL_EL) THEN
  REWRITE_TAC[P384_COMB_TAB_REDUCED; P384_COMB_TAB_LENGTH]);;

let P384_COMB_ENT_BOUNDS = prove
 (`!n j s. s < 4
           ==> p384_comb_ent_x n j s < p_384 /\ p384_comb_ent_v n j s < p_384`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `128 * s + p384_comb_idx n j s` P384_COMB_TAB_EL_REDUCED) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`n:num`; `j:num`; `s:num`] P384_COMB_IDX_BOUND) THEN
    UNDISCH_TAC `s < 4` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p384_comb_ent_x; p384_comb_ent_v] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Everything below is stated over the integers.                             *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;

(* ========================================================================= *)
(* Representations and the chord on affine points.                           *)
(* ========================================================================= *)

let P384_COMB_COPRIME = prove
 (`!c. ~((c == &0) (mod &p_384)) ==> coprime(c,&p_384)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_COPRIME_LREM; GSYM INT_CONG_LREM] THEN
  SUBGOAL_THEN `&0 <= c rem &p_384 /\ c rem &p_384 < &p_384` MP_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC INT_REM_POS; MATCH_MP_TAC INT_LT_REM] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`c rem &p_384`,`d:int`) THEN
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS] THEN
  REWRITE_TAC[INT_OF_NUM_LT; GSYM num_congruent; GSYM num_coprime] THEN
  X_GEN_TAC `m:num` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[PRIME_P384] THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `~((m == 0) (mod p_384))` THEN ASM_REWRITE_TAC[CONG_REFL];
    ASM_ARITH_TAC]);;

let P384_COMB_CANCEL = prove
 (`!a b c. ~((c == &0) (mod &p_384)) /\ (a * c == b * c) (mod &p_384)
           ==> (a == b) (mod &p_384)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP P384_COMB_COPRIME) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

let P384_COMB_NZ_MUL = prove
 (`!a b. ~((a == &0) (mod &p_384)) /\ ~((b == &0) (mod &p_384))
         ==> ~((a * b == &0) (mod &p_384))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((a == &0) (mod &p_384))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC P384_COMB_CANCEL THEN
  EXISTS_TAC `b:int` THEN ASM_REWRITE_TAC[INT_MUL_LZERO]);;

(* Jacobian representation (z invertible) and the table encoding. *)

let p384_comb_jac = new_definition
 `p384_comb_jac P (x:int,y:int,z:int) <=>
    ~((z == &0) (mod &p_384)) /\
    ?X Y. P = SOME(X,Y) /\ P IN group_carrier p384_group /\
          (x == X * z pow 2) (mod &p_384) /\ (y == Y * z pow 3) (mod &p_384)`;;

let p384_comb_enc = new_definition
 `p384_comb_enc P (hx:int,v:int) <=>
    ?X Y. P = SOME(X,Y) /\ P IN group_carrier p384_group /\
          (X == &2 * hx) (mod &p_384) /\
          (Y == &2 * v - &p384_comb_h2) (mod &p_384)`;;

(* The general chord on affine points of the curve. *)

let P384_COMB_CHORD_GEN = prove
 (`!x1 y1 x2 y2 l.
        SOME(x1,y1) IN group_carrier p384_group /\
        SOME(x2,y2) IN group_carrier p384_group /\
        ~(x1 = x2) /\ (l * (x2 - x1) == y2 - y1) (mod &p_384)
        ==> group_mul p384_group (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME((l pow 2 - x1 - x2) rem &p_384,
                 (l * (x1 - (l pow 2 - x1 - x2)) - y1) rem &p_384)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HMB_P384_CURVE]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check
                       (is_conj o concl))) THEN
  ASM_REWRITE_TAC[P384_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_384`; `ring_neg (integer_mod_ring p_384) (&3)`;
    `&b_384:int`; `x1:int`; `y1:int`; `x2:int`; `y2:int`;
    `l rem &p_384`] HMB_WEIERSTRASS_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384;
              IN_INTEGER_MOD_RING_CARRIER; HMB_P384_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN ASM_REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[HMB_P384_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let P384_COMB_REDUCED_CONG = prove
 (`!a b. &0 <= a /\ a < &p_384 /\ &0 <= b /\ b < &p_384
         ==> ((a == b) (mod &p_384) <=> a = b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[INT_CONG_REFL] THEN
  DISCH_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_384:int` THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let P384_COMB_ADD_CORE = prove
 (`!xa ya xb yb m z x y.
        SOME(xa,ya) IN group_carrier p384_group /\
        SOME(xb,yb) IN group_carrier p384_group /\
        ~(xa = xb) /\ ~((z == &0) (mod &p_384)) /\
        (m * (xb - xa) == z * (yb - ya)) (mod &p_384) /\
        (x == m pow 2 - (xa + xb) * z pow 2) (mod &p_384) /\
        (y == m * (x - xa * z pow 2) + ya * z pow 3) (mod &p_384)
        ==> p384_comb_jac
             (group_inv p384_group
               (group_mul p384_group (SOME(xa,ya)) (SOME(xb,yb))))
             (x,y,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv p384_group (group_mul p384_group (SOME(xa,ya)) (SOME(xb,yb)))
    IN group_carrier p384_group`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(xb - xa:int,&p_384)` ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_COPRIME THEN
    REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
    MP_TAC(ISPECL [`xa:int`; `ya:int`] HMB_P384_CURVE) THEN
    MP_TAC(ISPECL [`xb:int`; `yb:int`] HMB_P384_CURVE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`xb:int`; `xa:int`] P384_COMB_REDUCED_CONG) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`xb - xa:int`; `yb - ya:int`;
                `&p_384:int`] INT_CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `l:int`) THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`; `l:int`]
    P384_COMB_CHORD_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `((xb - xa) * l == yb - ya) (mod &p_384)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                         REWRITE_TAC[th])] THEN
  REWRITE_TAC[p384_comb_jac] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`(l pow 2 - xa - xb) rem &p_384`;
    `(--((l * (xa - (l pow 2 - xa - xb)) - ya))) rem &p_384`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[P384_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ; INT_NEG_REM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`l pow 2 - xa - xb:int`; `&p_384:int`] INT_REM_MOD_SELF) THEN
  MP_TAC(SPECL [`--((l * (xa - (l pow 2 - xa - xb)) - ya)):int`; `&p_384:int`]
    INT_REM_MOD_SELF) THEN
  SPEC_TAC(`(--((l * (xa - (l pow 2 - xa - xb)) - ya))) rem
            &p_384`,`y3:int`) THEN
  SPEC_TAC(`(l pow 2 - xa - xb) rem &p_384`,`x3:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`((xb - xa) * l == yb - ya) (mod &p_384)`;
    `coprime(xb - xa:int,&p_384)`;
    `(x3 == l pow 2 - xa - xb) (mod &p_384)`;
    `(y3 == --(l * (xa - (l pow 2 - xa - xb)) - ya)) (mod &p_384)`;
    `(m * (xb - xa) == z * (yb - ya)) (mod &p_384)`;
    `(x == m pow 2 - (xa + xb) * z pow 2) (mod &p_384)`;
    `(y == m * (x - xa * z pow 2) + ya * z pow 3) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let P384_COMB_TWO_NZ = prove
 (`~((&2 == &0) (mod &p_384))`,
  MP_TAC(SPECL [`&2:int`; `&0:int`] P384_COMB_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; p_384] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let P384_COMB_SAME_X = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p384_group /\
        SOME(xb,yb) IN group_carrier p384_group /\ xa = xb
        ==> SOME(xa,ya) = SOME(xb,yb) \/
            SOME(xa,ya) = group_inv p384_group (SOME(xb,yb))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HMB_P384_CURVE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[P384_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN `((ya - yb) * (ya + yb) == &0) (mod &p_384)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(ya pow 2 == xb pow 3 - &3 * xb + &b_384) (mod &p_384)`;
      `(yb pow 2 == xb pow 3 - &3 * xb + &b_384) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `(ya - yb == &0) (mod &p_384)` THENL
   [DISCH_THEN(K ALL_TAC) THEN DISJ1_TAC THEN
    UNDISCH_TAC `(ya - yb == &0) (mod &p_384)` THEN
    REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
    ASM_SIMP_TAC[P384_COMB_REDUCED_CONG];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP P384_COMB_COPRIME) THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `coprime(a,n) /\ (a * b == &0) (mod n) ==> (b == &0) (mod n)`)) THEN
    DISCH_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN `(ya == --yb rem &p_384) (mod &p_384)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_RREM] THEN POP_ASSUM MP_TAC THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC P384_COMB_REDUCED_CONG THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_LT_REM_EQ; INT_REM_POS_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_384] THEN ARITH_TAC]);;

let P384_COMB_JAC_SOME = prove
 (`!P x y z. p384_comb_jac P (x,y,z)
             ==> ~((z == &0) (mod &p_384)) /\
                 ?xa ya. P = SOME(xa,ya) /\
                         SOME(xa,ya) IN group_carrier p384_group /\
                         (x == xa * z pow 2) (mod &p_384) /\
                         (y == ya * z pow 3) (mod &p_384)`,
  REWRITE_TAC[p384_comb_jac] THEN MESON_TAC[]);;

let P384_COMB_DISTINCT_X = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p384_group /\
        SOME(xb,yb) IN group_carrier p384_group /\
        ~(SOME(xa,ya) = SOME(xb,yb)) /\
        ~(SOME(xa,ya) = group_inv p384_group (SOME(xb,yb)))
        ==> ~(xa = xb)`,
  MESON_TAC[P384_COMB_SAME_X]);;

let P384_COMB_ONE_NZ = prove
 (`~((&1 == &0) (mod &p_384))`,
  MP_TAC(SPECL [`&1:int`; `&0:int`] P384_COMB_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; p_384] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let P384_COMB_NZ_POW = prove
 (`!a k. ~((a == &0) (mod &p_384)) ==> ~((a pow k == &0) (mod &p_384))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[INT_POW; P384_COMB_ONE_NZ] THEN
  ASM_MESON_TAC[P384_COMB_NZ_MUL]);;

let P384_COMB_ADD_SYM = prove
 (`!xa ya xb yb m z t s x y.
        SOME(xa,ya) IN group_carrier p384_group /\
        SOME(xb,yb) IN group_carrier p384_group /\
        ~(xa = xb) /\ ~((z == &0) (mod &p_384)) /\
        (m * (xb - xa) == z * (yb - ya)) (mod &p_384) /\
        (&2 * t == (xa + xb) * z pow 2) (mod &p_384) /\
        (&2 * s == (ya + yb) * z pow 3) (mod &p_384) /\
        (x == m pow 2 - &2 * t) (mod &p_384) /\
        (y == s + m * (x - t)) (mod &p_384)
        ==> p384_comb_jac
             (group_inv p384_group
               (group_mul p384_group (SOME(xa,ya)) (SOME(xb,yb))))
             (x,y,z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC P384_COMB_ADD_CORE THEN
  EXISTS_TAC `m:int` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(&2 * t == (xa + xb) * z pow 2) (mod &p_384)`;
      `(x == m pow 2 - &2 * t) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P384_COMB_CANCEL THEN EXISTS_TAC `&2:int` THEN
    REWRITE_TAC[P384_COMB_TWO_NZ] THEN
    MAP_EVERY UNDISCH_TAC
     [`(m * (xb - xa) == z * (yb - ya)) (mod &p_384)`;
      `(&2 * t == (xa + xb) * z pow 2) (mod &p_384)`;
      `(&2 * s == (ya + yb) * z pow 3) (mod &p_384)`;
      `(y == s + m * (x - t)) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE]);;

let P384_COMB_ADD_JSYM = prove
 (`!P1 P2 x1 y1 x2 y2 w m z t s x y.
        p384_comb_jac P1 (x1,y1,w) /\ p384_comb_jac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv p384_group P2) /\
        ~((z == &0) (mod &p_384)) /\
        (m * w * (x2 - x1) == z * (y2 - y1)) (mod &p_384) /\
        (&2 * t * w pow 2 == (x1 + x2) * z pow 2) (mod &p_384) /\
        (&2 * s * w pow 3 == (y1 + y2) * z pow 3) (mod &p_384) /\
        (x == m pow 2 - &2 * t) (mod &p_384) /\
        (y == s + m * (x - t)) (mod &p_384)
        ==> p384_comb_jac (group_inv p384_group (group_mul p384_group P1 P2))
                          (x,y,z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P384_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P384_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  MATCH_MP_TAC P384_COMB_ADD_SYM THEN
  MAP_EVERY EXISTS_TAC [`m:int`; `t:int`; `s:int`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC P384_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    MATCH_MP_TAC P384_COMB_CANCEL THEN EXISTS_TAC `w pow 3` THEN
    ASM_SIMP_TAC[P384_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_384)`; `(y1 == ya * w pow 3) (mod &p_384)`;
      `(x2 == xb * w pow 2) (mod &p_384)`; `(y2 == yb * w pow 3) (mod &p_384)`;
      `(m * w * (x2 - x1) == z * (y2 - y1)) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P384_COMB_CANCEL THEN EXISTS_TAC `w pow 2` THEN
    ASM_SIMP_TAC[P384_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_384)`;
      `(x2 == xb * w pow 2) (mod &p_384)`;
      `(&2 * t * w pow 2 == (x1 + x2) * z pow 2) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P384_COMB_CANCEL THEN EXISTS_TAC `w pow 3` THEN
    ASM_SIMP_TAC[P384_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(y1 == ya * w pow 3) (mod &p_384)`;
      `(y2 == yb * w pow 3) (mod &p_384)`;
      `(&2 * s * w pow 3 == (y1 + y2) * z pow 3) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE]);;

let P384_COMB_REDUCED_NZ = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p384_group /\
        SOME(xb,yb) IN group_carrier p384_group /\ ~(xa = xb)
        ==> ~((xa - xb == &0) (mod &p_384))`,
  REWRITE_TAC[HMB_P384_CURVE] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `(xa - xb == &0) (mod &p_384)` THEN
  REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
  ASM_SIMP_TAC[P384_COMB_REDUCED_CONG]);;

let P384_COMB_CONG_NZ = prove
 (`!a b. (a == b) (mod &p_384) /\ ~((b == &0) (mod &p_384))
         ==> ~((a == &0) (mod &p_384))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((b == &0) (mod &p_384))` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`(a == b) (mod &p_384)`;
                         `(a == &0) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let P384_COMB_ADD_ONE = prove
 (`!P1 P2 x1 y1 x2 y2 w k z m x y.
        p384_comb_jac P1 (x1,y1,w) /\ p384_comb_jac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv p384_group P2) /\
        ~((k == &0) (mod &p_384)) /\
        (z == w * k * (x1 - x2)) (mod &p_384) /\
        (m == k * (y2 - y1)) (mod &p_384) /\
        (x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_384) /\
        (y == y2 * (k * (x1 - x2)) pow 3 +
              m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_384)
        ==> p384_comb_jac (group_inv p384_group (group_mul p384_group P1 P2))
                          (x,y,z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P384_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P384_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((z == &0) (mod &p_384))` ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_CONG_NZ THEN
    EXISTS_TAC `w * k * w pow 2 * (xa - xb):int` THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(z == w * k * (x1 - x2)) (mod &p_384)`;
        `(x1 == xa * w pow 2) (mod &p_384)`;
        `(x2 == xb * w pow 2) (mod &p_384)`] THEN
      CONV_TAC INTEGER_RULE;
      REPEAT(MATCH_MP_TAC P384_COMB_NZ_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[P384_COMB_NZ_POW] THEN
      MATCH_MP_TAC P384_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul p384_group (SOME(xa,ya)) (SOME(xb,yb)) =
    group_mul p384_group (SOME(xb,yb)) (SOME(xa,ya))`
  SUBST1_TAC THENL
   [MP_TAC ABELIAN_P384_GROUP THEN REWRITE_TAC[abelian_group] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC P384_COMB_ADD_CORE THEN
  EXISTS_TAC `--m:int` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_384)`; `(y1 == ya * w pow 3) (mod &p_384)`;
      `(x2 == xb * w pow 2) (mod &p_384)`; `(y2 == yb * w pow 3) (mod &p_384)`;
      `(z == w * k * (x1 - x2)) (mod &p_384)`;
      `(m == k * (y2 - y1)) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_384)`;
      `(x2 == xb * w pow 2) (mod &p_384)`;
      `(z == w * k * (x1 - x2)) (mod &p_384)`;
      `(x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(x2 == xb * w pow 2) (mod &p_384)`; `(y2 == yb * w pow 3) (mod &p_384)`;
      `(z == w * k * (x1 - x2)) (mod &p_384)`;
      `(y == y2 * (k * (x1 - x2)) pow 3 +
             m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE]);;

(* ========================================================================= *)
(* Congruences of the field operations.                                      *)
(* ========================================================================= *)

let P384_COMB_HALF_CONST = prove
 (`&2 * &((p_384 + 1) DIV 2):int = &p_384 + &1`,
  REWRITE_TAC[p_384] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV);;

let P384_COMB_LET_CONGS = map (fun t -> prove(t,
   REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
   REWRITE_TAC[p384_comb_add; p384_comb_sub; p384_comb_mul; p384_comb_sqr;
               p384_comb_dot; INT_REM_MOD_SELF] THEN
   TRY(REWRITE_TAC[p384_comb_nadd] THEN COND_CASES_TAC THEN
       CONV_TAC INTEGER_RULE) THEN
   TRY(REWRITE_TAC[p384_comb_half] THEN
       MP_TAC(SPECL [`a * &((p_384 + 1) DIV 2):int`; `&p_384:int`]
         INT_REM_MOD_SELF) THEN
       MP_TAC P384_COMB_HALF_CONST THEN
       SPEC_TAC(`(a * &((p_384 + 1) DIV 2)) rem &p_384`,`h:int`) THEN
       SPEC_TAC(`&((p_384 + 1) DIV 2):int`,`k:int`) THEN
       CONV_TAC INTEGER_RULE)))
 [`!a b v. p384_comb_add a b = v ==> (v == a + b) (mod &p_384)`;
  `!a b v. p384_comb_sub a b = v ==> (v == a - b) (mod &p_384)`;
  `!a b v. p384_comb_mul a b = v ==> (v == a * b) (mod &p_384)`;
  `!a v. p384_comb_sqr a = v ==> (v == a pow 2) (mod &p_384)`;
  `!a v. p384_comb_half a = v ==> (&2 * v == a) (mod &p_384)`;
  `!a b v. p384_comb_nadd a b = v ==> (v == --(a + b)) (mod &p_384)`;
  `!a b c d v. p384_comb_dot a b c d = v
               ==> (v == a * b + c * d) (mod &p_384)`];;

let P384_COMB_LET_CONG_RULE th =
  try tryfind (fun c -> MATCH_MP c th) P384_COMB_LET_CONGS
  with Failure _ -> th;;

let P384_COMB_LET_CONG_TAC = RULE_ASSUM_TAC P384_COMB_LET_CONG_RULE;;

(* ========================================================================= *)
(* Tactics for the column proofs.                                            *)
(* ========================================================================= *)

(* The variable defined by a congruence assumption (v == e) or (&2 * v == e) *)
let p384_comb_cong_lhs_var tm =
  try let l = rand(rator(rator tm)) in
      if fst(dest_const(fst(strip_comb tm))) <> "==" then fail() else
      if is_var l then l else
      let op,args = strip_comb l in
      if op = `( * ):int->int->int` && rand(rator l) = `&2:int` &&
         is_var(rand l) then rand l
      else fail()
  with Failure _ -> failwith "p384_comb_cong_lhs_var";;

(* Prove the congruence goal by INTEGER_RULE from the congruence assumptions *)
(* defining the named variables.                                             *)
let P384_COMB_CONG_TAC names (asl,w as gl) =
  let ths = filter (fun (_,th) ->
     try mem (fst(dest_var(p384_comb_cong_lhs_var(concl th)))) names
     with Failure _ -> false) asl in
  (MAP_EVERY (MP_TAC o snd) ths THEN CONV_TAC INTEGER_RULE) gl;;

(* Substitute away variable-to-variable equations v = w (w a variable). *)
let P384_COMB_VAR_EQ_SUBST_TAC =
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> let l,r = dest_eq(concl th) in is_var l && is_var r)));;

let P384_COMB_NZ_FROM = prove
 (`!a b c. (c * a == b) (mod &p_384) /\ ~((b == &0) (mod &p_384))
           ==> ~((a == &0) (mod &p_384))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((b == &0) (mod &p_384))` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`(c * a == b) (mod &p_384)`;
                         `(a == &0) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

(* Add the assumption ~(v == 0) (mod p_384), proved from v == e (mod p_384)  *)
(* (by P384_COMB_CONG_TAC names) and e nonzero (by ASM_SIMP_TAC).            *)
let P384_COMB_NZ_BY_TAC v e names =
  SUBGOAL_THEN
   (mk_neg(mk_icomb(mk_icomb(mk_icomb
     (`(==):int->int->(int->int->bool)->bool`,v),`&0:int`),
     `(mod) (&p_384:int)`)))
   ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_NZ_FROM THEN
    EXISTS_TAC e THEN EXISTS_TAC `&1:int` THEN
    ASM_SIMP_TAC[P384_COMB_NZ_MUL; P384_COMB_NZ_POW] THEN
    P384_COMB_CONG_TAC names;
    ALL_TAC];;

(* ========================================================================= *)
(* More group and chord lemmas for the column theorem.                       *)
(* ========================================================================= *)

let P384_COMB_INV_NE = prove
 (`!X Y. X IN group_carrier p384_group /\ Y IN group_carrier p384_group /\
         ~(X = Y) /\ ~(X = group_inv p384_group Y)
         ==> ~(group_inv p384_group X = group_inv p384_group Y) /\
             ~(group_inv p384_group X =
               group_inv p384_group (group_inv p384_group Y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV_EQ; GROUP_INV]);;

let P384_COMB_INV_MUL_INV = prove
 (`!X Y. X IN group_carrier p384_group /\ Y IN group_carrier p384_group
         ==> group_inv p384_group
              (group_mul p384_group (group_inv p384_group X)
                                    (group_inv p384_group Y)) =
             group_mul p384_group X Y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV] THEN
  MP_TAC ABELIAN_P384_GROUP THEN REWRITE_TAC[abelian_group] THEN
  DISCH_THEN(MP_TAC o SPECL [`Y:(int#int)option`; `X:(int#int)option`]) THEN
  ASM_REWRITE_TAC[]);;

let P384_COMB_JAC_XDIFF_NZ = prove
 (`!P1 P2 x1 y1 x2 y2 w.
        p384_comb_jac P1 (x1,y1,w) /\ p384_comb_jac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv p384_group P2)
        ==> ~((x1 - x2 == &0) (mod &p_384))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P384_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P384_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC P384_COMB_CONG_NZ THEN
  EXISTS_TAC `w pow 2 * (xa - xb):int` THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_384)`;
      `(x2 == xb * w pow 2) (mod &p_384)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P384_COMB_NZ_MUL THEN ASM_SIMP_TAC[P384_COMB_NZ_POW] THEN
    MATCH_MP_TAC P384_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]);;

let P384_COMB_JAC_XDIFF_NZ_INV = prove
 (`!X Y x1 y1 x2 y2 w.
        X IN group_carrier p384_group /\ Y IN group_carrier p384_group /\
        p384_comb_jac (group_inv p384_group X) (x1,y1,w) /\
        p384_comb_jac (group_inv p384_group Y) (x2,y2,w) /\
        ~(X = Y) /\ ~(X = group_inv p384_group Y)
        ==> ~((x1 - x2 == &0) (mod &p_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC P384_COMB_JAC_XDIFF_NZ THEN
  MAP_EVERY EXISTS_TAC
   [`group_inv p384_group X:(int#int)option`;
    `group_inv p384_group Y:(int#int)option`;
    `y1:int`; `y2:int`; `w:int`] THEN
  ASM_SIMP_TAC[P384_COMB_INV_NE]);;

let P384_COMB_ADD_ONE_INV = prove
 (`!X Y x1 y1 x2 y2 w k z m x y.
        X IN group_carrier p384_group /\ Y IN group_carrier p384_group /\
        p384_comb_jac (group_inv p384_group X) (x1,y1,w) /\
        p384_comb_jac (group_inv p384_group Y) (x2,y2,w) /\
        ~(X = Y) /\ ~(X = group_inv p384_group Y) /\
        ~((k == &0) (mod &p_384)) /\
        (z == w * k * (x1 - x2)) (mod &p_384) /\
        (m == k * (y2 - y1)) (mod &p_384) /\
        (x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_384) /\
        (y == y2 * (k * (x1 - x2)) pow 3 +
              m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_384)
        ==> p384_comb_jac (group_mul p384_group X Y) (x,y,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul p384_group X Y =
    group_inv p384_group (group_mul p384_group (group_inv p384_group X)
                                               (group_inv p384_group Y))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[P384_COMB_INV_MUL_INV]; ALL_TAC] THEN
  MATCH_MP_TAC P384_COMB_ADD_ONE THEN
  MAP_EVERY EXISTS_TAC
   [`x1:int`; `y1:int`; `x2:int`; `y2:int`; `w:int`; `k:int`; `m:int`] THEN
  ASM_SIMP_TAC[P384_COMB_INV_NE]);;

(* ========================================================================= *)
(* The generic column theorem: stage1 (stage0 ...) adds the four looked-up   *)
(* points to the state (P,Q) -> (E0 + E1 + P + Q, E2 + E3 + P + Q).          *)
(* ========================================================================= *)

let P384_COMB_COLUMN = prove
 (`!P Q E0 E1 E2 E3 ixU iyU ixV iyV iW ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3
    cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt oxU oyU oxV oyV oW.
     p384_comb_jac P (ixU,iyU,iW) /\ p384_comb_jac Q (ixV,iyV,iW) /\
     p384_comb_enc E0 (ix0,iv0) /\ p384_comb_enc E1 (ix1,iv1) /\
     p384_comb_enc E2 (ix2,iv2) /\ p384_comb_enc E3 (ix3,iv3) /\
     ~(E0 = E1) /\ ~(E0 = group_inv p384_group E1) /\
     ~(E2 = E3) /\ ~(E2 = group_inv p384_group E3) /\
     ~(P = Q) /\ ~(P = group_inv p384_group Q) /\
     ~(group_mul p384_group E0 E1 = group_mul p384_group P Q) /\
     ~(group_mul p384_group E0 E1 =
       group_inv p384_group (group_mul p384_group P Q)) /\
     ~(group_mul p384_group E2 E3 = group_mul p384_group P Q) /\
     ~(group_mul p384_group E2 E3 =
       group_inv p384_group (group_mul p384_group P Q))
     ==> p384_comb_stage0 ixU iyU ixV iyV iW ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 =
         (cW,cW3,cf1,cmA,cmB,cmR,csA,csB,csY,ctB,ctR1,cxA,cxAt) /\
         p384_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt
           =
         (oxU,oyU,oxV,oyV,oW)
         ==> p384_comb_jac (group_mul p384_group (group_mul p384_group E0 E1)
                                    (group_mul p384_group P Q)) (oxU,oyU,oW) /\
             p384_comb_jac (group_mul p384_group (group_mul p384_group E2 E3)
                                    (group_mul p384_group P Q)) (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p384_comb_stage0; p384_comb_stage1] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P384_COMB_VAR_EQ_SUBST_TAC THEN P384_COMB_LET_CONG_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p384_comb_enc]) THEN
  MAP_EVERY (fun (e,x,y) ->
    FIRST_X_ASSUM(X_CHOOSE_THEN x (X_CHOOSE_THEN y STRIP_ASSUME_TAC) o
      check (fun th -> is_exists(concl th) && free_in e (concl th))))
   [`E0:(int#int)option`,`ex0:int`,`ey0:int`;
    `E1:(int#int)option`,`ex1:int`,`ey1:int`;
    `E2:(int#int)option`,`ex2:int`,`ey2:int`;
    `E3:(int#int)option`,`ex3:int`,`ey3:int`] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && not(is_var(rhs(concl th)))))) THEN
  SUBGOAL_THEN `~(ex0:int = ex1) /\ ~(ex2:int = ex3)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P384_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P384_COMB_JAC_SOME o check
    (fun th -> free_in `P:(int#int)option` (concl th) &&
               can (term_match [] `p384_comb_jac P t`) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xp:int` (X_CHOOSE_THEN `yp:int` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P384_COMB_JAC_SOME o check
    (fun th -> free_in `Q:(int#int)option` (concl th) &&
               can (term_match [] `p384_comb_jac Q t`) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `xq:int` (X_CHOOSE_THEN `yq:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && not(is_var(rhs(concl th)))))) THEN
  SUBGOAL_THEN `~(xp:int = xq)` ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((d0 == &0) (mod &p_384)) /\ ~((d1 == &0) (mod &p_384)) /\
                ~((d == &0) (mod &p_384))` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC P384_COMB_NZ_FROM THENL
     [EXISTS_TAC `ex1 - ex0:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P384_COMB_CONG_TAC ["d0"; "ex0"; "ex1"];
        MATCH_MP_TAC P384_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `ex3 - ex2:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P384_COMB_CONG_TAC ["d1"; "ex2"; "ex3"];
        MATCH_MP_TAC P384_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `iW pow 2 * (xq - xp):int` THEN EXISTS_TAC `&1:int` THEN
      CONJ_TAC THENL
       [P384_COMB_CONG_TAC ["d"; "ixU"; "ixV"];
        MATCH_MP_TAC P384_COMB_NZ_MUL THEN ASM_SIMP_TAC[P384_COMB_NZ_POW] THEN
        MATCH_MP_TAC P384_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  P384_COMB_NZ_BY_TAC `g:int` `d0 * d1:int` ["g"] THEN
  P384_COMB_NZ_BY_TAC `Q':int` `d * g:int` ["Q'"] THEN
  P384_COMB_NZ_BY_TAC `cW:int` `iW * Q':int` ["cW"] THEN
  SUBGOAL_THEN
   `p384_comb_jac (group_inv p384_group
      (group_mul p384_group (SOME(ex0,ey0)) (SOME(ex1,ey1)))) (cxA,yA,cW)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_ADD_SYM THEN
    MAP_EVERY EXISTS_TAC [`cmA:int`; `tA:int`; `csA * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P384_COMB_CONG_TAC ["cmA"; "lA"; "Z"; "cW"; "Q'"; "g"; "d0"; "eA";
                "ex0"; "ex1"; "ey0"; "ey1"];
      P384_COMB_CONG_TAC ["tA"; "x01"; "W2_"; "ex0"; "ex1"];
      P384_COMB_CONG_TAC ["csA"; "sA0"; "cW3"; "W2_"; "ey0"; "ey1"];
      P384_COMB_CONG_TAC ["cxA"; "xA0"; "mA2"];
      P384_COMB_CONG_TAC ["yA"; "cxAt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p384_comb_jac (group_inv p384_group
      (group_mul p384_group (SOME(ex2,ey2)) (SOME(ex3,ey3)))) (xB,yB,cW)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_ADD_SYM THEN
    MAP_EVERY EXISTS_TAC [`cmB:int`; `ctB:int`; `csB * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P384_COMB_CONG_TAC ["cmB"; "lB"; "Z"; "cW"; "Q'"; "g"; "d1"; "eB";
                "ex2"; "ex3"; "ey2"; "ey3"];
      P384_COMB_CONG_TAC ["ctB"; "x23"; "W2_"; "ex2"; "ex3"];
      P384_COMB_CONG_TAC ["csB"; "sB0"; "cW3"; "W2_"; "ey2"; "ey3"];
      P384_COMB_CONG_TAC ["xB"; "xB0"; "mB2"];
      P384_COMB_CONG_TAC ["yB"; "xBt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p384_comb_jac (group_inv p384_group
      (group_mul p384_group (SOME(xp,yp)) (SOME(xq,yq)))) (xR,yR,cW)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_ADD_JSYM THEN
    MAP_EVERY EXISTS_TAC [`ixU:int`; `iyU:int`; `ixV:int`; `iyV:int`; `iW:int`;
                          `cmR:int`; `ctR1:int`; `cf1 * csY:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P384_COMB_CONG_TAC ["cmR"; "ee"; "cW"; "Q'"; "d"];
      P384_COMB_CONG_TAC ["ctR1"; "sU"; "f0"; "Q2_"; "cW"];
      P384_COMB_CONG_TAC ["cf1"; "csY"; "f0"; "Q2_"; "cW"];
      P384_COMB_CONG_TAC ["xR"; "xR0"; "mR2"];
      P384_COMB_CONG_TAC ["yR"; "xRt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a == &0) (mod &p_384)) /\ ~((b == &0) (mod &p_384))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P384_COMB_CONG_NZ THENL
     [EXISTS_TAC `cxA - xR:int` THEN CONJ_TAC THENL
      [P384_COMB_CONG_TAC ["a"]; ALL_TAC] THEN
      MATCH_MP_TAC P384_COMB_JAC_XDIFF_NZ_INV THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul p384_group (SOME(ex0,ey0)) (SOME(ex1,ey1))`;
        `group_mul p384_group (SOME(xp,yp)) (SOME(xq,yq))`;
        `yA:int`; `yR:int`; `cW:int`];
      EXISTS_TAC `xB - xR:int` THEN CONJ_TAC THENL
      [P384_COMB_CONG_TAC ["b"]; ALL_TAC] THEN
      MATCH_MP_TAC P384_COMB_JAC_XDIFF_NZ_INV THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul p384_group (SOME(ex2,ey2)) (SOME(ex3,ey3))`;
        `group_mul p384_group (SOME(xp,yp)) (SOME(xq,yq))`;
        `yB:int`; `yR:int`; `cW:int`]] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC P384_COMB_ADD_ONE_INV THENL
   [MAP_EVERY EXISTS_TAC [`cxA:int`; `yA:int`; `xR:int`; `yR:int`; `cW:int`;
                          `b:int`; `mU:int`] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT CONJ_TAC THENL
     [P384_COMB_CONG_TAC ["oW"; "PP"; "a"];
      P384_COMB_CONG_TAC ["mU"; "dA"];
      P384_COMB_CONG_TAC ["oxU"; "nAR"; "f1n"; "PP"; "a"];
      P384_COMB_CONG_TAC ["oyU"; "P3"; "f1n"; "PP"; "a"; "nUn"; "n1"]];
    MAP_EVERY EXISTS_TAC [`xB:int`; `yB:int`; `xR:int`; `yR:int`; `cW:int`;
                          `a:int`; `mV:int`] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT CONJ_TAC THENL
     [P384_COMB_CONG_TAC ["oW"; "PP"; "b"];
      P384_COMB_CONG_TAC ["mV"; "dB"];
      P384_COMB_CONG_TAC ["oxV"; "nBR"; "f1n"; "PP"; "b"];
      P384_COMB_CONG_TAC ["oyV"; "P3"; "f1n"; "PP"; "b"; "nVn"; "n1"]]]);;

(* ========================================================================= *)
(* The first column (p384_comb_begin0/1), the final addition and the final   *)
(* optional negation.                                                        *)
(* ========================================================================= *)

let P384_COMB_BEGIN = prove
 (`!E0 E1 E2 E3 ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3
    cW cW3 ctA ctB cmA cmA2 clB oxU oyU oxV oyV oW.
     p384_comb_enc E0 (ix0,iv0) /\ p384_comb_enc E1 (ix1,iv1) /\
     p384_comb_enc E2 (ix2,iv2) /\ p384_comb_enc E3 (ix3,iv3) /\
     ~(E0 = E1) /\ ~(E0 = group_inv p384_group E1) /\
     ~(E2 = E3) /\ ~(E2 = group_inv p384_group E3)
     ==> p384_comb_begin0 ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 =
         (cW,cW3,ctA,ctB,cmA,cmA2,clB) /\
         p384_comb_begin1 cW cW3 ctA ctB cmA cmA2 clB
           ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 = (oxU,oyU,oxV,oyV,oW)
         ==> p384_comb_jac (group_inv p384_group (group_mul p384_group E0 E1))
                           (oxU,oyU,oW) /\
             p384_comb_jac (group_inv p384_group (group_mul p384_group E2 E3))
                           (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p384_comb_begin0; p384_comb_begin1] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P384_COMB_VAR_EQ_SUBST_TAC THEN P384_COMB_LET_CONG_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p384_comb_enc]) THEN
  MAP_EVERY (fun (e,x,y) ->
    FIRST_X_ASSUM(X_CHOOSE_THEN x (X_CHOOSE_THEN y STRIP_ASSUME_TAC) o
      check (fun th -> is_exists(concl th) && free_in e (concl th))))
   [`E0:(int#int)option`,`ex0:int`,`ey0:int`;
    `E1:(int#int)option`,`ex1:int`,`ey1:int`;
    `E2:(int#int)option`,`ex2:int`,`ey2:int`;
    `E3:(int#int)option`,`ex3:int`,`ey3:int`] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && not(is_var(rhs(concl th)))))) THEN
  SUBGOAL_THEN `~(ex0:int = ex1) /\ ~(ex2:int = ex3)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P384_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((clB == &0) (mod &p_384)) /\ ~((LA == &0) (mod &p_384))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P384_COMB_NZ_FROM THENL
     [EXISTS_TAC `ex1 - ex0:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P384_COMB_CONG_TAC ["clB"; "ex0"; "ex1"];
        MATCH_MP_TAC P384_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `ex3 - ex2:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P384_COMB_CONG_TAC ["LA"; "ex2"; "ex3"];
        MATCH_MP_TAC P384_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  P384_COMB_NZ_BY_TAC `dd0:int` `clB:int` ["dd0"] THEN
  P384_COMB_NZ_BY_TAC `oW:int` `LA * dd0:int` ["oW"] THEN
  CONJ_TAC THEN MATCH_MP_TAC P384_COMB_ADD_SYM THENL
   [MAP_EVERY EXISTS_TAC [`cmA:int`; `ctA:int`; `sA * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P384_COMB_CONG_TAC ["cmA"; "dd6"; "oW"; "dd0"; "clB"; "ex0"; "ex1";
                          "ey0"; "ey1"];
      P384_COMB_CONG_TAC ["ctA"; "X01_"; "dd4"; "W2_"; "dd1"; "ex0"; "ex1"];
      P384_COMB_CONG_TAC ["sA"; "sA0"; "cW3"; "dd4"; "W2_"; "dd1"; "ey0";
                          "ey1"];
      P384_COMB_CONG_TAC ["oxU"; "xA0"; "cmA2"; "dd7"];
      P384_COMB_CONG_TAC ["oyU"; "xAt"]];
    MAP_EVERY EXISTS_TAC [`mB:int`; `ctB:int`; `sB * cW3:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P384_COMB_CONG_TAC ["mB"; "eB"; "oW"; "dd0"; "LA"; "ex2"; "ex3"; "ey2";
                          "ey3"];
      P384_COMB_CONG_TAC ["ctB"; "X23_"; "dd4"; "W2_"; "dd1"; "ex2"; "ex3"];
      P384_COMB_CONG_TAC ["sB"; "sB0"; "cW3"; "dd4"; "W2_"; "dd1"; "ey2";
                          "ey3"];
      P384_COMB_CONG_TAC ["oxV"; "xB0"; "mB2"];
      P384_COMB_CONG_TAC ["oyV"; "xBt"]]]);;

(* From the Jacobian congruence form to weierstrass_of_jacobian. *)

let P384_COMB_JAC_IN = prove
 (`!P x y z. p384_comb_jac P (x,y,z) ==> P IN group_carrier p384_group`,
  REWRITE_TAC[p384_comb_jac] THEN MESON_TAC[]);;

let P384_COMB_JAC_WEIER = prove
 (`!P x y z. p384_comb_jac P (x,y,z) /\
             &0 <= x /\ x < &p_384 /\ &0 <= y /\ y < &p_384 /\
             &0 <= z /\ z < &p_384
             ==> weierstrass_of_jacobian (integer_mod_ring p_384) (x,y,z) = P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P384_COMB_JAC_SOME)
    STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[HMB_P384_CURVE] o
    check (fun th ->
           can (term_match [] `SOME(a:int,b:int) IN s`) (concl th))) THEN
  MP_TAC(ISPECL [`integer_mod_ring p_384`; `SOME(xa:int,ya:int)`]
    WEIERSTRASS_OF_JACOBIAN_OF_WEIERSTRASS) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384; weierstrass_point;
                  IN_INTEGER_MOD_RING_CARRIER; jacobian_of_weierstrass] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o snd) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P384; jacobian_point;
                  IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ;
                INT_OF_NUM_LT] THEN
    REWRITE_TAC[p_384] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[jacobian_eq; INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `&1 rem &p_384 = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_REM_LT THEN REWRITE_TAC[p_384] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&0 == &0) (mod &p_384))` THEN REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ARITH `~(&1:int = &0)`] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(x == xa * z pow 2) (mod &p_384)`;
    UNDISCH_TAC `(y == ya * z pow 3) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

(* The final addition U + V of the last state. *)

let P384_COMB_LAST_RANGE = prove
 (`!xU yU xV yV W X Y Z.
     p384_comb_last xU yU xV yV W = (X,Y,Z)
     ==> &0 <= X /\ X < &p_384 /\ &0 <= Y /\ Y < &p_384 /\
         &0 <= Z /\ Z < &p_384`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p384_comb_last] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[p384_comb_sub; p384_comb_add; p384_comb_mul] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_384] THEN ARITH_TAC);;

let P384_COMB_JAC_INV_X = prove
 (`!P Q x1 y1 x2 y2 w.
        p384_comb_jac P (x1,y1,w) /\ p384_comb_jac Q (x2,y2,w) /\
        P = group_inv p384_group Q
        ==> (x2 - x1 == &0) (mod &p_384)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P384_COMB_JAC_SOME)
   (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P384_COMB_JAC_SOME) ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `xa:int = xb` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `P = group_inv p384_group Q` THEN
    ASM_REWRITE_TAC[P384_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(x1 == xb * w pow 2) (mod &p_384)`;
    `(x2 == xb * w pow 2) (mod &p_384)`] THEN
  CONV_TAC INTEGER_RULE);;

let P384_COMB_LAST = prove
 (`!P Q xU yU xV yV W X Y Z.
     p384_comb_jac P (xU,yU,W) /\ p384_comb_jac Q (xV,yV,W) /\ ~(P = Q) /\
     p384_comb_last xU yU xV yV W = (X,Y,Z)
     ==> &0 <= X /\ X < &p_384 /\ &0 <= Y /\ Y < &p_384 /\
         &0 <= Z /\ Z < &p_384 /\
         weierstrass_of_jacobian (integer_mod_ring p_384) (X,Y,Z) =
         group_inv p384_group (group_mul p384_group P Q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  DISCH_THEN(fun th -> MP_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP P384_COMB_LAST_RANGE th)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p384_comb_last] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P384_COMB_VAR_EQ_SUBST_TAC THEN P384_COMB_LET_CONG_TAC THEN
  SUBGOAL_THEN `P IN group_carrier p384_group /\ Q IN group_carrier p384_group`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[P384_COMB_JAC_IN]; ALL_TAC] THEN
  ASM_CASES_TAC `P = group_inv p384_group Q` THENL
   [SUBGOAL_THEN `Z = &0` SUBST1_TAC THENL
     [MP_TAC(SPECL [`Z:int`; `&0:int`] P384_COMB_REDUCED_CONG) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REWRITE_TAC[p_384] THEN INT_ARITH_TAC;
        DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MP_TAC(SPECL [`P:(int#int)option`; `Q:(int#int)option`;
                    `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`]
        P384_COMB_JAC_INV_X) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`(Z == W * d) (mod &p_384)`; `(d == xV - xU) (mod &p_384)`] THEN
      CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_INV_ID] THEN
      REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
      REWRITE_TAC[P384_GROUP]];
    ALL_TAC] THEN
  MATCH_MP_TAC P384_COMB_JAC_WEIER THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC P384_COMB_ADD_JSYM THEN
  MAP_EVERY EXISTS_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
                        `e:int`; `t1:int`; `oo:int`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((W == &0) (mod &p_384))` ASSUME_TAC THENL
   [ASM_MESON_TAC[P384_COMB_JAC_SOME]; ALL_TAC] THEN
  SUBGOAL_THEN `~((d == &0) (mod &p_384))` ASSUME_TAC THENL
   [MATCH_MP_TAC P384_COMB_CONG_NZ THEN EXISTS_TAC `xV - xU:int` THEN
    CONJ_TAC THENL [P384_COMB_CONG_TAC ["d"]; ALL_TAC] THEN
    MATCH_MP_TAC P384_COMB_JAC_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`Q:(int#int)option`; `P:(int#int)option`;
                          `yV:int`; `yU:int`; `W:int`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GROUP_INV_INV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC P384_COMB_CONG_NZ THEN EXISTS_TAC `W * d:int` THEN
    ASM_SIMP_TAC[P384_COMB_NZ_MUL] THEN P384_COMB_CONG_TAC ["Z"];
    P384_COMB_CONG_TAC ["e"; "Z"; "d"];
    P384_COMB_CONG_TAC ["t1"; "c"; "q"; "sU"; "Z"];
    P384_COMB_CONG_TAC ["oo"; "u"; "sY"; "c"; "q"; "Z"];
    P384_COMB_CONG_TAC ["X"; "X0_"; "e2"];
    P384_COMB_CONG_TAC ["Y"; "Y0"; "Xt"]]);;

(* The final optional negation of y (0 stays 0). *)

let P384_COMB_NEG_REM = prove
 (`!y. &0 <= y /\ y < &p_384
       ==> (if y = &0 then &0 else &p_384 - y) = --y rem &p_384`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[INT_REM_UNIQUE] THEN
  SUBGOAL_THEN `&0:int < &p_384` ASSUME_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_LT; p_384] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INT_ABS_NUM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_NEG_0; INT_CONG_REFL] THENL
   [ASM_INT_ARITH_TAC;
    CONJ_TAC THENL [ASM_INT_ARITH_TAC; CONV_TAC INTEGER_RULE]]);;

let P384_COMB_NEG_WEIER = prove
 (`!x y z. &0 <= y /\ y < &p_384
           ==> weierstrass_of_jacobian (integer_mod_ring p_384)
                 (x,(if y = &0 then &0 else &p_384 - y),z) =
               group_inv p384_group
                (weierstrass_of_jacobian (integer_mod_ring p_384) (x,y,z))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P384_COMB_NEG_REM] THEN
  REWRITE_TAC[weierstrass_of_jacobian; P384_GROUP] THEN
  COND_CASES_TAC THEN REWRITE_TAC[weierstrass_neg; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_MUL_LNEG]);;

(* ========================================================================= *)
(* The table: every entry of p384_comb_tab encodes its point.                *)
(* ========================================================================= *)

(* The scalar of entry e of table s:                                         *)
(*   2^(96s+84) + sum_{u<7} (2 e_u - 1) 2^(96s+12u).                         *)

let p384_comb_tent = new_definition
 `p384_comb_tent s e =
    &2 pow (96 * s + 84) +
    isum (0..6) (\u. hmb_sbit e u * &2 pow (96 * s + 12 * u))`;;

let P384_COMB_TENT_CONV =
  REWRITE_CONV[p384_comb_tent; hmb_sbit] THENC
  DEPTH_CONV NUM_RED_CONV THENC
  ONCE_DEPTH_CONV EXPAND_ISUM_CONV THENC
  DEPTH_CONV NUM_RED_CONV THENC INT_REDUCE_CONV;;

(* The affine points of the entries of table s, by chords from the tooth     *)
(* points 2^(96s+12u) G (hmb_pow2): entry 0 is the top tooth minus the 7     *)
(* others, and entry idx is entry idx - 2^t plus 2^(96s+12t+1) G for the     *)
(* lowest set bit t of idx.                                                  *)

let p384_comb_row =
  let cache = Array.make 4 [||] in
  fun s ->
    if s < 0 || s > 3 then failwith "p384_comb_row: out of range" else
    if Array.length cache.(s) > 0 then cache.(s) else
    let b = 96 * s in
    let e0 = itlist
     (fun u th -> HMB_CHORD_RULE th (HMB_NEG_RULE (hmb_pow2 (b + 12 * u))))
     (rev(0--6)) (hmb_pow2 (b + 84)) in
    let arr = Array.make 128 e0 in
    for idx = 1 to 127 do
      let t0 = hmb_lowbit idx in
      arr.(idx) <- HMB_CHORD_RULE arr.(idx - 1 lsl t0)
                                  (hmb_pow2 (b + 12 * t0 + 1))
    done;
    cache.(s) <- arr; arr;;

let P384_COMB_ENC_INTRO = prove
 (`!P x y hx v.
      P = SOME(&x,&y) /\ P IN group_carrier p384_group /\
      (&x == &2 * &hx) (mod &p_384) /\
      (&y == &2 * &v - &p384_comb_h2) (mod &p_384)
      ==> p384_comb_enc P (&hx,&v)`,
  REWRITE_TAC[p384_comb_enc] THEN MESON_TAC[]);;

let P384_COMB_ZPOW_IN = prove
 (`!a. group_zpow p384_group G_384 a IN group_carrier p384_group`,
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_384]);;

let p384_comb_h2_num = dest_numeral(rand(concl p384_comb_h2));;

let p384_comb_tab_pair_tm =
  `(&(FST(EL (128 * s + e) p384_comb_tab)),
    &(SND(EL (128 * s + e) p384_comb_tab))):int#int`;;

(* |- p384_comb_enc (group_zpow p384_group G_384 (p384_comb_tent s e))       *)
(*      (&(FST(EL (128 * s + e) p384_comb_tab)),                             *)
(*       &(SND(EL (128 * s + e) p384_comb_tab)))      for numerals s, e      *)

let P384_COMB_ENTRY_ENC =
  let s_tm = `s:num` and e_tm = `e:num` and two = hmb_mk_num (num 2) in
  fun s e ->
    let st = mk_small_numeral s and et = mk_small_numeral e in
    let pth0 = (p384_comb_row s).(e) in
    let eth = P384_COMB_TENT_CONV
      (list_mk_comb(`p384_comb_tent`,[st; et])) in
    let pth = CONV_RULE(LAND_CONV(RAND_CONV(REWR_CONV(SYM eth)))) pth0 in
    let _,x,y = hmb_dest_pt pth in
    let ptm = vsubst [st,s_tm; et,e_tm] p384_comb_tab_pair_tm in
    let elth =
     (LAND_CONV NUM_REDUCE_CONV THENC
      RAND_CONV(REWR_CONV p384_comb_tab) THENC EL_CONV)
     (rand(rand(lhand ptm))) in
    let hxv = rand(concl elth) in
    let hx = dest_numeral(lhand hxv) and v = dest_numeral(rand hxv) in
    let cx = hmb_cong_prove (hmb_mk_num x) (hmb_imul two (hmb_mk_num hx)) in
    let cy0 = hmb_cong_prove (hmb_mk_num y)
      (hmb_isub (hmb_imul two (hmb_mk_num v)) (hmb_mk_num p384_comb_h2_num)) in
    let cytm = vsubst [hmb_mk_num y,`yy:int`; hmb_mk_num v,`vv:int`]
      `(yy == &2 * vv - &p384_comb_h2) (mod &p_384)` in
    let cy = EQ_MP (SYM(REWRITE_CONV[p384_comb_h2] cytm)) cy0 in
    let inth = SPEC (rand(lhand(concl pth))) P384_COMB_ZPOW_IN in
    let encth = MATCH_MP P384_COMB_ENC_INTRO
      (end_itlist CONJ [pth; inth; cx; cy]) in
    let peq = REWRITE_CONV[elth] ptm in
    CONV_RULE(RAND_CONV(REWR_CONV(SYM peq))) encth;;

let P384_COMB_TAB_TAC =
  W(fun (_,w) ->
    let tent = rand(rand(rator w)) in
    let s = dest_small_numeral(rand(rator tent))
    and e = dest_small_numeral(rand tent) in
    ACCEPT_TAC(P384_COMB_ENTRY_ENC s e));;

let P384_COMB_TAB_ENC = prove
 (`!s e. s < 4 /\ e < 128
         ==> p384_comb_enc (group_zpow p384_group G_384 (p384_comb_tent s e))
               (&(FST(EL (128 * s + e) p384_comb_tab)),
                &(SND(EL (128 * s + e) p384_comb_tab)))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  P384_COMB_TAB_TAC);;

(* The same, with the encoding spelled out: entry (hx,v) stores the point    *)
(* (x,y) as x == 2 * hx and y == 2 * v - 2H where 2H == 2^384 - 1.           *)

let P384_COMB_TAB_POINTS = prove
 (`!s e. s < 4 /\ e < 128
         ==> ?x y. group_zpow p384_group G_384 (p384_comb_tent s e) =
                   SOME(x,y) /\
                   (x == &2 * &(FST(EL (128 * s + e) p384_comb_tab)))
                   (mod &p_384) /\
                   (y == &2 * &(SND(EL (128 * s + e) p384_comb_tab)) -
                         &p384_comb_h2) (mod &p_384)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP P384_COMB_TAB_ENC) THEN
  REWRITE_TAC[p384_comb_enc] THEN MESON_TAC[]);;

let P384_COMB_H2_CONG = prove
 (`(&p384_comb_h2 == &2 pow 384 - &1) (mod &p_384)`,
  REWRITE_TAC[p384_comb_h2; p_384] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `-- &1:int` THEN CONV_TAC INT_REDUCE_CONV);;

(* ========================================================================= *)
(* Block sums: sum_{q<32} 2^(12q) c_q with |c_q| <= 2^11 is 0 mod n_384      *)
(* only if all c_q are 0.                                                    *)
(* ========================================================================= *)

let p384_comb_bval = new_definition
 `p384_comb_bval (c:num->int) = isum (0..31) (\q. &2 pow (12 * q) * c q)`;;

let P384_COMB_BLOCK_PARTIAL_BOUND = prove
 (`!c (m:num). (!q. q <= m ==> abs(c q) <= &2 pow 11)
         ==> &4095 * abs(isum (0..m) (\q. &2 pow (12 * q) * c q)) <=
             &2 pow 11 * (&2 pow (12 * (m + 1)) - &1)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[INT_POW; INT_MUL_LID] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `q <= m ==> q <= SUC m`]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC m`) THEN REWRITE_TAC[LE_REFL] THEN
    REWRITE_TAC[ARITH_RULE `12 * (SUC m + 1) = 12 * (m + 1) + 12`;
                ARITH_RULE `12 * SUC m = 12 * (m + 1)`; INT_POW_ADD] THEN
    MP_TAC(ISPECL [`&2:int`; `12 * (m + 1)`] INT_POW_LE) THEN
    REWRITE_TAC[INT_POS] THEN
    SPEC_TAC(`(&2 pow (12 * (m + 1))):int`,`P:int`) THEN
    SPEC_TAC(`isum (0..m) (\q. &2 pow (12 * q) * c q)`,`S:int`) THEN
    SPEC_TAC(`(c:num->int) (SUC m)`,`d:int`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`S:int`; `P * d:int`] INT_ABS_TRIANGLE) THEN
    REWRITE_TAC[INT_ABS_MUL] THEN
    SUBGOAL_THEN `abs P:int = P` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INT_ABS_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `P * abs d:int <= P * &2 pow 11` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC]);;

let P384_COMB_BLOCK_STEP0 = prove
 (`!S P d:int. abs S < P /\ S + P * d = &0 ==> d = &0 /\ S = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `d:int = &0` THENL
   [UNDISCH_TAC `S + P * d:int = &0` THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `P * &1 <= P * abs(d:int)` MP_TAC THENL
   [MATCH_MP_TAC INT_LE_LMUL THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(P * d:int) = abs S` MP_TAC THENL
   [SUBGOAL_THEN `P * d:int = --S` SUBST1_TAC THENL
     [ASM_INT_ARITH_TAC; REWRITE_TAC[INT_ABS_NEG]];
    ALL_TAC] THEN
  REWRITE_TAC[INT_ABS_MUL] THEN
  SUBGOAL_THEN `abs P:int = P` SUBST1_TAC THENL
   [REWRITE_TAC[INT_ABS_REFL] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  ASM_INT_ARITH_TAC);;

let P384_COMB_BLOCK_PARTIAL_LT = prove
 (`!c (m:num). (!q. q <= m ==> abs(c q) <= &2 pow 11)
         ==> abs(isum (0..m) (\q. &2 pow (12 * q) * c q)) <
             &2 pow (12 * (m + 1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP P384_COMB_BLOCK_PARTIAL_BOUND) THEN
  MP_TAC(ISPECL [`&2:int`; `12 * (m + 1)`] INT_POW_LE) THEN
  REWRITE_TAC[INT_POS] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let P384_COMB_BLOCK_ZERO = prove
 (`!c. (!q. q < 32 ==> abs(c q) <= &2 pow 11) /\ p384_comb_bval c = &0
       ==> !q. q < 32 ==> c q = &0`,
  GEN_TAC THEN REWRITE_TAC[p384_comb_bval] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. k <= 31
        ==> isum (0..31 - k) (\q. &2 pow (12 * q) * c q) = &0 /\
            (!q. 31 - k < q /\ q <= 31 ==> c q = &0)`
  MP_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[SUB_0] THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `m = 31 - SUC k` THEN
    SUBGOAL_THEN `31 - k = SUC m` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`isum (0..m) (\q. &2 pow (12 * q) * c q)`;
                  `(&2 pow (12 * SUC m)):int`; `(c:num->int) (SUC m)`]
      P384_COMB_BLOCK_STEP0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `12 * SUC m = 12 * (m + 1)`] THEN
      MATCH_MP_TAC P384_COMB_BLOCK_PARTIAL_LT THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN
      STRIP_TAC THEN ASM_CASES_TAC `q = SUC m` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `31`) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ISUM_SING_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[INT_POW; INT_MUL_LID] THEN STRIP_TAC THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN ASM_CASES_TAC `q = 0` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let P384_COMB_BLOCK_NZ = prove
 (`!c q0. (!q. q < 32 ==> abs(c q) <= &2 pow 11) /\ q0 < 32 /\
          ~(c q0 = &0)
          ==> ~((p384_comb_bval c == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `p384_comb_bval c = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&n_384:int` THEN
    ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
    MP_TAC(SPECL [`c:num->int`; `31`] P384_COMB_BLOCK_PARTIAL_BOUND) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[GSYM p384_comb_bval]] THEN
    REWRITE_TAC[n_384] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    MP_TAC(SPEC `c:num->int` P384_COMB_BLOCK_ZERO) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ========================================================================= *)
(* The scalars of the comb: T n j s (the teeth of column j in table s),      *)
(* C n j (their sum), R n j = sum_{t=j}^{11} 2^(t-j) C n t, and the two      *)
(* partial sums U n j, V n j after column j (U + V = R).                     *)
(* ========================================================================= *)

let p384_comb_T = new_definition
 `p384_comb_T n j s =
    isum (0..7) (\u. hmb_sbit (p384_comb_b n) (96 * s + 12 * u + j) *
                     &2 pow (96 * s + 12 * u))`;;

let p384_comb_C = new_definition
 `p384_comb_C n j =
    p384_comb_T n j 0 + p384_comb_T n j 1 + p384_comb_T n j 2 +
    p384_comb_T n j 3`;;

let p384_comb_R = new_definition
 `p384_comb_R n j = isum (j..11) (\t. &2 pow (t - j) * p384_comb_C n t)`;;

let p384_comb_U = new_definition
 `p384_comb_U n j =
  p384_comb_R n (j + 1) + p384_comb_T n j 0 + p384_comb_T n j 1`;;

let p384_comb_V = new_definition
 `p384_comb_V n j =
  p384_comb_R n (j + 1) + p384_comb_T n j 2 + p384_comb_T n j 3`;;

let p384_comb_blk = new_definition
 `p384_comb_blk n j q =
    isum (j..11) (\t.
                  &2 pow (t - j) * hmb_sbit (p384_comb_b n) (12 * q + t))`;;

(* Block forms. *)

let P384_COMB_BVAL_ADD = prove
 (`!c d. p384_comb_bval c + p384_comb_bval d = p384_comb_bval (\q. c q + d q)`,
  REWRITE_TAC[p384_comb_bval; GSYM ISUM_ADD_NUMSEG; INT_ADD_LDISTRIB]);;

let P384_COMB_BVAL_SUB = prove
 (`!c d. p384_comb_bval c - p384_comb_bval d = p384_comb_bval (\q. c q - d q)`,
  REWRITE_TAC[p384_comb_bval; GSYM ISUM_SUB_NUMSEG; INT_SUB_LDISTRIB]);;

let P384_COMB_BVAL_NEG = prove
 (`!c. --(p384_comb_bval c) = p384_comb_bval (\q. --(c q))`,
  REWRITE_TAC[p384_comb_bval; GSYM ISUM_NEG; INT_MUL_RNEG]);;

let P384_COMB_T_BLOCK = prove
 (`!n j s. s < 4
           ==> p384_comb_T n j s =
               p384_comb_bval (\q. if q DIV 8 = s
                                   then hmb_sbit (p384_comb_b n) (12 * q + j)
                                   else &0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `s < 4 <=> s = 0 \/ s = 1 \/ s = 2 \/ s = 3`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[p384_comb_T; p384_comb_bval] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_ADD_LID; INT_ADD_RID] THEN
  CONV_TAC INT_RING);;

let P384_COMB_C_BLOCK = prove
 (`!n j. p384_comb_C n j =
         p384_comb_bval (\q. hmb_sbit (p384_comb_b n) (12 * q + j))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p384_comb_C; p384_comb_T; p384_comb_bval] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  CONV_TAC INT_RING);;

let P384_COMB_R_BLOCK = prove
 (`!n j. p384_comb_R n j = p384_comb_bval (p384_comb_blk n j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p384_comb_R; P384_COMB_C_BLOCK; p384_comb_bval;
              p384_comb_blk] THEN
  REWRITE_TAC[GSYM ISUM_LMUL] THEN
  GEN_REWRITE_TAC LAND_CONV [ISUM_SWAP_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  REWRITE_TAC[INT_MUL_AC]);;

let P384_COMB_R_12 = prove
 (`!n. p384_comb_R n 12 = &0`,
  GEN_TAC THEN REWRITE_TAC[p384_comb_R] THEN
  MATCH_MP_TAC ISUM_TRIV_NUMSEG THEN ARITH_TAC);;

let P384_COMB_R_STEP = prove
 (`!n j. j <= 11
         ==> p384_comb_R n j = p384_comb_C n j + &2 * p384_comb_R n (j + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p384_comb_R] THEN
  ASM_SIMP_TAC[ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_LID; GSYM ISUM_LMUL] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC ISUM_EQ_NUMSEG THEN
  X_GEN_TAC `t:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `t - j = (t - (j + 1)) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[INT_POW_ADD] THEN INT_ARITH_TAC]);;

let P384_COMB_UV_SUM = prove
 (`!n j. j <= 11 ==> p384_comb_U n j + p384_comb_V n j = p384_comb_R n j`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P384_COMB_R_STEP] THEN
  REWRITE_TAC[p384_comb_U; p384_comb_V; p384_comb_C] THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* R n 0 is the odd recoded scalar K = p384_comb_kodd n.                     *)
(* ========================================================================= *)

let P384_COMB_ISUM_REINDEX12 = prove
 (`!f k. isum (0..12 * k + 11) f =
         isum (0..k) (\q. isum (0..11) (\t. f (12 * q + t)))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ISUM_SING_NUMSEG; MULT_CLAUSES; ADD_CLAUSES; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `12 * SUC k + 11 = (12 * k + 11) + 12`] THEN
  SIMP_TAC[ISUM_ADD_SPLIT; LE_0] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `(12 * k + 11) + 1 = 0 + 12 * SUC k`;
              ARITH_RULE `(12 * k + 11) + 12 = 11 + 12 * SUC k`] THEN
  REWRITE_TAC[ISUM_OFFSET] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ADD_SYM]);;

let P384_COMB_KODD_PROPS = prove
 (`!n. ODD(p384_comb_kodd n) /\ 1 <= p384_comb_kodd n /\
       p384_comb_kodd n <= n_384`,
  GEN_TAC THEN REWRITE_TAC[p384_comb_kodd] THEN
  SUBGOAL_THEN `n MOD n_384 < n_384` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; n_384] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ODD n_384` MP_TAC THENL
   [REWRITE_TAC[n_384] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SPEC_TAC(`n MOD n_384`,`k:num`) THEN SPEC_TAC(`n_384`,`N:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `ODD(N - k)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REWRITE_TAC[ODD_SUB] THEN ASM_MESON_TAC[NOT_EVEN];
      ASM_ARITH_TAC];
    SUBGOAL_THEN `ODD k` ASSUME_TAC THENL
     [ASM_MESON_TAC[NOT_EVEN]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(k = 0)` MP_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `ODD 0` THEN
      REWRITE_TAC[ODD];
      ASM_ARITH_TAC]]);;

let P384_COMB_R_0 = prove
 (`!n. p384_comb_R n 0 = &(p384_comb_kodd n)`,
  GEN_TAC THEN
  REWRITE_TAC[P384_COMB_R_BLOCK; p384_comb_bval; p384_comb_blk] THEN
  REWRITE_TAC[SUB_0; GSYM ISUM_LMUL] THEN
  SUBGOAL_THEN
   `isum (0..31) (\q. isum (0..11) (\t. &2 pow (12 * q) *
       &2 pow t * hmb_sbit (p384_comb_b n) (12 * q + t))) =
    isum (0..383) (\p. hmb_sbit (p384_comb_b n) p * &2 pow p)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    REWRITE_TAC[ARITH_RULE `383 = 12 * 31 + 11`; P384_COMB_ISUM_REINDEX12] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[INT_POW_ADD] THEN REWRITE_TAC[INT_MUL_AC];
    ALL_TAC] THEN
  REWRITE_TAC[HMB_SBIT_SUM] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[p384_comb_b] THEN
  MP_TAC(SPEC `n:num` P384_COMB_KODD_PROPS) THEN
  SPEC_TAC(`p384_comb_kodd n`,`K:num`) THEN GEN_TAC THEN
  REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC(2 * m) DIV 2 = m`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[n_384]) THEN
  SUBGOAL_THEN `(m + 2 EXP 383) MOD 2 EXP 384 = m + 2 EXP 383` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; ADD1] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* ========================================================================= *)
(* Bounds and oddness of the block digits of R.                              *)
(* ========================================================================= *)

let P384_COMB_ODD_NZ = prove
 (`!x y:int. (x = &1 \/ x = -- &1) ==> ~(x + &2 * y = &0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(INT_ARITH `y:int = &0 \/ &1 <= y \/ y <= -- &1`) THEN INT_ARITH_TAC);;

let P384_COMB_BLK_BOUND = prove
 (`!n j q. j <= 11 ==> abs(p384_comb_blk n j q) <= &2 pow (12 - j) - &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p384_comb_blk] THEN
  MP_TAC(ISPECL [`j:num`;
    `\t. &2 pow (t - j) * hmb_sbit (p384_comb_b n) (12 * q + t)`;
    `0`; `11 - j`] ISUM_OFFSET) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; ARITH_RULE `j <= 11 ==> 11 - j + j = 11`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD_SUB] THEN
  ASM_SIMP_TAC[ARITH_RULE `j <= 11 ==> 12 - j = (11 - j) + 1`] THEN
  MATCH_MP_TAC HMB_ISUM_POW2_BOUND THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM] THEN
  MP_TAC(SPECL [`p384_comb_b n`; `12 * q + p + j`] HMB_SBIT_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let P384_COMB_BLK_NZ = prove
 (`!n j q. j <= 11 ==> ~(p384_comb_blk n j q = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[p384_comb_blk; ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_LID] THEN
  SUBGOAL_THEN
   `isum (j + 1..11)
      (\t. &2 pow (t - j) * hmb_sbit (p384_comb_b n) (12 * q + t)) =
    &2 * isum (j + 1..11)
      (\t. &2 pow (t - (j + 1)) * hmb_sbit (p384_comb_b n) (12 * q + t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ_NUMSEG THEN
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `t - j = (t - (j + 1)) + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[INT_POW_ADD] THEN INT_ARITH_TAC];
    MATCH_MP_TAC P384_COMB_ODD_NZ THEN REWRITE_TAC[HMB_SBIT_CASES]]);;

(* ========================================================================= *)
(* The no-exception facts: the scalars whose nonvanishing mod n_384 the      *)
(* column, begin and last additions need.                                    *)
(* ========================================================================= *)

let P384_COMB_SBIT_ABS = prove
 (`!u p. abs(hmb_sbit u p) = &1`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `p:num`] HMB_SBIT_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let P384_COMB_SBIT_NZ = prove
 (`!u p. ~(hmb_sbit u p = &0)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `p:num`] HMB_SBIT_CASES) THEN
  INT_ARITH_TAC);;

let P384_COMB_BLK_BOUND11 = prove
 (`!n j q. 1 <= j /\ j <= 11 ==> abs(p384_comb_blk n j q) <= &2047`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `q:num`] P384_COMB_BLK_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`12 - j`; `11`; `&2:int`] INT_POW_MONO) THEN
  ANTS_TAC THENL
  [ASM_ARITH_TAC; CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* The digits of these block sums: bound each sbit and blk term, split the   *)
(* table selections and finish by linear arithmetic.                         *)

let P384_COMB_DIGIT_TAC =
  let is_sb t = match t with
      Comb(Comb(Const("hmb_sbit",_),_),_) -> true | _ -> false
  and is_blk t = match t with
      Comb(Comb(Comb(Const("p384_comb_blk",_),_),_),_) -> true | _ -> false in
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  W(fun (_,w) ->
    MAP_EVERY (fun t ->
               MP_TAC(SPECL [rand(rator t); rand t] P384_COMB_SBIT_ABS))
      (find_terms is_sb w)) THEN
  W(fun (_,w) ->
    MAP_EVERY (fun t ->
       let n = rand(rator(rator t)) and j = rand(rator t) and q = rand t in
       MP_TAC(SPECL [n; j; q] P384_COMB_BLK_BOUND11))
      (find_terms is_blk w)) THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;;

let P384_COMB_NONDEG_PREP_TAC =
  SIMP_TAC[P384_COMB_T_BLOCK; P384_COMB_R_BLOCK; ARITH] THEN
  REWRITE_TAC[P384_COMB_BVAL_ADD; P384_COMB_BVAL_SUB] THEN
  MATCH_MP_TAC P384_COMB_BLOCK_NZ;;

let P384_COMB_NONDEG_Q0_TAC q0 =
  EXISTS_TAC q0 THEN BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[INT_SUB_RZERO; INT_ADD_RID; INT_ADD_LID; INT_SUB_LZERO;
              INT_NEG_EQ_0; INT_NEG_0] THEN
  CONJ_TAC THENL [P384_COMB_DIGIT_TAC; ALL_TAC];;

let P384_COMB_NONDEG_T01 = prove
 (`!n j. ~((p384_comb_T n j 0 - p384_comb_T n j 1 == &0) (mod &n_384)) /\
         ~((p384_comb_T n j 0 + p384_comb_T n j 1 == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN P384_COMB_NONDEG_PREP_TAC THEN
  P384_COMB_NONDEG_Q0_TAC `0` THEN REWRITE_TAC[P384_COMB_SBIT_NZ]);;

let P384_COMB_NONDEG_T23 = prove
 (`!n j. ~((p384_comb_T n j 2 - p384_comb_T n j 3 == &0) (mod &n_384)) /\
         ~((p384_comb_T n j 2 + p384_comb_T n j 3 == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN P384_COMB_NONDEG_PREP_TAC THEN
  P384_COMB_NONDEG_Q0_TAC `16` THEN REWRITE_TAC[P384_COMB_SBIT_NZ]);;

let P384_COMB_NONDEG_UV = prove
 (`!n j. ~((p384_comb_T n j 0 + p384_comb_T n j 1 - p384_comb_T n j 2 -
            p384_comb_T n j 3 == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN P384_COMB_NONDEG_PREP_TAC THEN
  P384_COMB_NONDEG_Q0_TAC `0` THEN REWRITE_TAC[P384_COMB_SBIT_NZ]);;

let P384_COMB_NONDEG_R = prove
 (`!n j. 1 <= j /\ j <= 11 ==> ~((p384_comb_R n j == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN P384_COMB_NONDEG_PREP_TAC THEN
  P384_COMB_NONDEG_Q0_TAC `0` THEN ASM_SIMP_TAC[P384_COMB_BLK_NZ]);;

let P384_COMB_NONDEG_RT = prove
 (`!n j. j <= 10
         ==> ~((p384_comb_R n (j + 1) + (p384_comb_T n j 0 + p384_comb_T n j 1)
                == &0) (mod &n_384)) /\
             ~((p384_comb_R n (j + 1) - (p384_comb_T n j 0 + p384_comb_T n j 1)
                == &0) (mod &n_384)) /\
             ~((p384_comb_R n (j + 1) + (p384_comb_T n j 2 + p384_comb_T n j 3)
                == &0) (mod &n_384)) /\
             ~((p384_comb_R n (j + 1) - (p384_comb_T n j 2 + p384_comb_T n j 3)
                == &0) (mod &n_384))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= j + 1 /\ j + 1 <= 11` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN P384_COMB_NONDEG_PREP_TAC THENL
   [P384_COMB_NONDEG_Q0_TAC `16`; P384_COMB_NONDEG_Q0_TAC `16`;
    P384_COMB_NONDEG_Q0_TAC `0`; P384_COMB_NONDEG_Q0_TAC `0`] THEN
  ASM_SIMP_TAC[P384_COMB_BLK_NZ]);;

(* ========================================================================= *)
(* The lookups: entry idx n j s of table s, complemented iff neg n j s,      *)
(* encodes T n j s G for j = 11 and -T n j s G for j < 11.                   *)
(* ========================================================================= *)

let P384_COMB_BITS7 = prove
 (`!b:num->num u.
     (!i. b i < 2) /\ u < 7
     ==> ((nsum (0..7) (\i. 2 EXP i * b i) MOD 128) DIV 2 EXP u) MOD 2 =
         b u /\
         ((127 - nsum (0..7) (\i. 2 EXP i * b i) MOD 128) DIV 2 EXP u) MOD 2 =
         1 - b u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nsum (0..7) (\i. 2 EXP i * b i) MOD 128 = nsum (0..6) (\i. 2 EXP i * b i)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `128 = 2 EXP 7`] THEN
    ASM_SIMP_TAC[DIGITSUM_MOD; FINITE_NUMSEG] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `127 - nsum (0..6) (\i. 2 EXP i * b i) =
    nsum (0..6) (\i. 2 EXP i * (1 - b i))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `x + y = 127 ==> 127 - x = y`) THEN
    REWRITE_TAC[GSYM NSUM_ADD_NUMSEG; GSYM LEFT_ADD_DISTRIB] THEN
    SUBGOAL_THEN
      `!i. (b:num->num) i + (1 - b i) = 1` (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN FIRST_ASSUM(MP_TAC o SPEC `i:num`) THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[MULT_CLAUSES] THEN CONV_TAC(LAND_CONV EXPAND_NSUM_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `u IN 0..6` ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[DIGITSUM_DIV_MOD; FINITE_NUMSEG; ARITH_RULE `1 - x < 2`]);;

let P384_COMB_TENT_IDX = prove
 (`!n j s. p384_comb_tent s (p384_comb_idx n j s) =
           if p384_comb_top n j s then p384_comb_T n j s
           else --(p384_comb_T n j s)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `\u. (p384_comb_b n DIV 2 EXP (96 * s + 12 * u + j)) MOD 2`
    P384_COMB_BITS7) THEN
  BETA_TAC THEN REWRITE_TAC[MOD_LT_EQ; ARITH_EQ; GSYM p384_comb_win] THEN
  DISCH_TAC THEN
  REWRITE_TAC[p384_comb_tent; p384_comb_T; p384_comb_idx] THEN
  REWRITE_TAC[ARITH_RULE `7 = SUC 6`; ISUM_CLAUSES_NUMSEG; LE_0] THEN
  BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  ASM_CASES_TAC `p384_comb_top n j s` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `hmb_sbit (p384_comb_b n) (96 * s + 84 + j) = &1`
    SUBST1_TAC THENL
     [UNDISCH_TAC `p384_comb_top n j s` THEN
      REWRITE_TAC[p384_comb_top; hmb_sbit; ODD_MOD] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC(INT_ARITH `a:int = b ==> c + a = b + &1 * c`) THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    REWRITE_TAC[hmb_sbit] THEN
    ASM_SIMP_TAC[ARITH_RULE `u <= 6 ==> u < 7`];
    SUBGOAL_THEN `hmb_sbit (p384_comb_b n) (96 * s + 84 + j) = -- &1`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~p384_comb_top n j s` THEN
      REWRITE_TAC[p384_comb_top; hmb_sbit; NOT_ODD; EVEN_MOD] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC(INT_ARITH `a:int = --b ==> c + a = --(b + -- &1 * c)`) THEN
    REWRITE_TAC[GSYM ISUM_NEG] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    REWRITE_TAC[hmb_sbit] THEN
    ASM_SIMP_TAC[ARITH_RULE `u <= 6 ==> u < 7`] THEN
    REWRITE_TAC[MOD_2_CASES] THEN COND_CASES_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC]);;

let P384_COMB_ENC_COMPL = prove
 (`!P hx v. p384_comb_enc P (&hx,&v) /\ v < 2 EXP 384
            ==> p384_comb_enc (group_inv p384_group P)
                              (&hx,&(2 EXP 384 - 1 - v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p384_comb_enc] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `X:int` (X_CHOOSE_THEN `Y:int` STRIP_ASSUME_TAC))
   ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`X:int`; `--Y rem &p_384`] THEN
  ASM_SIMP_TAC[GROUP_INV] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[P384_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(2 EXP 384 - 1 - v):int = &2 pow 384 - &1 - &v`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `x + &v + &1 = y ==> x = y - &1 - &v:int`) THEN
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_POW; INT_OF_NUM_EQ] THEN
    UNDISCH_TAC `v < 2 EXP 384` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_CONG_LREM] THEN
  MP_TAC P384_COMB_H2_CONG THEN
  UNDISCH_TAC `(Y == &2 * &v - &p384_comb_h2) (mod &p_384)` THEN
  CONV_TAC INTEGER_RULE);;

let P384_COMB_LOOKUP = prove
 (`!n j s.
     s < 4
     ==> p384_comb_enc
          (group_zpow p384_group G_384
            (if j < 11 then --(p384_comb_T n j s) else p384_comb_T n j s))
          (&(p384_comb_ent_x n j s),&(p384_comb_ent_v n j s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:num`; `p384_comb_idx n j s`] P384_COMB_TAB_ENC) THEN
  ASM_REWRITE_TAC[P384_COMB_IDX_BOUND; P384_COMB_TENT_IDX] THEN
  MP_TAC(SPEC `128 * s + p384_comb_idx n j s` P384_COMB_TAB_EL_REDUCED) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`n:num`; `j:num`; `s:num`] P384_COMB_IDX_BOUND) THEN
    UNDISCH_TAC `s < 4` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p384_comb_ent_x; p384_comb_ent_v; p384_comb_neg] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SPEC_TAC(`EL (128 * s + p384_comb_idx n j s) p384_comb_tab`,`e:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`hx:num`; `v:num`] THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `v < 2 EXP 384` ASSUME_TAC THENL
   [UNDISCH_TAC `v < p_384` THEN REWRITE_TAC[p_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `j < 11` THEN ASM_CASES_TAC `p384_comb_top n j s` THEN
  ASM_REWRITE_TAC[] THEN
  TRY(DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP P384_COMB_ENC_COMPL
           (CONJ th (ASSUME `v < 2 EXP 384`)))) THEN
    REWRITE_TAC[GSYM HMB_ZPOW_NEG; INT_NEG_NEG] THEN NO_TAC) THEN
  REWRITE_TAC[]);;

(* ========================================================================= *)
(* The composition over the 12 columns and the final result.                 *)
(* ========================================================================= *)

let P384_COMB_TUPLE3 = prove
 (`!t:int#int#int. ?a b c. t = (a,b,c)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P384_COMB_TUPLE5 = prove
 (`!t:int#int#int#int#int. ?a b c d e. t = (a,b,c,d,e)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P384_COMB_TUPLE7 = prove
 (`!t:int#int#int#int#int#int#int. ?a b c d e f g. t = (a,b,c,d,e,f,g)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P384_COMB_TUPLE13 = prove
 (`!t:int#int#int#int#int#int#int#int#int#int#int#int#int.
     ?a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13.
       t = (a1,a2,a3,a4,a5,a6,a7,a8,a9,a10,a11,a12,a13)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P384_COMB_NOT_CONG_FROM = prove
 (`!x y e. ~((e == &0) (mod &n_384)) /\ (x - y = e \/ y - x = e)
           ==> ~((x == y) (mod &n_384))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (DISJ_CASES_THEN (SUBST1_TAC o SYM))) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC INTEGER_RULE);;

let P384_COMB_UV_FACTS = prove
 (`!n j. j <= 10
         ==> p384_comb_U n (j + 1) + p384_comb_V n (j + 1) =
             p384_comb_R n (j + 1) /\
             p384_comb_U n (j + 1) - p384_comb_V n (j + 1) =
             p384_comb_T n (j + 1) 0 + p384_comb_T n (j + 1) 1 -
             p384_comb_T n (j + 1) 2 - p384_comb_T n (j + 1) 3 /\
             p384_comb_U n j =
             p384_comb_R n (j + 1) + p384_comb_T n j 0 + p384_comb_T n j 1 /\
             p384_comb_V n j =
             p384_comb_R n (j + 1) + p384_comb_T n j 2 + p384_comb_T n j 3`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC P384_COMB_UV_SUM THEN ASM_ARITH_TAC;
    REWRITE_TAC[p384_comb_U; p384_comb_V] THEN INT_ARITH_TAC;
    REWRITE_TAC[p384_comb_U];
    REWRITE_TAC[p384_comb_V]]);;

(* For a goal ~((x == y) (mod &n_384)): find an assumption ~((e == &0) ...)
   with x - y = e or y - x = e, given the facts P384_COMB_UV_FACTS at j. *)

let P384_COMB_NOT_CONG_TAC =
  let is_nz c =
    is_neg c &&
    (try fst(dest_const(repeat rator (dest_neg c))) = "==" &&
         rand(rator(dest_neg c)) = `&0:int`
     with Failure _ -> false) in
  MATCH_MP_TAC P384_COMB_NOT_CONG_FROM THEN
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_nz c then
      let e = rand(rator(rator(dest_neg c))) in
      EXISTS_TAC e THEN CONJ_TAC THENL
       [ACCEPT_TAC th;
        MP_TAC(MP (SPECL [`n:num`; `j:num`] P384_COMB_UV_FACTS) (ASSUME
            `j <= 10`)) THEN
        INT_ARITH_TAC]
    else NO_TAC);;

let P384_COMB_COLUMN_STEP = prove
 (`!n j xU yU xV yV W cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt
    oxU oyU oxV oyV oW.
     j <= 10 /\
     p384_comb_jac (group_zpow p384_group G_384 (--(p384_comb_U n (j + 1))))
                   (xU,yU,W) /\
     p384_comb_jac (group_zpow p384_group G_384 (--(p384_comb_V n (j + 1))))
                   (xV,yV,W) /\
     p384_comb_stage0 xU yU xV yV W
        (&(p384_comb_ent_x n j 0)) (&(p384_comb_ent_v n j 0))
        (&(p384_comb_ent_x n j 1)) (&(p384_comb_ent_v n j 1))
        (&(p384_comb_ent_x n j 2)) (&(p384_comb_ent_v n j 2))
        (&(p384_comb_ent_x n j 3)) (&(p384_comb_ent_v n j 3)) =
     (cW,cW3,cf1,cmA,cmB,cmR,csA,csB,csY,ctB,ctR1,cxA,cxAt) /\
     p384_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt =
     (oxU,oyU,oxV,oyV,oW)
     ==> p384_comb_jac (group_zpow p384_group G_384 (--(p384_comb_U n j)))
                       (oxU,oyU,oW) /\
         p384_comb_jac (group_zpow p384_group G_384 (--(p384_comb_V n j)))
                       (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j < 11 /\ 1 <= j + 1 /\ j + 1 <= 11` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun s -> MP_TAC(SPECL [`n:num`; `j:num`; s] P384_COMB_LOOKUP))
   [`0`; `1`; `2`; `3`] THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  STRIP_ASSUME_TAC(SPECL [`n:num`; `j:num`] P384_COMB_NONDEG_T01) THEN
  STRIP_ASSUME_TAC(SPECL [`n:num`; `j:num`] P384_COMB_NONDEG_T23) THEN
  ASSUME_TAC(SPECL [`n:num`; `j + 1`] P384_COMB_NONDEG_UV) THEN
  MP_TAC(SPECL [`n:num`; `j + 1`] P384_COMB_NONDEG_R) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `j:num`] P384_COMB_NONDEG_RT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow p384_group G_384 (--(p384_comb_U n (j + 1)))`;
    `group_zpow p384_group G_384 (--(p384_comb_V n (j + 1)))`;
    `group_zpow p384_group G_384 (--(p384_comb_T n j 0))`;
    `group_zpow p384_group G_384 (--(p384_comb_T n j 1))`;
    `group_zpow p384_group G_384 (--(p384_comb_T n j 2))`;
    `group_zpow p384_group G_384 (--(p384_comb_T n j 3))`;
    `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
    `&(p384_comb_ent_x n j 0):int`; `&(p384_comb_ent_v n j 0):int`;
    `&(p384_comb_ent_x n j 1):int`; `&(p384_comb_ent_v n j 1):int`;
    `&(p384_comb_ent_x n j 2):int`; `&(p384_comb_ent_v n j 2):int`;
    `&(p384_comb_ent_x n j 3):int`; `&(p384_comb_ent_v n j 3):int`;
    `cW:int`; `cW3:int`; `cf1:int`; `cmA:int`; `cmB:int`; `cmR:int`;
    `csA:int`; `csB:int`; `csY:int`; `ctB:int`; `ctR1:int`; `cxA:int`;
    `cxAt:int`; `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
   P384_COMB_COLUMN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM HMB_ZPOW_NEG; HMB_ZPOW_ADD; HMB_ZPOW_EQ; INT_NEG_NEG] THEN
    REPEAT CONJ_TAC THEN P384_COMB_NOT_CONG_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[HMB_ZPOW_ADD] THEN
  MATCH_MP_TAC(TAUT `(a <=> c) /\ (b <=> d) ==> a /\ b ==> c /\ d`) THEN
  CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(MP (SPECL [`n:num`; `j:num`] P384_COMB_UV_FACTS) (ASSUME
      `j <= 10`)) THEN INT_ARITH_TAC);;

let P384_COMB_ST_STEP = prove
 (`!n i xU yU xV yV W cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt.
     p384_comb_st n i = (xU,yU,xV,yV,W) /\
     p384_comb_stage0 xU yU xV yV W
        (&(p384_comb_ent_x n (10 - i) 0)) (&(p384_comb_ent_v n (10 - i) 0))
        (&(p384_comb_ent_x n (10 - i) 1)) (&(p384_comb_ent_v n (10 - i) 1))
        (&(p384_comb_ent_x n (10 - i) 2)) (&(p384_comb_ent_v n (10 - i) 2))
        (&(p384_comb_ent_x n (10 - i) 3)) (&(p384_comb_ent_v n (10 - i) 3)) =
     (cW,cW3,cf1,cmA,cmB,cmR,csA,csB,csY,ctB,ctR1,cxA,cxAt)
     ==> p384_comb_st n (SUC i) =
         p384_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA
           cxAt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[p384_comb_st] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let P384_COMB_ST_0 = prove
 (`!n. ?xU yU xV yV W.
        p384_comb_st n 0 = (xU,yU,xV,yV,W) /\
        p384_comb_jac (group_zpow p384_group G_384 (--(p384_comb_U n 11)))
                      (xU,yU,W) /\
        p384_comb_jac (group_zpow p384_group G_384 (--(p384_comb_V n 11)))
                      (xV,yV,W)`,
  GEN_TAC THEN
  MP_TAC(ISPEC
   `p384_comb_begin0
      (&(p384_comb_ent_x n 11 0)) (&(p384_comb_ent_v n 11 0))
      (&(p384_comb_ent_x n 11 1)) (&(p384_comb_ent_v n 11 1))
      (&(p384_comb_ent_x n 11 2)) (&(p384_comb_ent_v n 11 2))
      (&(p384_comb_ent_x n 11 3)) (&(p384_comb_ent_v n 11 3))`
   P384_COMB_TUPLE7) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`cW:int`; `cW3:int`; `ctA:int`; `ctB:int`; `cmA:int`; `cmA2:int`;
    `clB:int`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC
   `p384_comb_begin1 cW cW3 ctA ctB cmA cmA2 clB
      (&(p384_comb_ent_x n 11 0)) (&(p384_comb_ent_v n 11 0))
      (&(p384_comb_ent_x n 11 1)) (&(p384_comb_ent_v n 11 1))
      (&(p384_comb_ent_x n 11 2)) (&(p384_comb_ent_v n 11 2))
      (&(p384_comb_ent_x n 11 3)) (&(p384_comb_ent_v n 11 3))`
   P384_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[p384_comb_st; p384_comb_begin] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun s -> MP_TAC(SPECL [`n:num`; `11`; s] P384_COMB_LOOKUP))
   [`0`; `1`; `2`; `3`] THEN
  REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow p384_group G_384 (p384_comb_T n 11 0)`;
    `group_zpow p384_group G_384 (p384_comb_T n 11 1)`;
    `group_zpow p384_group G_384 (p384_comb_T n 11 2)`;
    `group_zpow p384_group G_384 (p384_comb_T n 11 3)`;
    `&(p384_comb_ent_x n 11 0):int`; `&(p384_comb_ent_v n 11 0):int`;
    `&(p384_comb_ent_x n 11 1):int`; `&(p384_comb_ent_v n 11 1):int`;
    `&(p384_comb_ent_x n 11 2):int`; `&(p384_comb_ent_v n 11 2):int`;
    `&(p384_comb_ent_x n 11 3):int`; `&(p384_comb_ent_v n 11 3):int`;
    `cW:int`; `cW3:int`; `ctA:int`; `ctB:int`; `cmA:int`; `cmA2:int`;
    `clB:int`; `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
   P384_COMB_BEGIN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM HMB_ZPOW_NEG; HMB_ZPOW_EQ] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC P384_COMB_NOT_CONG_FROM THENL
     [EXISTS_TAC `p384_comb_T n 11 0 - p384_comb_T n 11 1`;
      EXISTS_TAC `p384_comb_T n 11 0 + p384_comb_T n 11 1`;
      EXISTS_TAC `p384_comb_T n 11 2 - p384_comb_T n 11 3`;
      EXISTS_TAC `p384_comb_T n 11 2 + p384_comb_T n 11 3`] THEN
    REWRITE_TAC[P384_COMB_NONDEG_T01; P384_COMB_NONDEG_T23] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM HMB_ZPOW_NEG; HMB_ZPOW_ADD] THEN
  REWRITE_TAC[p384_comb_U; p384_comb_V; ARITH; P384_COMB_R_12; INT_ADD_LID]);;

let P384_COMB_ST_INV = prove
 (`!n i. i <= 11
         ==> ?xU yU xV yV W.
               p384_comb_st n i = (xU,yU,xV,yV,W) /\
               p384_comb_jac
                (group_zpow p384_group G_384 (--(p384_comb_U n (11 - i))))
                (xU,yU,W) /\
               p384_comb_jac
                (group_zpow p384_group G_384 (--(p384_comb_V n (11 - i))))
                (xV,yV,W)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[SUB_0; P384_COMB_ST_0]; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `11 - i = (10 - i) + 1 /\ 11 - SUC i = 10 - i`
   (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC
   `p384_comb_stage0 xU yU xV yV W
      (&(p384_comb_ent_x n (10 - i) 0)) (&(p384_comb_ent_v n (10 - i) 0))
      (&(p384_comb_ent_x n (10 - i) 1)) (&(p384_comb_ent_v n (10 - i) 1))
      (&(p384_comb_ent_x n (10 - i) 2)) (&(p384_comb_ent_v n (10 - i) 2))
      (&(p384_comb_ent_x n (10 - i) 3)) (&(p384_comb_ent_v n (10 - i) 3))`
   P384_COMB_TUPLE13) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`cW:int`; `cW3:int`; `cf1:int`; `cmA:int`; `cmB:int`; `cmR:int`;
    `csA:int`; `csB:int`; `csY:int`; `ctB:int`; `ctR1:int`; `cxA:int`;
    `cxAt:int`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPEC
   `p384_comb_stage1 cW cW3 cf1 cmA cmB cmR csA csB csY ctB ctR1 cxA cxAt`
   P384_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL
     [`n:num`; `i:num`; `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
      `cW:int`; `cW3:int`; `cf1:int`; `cmA:int`; `cmB:int`; `cmR:int`;
      `csA:int`; `csB:int`; `csY:int`; `ctB:int`; `ctR1:int`; `cxA:int`;
      `cxAt:int`] P384_COMB_ST_STEP) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL
     [`n:num`; `10 - i`; `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
      `cW:int`; `cW3:int`; `cf1:int`; `cmA:int`; `cmB:int`; `cmR:int`;
      `csA:int`; `csB:int`; `csY:int`; `ctB:int`; `ctR1:int`; `cxA:int`;
      `cxAt:int`; `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
     P384_COMB_COLUMN_STEP) THEN
    ASM_REWRITE_TAC[ARITH_RULE `10 - i <= 10`]]);;

(* The scalar of the result. *)

let P384_COMB_KODD_CONG = prove
 (`!n. (&n == (if p384_comb_flip n then --(&(p384_comb_kodd n))
              else &(p384_comb_kodd n))) (mod &n_384)`,
  GEN_TAC THEN REWRITE_TAC[p384_comb_flip; p384_comb_kodd] THEN
  SUBGOAL_THEN `n MOD n_384 <= n_384` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[MOD_LT_EQ; n_384] THEN ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
  MP_TAC(SPECL [`&n:int`; `&n_384:int`] INT_REM_MOD_SELF) THEN
  CONV_TAC INTEGER_RULE);;

let represents_plain_p384 = new_definition
 `represents_plain_p384 P (x,y,z) <=>
        x < p_384 /\ y < p_384 /\ z < p_384 /\
        weierstrass_of_jacobian (integer_mod_ring p_384)
         (tripled (modular_decode (384,p_384)) (x,y,z)) = P`;;

let P384_COMB_RESULT = prove
 (`!n. ?x y z. p384_comb_result n = (&x,&y,&z) /\
               represents_plain_p384 (group_pow p384_group G_384 n) (x,y,z)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`n:num`; `11`] P384_COMB_ST_INV) THEN
  REWRITE_TAC[LE_REFL; SUB_REFL] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `p384_comb_last xU yU xV yV W` P384_COMB_TUPLE3) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:int`; `Y:int`; `Z:int`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow p384_group G_384 (--(p384_comb_U n 0))`;
    `group_zpow p384_group G_384 (--(p384_comb_V n 0))`;
    `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
    `X:int`; `Y:int`; `Z:int`] P384_COMB_LAST) THEN
  ASM_REWRITE_TAC[HMB_ZPOW_EQ] THEN ANTS_TAC THENL
   [MATCH_MP_TAC P384_COMB_NOT_CONG_FROM THEN
    EXISTS_TAC `p384_comb_T n 0 0 + p384_comb_T n 0 1 -
                p384_comb_T n 0 2 - p384_comb_T n 0 3` THEN
    REWRITE_TAC[P384_COMB_NONDEG_UV] THEN
    REWRITE_TAC[p384_comb_U; p384_comb_V] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[HMB_ZPOW_ADD; GSYM HMB_ZPOW_NEG] THEN
  REWRITE_TAC[INT_ARITH `--(--a + --b):int = a + b`] THEN
  SIMP_TAC[P384_COMB_UV_SUM; LE_0; P384_COMB_R_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow p384_group G_384 n =
    if p384_comb_flip n
    then group_inv p384_group
          (group_zpow p384_group G_384 (&(p384_comb_kodd n)))
    else group_zpow p384_group G_384 (&(p384_comb_kodd n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM GROUP_NPOW; GSYM HMB_ZPOW_NEG] THEN
    MP_TAC(SPEC `n:num` P384_COMB_KODD_CONG) THEN
    COND_CASES_TAC THEN REWRITE_TAC[HMB_ZPOW_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?Y'. (if p384_comb_flip n /\ ~(Y = &0) then &p_384 - Y else Y) = Y' /\
         &0 <= Y' /\ Y' < &p_384 /\
         weierstrass_of_jacobian (integer_mod_ring p_384) (X,Y',Z) =
         (if p384_comb_flip n
          then group_inv p384_group
                (group_zpow p384_group G_384 (&(p384_comb_kodd n)))
          else group_zpow p384_group G_384 (&(p384_comb_kodd n)))`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `p384_comb_flip n` THEN ASM_REWRITE_TAC[] THENL
     [EXISTS_TAC `if Y = &0 then &0 else &p_384 - Y` THEN
      ASM_SIMP_TAC[P384_COMB_NEG_WEIER] THEN
      CONJ_TAC THENL
      [ASM_CASES_TAC `Y = &0` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      COND_CASES_TAC THEN ASM_INT_ARITH_TAC;
      EXISTS_TAC `Y:int` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[p384_comb_result] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`num_of_int X`; `num_of_int Y'`; `num_of_int Z`] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
  REWRITE_TAC[represents_plain_p384; tripled; modular_decode] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT; GSYM INT_OF_NUM_LT; INT_REM_LT]);;

(* The same, as a represents_plain_p384 statement. *)

let P384_COMB_RESULT_REPRESENTS = prove
 (`!n x y z. p384_comb_result n = (&x,&y,&z)
             ==> represents_plain_p384 (group_pow p384_group G_384 n) (x,y,z)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPEC `n:num` P384_COMB_RESULT) THEN
  ASM_REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ] THEN MESON_TAC[]);;

(* The same with the final state and the final addition of the code, and
   the optional negation of Y in num form (as the code's last segment). *)

let P384_COMB_RESULT_NUM = prove
 (`!n xU yU xV yV W x y z.
     p384_comb_st n 11 = (xU,yU,xV,yV,W) /\
     p384_comb_last xU yU xV yV W = (&x,&y,&z)
     ==> represents_plain_p384 (group_pow p384_group G_384 n)
          (x,(if p384_comb_flip n /\ ~(y = 0) then p_384 - y else y),z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` P384_COMB_RESULT) THEN
  REWRITE_TAC[p384_comb_result] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[PAIR_EQ; INT_OF_NUM_EQ; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`x':num`; `y':num`; `z':num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(if p384_comb_flip n /\ ~(y = 0) then p_384 - y else y) = y'`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && is_cond(lhand(concl th)))) THEN
    COND_CASES_TAC THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
    REWRITE_TAC[INT_ARITH `&p - &y:int = &z <=> &z + &y = &p`;
                INT_OF_NUM_ADD; INT_OF_NUM_EQ] THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the num priority.                                                 *)
(* ------------------------------------------------------------------------- *)

prioritize_num();;

(* ========================================================================= *)
(* Glue between the node facts of the code proofs and the definitions of     *)
(* the comb (the column computations and the states p384_comb_st,            *)
(* p384_comb_cross):                                                         *)
(*                                                                           *)
(*   COMB_LET_MATCH def args facts   (the let-chain matching engine)         *)
(*                                                                           *)
(* Unfolding lemmas for the composition:                                     *)
(*   P384_COMB_ST_0_BEGIN   st n 0 = begin1 of begin0's outputs (column 11)  *)
(*   P384_COMB_CROSS_ST     cross n i = stage0 of st n i (column 10 - i)     *)
(*   P384_COMB_CROSS_0      the same for i = 0 (column 10)                   *)
(*   P384_COMB_ST_SUC       st n (SUC i) = stage1 of cross n i               *)
(*   P384_COMB_ST_11        st n 11 = stage1 of cross n 10                   *)
(*   P384_COMB_CROSS_SUC    cross n (SUC i) = stage0 (column 9 - i) of       *)
(*                          stage1 of cross n i                              *)
(*   P384_COMB_RESULT_CROSS the result from cross n 10, stage1 and last      *)
(*                                                                           *)
(* Num forms with bounds (every value < p_384, so it fits a bignum slot):    *)
(*   P384_COMB_CROSS_NUM, P384_COMB_ST_NUM, P384_COMB_BEGIN0_NUM, and for    *)
(*   arbitrary arguments P384_COMB_STAGE0_NUM, P384_COMB_STAGE1_NUM,         *)
(*   P384_COMB_BEGIN1_NUM, P384_COMB_LAST_NUM.                               *)
(* ========================================================================= *)

prioritize_int();;

(* ========================================================================= *)
(* The let-chain matching engine COMB_LET_MATCH. It needs only core HOL      *)
(* (LET_DEF, LET_END_DEF) and the generated definitions it is applied to,    *)
(* not the elliptic-curve theories; it defines no constants and no           *)
(* theorems and sets no parser priorities (loading it twice is harmless).    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* COMB_LET_MATCH def args facts, for def one of the generated definitions   *)
(* p384_comb_stage0, _stage1, _begin0, _begin1, _last (|- !... . f x1 .. xn  *)
(* = let ... in (...)), args the n actual int arguments in the order of      *)
(* x1 .. xn (the argument order, not the quantifier order) and facts a       *)
(* list of theorems among which the node facts |- t = p384_comb_<op> a1 ..   *)
(* (any order; other theorems are ignored, conjunctions are split, a fact    *)
(* p384_comb_<op> a1 .. = t is also accepted), proves                        *)
(*                                                                           *)
(*   facts' |- f args = (t_1, ..., t_m)                                      *)
(*                                                                           *)
(* where facts' are the node facts used and t_i the value terms of the       *)
(* outputs (fact left-hand sides, or arguments passed through). One pass     *)
(* over the let-chain: for each binding x = e, with the operands of e        *)
(* already replaced by value terms, a fact with right-hand side e is found   *)
(* by a keyed lookup (operator and operand names), e is replaced by its      *)
(* left-hand side and the let is reduced. No arithmetic, no rewriting.       *)
(*                                                                           *)
(* Several facts may have the same right-hand side (begin0's dd2, dd3, dd4   *)
(* are three computations of W2_ - 0): then a later lookup may miss          *)
(* because the fact uses another one of the equal values; such a miss is     *)
(* retried modulo the equalities the facts imply (a congruence closure over  *)
(* the facts, computed only then). A binding with no fact fails with         *)
(*                                                                           *)
(*   COMB_LET_MATCH: no node fact for binding x = e                          *)
(*                                                                           *)
(* (e with the value terms of its operands).                                 *)
(* ------------------------------------------------------------------------- *)

let p384_comb_glue_ops =
  ["p384_comb_add"; "p384_comb_sub"; "p384_comb_mul"; "p384_comb_sqr";
   "p384_comb_half"; "p384_comb_nadd"; "p384_comb_dot"];;

let p384_comb_is_opapp tm =
  let f, xs = strip_comb tm in
  xs <> [] && is_const f && mem (fst(dest_const f)) p384_comb_glue_ops;;

(* lookup keys: operator and operand names (&v, &c, &numeral), else a hash *)

let p384_comb_atom_key tm =
  match tm with
    Comb(Const("int_of_num",_),Var(s,_)) -> s
  | Comb(Const("int_of_num",_),Const(s,_)) -> s
  | Comb(Const("int_of_num",_),t) when is_numeral t ->
      string_of_num(dest_numeral t)
  | Var(s,_) -> "'" ^ s
  | _ -> "#" ^ string_of_int(Hashtbl.hash_param 40 400 tm);;

let p384_comb_op_key tm =
  let f, xs = strip_comb tm in
  String.concat " " (fst(dest_const f) :: map p384_comb_atom_key xs);;

(* the node facts |- l = e (e an operation application) among ths *)

let p384_comb_node_facts ths =
  let one th acc =
    let c = concl th in
    if not (is_eq c) then acc else
    let l, r = dest_eq c in
    if p384_comb_is_opapp r && not (p384_comb_is_opapp l) then th :: acc
    else if p384_comb_is_opapp l && not (p384_comb_is_opapp r) then
      SYM th :: acc
    else acc in
  itlist one (itlist (fun th acc -> CONJUNCTS th @ acc) ths []) [];;

(* |- e0 = e for applications of the same operator whose operands are equal  *)
(* by the class proofs of find (find t = (rep, |- t = rep))                  *)

let p384_comb_op_congr find e0 e =
  let f0, xs0 = strip_comb e0 and f, xs = strip_comb e in
  if f0 <> f || length xs0 <> length xs then failwith "p384_comb_op_congr"
  else
    let eqs = map2 (fun x0 x ->
        if x0 = x then REFL x else
        let r0, p0 = find x0 and r, p = find x in
        if r0 <> r then failwith "p384_comb_op_congr" else TRANS p0 (SYM p))
      xs0 xs in
    rev_itlist (fun eq acc -> MK_COMB(acc, eq)) eqs (REFL f);;

let p384_comb_canon find e =
  let f, xs = strip_comb e in f, map (fun x -> fst(find x)) xs;;

(* congruence closure of the facts (l, e, |- l = e): returns find and the    *)
(* table canonical right-hand side -> fact                                   *)

let p384_comb_closure facts =
  let uf = Hashtbl.create 64 in
  let find t = try Hashtbl.find uf t with Not_found -> (t, REFL t) in
  let changed = ref true and tbl = ref (Hashtbl.create 1) in
  while !changed do
    changed := false;
    let t = Hashtbl.create 64 in
    List.iter (fun ((l, e, th) as fe) ->
        let k = p384_comb_canon find e in
        try let (l0, e0, th0) = Hashtbl.find t k in
            let rl, pl = find l and rl0, pl0 = find l0 in
            if rl <> rl0 then begin
              (* rl = l = e = e0 = l0 = rl0 *)
              let eq = p384_comb_op_congr find e e0 in
              let rr = TRANS (SYM pl)
                        (TRANS th (TRANS eq (TRANS (SYM th0) pl0))) in
              let ms = Hashtbl.fold (fun u (r, pu) acc ->
                  if r = rl then (u, pu) :: acc else acc) uf [] in
              List.iter (fun (u, pu) ->
                  Hashtbl.replace uf u (rl0, TRANS pu rr)) ms;
              Hashtbl.replace uf rl (rl0, rr);
              changed := true
            end
        with Not_found -> Hashtbl.add t k fe)
      facts;
    tbl := t
  done;
  find, !tbl;;

(* number of lookups that needed the congruence closure (for diagnostics) *)

let p384_comb_glue_fallbacks = ref 0;;

let COMB_LET_MATCH =
  let pth = LET_DEF and qth = LET_END_DEF in
  fun def args facts ->
    (* the quantifier order of a definition is not its argument order *)
    let dth = SPEC_ALL def in
    let vs = snd(strip_comb(lhs(concl dth))) in
    if length vs <> length args then
      failwith ("COMB_LET_MATCH: the definition takes " ^
                string_of_int (length vs) ^ " arguments, not " ^
                string_of_int (length args)) else
    let th0 = try INST (zip args vs) dth with Failure _ ->
      failwith "COMB_LET_MATCH: arguments do not fit the definition" in
    let facts = p384_comb_node_facts facts in
    let tbl = Hashtbl.create 97 in
    List.iter (fun th -> let e = rand(concl th) in
                 Hashtbl.add tbl (p384_comb_op_key e) (e, th)) (rev facts);
    let cl = lazy (p384_comb_closure
                    (map (fun th -> let l, e = dest_eq(concl th) in l, e, th)
                         facts)) in
    let lookup x e =
      try snd(find (fun (e', _) -> e' = e)
                   (Hashtbl.find_all tbl (p384_comb_op_key e)))
      with Failure _ | Not_found ->
      try let find, ctbl = Lazy.force cl in
          let (_, e0, th0) = Hashtbl.find ctbl (p384_comb_canon find e) in
          let th = TRANS th0 (p384_comb_op_congr find e0 e) in
          (incr p384_comb_glue_fallbacks; th)
      with Failure _ | Not_found ->
        failwith ("COMB_LET_MATCH: no node fact for binding " ^
                  fst(dest_var x) ^ " = " ^ string_of_term e) in
    let rec walk th =
      match rand(concl th) with
        Comb(Comb(Const("LET",_),(Abs(x,Comb(Const("LET_END",_),_)) as g)),e)
        as tm ->
          let fth = lookup x e in
          let l = lhs(concl fth) in
          let th1 = AP_TERM (rator tm) (SYM fth) in
          let th2 = ISPECL [g; l] pth in
          let th3 = BETA_CONV (rand(concl th2)) in
          let th4 = ISPEC (rand(rand(concl th3))) qth in
          walk (TRANS th (TRANS th1 (TRANS th2 (TRANS th3 th4))))
      | _ -> th in
    walk th0;;

(* ------------------------------------------------------------------------- *)
(* Unfolding lemmas for the composition.                                     *)
(*                                                                           *)
(* With the engine's theorems (f args = value terms) these give the region   *)
(* postconditions: region A from the entry's begin0 theorem by ST_0_BEGIN    *)
(* (st n 0) and CROSS_0 (cross n 0); one loop iteration from cross n i by    *)
(* CROSS_SUC (cross n (SUC i)); region B from cross n 10 by ST_11 and        *)
(* P384_COMB_RESULT_NUM, or by RESULT_CROSS in one step. For begin1, whose   *)
(* x0 .. x3 parameters are unused, pass the column-11 terms                  *)
(* &(p384_comb_ent_x n 11 s) to the engine for them, as ST_0_BEGIN has.      *)
(* ------------------------------------------------------------------------- *)

let P384_COMB_ST_0_BEGIN = prove
 (`!n W W3_ tA tB mA mA2 lB.
     p384_comb_begin0
       (&(p384_comb_ent_x n 11 0)) (&(p384_comb_ent_v n 11 0))
       (&(p384_comb_ent_x n 11 1)) (&(p384_comb_ent_v n 11 1))
       (&(p384_comb_ent_x n 11 2)) (&(p384_comb_ent_v n 11 2))
       (&(p384_comb_ent_x n 11 3)) (&(p384_comb_ent_v n 11 3)) =
     (W,W3_,tA,tB,mA,mA2,lB)
     ==> p384_comb_st n 0 =
         p384_comb_begin1 W W3_ tA tB mA mA2 lB
           (&(p384_comb_ent_x n 11 0)) (&(p384_comb_ent_v n 11 0))
           (&(p384_comb_ent_x n 11 1)) (&(p384_comb_ent_v n 11 1))
           (&(p384_comb_ent_x n 11 2)) (&(p384_comb_ent_v n 11 2))
           (&(p384_comb_ent_x n 11 3)) (&(p384_comb_ent_v n 11 3))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[p384_comb_st; p384_comb_begin] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let P384_COMB_CROSS_ST = prove
 (`!n i xU yU xV yV W.
     p384_comb_st n i = (xU,yU,xV,yV,W)
     ==> p384_comb_cross n i =
         p384_comb_stage0 xU yU xV yV W
           (&(p384_comb_ent_x n (10 - i) 0)) (&(p384_comb_ent_v n (10 - i) 0))
           (&(p384_comb_ent_x n (10 - i) 1)) (&(p384_comb_ent_v n (10 - i) 1))
           (&(p384_comb_ent_x n (10 - i) 2)) (&(p384_comb_ent_v n (10 - i) 2))
           (&(p384_comb_ent_x n (10 - i) 3))
             (&(p384_comb_ent_v n (10 - i) 3))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[p384_comb_cross] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let P384_COMB_CROSS_0 = prove
 (`!n xU yU xV yV W.
     p384_comb_st n 0 = (xU,yU,xV,yV,W)
     ==> p384_comb_cross n 0 =
         p384_comb_stage0 xU yU xV yV W
           (&(p384_comb_ent_x n 10 0)) (&(p384_comb_ent_v n 10 0))
           (&(p384_comb_ent_x n 10 1)) (&(p384_comb_ent_v n 10 1))
           (&(p384_comb_ent_x n 10 2)) (&(p384_comb_ent_v n 10 2))
           (&(p384_comb_ent_x n 10 3)) (&(p384_comb_ent_v n 10 3))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP P384_COMB_CROSS_ST) THEN
  CONV_TAC(DEPTH_CONV NUM_SUB_CONV) THEN DISCH_THEN ACCEPT_TAC);;

let P384_COMB_ST_SUC = prove
 (`!n i W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt.
     p384_comb_cross n i = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt)
     ==> p384_comb_st n (SUC i) =
         p384_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPEC `p384_comb_st n i` P384_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`sxU:int`; `syU:int`; `sxV:int`; `syV:int`;
                       `sW:int`] THEN
  DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP P384_COMB_CROSS_ST th) THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM) THEN
  ASM_REWRITE_TAC[p384_comb_st] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REFL_TAC);;

let P384_COMB_ST_11 = prove
 (`!n W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt.
     p384_comb_cross n 10 = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt)
     ==> p384_comb_st n 11 =
         p384_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP P384_COMB_ST_SUC) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_SUC_CONV) THEN DISCH_THEN ACCEPT_TAC);;

(* (9 - i = 10 - SUC i for all i, so no bound on i is needed) *)

let P384_COMB_CROSS_SUC = prove
 (`!n i W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt xU yU xV yV W'.
     p384_comb_cross n i = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt) /\
     p384_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt =
     (xU,yU,xV,yV,W')
     ==> p384_comb_cross n (SUC i) =
         p384_comb_stage0 xU yU xV yV W'
           (&(p384_comb_ent_x n (9 - i) 0)) (&(p384_comb_ent_v n (9 - i) 0))
           (&(p384_comb_ent_x n (9 - i) 1)) (&(p384_comb_ent_v n (9 - i) 1))
           (&(p384_comb_ent_x n (9 - i) 2)) (&(p384_comb_ent_v n (9 - i) 2))
           (&(p384_comb_ent_x n (9 - i) 3)) (&(p384_comb_ent_v n (9 - i) 3))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP P384_COMB_ST_SUC)
                             ASSUME_TAC) THEN
  SUBGOAL_THEN `p384_comb_st n (SUC i) = (xU,yU,xV,yV,W')`
   (SUBST1_TAC o MATCH_MP P384_COMB_CROSS_ST) THENL
   [ASM_REWRITE_TAC[]; REWRITE_TAC[ARITH_RULE `10 - SUC i = 9 - i`]]);;

let P384_COMB_RESULT_CROSS = prove
 (`!n W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt xU yU xV yV W' x y z.
     p384_comb_cross n 10 = (W,W3_,f1,mA,mB,mR,sA,sB,sY,tB,tR1,xA,xAt) /\
     p384_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt =
     (xU,yU,xV,yV,W') /\
     p384_comb_last xU yU xV yV W' = (&x,&y,&z)
     ==> represents_plain_p384 (group_pow p384_group G_384 n)
          (x,(if p384_comb_flip n /\ ~(y = 0) then p_384 - y else y),z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP P384_COMB_ST_11)
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MATCH_MP_TAC P384_COMB_RESULT_NUM THEN
  MAP_EVERY EXISTS_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W':int`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Num forms with bounds.                                                    *)
(*                                                                           *)
(* Every output of stage0, stage1, begin0 and last, and of begin1 except     *)
(* its W (passed through), is an add/sub/mul/sqr/half/dot result, so it is   *)
(* &c with c < p_384. P384_COMB_NUM_CONV_TAC extra conv proves a goal        *)
(* ?c_0 .. c_k. l = (&c_0, ..., &c_k) /\ c_0 < p_384 /\ ... /\ c_k < p_384   *)
(* from conv l = |- l = (t_0, ..., t_k), each t_i an operation application   *)
(* (witness num_of_int t_i) or &c with a bound |- c < p_384 in extra.        *)
(* ------------------------------------------------------------------------- *)

let P384_COMB_OP_RANGE = prove
 (`(!a b. &0 <= p384_comb_add a b /\ p384_comb_add a b < &p_384) /\
   (!a b. &0 <= p384_comb_sub a b /\ p384_comb_sub a b < &p_384) /\
   (!a b. &0 <= p384_comb_mul a b /\ p384_comb_mul a b < &p_384) /\
   (!a. &0 <= p384_comb_sqr a /\ p384_comb_sqr a < &p_384) /\
   (!a. &0 <= p384_comb_half a /\ p384_comb_half a < &p_384) /\
   (!a b c d. &0 <= p384_comb_dot a b c d /\ p384_comb_dot a b c d < &p_384)`,
  REWRITE_TAC[p384_comb_add; p384_comb_sub; p384_comb_mul; p384_comb_sqr;
              p384_comb_half; p384_comb_dot] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_384] THEN ARITH_TAC);;

let p384_comb_dest_tuple =
  let rec go t =
    try let a, b = dest_pair t in a :: go b with Failure _ -> [t] in
  go;;

let P384_COMB_NUM_WITNESS =
  let pth = prove
   (`!t:int. &0 <= t /\ t < &p_384
             ==> &(num_of_int t) = t /\ num_of_int t < p_384`,
    GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPEC `t:int` INT_OF_NUM_OF_INT) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[GSYM INT_OF_NUM_LT])
  and ranges =
    map (fun th ->
           let t = rand(lhand(snd(strip_forall(concl th)))) in
           fst(dest_const(repeat rator t)), th)
        (CONJUNCTS P384_COMB_OP_RANGE)
  and noi_tm = mk_const("num_of_int",[])
  and lt_tm = `(<):num->num->bool` and p_tm = `p_384` in
  fun extra th ->
    let one t =
      match t with
        Comb(Const("int_of_num",_),c) ->
          let bnd = mk_binop lt_tm c p_tm in
          let b = try find (fun b -> concl b = bnd) extra with Failure _ ->
            failwith ("P384_COMB_NUM_WITNESS: no bound for " ^
                      string_of_term c) in
          c, REFL t, b
      | _ ->
          let f, xs = strip_comb t in
          let rth = try SPECL xs (assoc (fst(dest_const f)) ranges)
                    with Failure _ ->
            failwith ("P384_COMB_NUM_WITNESS: no range for " ^
                      string_of_term t) in
          let m = MP (SPEC t pth) rth in
          mk_comb(noi_tm, t), CONJUNCT1 m, CONJUNCT2 m in
    let wes = map one (p384_comb_dest_tuple(rand(concl th))) in
    let rec tup eqs =
      match eqs with
        [e] -> e
      | e :: es ->
          let r = tup es in
          MK_COMB(AP_TERM (rator(rator(mk_pair(lhs(concl e),lhs(concl r)))))
                          e, r)
      | [] -> failwith "P384_COMB_NUM_WITNESS" in
    let teq = tup (map (fun (_, e, _) -> e) wes) in
    map (fun (w, _, _) -> w) wes,
    end_itlist CONJ (TRANS th (SYM teq) :: map (fun (_, _, b) -> b) wes);;

let P384_COMB_NUM_CONV_TAC extra conv : tactic = fun (asl, w as gl) ->
  let l = lhs(hd(conjuncts(snd(strip_exists w)))) in
  let ws, cth = P384_COMB_NUM_WITNESS extra (conv l) in
  (MAP_EVERY EXISTS_TAC ws THEN ACCEPT_TAC cth) gl;;

let P384_COMB_STAGE0_NUM = prove
 (`!xU yU xV yV W x0 v0 x1 v1 x2 v2 x3 v3.
     ?c_0 c_1 c_2 c_3 c_4 c_5 c_6 c_7 c_8 c_9 c_10 c_11 c_12.
       p384_comb_stage0 xU yU xV yV W x0 v0 x1 v1 x2 v2 x3 v3 =
       (&c_0,&c_1,&c_2,&c_3,&c_4,&c_5,&c_6,&c_7,&c_8,&c_9,&c_10,&c_11,&c_12) /\
       c_0 < p_384 /\ c_1 < p_384 /\ c_2 < p_384 /\ c_3 < p_384 /\
       c_4 < p_384 /\ c_5 < p_384 /\ c_6 < p_384 /\ c_7 < p_384 /\
       c_8 < p_384 /\ c_9 < p_384 /\ c_10 < p_384 /\ c_11 < p_384 /\
       c_12 < p_384`,
  REPEAT GEN_TAC THEN
  P384_COMB_NUM_CONV_TAC []
   (REWR_CONV p384_comb_stage0 THENC TOP_DEPTH_CONV let_CONV));;

let P384_COMB_STAGE1_NUM = prove
 (`!W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt.
     ?c_0 c_1 c_2 c_3 c_4.
       p384_comb_stage1 W W3_ f1 mA mB mR sA sB sY tB tR1 xA xAt =
       (&c_0,&c_1,&c_2,&c_3,&c_4) /\
       c_0 < p_384 /\ c_1 < p_384 /\ c_2 < p_384 /\ c_3 < p_384 /\
       c_4 < p_384`,
  REPEAT GEN_TAC THEN
  P384_COMB_NUM_CONV_TAC []
   (REWR_CONV p384_comb_stage1 THENC TOP_DEPTH_CONV let_CONV));;

let P384_COMB_BEGIN0_NUM = prove
 (`!x0 v0 x1 v1 x2 v2 x3 v3.
     ?c_0 c_1 c_2 c_3 c_4 c_5 c_6.
       p384_comb_begin0 x0 v0 x1 v1 x2 v2 x3 v3 =
       (&c_0,&c_1,&c_2,&c_3,&c_4,&c_5,&c_6) /\
       c_0 < p_384 /\ c_1 < p_384 /\ c_2 < p_384 /\ c_3 < p_384 /\
       c_4 < p_384 /\ c_5 < p_384 /\ c_6 < p_384`,
  REPEAT GEN_TAC THEN
  P384_COMB_NUM_CONV_TAC []
   (REWR_CONV p384_comb_begin0 THENC TOP_DEPTH_CONV let_CONV));;

let P384_COMB_BEGIN1_NUM = prove
 (`!w W3_ tA tB mA mA2 lB x0 v0 x1 v1 x2 v2 x3 v3.
     w < p_384
     ==> ?c_0 c_1 c_2 c_3 c_4.
           p384_comb_begin1 (&w) W3_ tA tB mA mA2 lB x0 v0 x1 v1 x2 v2 x3 v3 =
           (&c_0,&c_1,&c_2,&c_3,&c_4) /\
           c_0 < p_384 /\ c_1 < p_384 /\ c_2 < p_384 /\ c_3 < p_384 /\
           c_4 < p_384`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(fun b -> P384_COMB_NUM_CONV_TAC [b]
   (REWR_CONV p384_comb_begin1 THENC TOP_DEPTH_CONV let_CONV)));;

let P384_COMB_LAST_NUM = prove
 (`!xU yU xV yV W.
     ?c_0 c_1 c_2.
       p384_comb_last xU yU xV yV W = (&c_0,&c_1,&c_2) /\
       c_0 < p_384 /\ c_1 < p_384 /\ c_2 < p_384`,
  REPEAT GEN_TAC THEN
  P384_COMB_NUM_CONV_TAC []
   (REWR_CONV p384_comb_last THENC TOP_DEPTH_CONV let_CONV));;

let P384_COMB_CROSS_NUM = prove
 (`!n i.
     ?c_0 c_1 c_2 c_3 c_4 c_5 c_6 c_7 c_8 c_9 c_10 c_11 c_12.
       p384_comb_cross n i =
       (&c_0,&c_1,&c_2,&c_3,&c_4,&c_5,&c_6,&c_7,&c_8,&c_9,&c_10,&c_11,&c_12) /\
       c_0 < p_384 /\ c_1 < p_384 /\ c_2 < p_384 /\ c_3 < p_384 /\
       c_4 < p_384 /\ c_5 < p_384 /\ c_6 < p_384 /\ c_7 < p_384 /\
       c_8 < p_384 /\ c_9 < p_384 /\ c_10 < p_384 /\ c_11 < p_384 /\
       c_12 < p_384`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `p384_comb_st n i` P384_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`sxU:int`; `syU:int`; `sxV:int`; `syV:int`;
                       `sW:int`] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP P384_COMB_CROSS_ST) THEN
  MATCH_ACCEPT_TAC P384_COMB_STAGE0_NUM);;

let P384_COMB_ST_NUM = prove
 (`!n i.
     ?c_0 c_1 c_2 c_3 c_4.
       p384_comb_st n i = (&c_0,&c_1,&c_2,&c_3,&c_4) /\
       c_0 < p_384 /\ c_1 < p_384 /\ c_2 < p_384 /\ c_3 < p_384 /\
       c_4 < p_384`,
  GEN_TAC THEN INDUCT_TAC THENL
   [MP_TAC(SPECL
     [`&(p384_comb_ent_x n 11 0):int`; `&(p384_comb_ent_v n 11 0):int`;
      `&(p384_comb_ent_x n 11 1):int`; `&(p384_comb_ent_v n 11 1):int`;
      `&(p384_comb_ent_x n 11 2):int`; `&(p384_comb_ent_v n 11 2):int`;
      `&(p384_comb_ent_x n 11 3):int`; `&(p384_comb_ent_v n 11 3):int`]
     P384_COMB_BEGIN0_NUM) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`b_0:num`; `b_1:num`; `b_2:num`; `b_3:num`; `b_4:num`; `b_5:num`;
      `b_6:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o MATCH_MP P384_COMB_ST_0_BEGIN)
                               STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC P384_COMB_BEGIN1_NUM THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`n:num`; `i:num`] P384_COMB_CROSS_NUM) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC
     [`a_0:num`; `a_1:num`; `a_2:num`; `a_3:num`; `a_4:num`; `a_5:num`;
      `a_6:num`; `a_7:num`; `a_8:num`; `a_9:num`; `a_10:num`; `a_11:num`;
      `a_12:num`] THEN
    DISCH_THEN(SUBST1_TAC o MATCH_MP P384_COMB_ST_SUC o CONJUNCT1) THEN
    MATCH_ACCEPT_TAC P384_COMB_STAGE1_NUM]);;

prioritize_num();;
