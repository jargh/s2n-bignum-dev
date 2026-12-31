(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The mathematics of the four-table comb p256_montjscalarmulbase_alt, on    *)
(* the exact integer functions of its field operations (no machine code is   *)
(* involved here).                                                           *)
(*                                                                           *)
(* Main results:                                                             *)
(*   P256_COMB_ENT_BOUNDS   (the looked-up entries are reduced mod p_256)    *)
(*   P256_COMB_TAB_ENC      (every table entry encodes its point; also       *)
(*                          P256_COMB_TAB_POINTS)                            *)
(*   P256_COMB_RESULT_LAST  (the state after column 0, the final addition    *)
(*                          and the optional negation of Y give a            *)
(*                          Montgomery-Jacobian triple representing          *)
(*                          n * G_256)                                       *)
(* and the parts: P256_COMB_LOOKUP, P256_COMB_COLUMN, P256_COMB_BEGIN,       *)
(* P256_COMB_LAST, P256_COMB_NEG_WEIER, P256_COMB_ST_INV, the recoding       *)
(* lemmas (P256_COMB_R_0, P256_COMB_UV_SUM, ...) and the no-exception facts  *)
(* P256_COMB_NONDEG_*.                                                       *)
(*                                                                           *)
(* All field values are in the Montgomery domain: p256_comb_dec x is         *)
(* x / 2^256 mod p_256 (as an integer, up to congruence), and every          *)
(* operation is the plain one on decoded values.                             *)
(*                                                                           *)
(* The definitions p_256, p256_comb_<op>, p256_comb_begin, _column,          *)
(* _last and the recoding, table, lookups and states                         *)
(* (arm/proofs/utils/p256_comb4_spec.ml) are loaded before this file.        *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp256.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "common/p256_signed_comb.ml";;
needs "arm/proofs/utils/p256_comb4_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The x part and the (possibly complemented) y part of every looked-up      *)
(* table entry are reduced mod p_256.                                        *)
(* ------------------------------------------------------------------------- *)

let P256_COMB_TAB_LENGTH = prove
 (`LENGTH p256_comb_tab = 512`,
  REWRITE_TAC[p256_comb_tab] THEN CONV_TAC(LAND_CONV LENGTH_CONV) THEN
  REFL_TAC);;

let P256_COMB_TAB_REDUCED = prove
 (`ALL (\e. FST e < p_256 /\ SND e < p_256 /\ 2 EXP 256 - 1 - SND e < p_256)
       p256_comb_tab`,
  REWRITE_TAC[p256_comb_tab; ALL] THEN REWRITE_TAC[p_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P256_COMB_IDX_BOUND = prove
 (`!n j s. p256_comb_idx n j s < 128`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_comb_idx] THEN
  COND_CASES_TAC THEN REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC);;

let P256_COMB_TAB_EL_REDUCED = prove
 (`!k. k < 512
       ==> FST(EL k p256_comb_tab) < p_256 /\
           SND(EL k p256_comb_tab) < p_256 /\
           2 EXP 256 - 1 - SND(EL k p256_comb_tab) < p_256`,
  MP_TAC(ISPECL
   [`\e:num#num. FST e < p_256 /\ SND e < p_256 /\
                 2 EXP 256 - 1 - SND e < p_256`;
    `p256_comb_tab`] ALL_EL) THEN
  REWRITE_TAC[P256_COMB_TAB_REDUCED; P256_COMB_TAB_LENGTH]);;

let P256_COMB_ENT_BOUNDS = prove
 (`!n j t. t < 4
           ==> p256_comb_ent_x n j t < p_256 /\ p256_comb_ent_v n j t < p_256`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `128 * t + p256_comb_idx n j t` P256_COMB_TAB_EL_REDUCED) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`n:num`; `j:num`; `t:num`] P256_COMB_IDX_BOUND) THEN
    UNDISCH_TAC `t < 4` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p256_comb_ent_x; p256_comb_ent_v] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  COND_CASES_TAC THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Everything below is stated over the integers.                             *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;

(* ========================================================================= *)
(* Representations and the chord on affine points.                           *)
(* ========================================================================= *)

(* The Montgomery decoding of a field value: x / 2^256 mod p_256, as an      *)
(* integer up to congruence (montgomery_decode (256,p_256) n is              *)
(* p256_comb_dec (&n) rem &p_256).                                           *)

let p256_comb_dec = new_definition
 `p256_comb_dec (x:int) = &(inverse_mod p_256 (2 EXP 256)) * x`;;

let P256_COMB_COPRIME = prove
 (`!c. ~((c == &0) (mod &p_256)) ==> coprime(c,&p_256)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM INT_COPRIME_LREM; GSYM INT_CONG_LREM] THEN
  SUBGOAL_THEN `&0 <= c rem &p_256 /\ c rem &p_256 < &p_256` MP_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC INT_REM_POS; MATCH_MP_TAC INT_LT_REM] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_256] THEN ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`c rem &p_256`,`d:int`) THEN
  REWRITE_TAC[IMP_CONJ; GSYM INT_FORALL_POS] THEN
  REWRITE_TAC[INT_OF_NUM_LT; GSYM num_congruent; GSYM num_coprime] THEN
  X_GEN_TAC `m:num` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC PRIME_COPRIME_LT THEN ASM_REWRITE_TAC[PRIME_P256] THEN
  ASM_CASES_TAC `m = 0` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `~((m == 0) (mod p_256))` THEN ASM_REWRITE_TAC[CONG_REFL];
    ASM_ARITH_TAC]);;

let P256_COMB_CANCEL = prove
 (`!a b c. ~((c == &0) (mod &p_256)) /\ (a * c == b * c) (mod &p_256)
           ==> (a == b) (mod &p_256)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP P256_COMB_COPRIME) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

let P256_COMB_NZ_MUL = prove
 (`!a b. ~((a == &0) (mod &p_256)) /\ ~((b == &0) (mod &p_256))
         ==> ~((a * b == &0) (mod &p_256))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((a == &0) (mod &p_256))` THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC P256_COMB_CANCEL THEN
  EXISTS_TAC `b:int` THEN ASM_REWRITE_TAC[INT_MUL_LZERO]);;

(* Jacobian representation (z invertible) on decoded values, the same on     *)
(* Montgomery values, and the table encoding of a Montgomery pair.           *)

let p256_comb_djac = new_definition
 `p256_comb_djac P (x:int,y:int,z:int) <=>
    ~((z == &0) (mod &p_256)) /\
    ?X Y. P = SOME(X,Y) /\ P IN group_carrier p256_group /\
          (x == X * z pow 2) (mod &p_256) /\ (y == Y * z pow 3) (mod &p_256)`;;

let p256_comb_jac = new_definition
 `p256_comb_jac P (x:int,y:int,z:int) <=>
    p256_comb_djac P (p256_comb_dec x,p256_comb_dec y,p256_comb_dec z)`;;

let p256_comb_enc = new_definition
 `p256_comb_enc P (hx:int,v:int) <=>
    ?X Y. P = SOME(X,Y) /\ P IN group_carrier p256_group /\
          (X == &2 * p256_comb_dec hx) (mod &p_256) /\
          (Y == &2 * p256_comb_dec v - p256_comb_dec(&p256_comb_h2))
          (mod &p_256)`;;

(* The general chord on affine points of the curve. *)

let P256_COMB_CHORD_GEN = prove
 (`!x1 y1 x2 y2 l.
        SOME(x1,y1) IN group_carrier p256_group /\
        SOME(x2,y2) IN group_carrier p256_group /\
        ~(x1 = x2) /\ (l * (x2 - x1) == y2 - y1) (mod &p_256)
        ==> group_mul p256_group (SOME(x1,y1)) (SOME(x2,y2)) =
            SOME((l pow 2 - x1 - x2) rem &p_256,
                 (l * (x1 - (l pow 2 - x1 - x2)) - y1) rem &p_256)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[P256_HMB_P256_CURVE]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check
                       (is_conj o concl))) THEN
  ASM_REWRITE_TAC[P256_GROUP] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_256`; `ring_neg (integer_mod_ring p_256) (&3)`;
    `&b_256:int`; `x1:int`; `y1:int`; `x2:int`; `y2:int`;
    `l rem &p_256`] P256_HMB_WEIERSTRASS_CHORD) THEN
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256;
              IN_INTEGER_MOD_RING_CARRIER; P256_HMB_P256_NZ] THEN
  ASM_REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN ASM_REWRITE_TAC[INT_REM_EQ] THEN
  REWRITE_TAC[P256_HMB_P256_NZ; INT_OF_NUM_LT; LT_NZ] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_REDUCED_CONG = prove
 (`!a b. &0 <= a /\ a < &p_256 /\ &0 <= b /\ b < &p_256
         ==> ((a == b) (mod &p_256) <=> a = b)`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN SIMP_TAC[INT_CONG_REFL] THEN
  DISCH_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_256:int` THEN
  ASM_REWRITE_TAC[] THEN ASM_INT_ARITH_TAC);;

let P256_COMB_ADD_CORE = prove
 (`!xa ya xb yb m z x y.
        SOME(xa,ya) IN group_carrier p256_group /\
        SOME(xb,yb) IN group_carrier p256_group /\
        ~(xa = xb) /\ ~((z == &0) (mod &p_256)) /\
        (m * (xb - xa) == z * (yb - ya)) (mod &p_256) /\
        (x == m pow 2 - (xa + xb) * z pow 2) (mod &p_256) /\
        (y == m * (x - xa * z pow 2) + ya * z pow 3) (mod &p_256)
        ==> p256_comb_djac
             (group_inv p256_group
               (group_mul p256_group (SOME(xa,ya)) (SOME(xb,yb))))
             (x,y,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_inv p256_group (group_mul p256_group (SOME(xa,ya)) (SOME(xb,yb)))
    IN group_carrier p256_group`
  ASSUME_TAC THENL [ASM_SIMP_TAC[GROUP_INV; GROUP_MUL]; ALL_TAC] THEN
  SUBGOAL_THEN `coprime(xb - xa:int,&p_256)` ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_COPRIME THEN
    REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
    MP_TAC(ISPECL [`xa:int`; `ya:int`] P256_HMB_P256_CURVE) THEN
    MP_TAC(ISPECL [`xb:int`; `yb:int`] P256_HMB_P256_CURVE) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`xb:int`; `xa:int`] P256_COMB_REDUCED_CONG) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`xb - xa:int`; `yb - ya:int`;
                `&p_256:int`] INT_CONG_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `l:int`) THEN
  MP_TAC(SPECL [`xa:int`; `ya:int`; `xb:int`; `yb:int`; `l:int`]
    P256_COMB_CHORD_GEN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [UNDISCH_TAC `((xb - xa) * l == yb - ya) (mod &p_256)` THEN
    CONV_TAC INTEGER_RULE;
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
                         REWRITE_TAC[th])] THEN
  REWRITE_TAC[p256_comb_djac] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC
   [`(l pow 2 - xa - xb) rem &p_256`;
    `(--((l * (xa - (l pow 2 - xa - xb)) - ya))) rem &p_256`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[P256_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[option_INJ; PAIR_EQ; INT_NEG_REM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`l pow 2 - xa - xb:int`; `&p_256:int`] INT_REM_MOD_SELF) THEN
  MP_TAC(SPECL [`--((l * (xa - (l pow 2 - xa - xb)) - ya)):int`; `&p_256:int`]
    INT_REM_MOD_SELF) THEN
  SPEC_TAC(`(--((l * (xa - (l pow 2 - xa - xb)) - ya))) rem
            &p_256`,`y3:int`) THEN
  SPEC_TAC(`(l pow 2 - xa - xb) rem &p_256`,`x3:int`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MAP_EVERY UNDISCH_TAC
   [`((xb - xa) * l == yb - ya) (mod &p_256)`;
    `coprime(xb - xa:int,&p_256)`;
    `(x3 == l pow 2 - xa - xb) (mod &p_256)`;
    `(y3 == --(l * (xa - (l pow 2 - xa - xb)) - ya)) (mod &p_256)`;
    `(m * (xb - xa) == z * (yb - ya)) (mod &p_256)`;
    `(x == m pow 2 - (xa + xb) * z pow 2) (mod &p_256)`;
    `(y == m * (x - xa * z pow 2) + ya * z pow 3) (mod &p_256)`] THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_TWO_NZ = prove
 (`~((&2 == &0) (mod &p_256))`,
  MP_TAC(SPECL [`&2:int`; `&0:int`] P256_COMB_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; p_256] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let P256_COMB_SAME_X = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p256_group /\
        SOME(xb,yb) IN group_carrier p256_group /\ xa = xb
        ==> SOME(xa,ya) = SOME(xb,yb) \/
            SOME(xa,ya) = group_inv p256_group (SOME(xb,yb))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[P256_HMB_P256_CURVE] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[P256_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  SUBGOAL_THEN `((ya - yb) * (ya + yb) == &0) (mod &p_256)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(ya pow 2 == xb pow 3 - &3 * xb + &b_256) (mod &p_256)`;
      `(yb pow 2 == xb pow 3 - &3 * xb + &b_256) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `(ya - yb == &0) (mod &p_256)` THENL
   [DISCH_THEN(K ALL_TAC) THEN DISJ1_TAC THEN
    UNDISCH_TAC `(ya - yb == &0) (mod &p_256)` THEN
    REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
    ASM_SIMP_TAC[P256_COMB_REDUCED_CONG];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP P256_COMB_COPRIME) THEN
    REWRITE_TAC[IMP_IMP] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (INTEGER_RULE
     `coprime(a,n) /\ (a * b == &0) (mod n) ==> (b == &0) (mod n)`)) THEN
    DISCH_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN `(ya == --yb rem &p_256) (mod &p_256)` MP_TAC THENL
     [REWRITE_TAC[INT_CONG_RREM] THEN POP_ASSUM MP_TAC THEN
      CONV_TAC INTEGER_RULE;
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    MATCH_MP_TAC P256_COMB_REDUCED_CONG THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[INT_LT_REM_EQ; INT_REM_POS_EQ] THEN
    REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_256] THEN ARITH_TAC]);;

let P256_COMB_JAC_SOME = prove
 (`!P x y z. p256_comb_djac P (x,y,z)
             ==> ~((z == &0) (mod &p_256)) /\
                 ?xa ya. P = SOME(xa,ya) /\
                         SOME(xa,ya) IN group_carrier p256_group /\
                         (x == xa * z pow 2) (mod &p_256) /\
                         (y == ya * z pow 3) (mod &p_256)`,
  REWRITE_TAC[p256_comb_djac] THEN MESON_TAC[]);;

let P256_COMB_DISTINCT_X = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p256_group /\
        SOME(xb,yb) IN group_carrier p256_group /\
        ~(SOME(xa,ya) = SOME(xb,yb)) /\
        ~(SOME(xa,ya) = group_inv p256_group (SOME(xb,yb)))
        ==> ~(xa = xb)`,
  MESON_TAC[P256_COMB_SAME_X]);;

let P256_COMB_ONE_NZ = prove
 (`~((&1 == &0) (mod &p_256))`,
  MP_TAC(SPECL [`&1:int`; `&0:int`] P256_COMB_REDUCED_CONG) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_POS; INT_OF_NUM_LT; p_256] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN INT_ARITH_TAC]);;

let P256_COMB_NZ_POW = prove
 (`!a k. ~((a == &0) (mod &p_256)) ==> ~((a pow k == &0) (mod &p_256))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[INT_POW; P256_COMB_ONE_NZ] THEN
  ASM_MESON_TAC[P256_COMB_NZ_MUL]);;

let P256_COMB_ADD_SYM = prove
 (`!xa ya xb yb m z t s x y.
        SOME(xa,ya) IN group_carrier p256_group /\
        SOME(xb,yb) IN group_carrier p256_group /\
        ~(xa = xb) /\ ~((z == &0) (mod &p_256)) /\
        (m * (xb - xa) == z * (yb - ya)) (mod &p_256) /\
        (&2 * t == (xa + xb) * z pow 2) (mod &p_256) /\
        (&2 * s == (ya + yb) * z pow 3) (mod &p_256) /\
        (x == m pow 2 - &2 * t) (mod &p_256) /\
        (y == s + m * (x - t)) (mod &p_256)
        ==> p256_comb_djac
             (group_inv p256_group
               (group_mul p256_group (SOME(xa,ya)) (SOME(xb,yb))))
             (x,y,z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC P256_COMB_ADD_CORE THEN
  EXISTS_TAC `m:int` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(&2 * t == (xa + xb) * z pow 2) (mod &p_256)`;
      `(x == m pow 2 - &2 * t) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P256_COMB_CANCEL THEN EXISTS_TAC `&2:int` THEN
    REWRITE_TAC[P256_COMB_TWO_NZ] THEN
    MAP_EVERY UNDISCH_TAC
     [`(m * (xb - xa) == z * (yb - ya)) (mod &p_256)`;
      `(&2 * t == (xa + xb) * z pow 2) (mod &p_256)`;
      `(&2 * s == (ya + yb) * z pow 3) (mod &p_256)`;
      `(y == s + m * (x - t)) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE]);;

let P256_COMB_ADD_JSYM = prove
 (`!P1 P2 x1 y1 x2 y2 w m z t s x y.
        p256_comb_djac P1 (x1,y1,w) /\ p256_comb_djac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv p256_group P2) /\
        ~((z == &0) (mod &p_256)) /\
        (m * w * (x2 - x1) == z * (y2 - y1)) (mod &p_256) /\
        (&2 * t * w pow 2 == (x1 + x2) * z pow 2) (mod &p_256) /\
        (&2 * s * w pow 3 == (y1 + y2) * z pow 3) (mod &p_256) /\
        (x == m pow 2 - &2 * t) (mod &p_256) /\
        (y == s + m * (x - t)) (mod &p_256)
        ==> p256_comb_djac (group_inv p256_group (group_mul p256_group P1 P2))
                           (x,y,z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P256_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P256_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  MATCH_MP_TAC P256_COMB_ADD_SYM THEN
  MAP_EVERY EXISTS_TAC [`m:int`; `t:int`; `s:int`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC P256_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    MATCH_MP_TAC P256_COMB_CANCEL THEN EXISTS_TAC `w pow 3` THEN
    ASM_SIMP_TAC[P256_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_256)`; `(y1 == ya * w pow 3) (mod &p_256)`;
      `(x2 == xb * w pow 2) (mod &p_256)`; `(y2 == yb * w pow 3) (mod &p_256)`;
      `(m * w * (x2 - x1) == z * (y2 - y1)) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P256_COMB_CANCEL THEN EXISTS_TAC `w pow 2` THEN
    ASM_SIMP_TAC[P256_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_256)`;
      `(x2 == xb * w pow 2) (mod &p_256)`;
      `(&2 * t * w pow 2 == (x1 + x2) * z pow 2) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P256_COMB_CANCEL THEN EXISTS_TAC `w pow 3` THEN
    ASM_SIMP_TAC[P256_COMB_NZ_POW] THEN
    MAP_EVERY UNDISCH_TAC
     [`(y1 == ya * w pow 3) (mod &p_256)`;
      `(y2 == yb * w pow 3) (mod &p_256)`;
      `(&2 * s * w pow 3 == (y1 + y2) * z pow 3) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE]);;

let P256_COMB_REDUCED_NZ = prove
 (`!xa ya xb yb.
        SOME(xa,ya) IN group_carrier p256_group /\
        SOME(xb,yb) IN group_carrier p256_group /\ ~(xa = xb)
        ==> ~((xa - xb == &0) (mod &p_256))`,
  REWRITE_TAC[P256_HMB_P256_CURVE] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `(xa - xb == &0) (mod &p_256)` THEN
  REWRITE_TAC[INTEGER_RULE `(a - b == &0) (mod n) <=> (a == b) (mod n)`] THEN
  ASM_SIMP_TAC[P256_COMB_REDUCED_CONG]);;

let P256_COMB_CONG_NZ = prove
 (`!a b. (a == b) (mod &p_256) /\ ~((b == &0) (mod &p_256))
         ==> ~((a == &0) (mod &p_256))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((b == &0) (mod &p_256))` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`(a == b) (mod &p_256)`;
                         `(a == &0) (mod &p_256)`] THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_ADD_ONE = prove
 (`!P1 P2 x1 y1 x2 y2 w k z m x y.
        p256_comb_djac P1 (x1,y1,w) /\ p256_comb_djac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv p256_group P2) /\
        ~((k == &0) (mod &p_256)) /\
        (z == w * k * (x1 - x2)) (mod &p_256) /\
        (m == k * (y2 - y1)) (mod &p_256) /\
        (x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_256) /\
        (y == y2 * (k * (x1 - x2)) pow 3 +
              m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_256)
        ==> p256_comb_djac (group_inv p256_group (group_mul p256_group P1 P2))
                           (x,y,z)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P256_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P256_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((z == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_CONG_NZ THEN
    EXISTS_TAC `w * k * w pow 2 * (xa - xb):int` THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(z == w * k * (x1 - x2)) (mod &p_256)`;
        `(x1 == xa * w pow 2) (mod &p_256)`;
        `(x2 == xb * w pow 2) (mod &p_256)`] THEN
      CONV_TAC INTEGER_RULE;
      REPEAT(MATCH_MP_TAC P256_COMB_NZ_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[P256_COMB_NZ_POW] THEN
      MATCH_MP_TAC P256_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `group_mul p256_group (SOME(xa,ya)) (SOME(xb,yb)) =
    group_mul p256_group (SOME(xb,yb)) (SOME(xa,ya))`
  SUBST1_TAC THENL
   [MP_TAC ABELIAN_P256_GROUP THEN REWRITE_TAC[abelian_group] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC P256_COMB_ADD_CORE THEN
  EXISTS_TAC `--m:int` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_256)`; `(y1 == ya * w pow 3) (mod &p_256)`;
      `(x2 == xb * w pow 2) (mod &p_256)`; `(y2 == yb * w pow 3) (mod &p_256)`;
      `(z == w * k * (x1 - x2)) (mod &p_256)`;
      `(m == k * (y2 - y1)) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_256)`;
      `(x2 == xb * w pow 2) (mod &p_256)`;
      `(z == w * k * (x1 - x2)) (mod &p_256)`;
      `(x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    MAP_EVERY UNDISCH_TAC
     [`(x2 == xb * w pow 2) (mod &p_256)`; `(y2 == yb * w pow 3) (mod &p_256)`;
      `(z == w * k * (x1 - x2)) (mod &p_256)`;
      `(y == y2 * (k * (x1 - x2)) pow 3 +
             m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE]);;

(* ========================================================================= *)
(* Congruences of the field operations, on decoded values: each operation    *)
(* is the plain one on the decoded values (the products carry the factor     *)
(* 1 / 2^256, which the decoding of the result absorbs).                     *)
(* ========================================================================= *)

let P256_COMB_HALF_CONST = prove
 (`&2 * &((p_256 + 1) DIV 2):int = &p_256 + &1`,
  REWRITE_TAC[p_256] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV);;

let P256_COMB_LET_CONGS =
  let is_rem = can (term_match [] `x rem (n:int)`) in
  map (fun t -> prove(t,
   REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
   REWRITE_TAC[p256_comb_dec; p256_comb_add; p256_comb_sub; p256_comb_mul;
               p256_comb_sqr; p256_comb_dot; p256_comb_half] THEN
   MP_TAC P256_COMB_HALF_CONST THEN
   W(fun (_,w) ->
     let r = find_term is_rem w in
     MP_TAC(ISPECL [lhand r; rand r] INT_REM_MOD_SELF) THEN
     SPEC_TAC(r,`r:int`)) THEN
   SPEC_TAC(`&((p_256 + 1) DIV 2):int`,`h:int`) THEN
   SPEC_TAC(`&(inverse_mod p_256 (2 EXP 256)):int`,`k:int`) THEN
   CONV_TAC INTEGER_RULE))
 [`!a b v. p256_comb_add a b = v
           ==> (p256_comb_dec v == p256_comb_dec a + p256_comb_dec b)
               (mod &p_256)`;
  `!a b v. p256_comb_sub a b = v
           ==> (p256_comb_dec v == p256_comb_dec a - p256_comb_dec b)
               (mod &p_256)`;
  `!a b v. p256_comb_mul a b = v
           ==> (p256_comb_dec v == p256_comb_dec a * p256_comb_dec b)
               (mod &p_256)`;
  `!a v. p256_comb_sqr a = v
         ==> (p256_comb_dec v == p256_comb_dec a pow 2) (mod &p_256)`;
  `!a v. p256_comb_half a = v
         ==> (&2 * p256_comb_dec v == p256_comb_dec a) (mod &p_256)`;
  `!a b c d v. p256_comb_dot a b c d = v
               ==> (p256_comb_dec v ==
                    p256_comb_dec a * p256_comb_dec b +
                    p256_comb_dec c * p256_comb_dec d) (mod &p_256)`];;

let P256_COMB_LET_CONG_RULE th =
  try tryfind (fun c -> MATCH_MP c th) P256_COMB_LET_CONGS
  with Failure _ -> th;;

let P256_COMB_LET_CONG_TAC = RULE_ASSUM_TAC P256_COMB_LET_CONG_RULE;;

(* ========================================================================= *)
(* Tactics for the column proofs.                                            *)
(* ========================================================================= *)

(* Replace every decoded value p256_comb_dec v (v a variable) in the goal    *)
(* and the assumptions by a variable of the same name, and the decoded       *)
(* constant p256_comb_dec(&p256_comb_h2) by the variable h2d. It fails if a  *)
(* value variable also occurs other than decoded.                            *)

let P256_COMB_DECODE_TAC : tactic =
  let is_dec t = match t with
      Comb(Const("p256_comb_dec",_),_) -> true | _ -> false in
  fun (asl,w as gl) ->
    let n = length asl in
    (REPEAT(FIRST_X_ASSUM MP_TAC) THEN
     (fun (_,w as gl) ->
        let decs = setify(find_terms is_dec w) in
        let gen t =
          let x = rand t in
          if is_var x then x
          else if x = `&p256_comb_h2` then `h2d:int`
          else failwith "P256_COMB_DECODE_TAC: unexpected decoded term" in
        let gs = map gen decs in
        let w0 = subst (map (fun t -> genvar `:int`,t) decs) w in
        if exists (fun v -> vfree_in v w0) gs
        then failwith "P256_COMB_DECODE_TAC: a value occurs undecoded" else
        (MAP_EVERY (fun (t,g) -> SPEC_TAC(t,g)) (zip decs gs) THEN
         MAP_EVERY X_GEN_TAC (rev gs)) gl) THEN
     (fun gl -> funpow n (fun t -> t THEN DISCH_TAC) ALL_TAC gl)) gl;;

(* The variable defined by a congruence assumption (v == e) or (&2 * v == e) *)
let p256_comb_cong_lhs_var tm =
  try let l = rand(rator(rator tm)) in
      if fst(dest_const(fst(strip_comb tm))) <> "==" then fail() else
      if is_var l then l else
      let op,args = strip_comb l in
      if op = `( * ):int->int->int` && rand(rator l) = `&2:int` &&
         is_var(rand l) then rand l
      else fail()
  with Failure _ -> failwith "p256_comb_cong_lhs_var";;

(* Prove the congruence goal by INTEGER_RULE from the congruence assumptions *)
(* defining the named variables.                                             *)
let P256_COMB_CONG_TAC names (asl,w as gl) =
  let ths = filter (fun (_,th) ->
     try mem (fst(dest_var(p256_comb_cong_lhs_var(concl th)))) names
     with Failure _ -> false) asl in
  (MAP_EVERY (MP_TAC o snd) ths THEN CONV_TAC INTEGER_RULE) gl;;

(* Substitute away variable-to-variable equations v = w (w a variable).      *)
let P256_COMB_VAR_EQ_SUBST_TAC =
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
    (fun th -> let l,r = dest_eq(concl th) in is_var l && is_var r)));;

let P256_COMB_NZ_FROM = prove
 (`!a b c. (c * a == b) (mod &p_256) /\ ~((b == &0) (mod &p_256))
           ==> ~((a == &0) (mod &p_256))`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `~((b == &0) (mod &p_256))` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`(c * a == b) (mod &p_256)`;
                         `(a == &0) (mod &p_256)`] THEN
  CONV_TAC INTEGER_RULE);;

(* Add the assumption ~(v == 0) (mod p_256), proved from v == e (mod p_256)  *)
(* (by P256_COMB_CONG_TAC names) and e nonzero (by ASM_SIMP_TAC).            *)
let P256_COMB_NZ_BY_TAC v e names =
  SUBGOAL_THEN
   (mk_neg(mk_icomb(mk_icomb(mk_icomb
     (`(==):int->int->(int->int->bool)->bool`,v),`&0:int`),
     `(mod) (&p_256:int)`)))
   ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_NZ_FROM THEN
    EXISTS_TAC e THEN EXISTS_TAC `&1:int` THEN
    ASM_SIMP_TAC[P256_COMB_NZ_MUL; P256_COMB_NZ_POW] THEN
    P256_COMB_CONG_TAC names;
    ALL_TAC];;

(* ========================================================================= *)
(* More group and chord lemmas for the column theorem.                       *)
(* ========================================================================= *)

let P256_COMB_INV_NE = prove
 (`!X Y. X IN group_carrier p256_group /\ Y IN group_carrier p256_group /\
         ~(X = Y) /\ ~(X = group_inv p256_group Y)
         ==> ~(group_inv p256_group X = group_inv p256_group Y) /\
             ~(group_inv p256_group X =
               group_inv p256_group (group_inv p256_group Y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[GROUP_INV_EQ; GROUP_INV]);;

let P256_COMB_INV_MUL_INV = prove
 (`!X Y. X IN group_carrier p256_group /\ Y IN group_carrier p256_group
         ==> group_inv p256_group
              (group_mul p256_group (group_inv p256_group X)
                                    (group_inv p256_group Y)) =
             group_mul p256_group X Y`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[GROUP_INV_MUL; GROUP_INV; GROUP_INV_INV] THEN
  MP_TAC ABELIAN_P256_GROUP THEN REWRITE_TAC[abelian_group] THEN
  DISCH_THEN(MP_TAC o SPECL [`Y:(int#int)option`; `X:(int#int)option`]) THEN
  ASM_REWRITE_TAC[]);;

let P256_COMB_JAC_XDIFF_NZ = prove
 (`!P1 P2 x1 y1 x2 y2 w.
        p256_comb_djac P1 (x1,y1,w) /\ p256_comb_djac P2 (x2,y2,w) /\
        ~(P1 = P2) /\ ~(P1 = group_inv p256_group P2)
        ==> ~((x1 - x2 == &0) (mod &p_256))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P256_COMB_JAC_SOME)
   (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP P256_COMB_JAC_SOME) STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  SUBGOAL_THEN `~(xa:int = xb)` ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC P256_COMB_CONG_NZ THEN
  EXISTS_TAC `w pow 2 * (xa - xb):int` THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`(x1 == xa * w pow 2) (mod &p_256)`;
      `(x2 == xb * w pow 2) (mod &p_256)`] THEN
    CONV_TAC INTEGER_RULE;
    MATCH_MP_TAC P256_COMB_NZ_MUL THEN ASM_SIMP_TAC[P256_COMB_NZ_POW] THEN
    MATCH_MP_TAC P256_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]);;

let P256_COMB_JAC_XDIFF_NZ_INV = prove
 (`!X Y x1 y1 x2 y2 w.
        X IN group_carrier p256_group /\ Y IN group_carrier p256_group /\
        p256_comb_djac (group_inv p256_group X) (x1,y1,w) /\
        p256_comb_djac (group_inv p256_group Y) (x2,y2,w) /\
        ~(X = Y) /\ ~(X = group_inv p256_group Y)
        ==> ~((x1 - x2 == &0) (mod &p_256))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC P256_COMB_JAC_XDIFF_NZ THEN
  MAP_EVERY EXISTS_TAC
   [`group_inv p256_group X:(int#int)option`;
    `group_inv p256_group Y:(int#int)option`;
    `y1:int`; `y2:int`; `w:int`] THEN
  ASM_SIMP_TAC[P256_COMB_INV_NE]);;

let P256_COMB_ADD_ONE_INV = prove
 (`!X Y x1 y1 x2 y2 w k z m x y.
        X IN group_carrier p256_group /\ Y IN group_carrier p256_group /\
        p256_comb_djac (group_inv p256_group X) (x1,y1,w) /\
        p256_comb_djac (group_inv p256_group Y) (x2,y2,w) /\
        ~(X = Y) /\ ~(X = group_inv p256_group Y) /\
        ~((k == &0) (mod &p_256)) /\
        (z == w * k * (x1 - x2)) (mod &p_256) /\
        (m == k * (y2 - y1)) (mod &p_256) /\
        (x == m pow 2 - (x1 + x2) * (k * (x1 - x2)) pow 2) (mod &p_256) /\
        (y == y2 * (k * (x1 - x2)) pow 3 +
              m * (x2 * (k * (x1 - x2)) pow 2 - x)) (mod &p_256)
        ==> p256_comb_djac (group_mul p256_group X Y) (x,y,z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_mul p256_group X Y =
    group_inv p256_group (group_mul p256_group (group_inv p256_group X)
                                               (group_inv p256_group Y))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[P256_COMB_INV_MUL_INV]; ALL_TAC] THEN
  MATCH_MP_TAC P256_COMB_ADD_ONE THEN
  MAP_EVERY EXISTS_TAC
   [`x1:int`; `y1:int`; `x2:int`; `y2:int`; `w:int`; `k:int`; `m:int`] THEN
  ASM_SIMP_TAC[P256_COMB_INV_NE]);;

(* ========================================================================= *)
(* The generic column theorem: p256_comb_column adds the four looked-up      *)
(* points to the state (P,Q) -> (E0 + E1 + P + Q, E2 + E3 + P + Q).          *)
(* ========================================================================= *)

let P256_COMB_COLUMN = prove
 (`!P Q E0 E1 E2 E3 ixU iyU ixV iyV iW ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3
    oxU oyU oxV oyV oW.
     p256_comb_jac P (ixU,iyU,iW) /\ p256_comb_jac Q (ixV,iyV,iW) /\
     p256_comb_enc E0 (ix0,iv0) /\ p256_comb_enc E1 (ix1,iv1) /\
     p256_comb_enc E2 (ix2,iv2) /\ p256_comb_enc E3 (ix3,iv3) /\
     ~(E0 = E1) /\ ~(E0 = group_inv p256_group E1) /\
     ~(E2 = E3) /\ ~(E2 = group_inv p256_group E3) /\
     ~(P = Q) /\ ~(P = group_inv p256_group Q) /\
     ~(group_mul p256_group E0 E1 = group_mul p256_group P Q) /\
     ~(group_mul p256_group E0 E1 =
       group_inv p256_group (group_mul p256_group P Q)) /\
     ~(group_mul p256_group E2 E3 = group_mul p256_group P Q) /\
     ~(group_mul p256_group E2 E3 =
       group_inv p256_group (group_mul p256_group P Q))
     ==> p256_comb_column ixU iyU ixV iyV iW ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 =
         (oxU,oyU,oxV,oyV,oW)
         ==> p256_comb_jac (group_mul p256_group (group_mul p256_group E0 E1)
                                    (group_mul p256_group P Q)) (oxU,oyU,oW) /\
             p256_comb_jac (group_mul p256_group (group_mul p256_group E2 E3)
                                    (group_mul p256_group P Q)) (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p256_comb_column] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P256_COMB_VAR_EQ_SUBST_TAC THEN P256_COMB_LET_CONG_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p256_comb_enc; p256_comb_jac]) THEN
  REWRITE_TAC[p256_comb_jac] THEN P256_COMB_DECODE_TAC THEN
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
   [CONJ_TAC THEN MATCH_MP_TAC P256_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P256_COMB_JAC_SOME o check
    (fun th -> free_in `P:(int#int)option` (concl th) &&
               can (term_match [] `p256_comb_djac P t`) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xp:int` (X_CHOOSE_THEN `yp:int` STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP P256_COMB_JAC_SOME o check
    (fun th -> free_in `Q:(int#int)option` (concl th) &&
               can (term_match [] `p256_comb_djac Q t`) (concl th))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
   (X_CHOOSE_THEN `xq:int` (X_CHOOSE_THEN `yq:int` STRIP_ASSUME_TAC))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    is_var(lhs(concl th)) && not(is_var(rhs(concl th)))))) THEN
  SUBGOAL_THEN `~(xp:int = xq)` ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_DISTINCT_X THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((d0 == &0) (mod &p_256)) /\ ~((d1 == &0) (mod &p_256)) /\
                ~((d == &0) (mod &p_256))` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC P256_COMB_NZ_FROM THENL
     [EXISTS_TAC `ex1 - ex0:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P256_COMB_CONG_TAC ["d0"; "ex0"; "ex1"];
        MATCH_MP_TAC P256_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `ex3 - ex2:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P256_COMB_CONG_TAC ["d1"; "ex2"; "ex3"];
        MATCH_MP_TAC P256_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `iW pow 2 * (xq - xp):int` THEN EXISTS_TAC `&1:int` THEN
      CONJ_TAC THENL
       [P256_COMB_CONG_TAC ["d"; "ixU"; "ixV"];
        MATCH_MP_TAC P256_COMB_NZ_MUL THEN ASM_SIMP_TAC[P256_COMB_NZ_POW] THEN
        MATCH_MP_TAC P256_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  P256_COMB_NZ_BY_TAC `g:int` `d0 * d1:int` ["g"] THEN
  P256_COMB_NZ_BY_TAC `Q':int` `g * d:int` ["Q'"] THEN
  P256_COMB_NZ_BY_TAC `W':int` `iW * Q':int` ["W'"] THEN
  SUBGOAL_THEN
   `p256_comb_djac (group_inv p256_group
      (group_mul p256_group (SOME(ex0,ey0)) (SOME(ex1,ey1)))) (xA,yA,W')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_ADD_SYM THEN
    MAP_EVERY EXISTS_TAC [`mA:int`; `tA:int`; `sA * W3_:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P256_COMB_CONG_TAC ["mA"; "lA"; "Z"; "W'"; "Q'"; "g"; "d0"; "eA";
                          "ex0"; "ex1"; "ey0"; "ey1"];
      P256_COMB_CONG_TAC ["tA"; "x01"; "W2_"; "ex0"; "ex1"];
      P256_COMB_CONG_TAC ["sA"; "sA0"; "W3_"; "W2_"; "ey0"; "ey1"];
      P256_COMB_CONG_TAC ["xA"; "xA0"; "mA2"];
      P256_COMB_CONG_TAC ["yA"; "xAt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p256_comb_djac (group_inv p256_group
      (group_mul p256_group (SOME(ex2,ey2)) (SOME(ex3,ey3)))) (xB,yB,W')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_ADD_SYM THEN
    MAP_EVERY EXISTS_TAC [`mB:int`; `tB:int`; `sB * W3_:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P256_COMB_CONG_TAC ["mB"; "lB"; "Z"; "W'"; "Q'"; "g"; "d1"; "eB";
                          "ex2"; "ex3"; "ey2"; "ey3"];
      P256_COMB_CONG_TAC ["tB"; "x23"; "W2_"; "ex2"; "ex3"];
      P256_COMB_CONG_TAC ["sB"; "sB0"; "W3_"; "W2_"; "ey2"; "ey3"];
      P256_COMB_CONG_TAC ["xB"; "xB0"; "mB2"];
      P256_COMB_CONG_TAC ["yB"; "xBt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p256_comb_djac (group_inv p256_group
      (group_mul p256_group (SOME(xp,yp)) (SOME(xq,yq)))) (xR,yR,W')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_ADD_JSYM THEN
    MAP_EVERY EXISTS_TAC [`ixU:int`; `iyU:int`; `ixV:int`; `iyV:int`; `iW:int`;
                          `mR:int`; `tR1:int`; `f1 * sY:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P256_COMB_CONG_TAC ["mR"; "ee"; "W'"; "Q'"; "d"];
      P256_COMB_CONG_TAC ["tR1"; "sU"; "f0"; "Q2_"; "W'"];
      P256_COMB_CONG_TAC ["f1"; "sY"; "f0"; "Q2_"; "W'"];
      P256_COMB_CONG_TAC ["xR"; "xR0"; "mR2"];
      P256_COMB_CONG_TAC ["yR"; "xRt"]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((a == &0) (mod &p_256)) /\ ~((b == &0) (mod &p_256))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P256_COMB_CONG_NZ THENL
     [EXISTS_TAC `xA - xR:int` THEN CONJ_TAC THENL
      [P256_COMB_CONG_TAC ["a"]; ALL_TAC] THEN
      MATCH_MP_TAC P256_COMB_JAC_XDIFF_NZ_INV THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul p256_group (SOME(ex0,ey0)) (SOME(ex1,ey1))`;
        `group_mul p256_group (SOME(xp,yp)) (SOME(xq,yq))`;
        `yA:int`; `yR:int`; `W':int`];
      EXISTS_TAC `xB - xR:int` THEN CONJ_TAC THENL
      [P256_COMB_CONG_TAC ["b"]; ALL_TAC] THEN
      MATCH_MP_TAC P256_COMB_JAC_XDIFF_NZ_INV THEN
      MAP_EVERY EXISTS_TAC
       [`group_mul p256_group (SOME(ex2,ey2)) (SOME(ex3,ey3))`;
        `group_mul p256_group (SOME(xp,yp)) (SOME(xq,yq))`;
        `yB:int`; `yR:int`; `W':int`]] THEN
    ASM_SIMP_TAC[GROUP_MUL];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC P256_COMB_ADD_ONE_INV THENL
   [MAP_EVERY EXISTS_TAC [`xA:int`; `yA:int`; `xR:int`; `yR:int`; `W':int`;
                          `b:int`; `mU:int`] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT CONJ_TAC THENL
     [P256_COMB_CONG_TAC ["oW"; "PP"; "a"];
      P256_COMB_CONG_TAC ["mU"; "dA"];
      P256_COMB_CONG_TAC ["oxU"; "mU2"; "aF1"; "xAR"; "f1n"; "PP"; "a"];
      P256_COMB_CONG_TAC ["oyU"; "GG"; "P3"; "f1n"; "PP"; "a"; "z1"; "xUn";
                          "n1"]];
    MAP_EVERY EXISTS_TAC [`xB:int`; `yB:int`; `xR:int`; `yR:int`; `W':int`;
                          `a:int`; `mV:int`] THEN
    ASM_SIMP_TAC[GROUP_MUL] THEN REPEAT CONJ_TAC THENL
     [P256_COMB_CONG_TAC ["oW"; "PP"; "b"];
      P256_COMB_CONG_TAC ["mV"; "dB"];
      P256_COMB_CONG_TAC ["oxV"; "mV2"; "bF1"; "xBR"; "f1n"; "PP"; "b"];
      P256_COMB_CONG_TAC ["oyV"; "GG"; "P3"; "f1n"; "PP"; "b"; "z2"; "xVn";
                          "n1"]]]);;

(* ========================================================================= *)
(* The first column (p256_comb_begin), the final addition and the final      *)
(* optional negation.                                                        *)
(* ========================================================================= *)

let P256_COMB_BEGIN = prove
 (`!E0 E1 E2 E3 ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 oxU oyU oxV oyV oW.
     p256_comb_enc E0 (ix0,iv0) /\ p256_comb_enc E1 (ix1,iv1) /\
     p256_comb_enc E2 (ix2,iv2) /\ p256_comb_enc E3 (ix3,iv3) /\
     ~(E0 = E1) /\ ~(E0 = group_inv p256_group E1) /\
     ~(E2 = E3) /\ ~(E2 = group_inv p256_group E3)
     ==> p256_comb_begin ix0 iv0 ix1 iv1 ix2 iv2 ix3 iv3 =
         (oxU,oyU,oxV,oyV,oW)
         ==> p256_comb_jac (group_inv p256_group (group_mul p256_group E0 E1))
                           (oxU,oyU,oW) /\
             p256_comb_jac (group_inv p256_group (group_mul p256_group E2 E3))
                           (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p256_comb_begin] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P256_COMB_VAR_EQ_SUBST_TAC THEN P256_COMB_LET_CONG_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p256_comb_enc]) THEN
  REWRITE_TAC[p256_comb_jac] THEN P256_COMB_DECODE_TAC THEN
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
   [CONJ_TAC THEN MATCH_MP_TAC P256_COMB_DISTINCT_X THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((lB == &0) (mod &p_256)) /\ ~((lA == &0) (mod &p_256))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC P256_COMB_NZ_FROM THENL
     [EXISTS_TAC `ex1 - ex0:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P256_COMB_CONG_TAC ["lB"; "ex0"; "ex1"];
        MATCH_MP_TAC P256_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]];
      EXISTS_TAC `ex3 - ex2:int` THEN EXISTS_TAC `&2:int` THEN CONJ_TAC THENL
       [P256_COMB_CONG_TAC ["lA"; "ex2"; "ex3"];
        MATCH_MP_TAC P256_COMB_REDUCED_NZ THEN ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  P256_COMB_NZ_BY_TAC `oW:int` `lA * lB:int` ["oW"] THEN
  CONJ_TAC THEN MATCH_MP_TAC P256_COMB_ADD_SYM THENL
   [MAP_EVERY EXISTS_TAC [`mA:int`; `tA:int`; `sA * W3_:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P256_COMB_CONG_TAC ["mA"; "eA"; "oW"; "lB"; "ex0"; "ex1"; "ey0";
                          "ey1"];
      P256_COMB_CONG_TAC ["tA"; "x01"; "W2_"; "ex0"; "ex1"];
      P256_COMB_CONG_TAC ["sA"; "sA0"; "W3_"; "W2_"; "ey0"; "ey1"];
      P256_COMB_CONG_TAC ["oxU"; "xA0"; "mA2"];
      P256_COMB_CONG_TAC ["oyU"; "xAt"]];
    MAP_EVERY EXISTS_TAC [`mB:int`; `tB:int`; `sB * W3_:int`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [P256_COMB_CONG_TAC ["mB"; "eB"; "oW"; "lA"; "ex2"; "ex3"; "ey2";
                          "ey3"];
      P256_COMB_CONG_TAC ["tB"; "x23"; "W2_"; "ex2"; "ex3"];
      P256_COMB_CONG_TAC ["sB"; "sB0"; "W3_"; "W2_"; "ey2"; "ey3"];
      P256_COMB_CONG_TAC ["oxV"; "xB0"; "mB2"];
      P256_COMB_CONG_TAC ["oyV"; "xBt"]]]);;

(* From the Jacobian congruence form to weierstrass_of_jacobian. *)

let P256_COMB_JAC_IN = prove
 (`!P x y z. p256_comb_djac P (x,y,z) ==> P IN group_carrier p256_group`,
  REWRITE_TAC[p256_comb_djac] THEN MESON_TAC[]);;

let P256_COMB_JAC_WEIER = prove
 (`!P x y z. p256_comb_djac P (x,y,z) /\
             &0 <= x /\ x < &p_256 /\ &0 <= y /\ y < &p_256 /\
             &0 <= z /\ z < &p_256
             ==> weierstrass_of_jacobian (integer_mod_ring p_256) (x,y,z) = P`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P256_COMB_JAC_SOME)
    STRIP_ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[P256_HMB_P256_CURVE] o
    check (fun th ->
           can (term_match [] `SOME(a:int,b:int) IN s`) (concl th))) THEN
  MP_TAC(ISPECL [`integer_mod_ring p_256`; `SOME(xa:int,ya:int)`]
    WEIERSTRASS_OF_JACOBIAN_OF_WEIERSTRASS) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256; weierstrass_point;
                  IN_INTEGER_MOD_RING_CARRIER; jacobian_of_weierstrass] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o snd) THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256; jacobian_point;
                  IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; INT_OF_NUM_EQ;
                INT_OF_NUM_LT] THEN
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[jacobian_eq; INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `&1 rem &p_256 = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC INT_REM_LT THEN REWRITE_TAC[p_256] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(z = &0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~((&0 == &0) (mod &p_256))` THEN REWRITE_TAC[INT_CONG_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[INT_ARITH `~(&1:int = &0)`] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `(x == xa * z pow 2) (mod &p_256)`;
    UNDISCH_TAC `(y == ya * z pow 3) (mod &p_256)`] THEN
  CONV_TAC INTEGER_RULE);;

(* The representation only depends on the residues. *)

let P256_COMB_DJAC_REM = prove
 (`!P x y z. p256_comb_djac P (x rem &p_256,y rem &p_256,z rem &p_256) <=>
             p256_comb_djac P (x,y,z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_comb_djac; INT_CONG_LREM] THEN
  MP_TAC(SPECL [`z:int`; `&p_256:int`] INT_REM_MOD_SELF) THEN
  SPEC_TAC(`z rem &p_256`,`z':int`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!X:int. (X * z' pow 2 == X * z pow 2) (mod &p_256) /\
                        (X * z' pow 3 == X * z pow 3) (mod &p_256)`
  MP_TAC THENL
   [UNDISCH_TAC `(z' == z) (mod &p_256)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(z' == &0) (mod &p_256) <=> (z == &0) (mod &p_256)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `(z' == z) (mod &p_256)` THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  MESON_TAC[INT_CONG_TRANS; INT_CONG_SYM]);;

let P256_COMB_DJAC_WEIER = prove
 (`!P x y z. p256_comb_djac P (x,y,z)
             ==> weierstrass_of_jacobian (integer_mod_ring p_256)
                  (x rem &p_256,y rem &p_256,z rem &p_256) = P`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC P256_COMB_JAC_WEIER THEN
  ASM_REWRITE_TAC[P256_COMB_DJAC_REM] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_256] THEN ARITH_TAC);;

(* The final addition U + V of the last state. *)

let P256_COMB_LAST_RANGE = prove
 (`!xU yU xV yV W X Y Z.
     p256_comb_last xU yU xV yV W = (X,Y,Z)
     ==> &0 <= X /\ X < &p_256 /\ &0 <= Y /\ Y < &p_256 /\
         &0 <= Z /\ Z < &p_256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_comb_last] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[p256_comb_sub; p256_comb_dot; p256_comb_mul] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; INT_OF_NUM_LT; p_256] THEN ARITH_TAC);;

let P256_COMB_JAC_INV_X = prove
 (`!P Q x1 y1 x2 y2 w.
        p256_comb_djac P (x1,y1,w) /\ p256_comb_djac Q (x2,y2,w) /\
        P = group_inv p256_group Q
        ==> (x2 - x1 == &0) (mod &p_256)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P256_COMB_JAC_SOME)
   (CONJUNCTS_THEN2 (MP_TAC o MATCH_MP P256_COMB_JAC_SOME) ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xb:int` (X_CHOOSE_THEN `yb:int` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (X_CHOOSE_THEN `xa:int` (X_CHOOSE_THEN `ya:int` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `xa:int = xb` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `P = group_inv p256_group Q` THEN
    ASM_REWRITE_TAC[P256_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`(x1 == xb * w pow 2) (mod &p_256)`;
    `(x2 == xb * w pow 2) (mod &p_256)`] THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_LAST_WEIER = prove
 (`!P Q xU yU xV yV W X Y Z.
     p256_comb_jac P (xU,yU,W) /\ p256_comb_jac Q (xV,yV,W) /\ ~(P = Q) /\
     p256_comb_last xU yU xV yV W = (X,Y,Z)
     ==> weierstrass_of_jacobian (integer_mod_ring p_256)
          (p256_comb_dec X rem &p_256,p256_comb_dec Y rem &p_256,
           p256_comb_dec Z rem &p_256) =
         group_inv p256_group (group_mul p256_group P Q)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[p256_comb_last] THEN
  REPEAT LET_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  P256_COMB_VAR_EQ_SUBST_TAC THEN P256_COMB_LET_CONG_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p256_comb_jac]) THEN
  P256_COMB_DECODE_TAC THEN
  SUBGOAL_THEN `P IN group_carrier p256_group /\ Q IN group_carrier p256_group`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[P256_COMB_JAC_IN]; ALL_TAC] THEN
  ASM_CASES_TAC `P = group_inv p256_group Q` THENL
   [SUBGOAL_THEN `Z rem &p_256 = &0` SUBST1_TAC THENL
     [REWRITE_TAC[INT_REM_EQ_0] THEN
      MP_TAC(SPECL [`P:(int#int)option`; `Q:(int#int)option`;
                    `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`]
        P256_COMB_JAC_INV_X) THEN
      ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`(Z == W * d) (mod &p_256)`; `(d == xV - xU) (mod &p_256)`] THEN
      CONV_TAC INTEGER_RULE;
      ASM_SIMP_TAC[GROUP_MUL_LINV; GROUP_INV_ID] THEN
      REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
      REWRITE_TAC[P256_GROUP]];
    ALL_TAC] THEN
  MATCH_MP_TAC P256_COMB_DJAC_WEIER THEN
  MATCH_MP_TAC P256_COMB_ADD_JSYM THEN
  MAP_EVERY EXISTS_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
                        `e:int`; `t1:int`; `u * c:int`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~((W == &0) (mod &p_256))` ASSUME_TAC THENL
   [ASM_MESON_TAC[P256_COMB_JAC_SOME]; ALL_TAC] THEN
  SUBGOAL_THEN `~((d == &0) (mod &p_256))` ASSUME_TAC THENL
   [MATCH_MP_TAC P256_COMB_CONG_NZ THEN EXISTS_TAC `xV - xU:int` THEN
    CONJ_TAC THENL [P256_COMB_CONG_TAC ["d"]; ALL_TAC] THEN
    MATCH_MP_TAC P256_COMB_JAC_XDIFF_NZ THEN
    MAP_EVERY EXISTS_TAC [`Q:(int#int)option`; `P:(int#int)option`;
                          `yV:int`; `yU:int`; `W:int`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[GROUP_INV_INV];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC P256_COMB_CONG_NZ THEN EXISTS_TAC `W * d:int` THEN
    ASM_SIMP_TAC[P256_COMB_NZ_MUL] THEN P256_COMB_CONG_TAC ["Z"];
    P256_COMB_CONG_TAC ["e"; "Z"; "d"];
    P256_COMB_CONG_TAC ["t1"; "c"; "q"; "sU"; "Z"];
    P256_COMB_CONG_TAC ["u"; "sY"; "c"; "q"; "Z"];
    P256_COMB_CONG_TAC ["X"; "X0_"; "e2"];
    P256_COMB_CONG_TAC ["Y"; "Xt"]]);;

let P256_COMB_LAST = prove
 (`!P Q xU yU xV yV W X Y Z.
     p256_comb_jac P (xU,yU,W) /\ p256_comb_jac Q (xV,yV,W) /\ ~(P = Q) /\
     p256_comb_last xU yU xV yV W = (X,Y,Z)
     ==> &0 <= X /\ X < &p_256 /\ &0 <= Y /\ Y < &p_256 /\
         &0 <= Z /\ Z < &p_256 /\
         weierstrass_of_jacobian (integer_mod_ring p_256)
          (p256_comb_dec X rem &p_256,p256_comb_dec Y rem &p_256,
           p256_comb_dec Z rem &p_256) =
         group_inv p256_group (group_mul p256_group P Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP P256_COMB_LAST_RANGE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`P:(int#int)option`; `Q:(int#int)option`;
                `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
                `X:int`; `Y:int`; `Z:int`] P256_COMB_LAST_WEIER) THEN
  ASM_REWRITE_TAC[]);;

(* The final optional negation of y (0 stays 0), in the Montgomery domain.   *)

let P256_COMB_NEG_WEIER = prove
 (`!x y z. weierstrass_of_jacobian (integer_mod_ring p_256)
             (x,(--y) rem &p_256,z) =
           group_inv p256_group
            (weierstrass_of_jacobian (integer_mod_ring p_256) (x,y,z))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[weierstrass_of_jacobian; P256_GROUP] THEN
  COND_CASES_TAC THEN REWRITE_TAC[weierstrass_neg; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_MUL_LNEG]);;

let P256_COMB_DEC_NEG = prove
 (`!y. p256_comb_dec (if y = &0 then &0 else &p_256 - y) rem &p_256 =
       (--(p256_comb_dec y rem &p_256)) rem &p_256`,
  GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[p256_comb_dec; INT_MUL_RZERO; INT_REM_ZERO; INT_NEG_0] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

(* ========================================================================= *)
(* The table: every entry of p256_comb_tab encodes its point.                *)
(* ========================================================================= *)

(* The scalar of entry e of table s:                                         *)
(*   2^(64s+56) + sum_{u<7} (2 e_u - 1) 2^(64s+8u).                          *)

let p256_comb_tent = new_definition
 `p256_comb_tent s e =
    &2 pow (64 * s + 56) +
    isum (0..6) (\u. p256_hmb_sbit e u * &2 pow (64 * s + 8 * u))`;;

let P256_COMB_TENT_CONV =
  REWRITE_CONV[p256_comb_tent; p256_hmb_sbit] THENC
  DEPTH_CONV NUM_RED_CONV THENC
  ONCE_DEPTH_CONV EXPAND_ISUM_CONV THENC
  DEPTH_CONV NUM_RED_CONV THENC INT_REDUCE_CONV;;

(* The affine points of the entries of table s, by chords from the tooth     *)
(* points 2^(64s+8u) G (p256_hmb_pow2): entry 0 is the top tooth minus the   *)
(* 7 others, and entry idx is entry idx - 2^t plus 2^(64s+8t+1) G for the    *)
(* lowest set bit t of idx.                                                  *)

let p256_comb_row =
  let cache = Array.make 4 [||] in
  fun s ->
    if s < 0 || s > 3 then failwith "p256_comb_row: out of range" else
    if Array.length cache.(s) > 0 then cache.(s) else
    let b = 64 * s in
    let e0 = itlist
     (fun u th ->
        P256_HMB_CHORD_RULE th (P256_HMB_NEG_RULE (p256_hmb_pow2 (b + 8 * u))))
     (rev(0--6)) (p256_hmb_pow2 (b + 56)) in
    let arr = Array.make 128 e0 in
    for idx = 1 to 127 do
      let t0 = p256_hmb_lowbit idx in
      arr.(idx) <- P256_HMB_CHORD_RULE arr.(idx - 1 lsl t0)
                                       (p256_hmb_pow2 (b + 8 * t0 + 1))
    done;
    cache.(s) <- arr; arr;;

(* The Montgomery factor: 2^256 * (1 / 2^256 mod p_256) == 1. *)

let P256_COMB_DEC_R = prove
 (`(&2 pow 256 * &(inverse_mod p_256 (2 EXP 256)) == &1) (mod &p_256)`,
  REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_MUL; GSYM num_congruent] THEN
  MATCH_MP_TAC INVERSE_MOD_RMUL THEN
  REWRITE_TAC[COPRIME_REXP] THEN DISJ1_TAC THEN
  ONCE_REWRITE_TAC[COPRIME_SYM] THEN REWRITE_TAC[COPRIME_2; p_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let P256_COMB_ENC_INTRO = prove
 (`!P x y hx v.
      P = SOME(&x,&y) /\ P IN group_carrier p256_group /\
      (&2 pow 256 * &x == &2 * &hx) (mod &p_256) /\
      (&2 pow 256 * &y == &2 * &v - &p256_comb_h2) (mod &p_256)
      ==> p256_comb_enc P (&hx,&v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p256_comb_enc] THEN
  MAP_EVERY EXISTS_TAC [`&x:int`; `&y:int`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p256_comb_dec] THEN MP_TAC P256_COMB_DEC_R THEN
  MAP_EVERY UNDISCH_TAC
   [`(&2 pow 256 * &x == &2 * &hx) (mod &p_256)`;
    `(&2 pow 256 * &y == &2 * &v - &p256_comb_h2) (mod &p_256)`] THEN
  SPEC_TAC(`&(inverse_mod p_256 (2 EXP 256)):int`,`k:int`) THEN
  SPEC_TAC(`(&2 pow 256):int`,`r:int`) THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_ZPOW_IN = prove
 (`!a. group_zpow p256_group G_256 a IN group_carrier p256_group`,
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_256]);;

let p256_comb_h2_num = dest_numeral(rand(concl p256_comb_h2));;

let p256_comb_tab_pair_tm =
  `(&(FST(EL (128 * s + e) p256_comb_tab)),
    &(SND(EL (128 * s + e) p256_comb_tab))):int#int`;;

(* |- p256_comb_enc (group_zpow p256_group G_256 (p256_comb_tent s e))       *)
(*      (&(FST(EL (128 * s + e) p256_comb_tab)),                             *)
(*       &(SND(EL (128 * s + e) p256_comb_tab)))      for numerals s, e      *)

let P256_COMB_ENTRY_ENC =
  let s_tm = `s:num` and e_tm = `e:num`
  and two = p256_hmb_mk_num (num 2) and r_tm = `(&2 pow 256):int` in
  fun s e ->
    let st = mk_small_numeral s and et = mk_small_numeral e in
    let pth0 = (p256_comb_row s).(e) in
    let eth = P256_COMB_TENT_CONV
      (list_mk_comb(`p256_comb_tent`,[st; et])) in
    let pth = CONV_RULE(LAND_CONV(RAND_CONV(REWR_CONV(SYM eth)))) pth0 in
    let _,x,y = p256_hmb_dest_pt pth in
    let ptm = vsubst [st,s_tm; et,e_tm] p256_comb_tab_pair_tm in
    let elth =
     (LAND_CONV NUM_REDUCE_CONV THENC
      RAND_CONV(REWR_CONV p256_comb_tab) THENC EL_CONV)
     (rand(rand(lhand ptm))) in
    let hxv = rand(concl elth) in
    let hx = dest_numeral(lhand hxv) and v = dest_numeral(rand hxv) in
    let cx = p256_hmb_cong_prove (p256_hmb_imul r_tm (p256_hmb_mk_num x))
               (p256_hmb_imul two (p256_hmb_mk_num hx)) in
    let cy0 = p256_hmb_cong_prove (p256_hmb_imul r_tm (p256_hmb_mk_num y))
      (p256_hmb_isub (p256_hmb_imul two (p256_hmb_mk_num v))
                     (p256_hmb_mk_num p256_comb_h2_num)) in
    let cytm = vsubst [p256_hmb_mk_num y,`yy:int`; p256_hmb_mk_num v,`vv:int`]
      `(&2 pow 256 * yy == &2 * vv - &p256_comb_h2) (mod &p_256)` in
    let cy = EQ_MP (SYM(REWRITE_CONV[p256_comb_h2] cytm)) cy0 in
    let inth = SPEC (rand(lhand(concl pth))) P256_COMB_ZPOW_IN in
    let encth = MATCH_MP P256_COMB_ENC_INTRO
      (end_itlist CONJ [pth; inth; cx; cy]) in
    let peq = REWRITE_CONV[elth] ptm in
    CONV_RULE(RAND_CONV(REWR_CONV(SYM peq))) encth;;

let P256_COMB_TAB_TAC =
  W(fun (_,w) ->
    let tent = rand(rand(rator w)) in
    let s = dest_small_numeral(rand(rator tent))
    and e = dest_small_numeral(rand tent) in
    ACCEPT_TAC(P256_COMB_ENTRY_ENC s e));;

let P256_COMB_TAB_ENC = prove
 (`!s e. s < 4 /\ e < 128
         ==> p256_comb_enc (group_zpow p256_group G_256 (p256_comb_tent s e))
               (&(FST(EL (128 * s + e) p256_comb_tab)),
                &(SND(EL (128 * s + e) p256_comb_tab)))`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  P256_COMB_TAB_TAC);;

(* The same, with the encoding spelled out: entry (hx,v) stores the point    *)
(* (x,y) as 2 * hx == 2^256 * x and 2 * v == 2^256 * y + p256_comb_h2        *)
(* (mod p_256), where p256_comb_h2 == 2^256 - 1 (P256_COMB_H2_CONG).         *)

let P256_COMB_TAB_POINTS = prove
 (`!s e. s < 4 /\ e < 128
         ==> ?x y. group_zpow p256_group G_256 (p256_comb_tent s e) =
                   SOME(x,y) /\
                   (&2 * &(FST(EL (128 * s + e) p256_comb_tab)) ==
                    &2 pow 256 * x) (mod &p_256) /\
                   (&2 * &(SND(EL (128 * s + e) p256_comb_tab)) ==
                    &2 pow 256 * y + &p256_comb_h2) (mod &p_256)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP P256_COMB_TAB_ENC) THEN
  REWRITE_TAC[p256_comb_enc; p256_comb_dec] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `y:int`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`x:int`; `y:int`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC P256_COMB_DEC_R THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o filter (fun th ->
    can (term_match [] `(a:int == b) (mod n)`) (concl th))) THEN
  SPEC_TAC(`&(inverse_mod p_256 (2 EXP 256)):int`,`k:int`) THEN
  SPEC_TAC(`(&2 pow 256):int`,`r:int`) THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_H2_CONG = prove
 (`(&p256_comb_h2 == &2 pow 256 - &1) (mod &p_256)`,
  REWRITE_TAC[p256_comb_h2; p_256] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[int_congruent] THEN
  EXISTS_TAC `-- &1:int` THEN CONV_TAC INT_REDUCE_CONV);;

(* ========================================================================= *)
(* Block sums: sum_{q<32} 2^(8q) c_q with |c_q| <= 2^7 is 0 mod n_256        *)
(* only if all c_q are 0.                                                    *)
(* ========================================================================= *)

let p256_comb_bval = new_definition
 `p256_comb_bval (c:num->int) = isum (0..31) (\q. &2 pow (8 * q) * c q)`;;

let P256_COMB_BLOCK_PARTIAL_BOUND = prove
 (`!c (m:num). (!q. q <= m ==> abs(c q) <= &2 pow 7)
         ==> &255 * abs(isum (0..m) (\q. &2 pow (8 * q) * c q)) <=
             &2 pow 7 * (&2 pow (8 * (m + 1)) - &1)`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[INT_POW; INT_MUL_LID] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `q <= m ==> q <= SUC m`]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC m`) THEN REWRITE_TAC[LE_REFL] THEN
    REWRITE_TAC[ARITH_RULE `8 * (SUC m + 1) = 8 * (m + 1) + 8`;
                ARITH_RULE `8 * SUC m = 8 * (m + 1)`; INT_POW_ADD] THEN
    MP_TAC(ISPECL [`&2:int`; `8 * (m + 1)`] INT_POW_LE) THEN
    REWRITE_TAC[INT_POS] THEN
    SPEC_TAC(`(&2 pow (8 * (m + 1))):int`,`P:int`) THEN
    SPEC_TAC(`isum (0..m) (\q. &2 pow (8 * q) * c q)`,`S:int`) THEN
    SPEC_TAC(`(c:num->int) (SUC m)`,`d:int`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    MP_TAC(ISPECL [`S:int`; `P * d:int`] INT_ABS_TRIANGLE) THEN
    REWRITE_TAC[INT_ABS_MUL] THEN
    SUBGOAL_THEN `abs P:int = P` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[INT_ABS_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `P * abs d:int <= P * &2 pow 7` MP_TAC THENL
     [MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC INT_REDUCE_CONV THEN ASM_INT_ARITH_TAC]);;

let P256_COMB_BLOCK_STEP0 = prove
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

let P256_COMB_BLOCK_PARTIAL_LT = prove
 (`!c (m:num). (!q. q <= m ==> abs(c q) <= &2 pow 7)
         ==> abs(isum (0..m) (\q. &2 pow (8 * q) * c q)) <
             &2 pow (8 * (m + 1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP P256_COMB_BLOCK_PARTIAL_BOUND) THEN
  MP_TAC(ISPECL [`&2:int`; `8 * (m + 1)`] INT_POW_LE) THEN
  REWRITE_TAC[INT_POS] THEN CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let P256_COMB_BLOCK_ZERO = prove
 (`!c. (!q. q < 32 ==> abs(c q) <= &2 pow 7) /\ p256_comb_bval c = &0
       ==> !q. q < 32 ==> c q = &0`,
  GEN_TAC THEN REWRITE_TAC[p256_comb_bval] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. k <= 31
        ==> isum (0..31 - k) (\q. &2 pow (8 * q) * c q) = &0 /\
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
    MP_TAC(SPECL [`isum (0..m) (\q. &2 pow (8 * q) * c q)`;
                  `(&2 pow (8 * SUC m)):int`; `(c:num->int) (SUC m)`]
      P256_COMB_BLOCK_STEP0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `8 * SUC m = 8 * (m + 1)`] THEN
      MATCH_MP_TAC P256_COMB_BLOCK_PARTIAL_LT THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:num` THEN
      STRIP_TAC THEN ASM_CASES_TAC `q = SUC m` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPEC `31`) THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[ISUM_SING_NUMSEG] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[INT_POW; INT_MUL_LID] THEN STRIP_TAC THEN
    X_GEN_TAC `q:num` THEN DISCH_TAC THEN ASM_CASES_TAC `q = 0` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let P256_COMB_BLOCK_NZ = prove
 (`!c q0. (!q. q < 32 ==> abs(c q) <= &2 pow 7) /\ q0 < 32 /\
          ~(c q0 = &0)
          ==> ~((p256_comb_bval c == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `p256_comb_bval c = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&n_256:int` THEN
    ASM_REWRITE_TAC[INT_SUB_RZERO] THEN
    MP_TAC(SPECL [`c:num->int`; `31`] P256_COMB_BLOCK_PARTIAL_BOUND) THEN
    ANTS_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[GSYM p256_comb_bval]] THEN
    REWRITE_TAC[n_256] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    MP_TAC(SPEC `c:num->int` P256_COMB_BLOCK_ZERO) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ========================================================================= *)
(* The scalars of the comb: T n j s (the teeth of column j in table s),      *)
(* C n j (their sum), R n j = sum_{t=j}^{7} 2^(t-j) C n t, and the two       *)
(* partial sums U n j, V n j after column j (U + V = R).                     *)
(* ========================================================================= *)

let p256_comb_T = new_definition
 `p256_comb_T n j s =
    isum (0..7) (\u. p256_hmb_sbit (p256_comb_b n) (64 * s + 8 * u + j) *
                     &2 pow (64 * s + 8 * u))`;;

let p256_comb_C = new_definition
 `p256_comb_C n j =
    p256_comb_T n j 0 + p256_comb_T n j 1 + p256_comb_T n j 2 +
    p256_comb_T n j 3`;;

let p256_comb_R = new_definition
 `p256_comb_R n j = isum (j..7) (\t. &2 pow (t - j) * p256_comb_C n t)`;;

let p256_comb_U = new_definition
 `p256_comb_U n j =
  p256_comb_R n (j + 1) + p256_comb_T n j 0 + p256_comb_T n j 1`;;

let p256_comb_V = new_definition
 `p256_comb_V n j =
  p256_comb_R n (j + 1) + p256_comb_T n j 2 + p256_comb_T n j 3`;;

let p256_comb_blk = new_definition
 `p256_comb_blk n j q =
    isum (j..7) (\t.
                 &2 pow (t - j) * p256_hmb_sbit (p256_comb_b n) (8 * q + t))`;;

(* Block forms. *)

let P256_COMB_BVAL_ADD = prove
 (`!c d. p256_comb_bval c + p256_comb_bval d = p256_comb_bval (\q. c q + d q)`,
  REWRITE_TAC[p256_comb_bval; GSYM ISUM_ADD_NUMSEG; INT_ADD_LDISTRIB]);;

let P256_COMB_BVAL_SUB = prove
 (`!c d. p256_comb_bval c - p256_comb_bval d = p256_comb_bval (\q. c q - d q)`,
  REWRITE_TAC[p256_comb_bval; GSYM ISUM_SUB_NUMSEG; INT_SUB_LDISTRIB]);;

let P256_COMB_BVAL_NEG = prove
 (`!c. --(p256_comb_bval c) = p256_comb_bval (\q. --(c q))`,
  REWRITE_TAC[p256_comb_bval; GSYM ISUM_NEG; INT_MUL_RNEG]);;

let P256_COMB_T_BLOCK = prove
 (`!n j s. s < 4
           ==> p256_comb_T n j s =
               p256_comb_bval
                (\q. if q DIV 8 = s
                     then p256_hmb_sbit (p256_comb_b n) (8 * q + j)
                     else &0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `s < 4 <=> s = 0 \/ s = 1 \/ s = 2 \/ s = 3`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  REWRITE_TAC[p256_comb_T; p256_comb_bval] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  REWRITE_TAC[INT_MUL_RZERO; INT_ADD_LID; INT_ADD_RID] THEN
  CONV_TAC INT_RING);;

let P256_COMB_C_BLOCK = prove
 (`!n j. p256_comb_C n j =
         p256_comb_bval (\q. p256_hmb_sbit (p256_comb_b n) (8 * q + j))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p256_comb_C; p256_comb_T; p256_comb_bval] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_ISUM_CONV) THEN
  REWRITE_TAC[ADD_ASSOC] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[ADD_CLAUSES] THEN
  CONV_TAC INT_RING);;

let P256_COMB_R_BLOCK = prove
 (`!n j. p256_comb_R n j = p256_comb_bval (p256_comb_blk n j)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p256_comb_R; P256_COMB_C_BLOCK; p256_comb_bval;
              p256_comb_blk] THEN
  REWRITE_TAC[GSYM ISUM_LMUL] THEN
  GEN_REWRITE_TAC LAND_CONV [ISUM_SWAP_NUMSEG] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  REWRITE_TAC[INT_MUL_AC]);;

let P256_COMB_R_8 = prove
 (`!n. p256_comb_R n 8 = &0`,
  GEN_TAC THEN REWRITE_TAC[p256_comb_R] THEN
  MATCH_MP_TAC ISUM_TRIV_NUMSEG THEN ARITH_TAC);;

let P256_COMB_R_STEP = prove
 (`!n j. j <= 7
         ==> p256_comb_R n j = p256_comb_C n j + &2 * p256_comb_R n (j + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_comb_R] THEN
  ASM_SIMP_TAC[ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_LID; GSYM ISUM_LMUL] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC ISUM_EQ_NUMSEG THEN
  X_GEN_TAC `t:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `t - j = (t - (j + 1)) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[INT_POW_ADD] THEN INT_ARITH_TAC]);;

let P256_COMB_UV_SUM = prove
 (`!n j. j <= 7 ==> p256_comb_U n j + p256_comb_V n j = p256_comb_R n j`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P256_COMB_R_STEP] THEN
  REWRITE_TAC[p256_comb_U; p256_comb_V; p256_comb_C] THEN INT_ARITH_TAC);;

(* ========================================================================= *)
(* R n 0 is the odd recoded scalar K = p256_comb_kodd n.                     *)
(* ========================================================================= *)

let P256_COMB_ISUM_REINDEX8 = prove
 (`!f k. isum (0..8 * k + 7) f =
         isum (0..k) (\q. isum (0..7) (\t. f (8 * q + t)))`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[ISUM_SING_NUMSEG; MULT_CLAUSES; ADD_CLAUSES; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[ISUM_CLAUSES_NUMSEG; LE_0] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `8 * SUC k + 7 = (8 * k + 7) + 8`] THEN
  SIMP_TAC[ISUM_ADD_SPLIT; LE_0] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `(8 * k + 7) + 1 = 0 + 8 * SUC k`;
              ARITH_RULE `(8 * k + 7) + 8 = 7 + 8 * SUC k`] THEN
  REWRITE_TAC[ISUM_OFFSET] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ADD_SYM]);;

let P256_COMB_KODD_PROPS = prove
 (`!n. ODD(p256_comb_kodd n) /\ 1 <= p256_comb_kodd n /\
       p256_comb_kodd n <= n_256`,
  GEN_TAC THEN REWRITE_TAC[p256_comb_kodd] THEN
  SUBGOAL_THEN `n MOD n_256 < n_256` MP_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ; n_256] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ODD n_256` MP_TAC THENL
   [REWRITE_TAC[n_256] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SPEC_TAC(`n MOD n_256`,`k:num`) THEN SPEC_TAC(`n_256`,`N:num`) THEN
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

let P256_COMB_R_0 = prove
 (`!n. p256_comb_R n 0 = &(p256_comb_kodd n)`,
  GEN_TAC THEN
  REWRITE_TAC[P256_COMB_R_BLOCK; p256_comb_bval; p256_comb_blk] THEN
  REWRITE_TAC[SUB_0; GSYM ISUM_LMUL] THEN
  SUBGOAL_THEN
   `isum (0..31) (\q. isum (0..7) (\t. &2 pow (8 * q) *
       &2 pow t * p256_hmb_sbit (p256_comb_b n) (8 * q + t))) =
    isum (0..255) (\p. p256_hmb_sbit (p256_comb_b n) p * &2 pow p)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    REWRITE_TAC[ARITH_RULE `255 = 8 * 31 + 7`; P256_COMB_ISUM_REINDEX8] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[INT_POW_ADD] THEN REWRITE_TAC[INT_MUL_AC];
    ALL_TAC] THEN
  REWRITE_TAC[P256_HMB_SBIT_SUM] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[p256_comb_b] THEN
  MP_TAC(SPEC `n:num` P256_COMB_KODD_PROPS) THEN
  SPEC_TAC(`p256_comb_kodd n`,`K:num`) THEN GEN_TAC THEN
  REWRITE_TAC[ODD_EXISTS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`) STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[ARITH_RULE `SUC(2 * m) DIV 2 = m`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[n_256]) THEN
  SUBGOAL_THEN `(m + 2 EXP 255) MOD 2 EXP 256 = m + 2 EXP 255` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; ADD1] THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* ========================================================================= *)
(* Bounds and oddness of the block digits of R.                              *)
(* ========================================================================= *)

let P256_COMB_ODD_NZ = prove
 (`!x y:int. (x = &1 \/ x = -- &1) ==> ~(x + &2 * y = &0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(INT_ARITH `y:int = &0 \/ &1 <= y \/ y <= -- &1`) THEN INT_ARITH_TAC);;

let P256_COMB_BLK_BOUND = prove
 (`!n j q. j <= 7 ==> abs(p256_comb_blk n j q) <= &2 pow (8 - j) - &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_comb_blk] THEN
  MP_TAC(ISPECL [`j:num`;
    `\t. &2 pow (t - j) * p256_hmb_sbit (p256_comb_b n) (8 * q + t)`;
    `0`; `7 - j`] ISUM_OFFSET) THEN
  ASM_SIMP_TAC[ADD_CLAUSES; ARITH_RULE `j <= 7 ==> 7 - j + j = 7`] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD_SUB] THEN
  ASM_SIMP_TAC[ARITH_RULE `j <= 7 ==> 8 - j = (7 - j) + 1`] THEN
  MATCH_MP_TAC P256_HMB_ISUM_POW2_BOUND THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[INT_ABS_MUL; INT_ABS_POW; INT_ABS_NUM] THEN
  MP_TAC(SPECL [`p256_comb_b n`; `8 * q + p + j`] P256_HMB_SBIT_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let P256_COMB_BLK_NZ = prove
 (`!n j q. j <= 7 ==> ~(p256_comb_blk n j q = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[p256_comb_blk; ISUM_CLAUSES_LEFT] THEN
  REWRITE_TAC[SUB_REFL; INT_POW; INT_MUL_LID] THEN
  SUBGOAL_THEN
   `isum (j + 1..7)
      (\t. &2 pow (t - j) * p256_hmb_sbit (p256_comb_b n) (8 * q + t)) =
    &2 * isum (j + 1..7)
      (\t. &2 pow (t - (j + 1)) * p256_hmb_sbit (p256_comb_b n) (8 * q + t))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM ISUM_LMUL] THEN MATCH_MP_TAC ISUM_EQ_NUMSEG THEN
    X_GEN_TAC `t:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `t - j = (t - (j + 1)) + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[INT_POW_ADD] THEN INT_ARITH_TAC];
    MATCH_MP_TAC P256_COMB_ODD_NZ THEN REWRITE_TAC[P256_HMB_SBIT_CASES]]);;

(* ========================================================================= *)
(* The no-exception facts: the scalars whose nonvanishing mod n_256 the      *)
(* column, begin and last additions need.                                    *)
(* ========================================================================= *)

let P256_COMB_SBIT_ABS = prove
 (`!u p. abs(p256_hmb_sbit u p) = &1`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `p:num`] P256_HMB_SBIT_CASES) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN INT_ARITH_TAC);;

let P256_COMB_SBIT_NZ = prove
 (`!u p. ~(p256_hmb_sbit u p = &0)`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`u:num`; `p:num`] P256_HMB_SBIT_CASES) THEN
  INT_ARITH_TAC);;

let P256_COMB_BLK_BOUND7 = prove
 (`!n j q. 1 <= j /\ j <= 7 ==> abs(p256_comb_blk n j q) <= &127`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `j:num`; `q:num`] P256_COMB_BLK_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`8 - j`; `7`; `&2:int`] INT_POW_MONO) THEN
  ANTS_TAC THENL
  [ASM_ARITH_TAC; CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* The digits of these block sums: bound each sbit and blk term, split the   *)
(* table selections and finish by linear arithmetic.                         *)

let P256_COMB_DIGIT_TAC =
  let is_sb t = match t with
      Comb(Comb(Const("p256_hmb_sbit",_),_),_) -> true | _ -> false
  and is_blk t = match t with
      Comb(Comb(Comb(Const("p256_comb_blk",_),_),_),_) -> true | _ -> false in
  X_GEN_TAC `q:num` THEN DISCH_TAC THEN
  W(fun (_,w) ->
    MAP_EVERY (fun t ->
               MP_TAC(SPECL [rand(rator t); rand t] P256_COMB_SBIT_ABS))
      (find_terms is_sb w)) THEN
  W(fun (_,w) ->
    MAP_EVERY (fun t ->
       let n = rand(rator(rator t)) and j = rand(rator t) and q = rand t in
       MP_TAC(SPECL [n; j; q] P256_COMB_BLK_BOUND7))
      (find_terms is_blk w)) THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;;

let P256_COMB_NONDEG_PREP_TAC =
  SIMP_TAC[P256_COMB_T_BLOCK; P256_COMB_R_BLOCK; ARITH] THEN
  REWRITE_TAC[P256_COMB_BVAL_ADD; P256_COMB_BVAL_SUB] THEN
  MATCH_MP_TAC P256_COMB_BLOCK_NZ;;

let P256_COMB_NONDEG_Q0_TAC q0 =
  EXISTS_TAC q0 THEN BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[INT_SUB_RZERO; INT_ADD_RID; INT_ADD_LID; INT_SUB_LZERO;
              INT_NEG_EQ_0; INT_NEG_0] THEN
  CONJ_TAC THENL [P256_COMB_DIGIT_TAC; ALL_TAC];;

let P256_COMB_NONDEG_T01 = prove
 (`!n j. ~((p256_comb_T n j 0 - p256_comb_T n j 1 == &0) (mod &n_256)) /\
         ~((p256_comb_T n j 0 + p256_comb_T n j 1 == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN P256_COMB_NONDEG_PREP_TAC THEN
  P256_COMB_NONDEG_Q0_TAC `0` THEN REWRITE_TAC[P256_COMB_SBIT_NZ]);;

let P256_COMB_NONDEG_T23 = prove
 (`!n j. ~((p256_comb_T n j 2 - p256_comb_T n j 3 == &0) (mod &n_256)) /\
         ~((p256_comb_T n j 2 + p256_comb_T n j 3 == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN P256_COMB_NONDEG_PREP_TAC THEN
  P256_COMB_NONDEG_Q0_TAC `16` THEN REWRITE_TAC[P256_COMB_SBIT_NZ]);;

let P256_COMB_NONDEG_UV = prove
 (`!n j. ~((p256_comb_T n j 0 + p256_comb_T n j 1 - p256_comb_T n j 2 -
            p256_comb_T n j 3 == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN P256_COMB_NONDEG_PREP_TAC THEN
  P256_COMB_NONDEG_Q0_TAC `0` THEN REWRITE_TAC[P256_COMB_SBIT_NZ]);;

let P256_COMB_NONDEG_R = prove
 (`!n j. 1 <= j /\ j <= 7 ==> ~((p256_comb_R n j == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN P256_COMB_NONDEG_PREP_TAC THEN
  P256_COMB_NONDEG_Q0_TAC `0` THEN ASM_SIMP_TAC[P256_COMB_BLK_NZ]);;

let P256_COMB_NONDEG_RT = prove
 (`!n j. j <= 6
         ==> ~((p256_comb_R n (j + 1) + (p256_comb_T n j 0 + p256_comb_T n j 1)
                == &0) (mod &n_256)) /\
             ~((p256_comb_R n (j + 1) - (p256_comb_T n j 0 + p256_comb_T n j 1)
                == &0) (mod &n_256)) /\
             ~((p256_comb_R n (j + 1) + (p256_comb_T n j 2 + p256_comb_T n j 3)
                == &0) (mod &n_256)) /\
             ~((p256_comb_R n (j + 1) - (p256_comb_T n j 2 + p256_comb_T n j 3)
                == &0) (mod &n_256))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= j + 1 /\ j + 1 <= 7` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN P256_COMB_NONDEG_PREP_TAC THENL
   [P256_COMB_NONDEG_Q0_TAC `16`; P256_COMB_NONDEG_Q0_TAC `16`;
    P256_COMB_NONDEG_Q0_TAC `0`; P256_COMB_NONDEG_Q0_TAC `0`] THEN
  ASM_SIMP_TAC[P256_COMB_BLK_NZ]);;

(* ========================================================================= *)
(* The lookups: entry idx n j s of table s, complemented iff neg n j s,      *)
(* encodes T n j s G for j = 7 and -T n j s G for j < 7.                     *)
(* ========================================================================= *)

let P256_COMB_BITS7 = prove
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

let P256_COMB_TENT_IDX = prove
 (`!n j s. p256_comb_tent s (p256_comb_idx n j s) =
           if p256_comb_top n j s then p256_comb_T n j s
           else --(p256_comb_T n j s)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `\u. (p256_comb_b n DIV 2 EXP (64 * s + 8 * u + j)) MOD 2`
    P256_COMB_BITS7) THEN
  BETA_TAC THEN REWRITE_TAC[MOD_LT_EQ; ARITH_EQ; GSYM p256_comb_win] THEN
  DISCH_TAC THEN
  REWRITE_TAC[p256_comb_tent; p256_comb_T; p256_comb_idx] THEN
  REWRITE_TAC[ARITH_RULE `7 = SUC 6`; ISUM_CLAUSES_NUMSEG; LE_0] THEN
  BETA_TAC THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  ASM_CASES_TAC `p256_comb_top n j s` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `p256_hmb_sbit (p256_comb_b n) (64 * s + 56 + j) = &1`
    SUBST1_TAC THENL
     [UNDISCH_TAC `p256_comb_top n j s` THEN
      REWRITE_TAC[p256_comb_top; p256_hmb_sbit; ODD_MOD] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC(INT_ARITH `a:int = b ==> c + a = b + &1 * c`) THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    REWRITE_TAC[p256_hmb_sbit] THEN
    ASM_SIMP_TAC[ARITH_RULE `u <= 6 ==> u < 7`];
    SUBGOAL_THEN `p256_hmb_sbit (p256_comb_b n) (64 * s + 56 + j) = -- &1`
    SUBST1_TAC THENL
     [UNDISCH_TAC `~p256_comb_top n j s` THEN
      REWRITE_TAC[p256_comb_top; p256_hmb_sbit; NOT_ODD; EVEN_MOD] THEN
      DISCH_THEN SUBST1_TAC THEN CONV_TAC INT_REDUCE_CONV;
      ALL_TAC] THEN
    MATCH_MP_TAC(INT_ARITH `a:int = --b ==> c + a = --(b + -- &1 * c)`) THEN
    REWRITE_TAC[GSYM ISUM_NEG] THEN
    MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `u:num` THEN STRIP_TAC THEN
    REWRITE_TAC[p256_hmb_sbit] THEN
    ASM_SIMP_TAC[ARITH_RULE `u <= 6 ==> u < 7`] THEN
    REWRITE_TAC[MOD_2_CASES] THEN COND_CASES_TAC THEN
    CONV_TAC NUM_REDUCE_CONV THEN INT_ARITH_TAC]);;

(* The bitwise complement 2^256 - 1 - v of the y part encodes the negated    *)
(* point, since p256_comb_h2 == 2^256 - 1 (mod p_256).                       *)

let P256_COMB_ENC_COMPL = prove
 (`!P hx v. p256_comb_enc P (&hx,&v) /\ v < 2 EXP 256
            ==> p256_comb_enc (group_inv p256_group P)
                              (&hx,&(2 EXP 256 - 1 - v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_comb_enc] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `X:int` (X_CHOOSE_THEN `Y:int` STRIP_ASSUME_TAC))
   ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`X:int`; `--Y rem &p_256`] THEN
  ASM_SIMP_TAC[GROUP_INV] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN
    REWRITE_TAC[P256_GROUP; weierstrass_neg; INTEGER_MOD_RING_CLAUSES];
    ALL_TAC] THEN
  SUBGOAL_THEN `&(2 EXP 256 - 1 - v):int = &2 pow 256 - &1 - &v`
  SUBST1_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `x + &v + &1 = y ==> x = y - &1 - &v:int`) THEN
    REWRITE_TAC[INT_OF_NUM_ADD; INT_OF_NUM_POW; INT_OF_NUM_EQ] THEN
    UNDISCH_TAC `v < 2 EXP 256` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INT_CONG_LREM] THEN
  MP_TAC P256_COMB_H2_CONG THEN
  UNDISCH_TAC
   `(Y == &2 * p256_comb_dec(&v) - p256_comb_dec(&p256_comb_h2))
    (mod &p_256)` THEN
  REWRITE_TAC[p256_comb_dec] THEN
  SPEC_TAC(`&(inverse_mod p_256 (2 EXP 256)):int`,`k:int`) THEN
  SPEC_TAC(`&p256_comb_h2:int`,`h:int`) THEN
  CONV_TAC INTEGER_RULE);;

let P256_COMB_LOOKUP = prove
 (`!n j s.
     s < 4
     ==> p256_comb_enc
          (group_zpow p256_group G_256
            (if j < 7 then --(p256_comb_T n j s) else p256_comb_T n j s))
          (&(p256_comb_ent_x n j s),&(p256_comb_ent_v n j s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s:num`; `p256_comb_idx n j s`] P256_COMB_TAB_ENC) THEN
  ASM_REWRITE_TAC[P256_COMB_IDX_BOUND; P256_COMB_TENT_IDX] THEN
  MP_TAC(SPEC `128 * s + p256_comb_idx n j s` P256_COMB_TAB_EL_REDUCED) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`n:num`; `j:num`; `s:num`] P256_COMB_IDX_BOUND) THEN
    UNDISCH_TAC `s < 4` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p256_comb_ent_x; p256_comb_ent_v; p256_comb_neg] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SPEC_TAC(`EL (128 * s + p256_comb_idx n j s) p256_comb_tab`,`e:num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`hx:num`; `v:num`] THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN
  SUBGOAL_THEN `v < 2 EXP 256` ASSUME_TAC THENL
   [UNDISCH_TAC `v < p_256` THEN REWRITE_TAC[p_256] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `j < 7` THEN ASM_CASES_TAC `p256_comb_top n j s` THEN
  ASM_REWRITE_TAC[] THEN
  TRY(DISCH_THEN(fun th ->
    MP_TAC(MATCH_MP P256_COMB_ENC_COMPL
           (CONJ th (ASSUME `v < 2 EXP 256`)))) THEN
    REWRITE_TAC[GSYM P256_HMB_ZPOW_NEG; INT_NEG_NEG] THEN NO_TAC) THEN
  REWRITE_TAC[]);;

(* ========================================================================= *)
(* The composition over the 8 columns and the final result.                  *)
(* ========================================================================= *)

let P256_COMB_TUPLE3 = prove
 (`!t:int#int#int. ?a b c. t = (a,b,c)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P256_COMB_TUPLE5 = prove
 (`!t:int#int#int#int#int. ?a b c d e. t = (a,b,c,d,e)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[]);;

let P256_COMB_NOT_CONG_FROM = prove
 (`!x y e. ~((e == &0) (mod &n_256)) /\ (x - y = e \/ y - x = e)
           ==> ~((x == y) (mod &n_256))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (DISJ_CASES_THEN (SUBST1_TAC o SYM))) THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN CONV_TAC INTEGER_RULE);;

let P256_COMB_UV_FACTS = prove
 (`!n j. j <= 6
         ==> p256_comb_U n (j + 1) + p256_comb_V n (j + 1) =
             p256_comb_R n (j + 1) /\
             p256_comb_U n (j + 1) - p256_comb_V n (j + 1) =
             p256_comb_T n (j + 1) 0 + p256_comb_T n (j + 1) 1 -
             p256_comb_T n (j + 1) 2 - p256_comb_T n (j + 1) 3 /\
             p256_comb_U n j =
             p256_comb_R n (j + 1) + p256_comb_T n j 0 + p256_comb_T n j 1 /\
             p256_comb_V n j =
             p256_comb_R n (j + 1) + p256_comb_T n j 2 + p256_comb_T n j 3`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC P256_COMB_UV_SUM THEN ASM_ARITH_TAC;
    REWRITE_TAC[p256_comb_U; p256_comb_V] THEN INT_ARITH_TAC;
    REWRITE_TAC[p256_comb_U];
    REWRITE_TAC[p256_comb_V]]);;

(* For a goal ~((x == y) (mod &n_256)): find an assumption ~((e == &0) ...)
   with x - y = e or y - x = e, given the facts P256_COMB_UV_FACTS at j. *)

let P256_COMB_NOT_CONG_TAC =
  let is_nz c =
    is_neg c &&
    (try fst(dest_const(repeat rator (dest_neg c))) = "==" &&
         rand(rator(dest_neg c)) = `&0:int`
     with Failure _ -> false) in
  MATCH_MP_TAC P256_COMB_NOT_CONG_FROM THEN
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_nz c then
      let e = rand(rator(rator(dest_neg c))) in
      EXISTS_TAC e THEN CONJ_TAC THENL
       [ACCEPT_TAC th;
        MP_TAC(MP (SPECL [`n:num`; `j:num`] P256_COMB_UV_FACTS) (ASSUME
            `j <= 6`)) THEN
        INT_ARITH_TAC]
    else NO_TAC);;

(* One column j <= 6: from the state for -U_(j+1), -V_(j+1) to the state for *)
(* -U_j, -V_j.                                                               *)

let P256_COMB_COLUMN_STEP = prove
 (`!n j xU yU xV yV W oxU oyU oxV oyV oW.
     j <= 6 /\
     p256_comb_jac (group_zpow p256_group G_256 (--(p256_comb_U n (j + 1))))
                   (xU,yU,W) /\
     p256_comb_jac (group_zpow p256_group G_256 (--(p256_comb_V n (j + 1))))
                   (xV,yV,W) /\
     p256_comb_column xU yU xV yV W
        (&(p256_comb_ent_x n j 0)) (&(p256_comb_ent_v n j 0))
        (&(p256_comb_ent_x n j 1)) (&(p256_comb_ent_v n j 1))
        (&(p256_comb_ent_x n j 2)) (&(p256_comb_ent_v n j 2))
        (&(p256_comb_ent_x n j 3)) (&(p256_comb_ent_v n j 3)) =
     (oxU,oyU,oxV,oyV,oW)
     ==> p256_comb_jac (group_zpow p256_group G_256 (--(p256_comb_U n j)))
                       (oxU,oyU,oW) /\
         p256_comb_jac (group_zpow p256_group G_256 (--(p256_comb_V n j)))
                       (oxV,oyV,oW)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `j < 7 /\ 1 <= j + 1 /\ j + 1 <= 7` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun s -> MP_TAC(SPECL [`n:num`; `j:num`; s] P256_COMB_LOOKUP))
   [`0`; `1`; `2`; `3`] THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  STRIP_ASSUME_TAC(SPECL [`n:num`; `j:num`] P256_COMB_NONDEG_T01) THEN
  STRIP_ASSUME_TAC(SPECL [`n:num`; `j:num`] P256_COMB_NONDEG_T23) THEN
  ASSUME_TAC(SPECL [`n:num`; `j + 1`] P256_COMB_NONDEG_UV) THEN
  MP_TAC(SPECL [`n:num`; `j + 1`] P256_COMB_NONDEG_R) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `j:num`] P256_COMB_NONDEG_RT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow p256_group G_256 (--(p256_comb_U n (j + 1)))`;
    `group_zpow p256_group G_256 (--(p256_comb_V n (j + 1)))`;
    `group_zpow p256_group G_256 (--(p256_comb_T n j 0))`;
    `group_zpow p256_group G_256 (--(p256_comb_T n j 1))`;
    `group_zpow p256_group G_256 (--(p256_comb_T n j 2))`;
    `group_zpow p256_group G_256 (--(p256_comb_T n j 3))`;
    `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
    `&(p256_comb_ent_x n j 0):int`; `&(p256_comb_ent_v n j 0):int`;
    `&(p256_comb_ent_x n j 1):int`; `&(p256_comb_ent_v n j 1):int`;
    `&(p256_comb_ent_x n j 2):int`; `&(p256_comb_ent_v n j 2):int`;
    `&(p256_comb_ent_x n j 3):int`; `&(p256_comb_ent_v n j 3):int`;
    `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
   P256_COMB_COLUMN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM P256_HMB_ZPOW_NEG; P256_HMB_ZPOW_ADD; P256_HMB_ZPOW_EQ;
                INT_NEG_NEG] THEN
    REPEAT CONJ_TAC THEN P256_COMB_NOT_CONG_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[P256_HMB_ZPOW_ADD] THEN
  MATCH_MP_TAC(TAUT `(a <=> c) /\ (b <=> d) ==> a /\ b ==> c /\ d`) THEN
  CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(MP (SPECL [`n:num`; `j:num`] P256_COMB_UV_FACTS) (ASSUME
      `j <= 6`)) THEN INT_ARITH_TAC);;

let P256_COMB_ST_STEP = prove
 (`!n i xU yU xV yV W.
     p256_comb_st n i = (xU,yU,xV,yV,W)
     ==> p256_comb_st n (SUC i) =
         p256_comb_column xU yU xV yV W
           (&(p256_comb_ent_x n (6 - i) 0)) (&(p256_comb_ent_v n (6 - i) 0))
           (&(p256_comb_ent_x n (6 - i) 1)) (&(p256_comb_ent_v n (6 - i) 1))
           (&(p256_comb_ent_x n (6 - i) 2)) (&(p256_comb_ent_v n (6 - i) 2))
           (&(p256_comb_ent_x n (6 - i) 3)) (&(p256_comb_ent_v n (6 - i) 3))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[p256_comb_st] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REFL_TAC);;

(* Column 7: the state for -U_7 = -(T_0 + T_1), -V_7 = -(T_2 + T_3).         *)

let P256_COMB_ST_0 = prove
 (`!n. ?xU yU xV yV W.
        p256_comb_st n 0 = (xU,yU,xV,yV,W) /\
        p256_comb_jac (group_zpow p256_group G_256 (--(p256_comb_U n 7)))
                      (xU,yU,W) /\
        p256_comb_jac (group_zpow p256_group G_256 (--(p256_comb_V n 7)))
                      (xV,yV,W)`,
  GEN_TAC THEN
  MP_TAC(ISPEC
   `p256_comb_begin
      (&(p256_comb_ent_x n 7 0)) (&(p256_comb_ent_v n 7 0))
      (&(p256_comb_ent_x n 7 1)) (&(p256_comb_ent_v n 7 1))
      (&(p256_comb_ent_x n 7 2)) (&(p256_comb_ent_v n 7 2))
      (&(p256_comb_ent_x n 7 3)) (&(p256_comb_ent_v n 7 3))`
   P256_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[p256_comb_st]; ALL_TAC] THEN
  MAP_EVERY (fun s -> MP_TAC(SPECL [`n:num`; `7`; s] P256_COMB_LOOKUP))
   [`0`; `1`; `2`; `3`] THEN
  REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC THEN
  MP_TAC(ISPECL
   [`group_zpow p256_group G_256 (p256_comb_T n 7 0)`;
    `group_zpow p256_group G_256 (p256_comb_T n 7 1)`;
    `group_zpow p256_group G_256 (p256_comb_T n 7 2)`;
    `group_zpow p256_group G_256 (p256_comb_T n 7 3)`;
    `&(p256_comb_ent_x n 7 0):int`; `&(p256_comb_ent_v n 7 0):int`;
    `&(p256_comb_ent_x n 7 1):int`; `&(p256_comb_ent_v n 7 1):int`;
    `&(p256_comb_ent_x n 7 2):int`; `&(p256_comb_ent_v n 7 2):int`;
    `&(p256_comb_ent_x n 7 3):int`; `&(p256_comb_ent_v n 7 3):int`;
    `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
   P256_COMB_BEGIN) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[GSYM P256_HMB_ZPOW_NEG; P256_HMB_ZPOW_EQ] THEN
    REPEAT CONJ_TAC THEN
    MATCH_MP_TAC P256_COMB_NOT_CONG_FROM THENL
     [EXISTS_TAC `p256_comb_T n 7 0 - p256_comb_T n 7 1`;
      EXISTS_TAC `p256_comb_T n 7 0 + p256_comb_T n 7 1`;
      EXISTS_TAC `p256_comb_T n 7 2 - p256_comb_T n 7 3`;
      EXISTS_TAC `p256_comb_T n 7 2 + p256_comb_T n 7 3`] THEN
    REWRITE_TAC[P256_COMB_NONDEG_T01; P256_COMB_NONDEG_T23] THEN
    INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM P256_HMB_ZPOW_NEG; P256_HMB_ZPOW_ADD] THEN
  REWRITE_TAC[p256_comb_U; p256_comb_V; ARITH; P256_COMB_R_8; INT_ADD_LID]);;

(* The loop invariant: after column 7 - i the state is for -U_(7-i) and      *)
(* -V_(7-i).                                                                 *)

let P256_COMB_ST_INV = prove
 (`!n i. i <= 7
         ==> ?xU yU xV yV W.
               p256_comb_st n i = (xU,yU,xV,yV,W) /\
               p256_comb_jac
                (group_zpow p256_group G_256 (--(p256_comb_U n (7 - i))))
                (xU,yU,W) /\
               p256_comb_jac
                (group_zpow p256_group G_256 (--(p256_comb_V n (7 - i))))
                (xV,yV,W)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[SUB_0; P256_COMB_ST_0]; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `7 - i = (6 - i) + 1 /\ 7 - SUC i = 6 - i`
   (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC
   `p256_comb_column xU yU xV yV W
      (&(p256_comb_ent_x n (6 - i) 0)) (&(p256_comb_ent_v n (6 - i) 0))
      (&(p256_comb_ent_x n (6 - i) 1)) (&(p256_comb_ent_v n (6 - i) 1))
      (&(p256_comb_ent_x n (6 - i) 2)) (&(p256_comb_ent_v n (6 - i) 2))
      (&(p256_comb_ent_x n (6 - i) 3)) (&(p256_comb_ent_v n (6 - i) 3))`
   P256_COMB_TUPLE5) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL
     [`n:num`; `i:num`; `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`]
     P256_COMB_ST_STEP) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL
     [`n:num`; `6 - i`; `xU:int`; `yU:int`; `xV:int`; `yV:int`; `W:int`;
      `oxU:int`; `oyU:int`; `oxV:int`; `oyV:int`; `oW:int`]
     P256_COMB_COLUMN_STEP) THEN
    ASM_REWRITE_TAC[ARITH_RULE `6 - i <= 6`]]);;

(* The scalar of the result. *)

let P256_COMB_KODD_CONG = prove
 (`!n. (&n == (if p256_comb_flip n then --(&(p256_comb_kodd n))
              else &(p256_comb_kodd n))) (mod &n_256)`,
  GEN_TAC THEN REWRITE_TAC[p256_comb_flip; p256_comb_kodd] THEN
  SUBGOAL_THEN `n MOD n_256 <= n_256` ASSUME_TAC THENL
   [MATCH_MP_TAC LT_IMP_LE THEN REWRITE_TAC[MOD_LT_EQ; n_256] THEN ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
  MP_TAC(SPECL [`&n:int`; `&n_256:int`] INT_REM_MOD_SELF) THEN
  CONV_TAC INTEGER_RULE);;

(* The optional negation of the y coordinate, from num to int. *)

let P256_COMB_OPTNEG_NUM = prove
 (`!y. y < p_256
       ==> &(if ~(y = 0) then p_256 - y else y):int =
           if &y = &0 then &0 else &p_256 - &y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN
  ASM_CASES_TAC `y = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem: the final state, the final addition of the code and the *)
(* optional negation of Y give the Montgomery-Jacobian triple of n G.        *)
(* ------------------------------------------------------------------------- *)

let represents_p256 = new_definition
 `represents_p256 P (x,y,z) <=>
        x < p_256 /\ y < p_256 /\ z < p_256 /\
        weierstrass_of_jacobian (integer_mod_ring p_256)
         (tripled (montgomery_decode (256,p_256)) (x,y,z)) = P`;;

let P256_COMB_RESULT_LAST = prove
 (`!n xU yU xV yV W XX YY ZZ.
     p256_comb_st n 7 = (&xU,&yU,&xV,&yV,&W) /\
     p256_comb_last (&xU) (&yU) (&xV) (&yV) (&W) = (&XX,&YY,&ZZ) /\
     XX < p_256 /\ YY < p_256 /\ ZZ < p_256
     ==> represents_p256 (group_pow p256_group G_256 n)
          (XX,(if p256_comb_flip n /\ ~(YY = 0) then p_256 - YY else YY),ZZ)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `p256_comb_jac (group_zpow p256_group G_256 (--(p256_comb_U n 0)))
                  (&xU,&yU,&W) /\
    p256_comb_jac (group_zpow p256_group G_256 (--(p256_comb_V n 0)))
                  (&xV,&yV,&W)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `7`] P256_COMB_ST_INV) THEN
    ASM_REWRITE_TAC[LE_REFL; SUB_REFL; PAIR_EQ] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`group_zpow p256_group G_256 (--(p256_comb_U n 0))`;
    `group_zpow p256_group G_256 (--(p256_comb_V n 0))`;
    `&xU:int`; `&yU:int`; `&xV:int`; `&yV:int`; `&W:int`;
    `&XX:int`; `&YY:int`; `&ZZ:int`] P256_COMB_LAST) THEN
  ASM_REWRITE_TAC[P256_HMB_ZPOW_EQ] THEN ANTS_TAC THENL
   [MATCH_MP_TAC P256_COMB_NOT_CONG_FROM THEN
    EXISTS_TAC `p256_comb_T n 0 0 + p256_comb_T n 0 1 -
                p256_comb_T n 0 2 - p256_comb_T n 0 3` THEN
    REWRITE_TAC[P256_COMB_NONDEG_UV] THEN
    REWRITE_TAC[p256_comb_U; p256_comb_V] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[P256_HMB_ZPOW_ADD; GSYM P256_HMB_ZPOW_NEG] THEN
  REWRITE_TAC[INT_ARITH `--(--a + --b):int = a + b`] THEN
  SIMP_TAC[P256_COMB_UV_SUM; LE_0; P256_COMB_R_0] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow p256_group G_256 n =
    if p256_comb_flip n
    then group_inv p256_group
          (group_zpow p256_group G_256 (&(p256_comb_kodd n)))
    else group_zpow p256_group G_256 (&(p256_comb_kodd n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM GROUP_NPOW; GSYM P256_HMB_ZPOW_NEG] THEN
    MP_TAC(SPEC `n:num` P256_COMB_KODD_CONG) THEN
    COND_CASES_TAC THEN REWRITE_TAC[P256_HMB_ZPOW_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[represents_p256; tripled; montgomery_decode] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_MUL; GSYM p256_comb_dec] THEN
  ASM_CASES_TAC `p256_comb_flip n` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(YY = 0)` THEN REWRITE_TAC[p_256] THEN ARITH_TAC;
    ASM_SIMP_TAC[P256_COMB_OPTNEG_NUM] THEN
    ASM_REWRITE_TAC[P256_COMB_DEC_NEG; P256_COMB_NEG_WEIER]]);;

(* ------------------------------------------------------------------------- *)
(* Restore the standard priorities (in particular & as real), as the files   *)
(* that need this one expect.                                                *)
(* ------------------------------------------------------------------------- *)

prioritize_int();;
prioritize_real();;
prioritize_num();;
