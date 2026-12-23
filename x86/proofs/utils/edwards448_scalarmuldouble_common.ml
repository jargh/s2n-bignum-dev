(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared part of the proofs of the x86 double scalar multiplications       *)
(* edwards448_scalarmuldouble_VARIABLE_TIME[_alt] (n * P + m * B, B the     *)
(* RFC 8032 basepoint, interleaved wNAF of widths 5 and 8 over 449 digit     *)
(* positions). It builds on the proof support of the x86 fixed-base          *)
(* edwards448 scalar multiplications (utils/edwards448_scalarmulbase_common: *)
(* the point representations, the point lemmas of the doubling and the      *)
(* mixed addition, the tactics for the calls of the local field operations  *)
(* and the inlined library additions, subtractions and negations) and on    *)
(* the generic wNAF material of the P-384 double scalar multiplications     *)
(* (common/p384_scalarmuldouble.ml, utils/p384_scalarmuldouble_common.ml).  *)
(*                                                                           *)
(* This file has:                                                            *)
(*                                                                           *)
(*  - the representations of the table entries of P and the point lemmas    *)
(*    of the extended addition, the selections and the steps of the table   *)
(*    computation and of the main loop;                                     *)
(*  - the wNAF digits for 449 positions and the proof of the recoding;      *)
(*  - the static table of the odd multiples of B;                           *)
(*  - the statements of the local routines and the tactics proving them;    *)
(*  - the tactics for the main code and its memory safety.                  *)
(*                                                                           *)
(* All names are edwards448_dm_* / EDWARDS448_DM_* (except wnaf_top448).     *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "x86/proofs/utils/edwards448_scalarmulbase_common.ml";;
needs "x86/proofs/utils/p384_scalarmuldouble_common.ml";;

(* ------------------------------------------------------------------------- *)
(* An entry (X,Y,Z,K) of the table of P: extended coordinates with           *)
(* K = T * d_448 in place of T.                                              *)
(* ------------------------------------------------------------------------- *)

let edwards448_dm_pentry = define
 `edwards448_dm_pentry P (X,Y,Z,K) <=>
    ?W. edwards448_exprojective P (X,Y,Z,W) /\ K = (W * d_448) MOD p_448`;;

let EDWARDS448_DM_PENTRY_BOUND = prove
 (`!P X Y Z K. edwards448_dm_pentry P (X,Y,Z,K)
               ==> X < p_448 /\ Y < p_448 /\ Z < p_448 /\ K < p_448`,
  REWRITE_TAC[edwards448_dm_pentry] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `W:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EDWARDS448_CB_EXPROJECTIVE_BOUND) THEN
  ASM_REWRITE_TAC[MOD_LT_EQ; EDWARDS448_CB_P448_NZ]);;

(* ------------------------------------------------------------------------- *)
(* The point algebra of the routines. The doubling and the mixed addition    *)
(* are those of the comb with T3 = E * H deferred; the extended addition is  *)
(* edwards_exprojadd with a = 1 and K2 = T2 * d.                             *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_DM_DBL_LEMMA = prove
 (`!P x1 y1 z1 a b c s s2 g h e c2 f X3 Y3 Z3.
     P IN group_carrier edwards448_group /\
     edwards448_projective P (x1,y1,z1) /\
     a = (x1 EXP 2) MOD p_448 /\
     b = (y1 EXP 2) MOD p_448 /\
     c = (z1 EXP 2) MOD p_448 /\
     (x1 < p_448 /\ y1 < p_448 ==> s = (x1 + y1) MOD p_448) /\
     s2 = (s EXP 2) MOD p_448 /\
     (a < p_448 /\ b < p_448 ==> g = (a + b) MOD p_448) /\
     (b < p_448 /\ a < p_448 ==> &h = (&b - &a) rem &p_448) /\
     (s2 < p_448 /\ g < p_448 ==> &e = (&s2 - &g) rem &p_448) /\
     (c < p_448 ==> c2 = (c + c) MOD p_448) /\
     (c2 < p_448 /\ g < p_448 ==> &f = (&c2 - &g) rem &p_448) /\
     X3 = (e * f) MOD p_448 /\
     Y3 = (g * h) MOD p_448 /\
     Z3 = (g * f) MOD p_448
     ==> edwards448_exprojective (group_mul edwards448_group P P)
                                 (X3,Y3,Z3,(e * h) MOD p_448)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EDWARDS448_CB_DBL_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`x1:num`; `y1:num`; `z1:num`; `a:num`; `b:num`; `c:num`; `s:num`;
    `s2:num`; `g:num`; `h:num`; `e:num`; `c2:num`; `f:num`] THEN
  ASM_REWRITE_TAC[]);;

let EDWARDS448_DM_MADD_LEMMA = prove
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
     ==> edwards448_exprojective (group_mul edwards448_group P Q)
                                 (X3,Y3,Z3,(e * h) MOD p_448)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EDWARDS448_CB_MADD_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`x1:num`; `y1:num`; `z1:num`; `w1:num`; `x2:num`; `y2:num`; `k2:num`;
    `a:num`; `b:num`; `c:num`; `s1:num`; `s2:num`; `e':num`; `h:num`;
    `ab:num`; `e:num`; `f:num`; `g:num`] THEN
  ASM_REWRITE_TAC[]);;

let EDWARDS448_DM_ADD_LEMMA = prove
 (`!P Q x1 y1 z1 w1 x2 y2 z2 k2 a b c dd s1 s2 e' h ab e f g X3 Y3 Z3.
     P IN group_carrier edwards448_group /\
     Q IN group_carrier edwards448_group /\
     edwards448_exprojective P (x1,y1,z1,w1) /\
     edwards448_dm_pentry Q (x2,y2,z2,k2) /\
     a = (x1 * x2) MOD p_448 /\
     b = (y1 * y2) MOD p_448 /\
     c = (w1 * k2) MOD p_448 /\
     dd = (z1 * z2) MOD p_448 /\
     (x1 < p_448 /\ y1 < p_448 ==> s1 = (x1 + y1) MOD p_448) /\
     (x2 < p_448 /\ y2 < p_448 ==> s2 = (x2 + y2) MOD p_448) /\
     e' = (s1 * s2) MOD p_448 /\
     (b < p_448 /\ a < p_448 ==> &h = (&b - &a) rem &p_448) /\
     (a < p_448 /\ b < p_448 ==> ab = (a + b) MOD p_448) /\
     (e' < p_448 /\ ab < p_448 ==> &e = (&e' - &ab) rem &p_448) /\
     (dd < p_448 /\ c < p_448 ==> &f = (&dd - &c) rem &p_448) /\
     (dd < p_448 /\ c < p_448 ==> g = (dd + c) MOD p_448) /\
     X3 = (e * f) MOD p_448 /\
     Y3 = (g * h) MOD p_448 /\
     Z3 = (f * g) MOD p_448
     ==> edwards448_exprojective (group_mul edwards448_group P Q)
                                 (X3,Y3,Z3,(e * h) MOD p_448)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w2:num` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [edwards448_dm_pentry]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EDWARDS448_CB_EXPROJECTIVE_BOUND o
    check (fun th -> free_in `x1:num` (concl th) &&
                     can (term_match [] `edwards448_exprojective P t`)
                         (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EDWARDS448_CB_EXPROJECTIVE_BOUND o
    check (fun th -> free_in `x2:num` (concl th) &&
                     can (term_match [] `edwards448_exprojective P t`)
                         (concl th))) THEN
  EDWARDS448_CB_UNCOND_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) && is_var(lhs(concl th)) &&
              mem (fst(dest_var(lhs(concl th))))
                  ["X3";"Y3";"Z3";"a";"b";"c";"dd";"s1";"s2";"e'";"ab";
                   "g";"k2"]))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[edwards448_exprojective]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM;
              edwards448_exprojective] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_448`; `&1:int`; `&d_448:int`;
    `FST(P:int#int)`; `SND(P:int#int)`;
    `&x1:int`; `&y1:int`; `&z1:int`; `&w1:int`;
    `FST(Q:int#int)`; `SND(Q:int#int)`;
    `&x2:int`; `&y2:int`; `&z2:int`; `&w2:int`]
   EDWARDS_EXPROJADD) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EDWARDS448_CB_FIELD_FACTS] THEN
    ASM_SIMP_TAC[EDWARDS448_CB_CARRIER_CURVE];
    ALL_TAC] THEN
  REWRITE_TAC[EDWARDS448_GROUP; e_448] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[edwards_exprojadd; INTEGER_MOD_RING_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_OF_NUM_CLAUSES]) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[PAIR_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The negations of the selections, the neutral point, the loaded point and  *)
(* the conversion to affine form.                                            *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_DM_EXPROJECTIVE_NEG = prove
 (`!P X Y Z W.
     edwards448_exprojective P (X,Y,Z,W)
     ==> edwards448_exprojective (group_inv edwards448_group P)
          ((p_448 - X) MOD p_448,Y,Z,(p_448 - W) MOD p_448)`,
  REWRITE_TAC[FORALL_PAIR_THM; edwards448_exprojective] THEN
  MAP_EVERY X_GEN_TAC [`x:int`; `y:int`] THEN REPEAT GEN_TAC THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP EDWARDS448_CB_EXPROJECTIVE_BOUND o
    REWRITE_RULE[GSYM edwards448_exprojective]) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `&((p_448 - X) MOD p_448):int =
    ring_neg (integer_mod_ring p_448) (&X) /\
    &((p_448 - W) MOD p_448):int =
    ring_neg (integer_mod_ring p_448) (&W)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[INTEGER_MOD_RING_CLAUSES] THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE; GSYM INT_OF_NUM_REM] THEN
    REWRITE_TAC[INT_REM_EQ] THEN CONJ_TAC THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[EDWARDS448_GROUP; edwards_neg] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o rev) THEN
  SIMP_TAC[EXPROJECTIVE_ALT; FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RING_NEG; RING_MUL_LNEG] THEN
  ASM_REWRITE_TAC[]);;

let EDWARDS448_DM_PENTRY_NEG = prove
 (`!P X Y Z K.
     edwards448_dm_pentry P (X,Y,Z,K)
     ==> edwards448_dm_pentry (group_inv edwards448_group P)
          ((p_448 - X) MOD p_448,Y,Z,(p_448 - K) MOD p_448)`,
  REWRITE_TAC[edwards448_dm_pentry] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `W:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(p_448 - W) MOD p_448` THEN
  ASM_SIMP_TAC[EDWARDS448_DM_EXPROJECTIVE_NEG] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EDWARDS448_CB_EXPROJECTIVE_BOUND) THEN
  SUBGOAL_THEN `W <= p_448 /\ (W * d_448) MOD p_448 <= p_448`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LT_IMP_LE] THEN MATCH_MP_TAC LT_IMP_LE THEN
    REWRITE_TAC[MOD_LT_EQ; EDWARDS448_CB_P448_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; GSYM INT_OF_NUM_REM;
               GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  CONV_TAC INTEGER_RULE);;

let EDWARDS448_DM_PROJECTIVE_NEUTRAL = prove
 (`edwards448_projective (group_id edwards448_group) (0,1,1)`,
  REWRITE_TAC[edwards448_projective; EDWARDS448_GROUP; edwards_0] THEN
  SIMP_TAC[PROJECTIVE_ALT; FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[p_448] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC INT_REDUCE_CONV);;

(* The point (x,y) loaded with X = x * 1, Y = y * 1 and T = X * Y modulo     *)
(* p_448 (the products by Z = 1 reduce the input coordinates).               *)

let EDWARDS448_DM_LOADPT = prove
 (`!P x y X Y W.
     paired (modular_decode (448,p_448)) (x,y) = P /\
     X = (x * 1) MOD p_448 /\ Y = (y * 1) MOD p_448 /\
     W = (X * Y) MOD p_448
     ==> edwards448_exprojective P (X,Y,1,W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `P:int#int`)) THEN
  ASM_REWRITE_TAC[paired; modular_decode; MULT_CLAUSES] THEN
  REWRITE_TAC[edwards448_exprojective] THEN
  SIMP_TAC[EXPROJECTIVE_ALT; FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[INT_MUL_RID; INT_REM_REM; INT_OF_NUM_EQ; ARITH_EQ] THEN
  MP_TAC EDWARDS448_CB_P448_NZ THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_LT] THEN
  SIMP_TAC[INT_REM_POS; INT_LT_REM; INT_POS;
           INT_ARITH `&1:int < p ==> &0 < p`]);;

let EDWARDS448_DM_AFFINE = prove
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

(* ------------------------------------------------------------------------- *)
(* Group steps of the main loop (as for P-384), on the accumulator           *)
(* group_mul (group_zpow P a) (group_zpow F_448 b).                          *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_DM_DOUBLE_ZPOW = prove
 (`!Q G0 a b.
        Q IN group_carrier edwards448_group /\
        G0 IN group_carrier edwards448_group
        ==> group_mul edwards448_group
             (group_mul edwards448_group (group_zpow edwards448_group Q a)
                                         (group_zpow edwards448_group G0 b))
             (group_mul edwards448_group (group_zpow edwards448_group Q a)
                                         (group_zpow edwards448_group G0 b)) =
            group_mul edwards448_group
             (group_zpow edwards448_group Q (&2 * a))
             (group_zpow edwards448_group G0 (&2 * b))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[INT_MUL_SYM] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_MUL] THEN
  ASM_SIMP_TAC[GSYM ABELIAN_GROUP_MUL_ZPOW; ABELIAN_EDWARDS448_GROUP;
               GROUP_ZPOW] THEN
  ASM_SIMP_TAC[GROUP_ZPOW_2; GROUP_MUL; GROUP_ZPOW]);;

let EDWARDS448_DM_ADD_ZPOW_LEFT = prove
 (`!Q G0 a b d.
        Q IN group_carrier edwards448_group /\
        G0 IN group_carrier edwards448_group
        ==> group_mul edwards448_group
             (group_mul edwards448_group (group_zpow edwards448_group Q a)
                                         (group_zpow edwards448_group G0 b))
             (group_zpow edwards448_group Q d) =
            group_mul edwards448_group
             (group_zpow edwards448_group Q (a + d))
             (group_zpow edwards448_group G0 b)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
  MP_TAC ABELIAN_EDWARDS448_GROUP THEN REWRITE_TAC[abelian_group] THEN
  ASM_MESON_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW]);;

let EDWARDS448_DM_ADD_ZPOW_RIGHT = prove
 (`!Q G0 a b d.
        Q IN group_carrier edwards448_group /\
        G0 IN group_carrier edwards448_group
        ==> group_mul edwards448_group
             (group_mul edwards448_group (group_zpow edwards448_group Q a)
                                         (group_zpow edwards448_group G0 b))
             (group_zpow edwards448_group G0 d) =
            group_mul edwards448_group
             (group_zpow edwards448_group Q a)
             (group_zpow edwards448_group G0 (b + d))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GROUP_ZPOW_ADD] THEN
  ASM_MESON_TAC[GROUP_MUL_ASSOC; GROUP_ZPOW]);;

let EDWARDS448_DM_SIGNED_ENTRY = prove
 (`!Q idx d.
        Q IN group_carrier edwards448_group /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1)))
        ==> (if d < &0
             then group_inv edwards448_group
                   (group_pow edwards448_group Q (2 * idx + 1))
             else group_pow edwards448_group Q (2 * idx + 1)) =
            group_zpow edwards448_group Q d`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[GROUP_ZPOW_POW; INT_ARITH `~(&n:int < &0)`] THEN
  REWRITE_TAC[INT_NEG_LT0; INT_OF_NUM_LT; ARITH_RULE `0 < 2 * i + 1`]);;

let EDWARDS448_DM_ACC_IN = prove
 (`!P a b. P IN group_carrier edwards448_group
           ==> group_mul edwards448_group (group_zpow edwards448_group P a)
                (group_zpow edwards448_group F_448 b)
               IN group_carrier edwards448_group`,
  SIMP_TAC[GROUP_MUL; GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448]);;

(* ------------------------------------------------------------------------- *)
(* The steps of the main loop, with the guard ok (that the input point is    *)
(* in the group) on the representations of the multiples of P, and the      *)
(* postconditions of the routines in the hypotheses.                         *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_DM_LOOP_DBL = prove
 (`!ok P a b x y z X3 Y3 Z3 E3 H3.
     (ok ==> P IN group_carrier edwards448_group) /\
     (ok ==> edwards448_projective
              (group_mul edwards448_group (group_zpow edwards448_group P a)
                                          (group_zpow edwards448_group F_448 b))
              (x,y,z)) /\
     (!Q. Q IN group_carrier edwards448_group /\
          edwards448_projective Q (x,y,z)
          ==> edwards448_exprojective (group_mul edwards448_group Q Q)
               (X3,Y3,Z3,(E3 * H3) MOD p_448))
     ==> (ok ==> edwards448_exprojective
                  (group_mul edwards448_group
                    (group_zpow edwards448_group P (&2 * a))
                    (group_zpow edwards448_group F_448 (&2 * b)))
                  (X3,Y3,Z3,(E3 * H3) MOD p_448))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM EDWARDS448_DM_DOUBLE_ZPOW;
               GENERATOR_IN_GROUP_CARRIER_F448] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[EDWARDS448_DM_ACC_IN]);;

let EDWARDS448_DM_LOOP_PADD = prove
 (`!ok P a b d idx x y z t sx sy sz sk X3 Y3 Z3 E3 H3.
     (ok ==> P IN group_carrier edwards448_group) /\
     (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
     (ok ==> edwards448_exprojective
              (group_mul edwards448_group (group_zpow edwards448_group P a)
                                          (group_zpow edwards448_group F_448 b))
              (x,y,z,t)) /\
     (ok ==> edwards448_dm_pentry
              (if d < &0
               then group_inv edwards448_group
                     (group_pow edwards448_group P (2 * idx + 1))
               else group_pow edwards448_group P (2 * idx + 1))
              (sx,sy,sz,sk)) /\
     (!Q R. Q IN group_carrier edwards448_group /\
            R IN group_carrier edwards448_group /\
            edwards448_exprojective Q (x,y,z,t) /\
            edwards448_dm_pentry R (sx,sy,sz,sk)
            ==> edwards448_exprojective (group_mul edwards448_group Q R)
                 (X3,Y3,Z3,(E3 * H3) MOD p_448))
     ==> (ok ==> edwards448_exprojective
                  (group_mul edwards448_group
                    (group_zpow edwards448_group P (a + d))
                    (group_zpow edwards448_group F_448 b))
                  (X3,Y3,Z3,(E3 * H3) MOD p_448))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`P:int#int`; `idx:num`; `d:int`] EDWARDS448_DM_SIGNED_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC) THEN
  ASM_SIMP_TAC[GSYM EDWARDS448_DM_ADD_ZPOW_LEFT;
               GENERATOR_IN_GROUP_CARRIER_F448] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[EDWARDS448_DM_ACC_IN; GROUP_ZPOW]);;

let EDWARDS448_DM_LOOP_BADD = prove
 (`!ok P a b d idx x y z t sx sy sk X3 Y3 Z3 E3 H3.
     (ok ==> P IN group_carrier edwards448_group) /\
     (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
     (ok ==> edwards448_exprojective
              (group_mul edwards448_group (group_zpow edwards448_group P a)
                                          (group_zpow edwards448_group F_448 b))
              (x,y,z,t)) /\
     edwards448_niels
      (if d < &0
       then group_inv edwards448_group
             (group_pow edwards448_group F_448 (2 * idx + 1))
       else group_pow edwards448_group F_448 (2 * idx + 1))
      (sx,sy,sk) /\
     (!Q R. Q IN group_carrier edwards448_group /\
            R IN group_carrier edwards448_group /\
            edwards448_exprojective Q (x,y,z,t) /\
            edwards448_niels R (sx,sy,sk)
            ==> edwards448_exprojective (group_mul edwards448_group Q R)
                 (X3,Y3,Z3,(E3 * H3) MOD p_448))
     ==> (ok ==> edwards448_exprojective
                  (group_mul edwards448_group
                    (group_zpow edwards448_group P a)
                    (group_zpow edwards448_group F_448 (b + d)))
                  (X3,Y3,Z3,(E3 * H3) MOD p_448))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`F_448`; `idx:num`; `d:int`] EDWARDS448_DM_SIGNED_ENTRY) THEN
  ASM_REWRITE_TAC[GENERATOR_IN_GROUP_CARRIER_F448] THEN
  DISCH_THEN(SUBST_ALL_TAC) THEN
  ASM_SIMP_TAC[GSYM EDWARDS448_DM_ADD_ZPOW_RIGHT;
               GENERATOR_IN_GROUP_CARRIER_F448] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[EDWARDS448_DM_ACC_IN; GROUP_ZPOW;
               GENERATOR_IN_GROUP_CARRIER_F448]);;

(* The T computation and the projective form for the next doubling. *)

let EDWARDS448_DM_TMUL = prove
 (`!ok Q x y z e h t.
     (ok ==> edwards448_exprojective Q (x,y,z,(e * h) MOD p_448)) /\
     t = (e * h) MOD p_448
     ==> (ok ==> edwards448_exprojective Q (x,y,z,t))`,
  MESON_TAC[]);;

let EDWARDS448_DM_PROJ = prove
 (`!ok Q x y z t.
     (ok ==> edwards448_exprojective Q (x,y,z,t))
     ==> (ok ==> edwards448_projective Q (x,y,z))`,
  MESON_TAC[EDWARDS448_CB_EXPROJECTIVE_PROJECTIVE]);;

(* ------------------------------------------------------------------------- *)
(* The table computation: the odd multiples from P and P * P.                *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_DM_PRE_DBL = prove
 (`!ok P x y z t X3 Y3 Z3 E3 H3.
     (ok ==> P IN group_carrier edwards448_group) /\
     (ok ==> edwards448_exprojective P (x,y,z,t)) /\
     (!Q. Q IN group_carrier edwards448_group /\
          edwards448_projective Q (x,y,z)
          ==> edwards448_exprojective (group_mul edwards448_group Q Q)
               (X3,Y3,Z3,(E3 * H3) MOD p_448))
     ==> (ok ==> edwards448_exprojective (group_pow edwards448_group P 2)
                  (X3,Y3,Z3,(E3 * H3) MOD p_448))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[GROUP_POW_2] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[EDWARDS448_CB_EXPROJECTIVE_PROJECTIVE]);;

let EDWARDS448_DM_PRE_ADD = prove
 (`!ok P j x y z t sx sy sz sk X3 Y3 Z3 E3 H3.
     (ok ==> P IN group_carrier edwards448_group) /\
     (ok ==> edwards448_exprojective
              (group_pow edwards448_group P (2 * j + 1)) (x,y,z,t)) /\
     (ok ==> edwards448_dm_pentry (group_pow edwards448_group P 2)
                                  (sx,sy,sz,sk)) /\
     (!Q R. Q IN group_carrier edwards448_group /\
            R IN group_carrier edwards448_group /\
            edwards448_exprojective Q (x,y,z,t) /\
            edwards448_dm_pentry R (sx,sy,sz,sk)
            ==> edwards448_exprojective (group_mul edwards448_group Q R)
                 (X3,Y3,Z3,(E3 * H3) MOD p_448))
     ==> (ok ==> edwards448_exprojective
                  (group_pow edwards448_group P (2 * (j + 1) + 1))
                  (X3,Y3,Z3,(E3 * H3) MOD p_448))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `group_pow edwards448_group P (2 * (j + 1) + 1) =
    group_mul edwards448_group (group_pow edwards448_group P (2 * j + 1))
                               (group_pow edwards448_group P 2)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM GROUP_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[GROUP_POW]]);;

(* A table entry from the extended accumulator and k = t * d. *)

let EDWARDS448_DM_STORE = prove
 (`!ok Q x y z t k.
     (ok ==> edwards448_exprojective Q (x,y,z,t)) /\
     k = (t * d_448) MOD p_448
     ==> (ok ==> edwards448_dm_pentry Q (x,y,z,k))`,
  REWRITE_TAC[edwards448_dm_pentry] THEN MESON_TAC[]);;

(* P as group_pow P 1 (entry 0 of the table). *)

let EDWARDS448_DM_POW1 = prove
 (`!ok P r.
     (ok ==> P IN group_carrier edwards448_group) /\
     (ok ==> edwards448_exprojective P r)
     ==> (ok ==> edwards448_exprojective (group_pow edwards448_group P 1) r)`,
  MESON_TAC[GROUP_POW_1]);;

(* ------------------------------------------------------------------------- *)
(* The selections: the entry copied with x and k negated under nb.          *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_DM_PSEL = prove
 (`!ok Q x y z k sx sk nb.
     (ok ==> edwards448_dm_pentry Q (x,y,z,k)) /\
     (x < p_448 ==> sx = if nb then (p_448 - x) MOD p_448 else x) /\
     (k < p_448 ==> sk = if nb then (p_448 - k) MOD p_448 else k)
     ==> (ok ==> edwards448_dm_pentry
                  (if nb then group_inv edwards448_group Q else Q)
                  (sx,y,z,sk))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `ok:bool` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP EDWARDS448_DM_PENTRY_BOUND) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[EDWARDS448_DM_PENTRY_NEG]);;

let EDWARDS448_DM_BSEL = prove
 (`!Q x y k sx sk nb.
     edwards448_niels Q (x,y,k) /\
     (x < p_448 ==> sx = if nb then (p_448 - x) MOD p_448 else x) /\
     (k < p_448 ==> sk = if nb then (p_448 - k) MOD p_448 else k)
     ==> edwards448_niels (if nb then group_inv edwards448_group Q else Q)
                          (sx,y,sk)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `x < p_448 /\ k < p_448` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [edwards448_niels]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[MOD_LT_EQ; EDWARDS448_CB_P448_NZ];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[EDWARDS448_CB_NIELS_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The wNAF digits for 449 positions (the generic material of               *)
(* common/p384_scalarmuldouble.ml: wnaf_win, wnaf_digit, wnaf_bytes).       *)
(* ------------------------------------------------------------------------- *)

let wnaf_top448 = new_definition
 `wnaf_top448 w k j = isum (j..448) (\i. wnaf_digit w k i * &2 pow (i - j))`;;

let WNAF_TOP448_449 = prove
 (`!w k. wnaf_top448 w k 449 = &0`,
  REWRITE_TAC[wnaf_top448] THEN SIMP_TAC[WNAF_TOP_GEN_TRIV; ARITH]);;

let WNAF_TOP448_STEP = prove
 (`!w k j. j <= 448
           ==> wnaf_top448 w k j =
               &2 * wnaf_top448 w k (j + 1) + wnaf_digit w k j`,
  REWRITE_TAC[wnaf_top448; WNAF_TOP_GEN_STEP]);;

let WNAF_TOP448_0 = prove
 (`!w k. 2 <= w /\ k < 2 EXP 448 ==> wnaf_top448 w k 0 = &k`,
  REWRITE_TAC[wnaf_top448; WNAF_TOP_GEN_0]);;

let EDWARDS448_DM_ZF_449 = prove
 (`!i. i < 449
       ==> (val (word_add (word i) (word 18446744073709551168):int64) = 0 <=>
            i + 1 = 449)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i < 449 ==> i < 18446744073709551616`] THEN
  ASM_CASES_TAC `i = 448` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE
   `i < 449 /\ ~(i = 448)
    ==> i + 18446744073709551168 < 18446744073709551616`] THEN
  ASM_ARITH_TAC);;

let EDWARDS448_DM_RECODE_WIN = prove
 (`!w k i.
        2 <= w /\ w <= 8 /\ i < 449
        ==> word_add
             (if bit 0 (word_ushr (word (wnaf_win w k i):int64) 0)
              then word_and (word (wnaf_win w k i)) (word (2 EXP (w - 1)))
              else word_ushr (word (wnaf_win w k i)) 1)
             (word_and
               (word_neg
                (word_zx (word_and
                  (word_zx (word_ushr
                             (word (bigdigit k ((i + w) DIV 64)):int64)
                             (val (word ((i + w) MOD 256):byte) MOD 64)):int32)
                  (word 1)):int64))
               (word (2 EXP (w - 1)))) =
            word (wnaf_win w k (i + 1)):int64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DMUL_RECODE_BIT; WORD_AND_MASK; WORD_USHR_ZERO;
              BIT_LSB_WORD] THEN
  REWRITE_TAC[GSYM ADD1; wnaf_win; GSYM BITVAL_ODD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] WNAF_WIN_BOUND) THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ODD(wnaf_win w k i)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THENL
   [ASM_SIMP_TAC[DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
                 ARITH_RULE `w <= 8 ==> w <= 64`];
    SUBGOAL_THEN `wnaf_win w k i < 2 EXP 64` ASSUME_TAC THENL
     [TRANS_TAC LET_TRANS `2 EXP w` THEN ASM_REWRITE_TAC[LT_EXP] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[DMUL_WORD_USHR_WORD_SMALL; EXP_1]]] THEN
  ASM_CASES_TAC `ODD(k DIV 2 EXP (i + w))` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[WORD_ADD]);;

(* ------------------------------------------------------------------------- *)
(* The recoding subroutine (that of the x86 P-384 double scalar             *)
(* multiplications, for 449 digits of an 8-word scalar whose top word is    *)
(* zero): out[j] = the digit j, j = 0, ..., 448, of the width-w wNAF of k.  *)
(* Functional correctness and memory safety together, since the memory      *)
(* safety of the table lookups depends on the digits. The proof for the     *)
(* subroutine at pc + entry of the code with execution theorem exec.        *)
(* ------------------------------------------------------------------------- *)

let edwards448_dm_recode_goal mc entry =
  edwards448_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral entry,`off:num`]
 `!out sc w k pc stackpointer returnaddress e.
        2 <= w /\ w <= 8 /\ k < 2 EXP 448 /\
        nonoverlapping (out,449) (word pc,LENGTH (mc:byte list)) /\
        nonoverlapping (out,449) (sc,64) /\
        nonoverlapping (out,449) (stackpointer,8)
        ==> ensures x86
             (\s. bytes_loaded s (word pc) mc /\
                  read RIP s = word(pc + off) /\
                  read RSP s = stackpointer /\
                  read (memory :> bytes64 stackpointer) s = returnaddress /\
                  read RDI s = out /\ read RSI s = sc /\ read RDX s = word w /\
                  bignum_from_memory (sc,8) s = k /\
                  read events s = e)
             (\s. read RIP s = returnaddress /\
                  read RSP s = word_add stackpointer (word 8) /\
                  read (memory :> bytes(out,449)) s = wnaf_bytes w k 449 /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2 [sc,64; out,449; stackpointer,8]
                                          [out,449])
             (MAYCHANGE [RIP; RSP; RAX; RCX; RDX; R8; R9; R10; R11] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bytes(out,449)])`);;

let EDWARDS448_DM_RECODE_TAC exec entry =
  let pcplus n = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n) in
  let sc8th = CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
                (SPECL [`8`; `sc:int64`] BIGNUM_FROM_MEMORY_BYTES) in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS; fst exec] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_WHILE_PUP_TAC `449` (pcplus(entry + 0x28)) (pcplus(entry + 0x6f))
   `\i s. (read RDI s = out /\ read RSI s = sc /\ read R8 s = word w /\
           read R9 s = word 0 /\ read R10 s = word(2 EXP (w - 1)) /\
           read RAX s = word(wnaf_win w k i) /\ read R11 s = word i /\
           read RSP s = stackpointer /\
           read (memory :> bytes64 stackpointer) s = returnaddress /\
           read (memory :> bytes(sc,64)) s = k /\
           read (memory :> bytes(out,i)) s = wnaf_bytes w k i /\
           (exists ea. read events s = APPEND ea e /\
                       memaccess_inbounds ea [sc,64; out,449; stackpointer,8]
                                             [out,449])) /\
          (read ZF s <=> i = 449)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `read (memory :> bytes64 sc) s0 = word(bigdigit k 0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[GSYM sc8th] THEN
      REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; WORD_VAL];
      ALL_TAC] THEN
    X86_STEPS_TAC exec (1--12) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    DMUL_MEMSAFE_CONJ_TAC THEN
    MP_TAC(SPEC `w:num` DMUL_RECODE_INIT) THEN
    ASM_REWRITE_TAC[ARITH_RULE `w < 9 <=> w <= 8`] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[WORD_AND_MASK_WORD; wnaf_win; VAL_WORD_BIGDIGIT] THEN
    REWRITE_TAC[wnaf_bytes; bigdigit; MULT_CLAUSES; EXP; DIV_1] THEN
    ASM_SIMP_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `w <= 8 ==> MIN 64 w = w`];

    (*** Loop body ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    VAL_INT64_TAC `i:num` THEN VAL_INT64_TAC `w:num` THEN
    REWRITE_TAC[DMUL_READ_MEMORY_BYTES_STEP] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec (1--12) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
    SUBGOAL_THEN `read RDX s12:int64 = word((i + w) DIV 64)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
      ASM_SIMP_TAC[DMUL_WORD_USHR_WORD_SMALL;
                   ARITH_RULE `i < 449 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
      CONV_TAC NUM_REDUCE_CONV;
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read RDX s12 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word((i + w) DIV 64):int64) = (i + w) DIV 64`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 449` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(i + w) DIV 64 < 8` ASSUME_TAC THENL
     [UNDISCH_TAC `i < 449` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes64 (word_add sc (word(8 * ((i + w) DIV 64))))) s12 =
      word(bigdigit k ((i + w) DIV 64))`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[GSYM sc8th] THEN
      REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      ASM_SIMP_TAC[ARITH_RULE `i < 449 /\ w <= 8 ==> (i + w) DIV 64 < 8`] THEN
      REWRITE_TAC[WORD_VAL];
      ALL_TAC] THEN
    SUBGOAL_THEN `read RCX s12:int64 = word(i + w)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD];
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read RCX s12 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word(i + w):int64) = i + w` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 449` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    X86_STEPS_TAC exec (13--20) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC THEN
    ASM_SIMP_TAC[EDWARDS448_DM_RECODE_WIN; DMUL_RECODE_DIGIT;
                 EDWARDS448_DM_ZF_449] THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM ADD1; wnaf_bytes] THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_8; DIMINDEX_32;
                DIMINDEX_64; MOD_MOD_EXP_MIN; MOD_MOD_REFL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL];

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LT_IMP_NE] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC;

    (*** Exit and return ***)

    REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    X86_STEPS_TAC exec (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC];;

(* ------------------------------------------------------------------------- *)
(* The static table of the odd multiples B, 3 B, ..., 127 B of the           *)
(* basepoint, 10808 bytes: entry i, at offset 168 * i, holds x, y and        *)
(* k = d * x * y mod p_448 of (2 * i + 1) * B (7 words each), then d_448     *)
(* at offset 10752.                                                          *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_DM_D448_NUM = prove
 (`d_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018326358`,
  REWRITE_TAC[d_448]);;

(* |- edwards448_niels (group_pow edwards448_group F_448 (2 * i + 1))       *)
(* (x,y,k), i = 0, ..., 63, with numerals: one doubling and 63 additions.   *)

let edwards448_dm_btable_entries () =
  let f1 = EDWARDS448_COMB_F_THM in
  let f2 = EDWARDS448_COMB_ADD_RULE f1 f1 in
  let rec loop i acc =
    if i >= 64 then rev acc
    else loop (i + 1) (EDWARDS448_COMB_ADD_RULE (hd acc) f2 :: acc) in
  map (REWRITE_RULE[CONJUNCT1 GROUP_ZPOW_POW] o edwards448_cb_niels_rule)
      (loop 1 [f1]);;

let edwards448_dm_btable_goal datadef =
  subst [lhs(concl datadef),`data:byte list`]
  `read (memory :> bytes(wpc,10808)) s = num_of_bytelist data
   ==> (!i. i < 64
            ==> edwards448_niels
                 (group_pow edwards448_group F_448 (2 * i + 1))
                 (bignum_from_memory (word_add wpc (word(168 * i)),7) s,
                  bignum_from_memory (word_add wpc (word(168 * i + 56)),7) s,
                  bignum_from_memory
                    (word_add wpc (word(168 * i + 112)),7) s)) /\
       bignum_from_memory (word_add wpc (word 10752),7) s = d_448`;;

let EDWARDS448_DM_BTABLE_TAC bldth datadef =
  let tbl = Hashtbl.create 5000 in
  let is_read64 tm =
    match tm with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                     Comb(Const("bytes64",_),_))),_) -> true
    | _ -> false in
  let READ_CONV tm =
    if is_read64 tm then
      try Hashtbl.find tbl (string_of_term tm)
      with Not_found -> failwith ("EDWARDS448_DM_BTABLE_TAC: read not found: " ^
                                  string_of_term tm)
    else failwith "EDWARDS448_DM_BTABLE_TAC" in
  let FILL_TAC (asl,w) =
    Hashtbl.clear tbl;
    List.iter
     (fun c -> Hashtbl.replace tbl (string_of_term(lhs(concl c))) c)
     (CONJUNCTS(snd(hd asl)));
    ALL_TAC (asl,w) in
  REWRITE_TAC[GSYM bldth; datadef] THEN
  SUBST1_TAC(WORD_RULE `wpc:int64 = word(val wpc + 0)`) THEN
  SPEC_TAC(`val(wpc:int64)`,`pc:num`) THEN GEN_TAC THEN
  CONV_TAC(LAND_CONV DATA64_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_CLAUSES; bytes_loaded_nil] THEN DISCH_TAC THEN
  FILL_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC(EDWARDS448_DM_D448_NUM :: edwards448_dm_btable_entries ());;

(* ------------------------------------------------------------------------- *)
(* The statements of the local routines on the routines blob mc, at offset   *)
(* off. They work on the frame of the main code just above their return     *)
(* address (stackpointer): the accumulator X, Y, Z, T, E, H at 8, 64, 120,  *)
(* 176, 232, 288 and the selected entry at 344 (X, Y, Z, K at 344, 400, 456, *)
(* 512 from the table of P, x, y, k at 344, 400, 456 from the table of B).   *)
(* Their own frames, with those of the calls of the local multiplication    *)
(* and squaring, take frame bytes below the return address.                 *)
(* ------------------------------------------------------------------------- *)

let edwards448_dm_subst mc off frame tm =
  edwards448_cb_pc0
   (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`;
           mk_small_numeral frame,`frame:num`;
           mk_small_numeral (frame + 568),`region:num`] tm);;

(* The doubling: (X,Y,Z) := 2 * (X,Y,Z) with the factors E, H of T. *)

let edwards448_dm_dbl_goal mc off frame =
  edwards448_dm_subst mc off frame
 `!x1 y1 z1 pc stackpointer returnaddress.
     nonoverlapping (word_sub stackpointer (word frame),region)
                    (word pc,LENGTH (mc:byte list))
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read (memory :> bytes(word_add stackpointer (word 8),8 * 7)) s =
               x1 /\
               read (memory :> bytes(word_add stackpointer (word 64),8 * 7)) s =
               y1 /\
               read (memory :> bytes(word_add stackpointer (word 120),8 * 7))
                    s = z1)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P. P IN group_carrier edwards448_group /\
                    edwards448_projective P (x1,y1,z1)
                    ==> edwards448_exprojective
                         (group_mul edwards448_group P P)
                         (read (memory :> bytes(word_add stackpointer
                                 (word 8),8 * 7)) s,
                          read (memory :> bytes(word_add stackpointer
                                 (word 64),8 * 7)) s,
                          read (memory :> bytes(word_add stackpointer
                                 (word 120),8 * 7)) s,
                          (read (memory :> bytes(word_add stackpointer
                                  (word 232),8 * 7)) s *
                           read (memory :> bytes(word_add stackpointer
                                  (word 288),8 * 7)) s) MOD p_448)))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(word_add stackpointer (word 8),168);
             memory :> bytes(word_add stackpointer (word 232),112);
             memory :> bytes(word_sub stackpointer (word frame),frame)])`;;

(* The extended addition of the selected entry of the table of P. *)

let edwards448_dm_add_goal mc off frame =
  edwards448_dm_subst mc off frame
 `!x1 y1 z1 w1 x2 y2 z2 k2 pc stackpointer returnaddress.
     nonoverlapping (word_sub stackpointer (word frame),region)
                    (word pc,LENGTH (mc:byte list))
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read (memory :> bytes(word_add stackpointer (word 8),8 * 7)) s =
               x1 /\
               read (memory :> bytes(word_add stackpointer (word 64),8 * 7)) s =
               y1 /\
               read (memory :> bytes(word_add stackpointer (word 120),8 * 7))
                    s = z1 /\
               read (memory :> bytes(word_add stackpointer (word 176),8 * 7))
                    s = w1 /\
               read (memory :> bytes(word_add stackpointer (word 344),8 * 7))
                    s = x2 /\
               read (memory :> bytes(word_add stackpointer (word 400),8 * 7))
                    s = y2 /\
               read (memory :> bytes(word_add stackpointer (word 456),8 * 7))
                    s = z2 /\
               read (memory :> bytes(word_add stackpointer (word 512),8 * 7))
                    s = k2)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P Q. P IN group_carrier edwards448_group /\
                      Q IN group_carrier edwards448_group /\
                      edwards448_exprojective P (x1,y1,z1,w1) /\
                      edwards448_dm_pentry Q (x2,y2,z2,k2)
                      ==> edwards448_exprojective
                           (group_mul edwards448_group P Q)
                           (read (memory :> bytes(word_add stackpointer
                                   (word 8),8 * 7)) s,
                            read (memory :> bytes(word_add stackpointer
                                   (word 64),8 * 7)) s,
                            read (memory :> bytes(word_add stackpointer
                                   (word 120),8 * 7)) s,
                            (read (memory :> bytes(word_add stackpointer
                                    (word 232),8 * 7)) s *
                             read (memory :> bytes(word_add stackpointer
                                    (word 288),8 * 7)) s) MOD p_448)))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(word_add stackpointer (word 8),168);
             memory :> bytes(word_add stackpointer (word 232),112);
             memory :> bytes(word_sub stackpointer (word frame),frame)])`;;

(* The mixed addition of the selected entry of the table of B. *)

let edwards448_dm_madd_goal mc off frame =
  edwards448_dm_subst mc off frame
 `!x1 y1 z1 w1 x2 y2 k2 pc stackpointer returnaddress.
     nonoverlapping (word_sub stackpointer (word frame),region)
                    (word pc,LENGTH (mc:byte list))
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read (memory :> bytes(word_add stackpointer (word 8),8 * 7)) s =
               x1 /\
               read (memory :> bytes(word_add stackpointer (word 64),8 * 7)) s =
               y1 /\
               read (memory :> bytes(word_add stackpointer (word 120),8 * 7))
                    s = z1 /\
               read (memory :> bytes(word_add stackpointer (word 176),8 * 7))
                    s = w1 /\
               read (memory :> bytes(word_add stackpointer (word 344),8 * 7))
                    s = x2 /\
               read (memory :> bytes(word_add stackpointer (word 400),8 * 7))
                    s = y2 /\
               read (memory :> bytes(word_add stackpointer (word 456),8 * 7))
                    s = k2)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P Q. P IN group_carrier edwards448_group /\
                      Q IN group_carrier edwards448_group /\
                      edwards448_exprojective P (x1,y1,z1,w1) /\
                      edwards448_niels Q (x2,y2,k2)
                      ==> edwards448_exprojective
                           (group_mul edwards448_group P Q)
                           (read (memory :> bytes(word_add stackpointer
                                   (word 8),8 * 7)) s,
                            read (memory :> bytes(word_add stackpointer
                                   (word 64),8 * 7)) s,
                            read (memory :> bytes(word_add stackpointer
                                   (word 120),8 * 7)) s,
                            (read (memory :> bytes(word_add stackpointer
                                    (word 232),8 * 7)) s *
                             read (memory :> bytes(word_add stackpointer
                                    (word 288),8 * 7)) s) MOD p_448)))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(word_add stackpointer (word 8),168);
             memory :> bytes(word_add stackpointer (word 232),112);
             memory :> bytes(word_sub stackpointer (word frame),frame)])`;;

(* The selection of an entry (X,Y,Z,K) of the table of P at ent, with X and  *)
(* K negated if neg is nonzero.                                              *)

let edwards448_dm_selp_goal mc off =
  edwards448_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
 `!ent neg x y z k pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 8),576))
         [(word pc,LENGTH (mc:byte list)); (ent,224)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RCX s = ent /\ read R9 s = neg /\
               read (memory :> bytes(ent,8 * 7)) s = x /\
               read (memory :> bytes(word_add ent (word 56),8 * 7)) s = y /\
               read (memory :> bytes(word_add ent (word 112),8 * 7)) s = z /\
               read (memory :> bytes(word_add ent (word 168),8 * 7)) s = k)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (x < p_448
                ==> read (memory :> bytes(word_add stackpointer (word 344),
                                          8 * 7)) s =
                    if ~(neg = word 0) then (p_448 - x) MOD p_448 else x) /\
               read (memory :> bytes(word_add stackpointer (word 400),8 * 7))
                    s = y /\
               read (memory :> bytes(word_add stackpointer (word 456),8 * 7))
                    s = z /\
               (k < p_448
                ==> read (memory :> bytes(word_add stackpointer (word 512),
                                          8 * 7)) s =
                    if ~(neg = word 0) then (p_448 - k) MOD p_448 else k))
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add stackpointer (word 344),224);
                      memory :> bytes(word_sub stackpointer (word 8),8)])`);;

(* The selection of an entry (x,y,k) of the table of B at ent. *)

let edwards448_dm_selb_goal mc off =
  edwards448_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
 `!ent neg x y k pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 8),576))
         [(word pc,LENGTH (mc:byte list)); (ent,168)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RCX s = ent /\ read R9 s = neg /\
               read (memory :> bytes(ent,8 * 7)) s = x /\
               read (memory :> bytes(word_add ent (word 56),8 * 7)) s = y /\
               read (memory :> bytes(word_add ent (word 112),8 * 7)) s = k)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (x < p_448
                ==> read (memory :> bytes(word_add stackpointer (word 344),
                                          8 * 7)) s =
                    if ~(neg = word 0) then (p_448 - x) MOD p_448 else x) /\
               read (memory :> bytes(word_add stackpointer (word 400),8 * 7))
                    s = y /\
               (k < p_448
                ==> read (memory :> bytes(word_add stackpointer (word 456),
                                          8 * 7)) s =
                    if ~(neg = word 0) then (p_448 - k) MOD p_448 else k))
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add stackpointer (word 344),168);
                      memory :> bytes(word_sub stackpointer (word 8),8)])`);;

(* The store of the accumulator as a table entry (X,Y,Z,T * d) at dst, with *)
(* d at dptr.                                                                *)

let edwards448_dm_storent_goal mc off =
  edwards448_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
 `!dst dptr x y z t dv pc stackpointer returnaddress.
     ALL (nonoverlapping (dst,224))
         [(word pc,LENGTH (mc:byte list));
          (word_sub stackpointer (word 120),352); (dptr,56)] /\
     ALL (nonoverlapping (word_sub stackpointer (word 120),352))
         [(word pc,LENGTH (mc:byte list)); (dptr,56)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDI s = dst /\ read RDX s = dptr /\
               read (memory :> bytes(word_add stackpointer (word 8),8 * 7)) s =
               x /\
               read (memory :> bytes(word_add stackpointer (word 64),8 * 7)) s =
               y /\
               read (memory :> bytes(word_add stackpointer (word 120),8 * 7))
                    s = z /\
               read (memory :> bytes(word_add stackpointer (word 176),8 * 7))
                    s = t /\
               read (memory :> bytes(dptr,8 * 7)) s = dv)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               read (memory :> bytes(dst,8 * 7)) s = x /\
               read (memory :> bytes(word_add dst (word 56),8 * 7)) s = y /\
               read (memory :> bytes(word_add dst (word 112),8 * 7)) s = z /\
               read (memory :> bytes(word_add dst (word 168),8 * 7)) s =
               (t * dv) MOD p_448)
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(dst,224);
                      memory :> bytes(word_sub stackpointer (word 120),120)])`);;

(* ------------------------------------------------------------------------- *)
(* The point algebra at the end of the doubling and the two additions, from  *)
(* the facts left by the actions (EDWARDS448_CB_ACTIONS_TAC) with the        *)
(* outputs named as in the lemmas.                                           *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_DM_DBL_POINT_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[edwards448_cb_val]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC EDWARDS448_DM_DBL_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`x1:num`; `y1:num`; `z1:num`; `a:num`; `b:num`; `c:num`; `s:num`;
    `s2:num`; `g:num`; `c2:num`; `f:num`] THEN
  ASM_REWRITE_TAC[];;

let EDWARDS448_DM_ADD_POINT_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[edwards448_cb_val]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC EDWARDS448_DM_ADD_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`x1:num`; `y1:num`; `z1:num`; `w1:num`; `x2:num`; `y2:num`; `z2:num`;
    `k2:num`; `a:num`; `b:num`; `c:num`; `dd:num`; `s1:num`; `s2:num`;
    `e':num`; `ab:num`; `f:num`; `g:num`] THEN
  ASM_REWRITE_TAC[];;

let EDWARDS448_DM_MADD_POINT_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[edwards448_cb_val]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC EDWARDS448_DM_MADD_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`x1:num`; `y1:num`; `z1:num`; `w1:num`; `x2:num`; `y2:num`; `k2:num`;
    `a:num`; `b:num`; `c:num`; `s1:num`; `s2:num`; `e':num`; `ab:num`;
    `f:num`; `g:num`] THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The copies of the selections and of the entry store: the 7-word fields    *)
(* at the destination, from the word facts of the copy (BIGNUM_LEXPAND),     *)
(* for the field names (variables bound to bignum_of_wordlists) and the      *)
(* destination addresses in state s.                                         *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_DM_FIELD_TAC sv (dst,v) =
  let lt = subst [dst,`a:int64`; sv,`s:x86state`]
             `read (memory :> bytes(a,8 * 7)) s` in
  SUBGOAL_THEN (mk_eq(lt,v)) ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* Digitize the 7-word fields of a source (names and addresses) in state s0; *)
(* the facts bignum_of_wordlist [...] = v remain as assumptions.             *)

let EDWARDS448_DM_DIGITIZE_TAC fields =
  MAP_EVERY (fun (nm,(a,v)) ->
    BIGNUM_LDIGITIZE_TAC nm
     (subst [a,`a:int64`] `read (memory :> bytes(a,8 * 7)) s0`))
   fields;;

(* ------------------------------------------------------------------------- *)
(* The proofs of the selections and of the entry store, for the routines     *)
(* blob EXEC execth, the tactic optnegtac (offset -> state -> tactic) for    *)
(* the inlined optional negation and the local multiplication call tactic    *)
(* multac (state -> tactic), with the routine offsets of the two optional    *)
(* negations or the call.                                                    *)
(* ------------------------------------------------------------------------- *)

(* A selection with nf fields (4 for the table of P, 3 for B), whose first   *)
(* and last fields are negated in place. With the frame of 8 bytes, the      *)
(* selected entry is at stackpointer + 352 after WORD_FORALL_OFFSET_TAC.     *)

let EDWARDS448_DM_SEL_TAC execth optnegtac (o1,o2) nf =
  let fv = ["x"; "y"; "z"; "k"] in
  let fvs = if nf = 4 then fv else ["x"; "y"; "k"] in
  let vars = [`ent:int64`; `neg:int64`] @
             map (fun v -> mk_var(v,`:num`)) fvs @ [`pc:num`] in
  let src i = if i = 0 then `ent:int64` else
              mk_comb(mk_comb(`word_add:int64->int64->int64`,`ent:int64`),
                      mk_comb(`word:num->int64`,mk_small_numeral(56 * i))) in
  let dst i = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                               `stackpointer:int64`),
                      mk_comb(`word:num->int64`,
                              mk_small_numeral(352 + 56 * i))) in
  let fields = map (fun i -> el i fvs ^ "_",(src i,mk_var(el i fvs,`:num`)))
                   (0--(nf-1)) in
  let n1 = 2 + 14 * nf + 3 in
  EDWARDS448_CB_ROUTINE_INTRO_TAC execth vars 8 ALL_TAC THEN
  EDWARDS448_DM_DIGITIZE_TAC fields THEN
  X86_STEPS_TAC execth (1--n1) THEN
  MAP_EVERY (fun i -> EDWARDS448_DM_FIELD_TAC
               (mk_var("s"^string_of_int n1,`:x86state`))
               (dst i,snd(snd(el i fields))))
            (0--(nf-1)) THEN
  optnegtac o1 (n1+1) THEN
  X86_STEPS_TAC execth ((n1+2)--(n1+4)) THEN
  optnegtac o2 (n1+5) THEN
  X86_STEPS_TAC execth ((n1+6)--(n1+7)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* The entry store: 21 words copied, then the multiplication by d (call at  *)
(* step 46) and the return. With the frame of 120 bytes, the accumulator is *)
(* at stackpointer + 128 after WORD_FORALL_OFFSET_TAC.                      *)

let EDWARDS448_DM_STORENT_TAC execth multac =
  let acc i = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                               `stackpointer:int64`),
                      mk_comb(`word:num->int64`,mk_small_numeral(128 + 56 * i)))
  and dst i = if i = 0 then `dst:int64` else
              mk_comb(mk_comb(`word_add:int64->int64->int64`,`dst:int64`),
                      mk_comb(`word:num->int64`,mk_small_numeral(56 * i))) in
  let fvs = ["x"; "y"; "z"] in
  let fields = map (fun i -> el i fvs ^ "_",(acc i,mk_var(el i fvs,`:num`)))
                   (0--2) in
  EDWARDS448_CB_ROUTINE_INTRO_TAC execth
   [`dst:int64`; `dptr:int64`; `x:num`; `y:num`; `z:num`; `t:num`; `dv:num`;
    `pc:num`] 120 ALL_TAC THEN
  EDWARDS448_DM_DIGITIZE_TAC fields THEN
  X86_STEPS_TAC execth (1--45) THEN
  MAP_EVERY (fun i -> EDWARDS448_DM_FIELD_TAC `s45:x86state`
               (dst i,snd(snd(el i fields))))
            (0--2) THEN
  multac 46 THEN
  X86_STEPS_TAC execth [47] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The table of P in the main frame: 8 entries of 224 bytes (X, Y, Z, K of   *)
(* 7 words each).                                                            *)
(* ------------------------------------------------------------------------- *)

let edwards448_dm_tent = new_definition
 `edwards448_dm_tent ptv i j = (ptv DIV 2 EXP (1792 * i + 448 * j)) MOD 2 EXP 448`;;

let edwards448_dm_ptable = new_definition
 `edwards448_dm_ptable ok P ptv <=>
    !i. i < 8
        ==> (ok ==> edwards448_dm_pentry
                     (group_pow edwards448_group P (2 * i + 1))
                     (edwards448_dm_tent ptv i 0,edwards448_dm_tent ptv i 1,
                      edwards448_dm_tent ptv i 2,edwards448_dm_tent ptv i 3))`;;

let EDWARDS448_DM_READ_PENTRY = prove
 (`!b off ptv i s.
     read (memory :> bytes(word_add b (word off),1792)) s = ptv /\ i < 8
     ==> read (memory :> bytes(word_add b (word(off + 224 * i)),8 * 7)) s =
         edwards448_dm_tent ptv i 0 /\
         read (memory :> bytes(word_add b (word((off + 224 * i) + 56)),
                               8 * 7)) s =
         edwards448_dm_tent ptv i 1 /\
         read (memory :> bytes(word_add b (word((off + 224 * i) + 112)),
                               8 * 7)) s =
         edwards448_dm_tent ptv i 2 /\
         read (memory :> bytes(word_add b (word((off + 224 * i) + 168)),
                               8 * 7)) s =
         edwards448_dm_tent ptv i 3`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  REWRITE_TAC[edwards448_dm_tent; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `1792 * i + 448 * 0 = 8 * (224 * i)`;
              ARITH_RULE `1792 * i + 448 * 1 = 8 * (224 * i + 56)`;
              ARITH_RULE `1792 * i + 448 * 2 = 8 * (224 * i + 112)`;
              ARITH_RULE `1792 * i + 448 * 3 = 8 * (224 * i + 168)`;
              ARITH_RULE `448 = 8 * 56`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_add b (word off)) (word k):int64 =
    word_add b (word(off + k))`] THEN
  REWRITE_TAC[ADD_ASSOC; ARITH_RULE `8 * 7 = 56`] THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN REPEAT AP_TERM_TAC THEN
  REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The digit loads (movzx esi,[base+rbp]; test esi,esi and, for a nonzero    *)
(* digit, xor esi,0x80; sub rsi,0x80, as for the x86 P-384 double scalar    *)
(* multiplications), and the sign flag and the entry offset computed from    *)
(* the digit d = +/-(2 * idx + 1): mov r9,rsi; shr r9,63; mov rcx,rsi;      *)
(* neg rcx; cmovs rcx,rsi; shr rcx,1; imul rcx,rcx,size.                     *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_DM_READ_WNAF_BYTE_1 = prove
 (`!a w k n j s.
        read (memory :> bytes(a,n)) s = wnaf_bytes w k n /\ j < n
        ==> read (memory :> bytes8 (word_add a (word (1 * j)))) s =
            word_zx(iword(wnaf_digit w k j):int64)`,
  REWRITE_TAC[MULT_CLAUSES; DMUL_READ_WNAF_BYTE]);;

let EDWARDS448_DM_DIGIT_LOAD = prove
 (`!d. abs d < &128
       ==> (val(word_zx(word_zx(word_zx(word_zx(iword d:int64):byte):int32)
                :int64):int32) = 0 <=> d = &0) /\
           word_sub (word_zx (word_xor (word_zx (word_zx (word_zx (word_zx
                      (iword d:int64):byte):int32):int64):int32) (word 128))
                     :int64) (word 128) = iword d`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `word_zx(iword d:int64):byte = iword d` SUBST1_TAC THENL
   [REWRITE_TAC[word_zx; WORD_IWORD; IWORD_EQ; DIMINDEX_8] THEN
    MP_TAC(ISPEC `d:int` (INST_TYPE [`:64`,`:N`] VAL_IWORD_CONG)) THEN
    REWRITE_TAC[DIMINDEX_64] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(m:int) divides n ==> (a == b) (mod n) ==> (a == b) (mod m)`) THEN
    REWRITE_TAC[GSYM(NUM_REDUCE_CONV `8 + 56`); INT_POW_ADD] THEN
    CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `ival(iword d:byte) = d` MP_TAC THENL
   [MATCH_MP_TAC IVAL_IWORD THEN REWRITE_TAC[DIMINDEX_8] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`iword d:byte`,`b:byte`) THEN GEN_TAC THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IVAL_EQ_0; GSYM VAL_EQ_0] THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
    MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
    SIMP_TAC[MOD_LT; ARITH_RULE `n < 2 EXP 8 ==> n < 2 EXP 32 /\ n < 2 EXP 64`];
    TRANS_TAC EQ_TRANS `word_sx(b:byte):int64` THEN CONJ_TAC THENL
     [CONV_TAC WORD_BLAST;
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[word_sx]]]);;

let EDWARDS448_DM_SIGN_OFFSET =
  let mk sz =
    CONV_RULE(TOP_DEPTH_CONV let_CONV) (prove
     (subst [mk_small_numeral sz,`sz:num`]
       `!neg idx.
          idx < 64
          ==> let d = if neg then word_neg(word(2 * idx + 1))
                      else word(2 * idx + 1):int64 in
              word_ushr d 63 = word(bitval neg) /\
              word_mul (word_ushr (if ival(word_neg d) < &0 then d
                                   else word_neg d) 1) (word sz) =
              word(sz * idx)`,
      GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
      BOOL_CASES_TAC `neg:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV))) in
  (mk 224,mk 168);;

(* ------------------------------------------------------------------------- *)
(* The main code, for a value of type edwards448_dm_config: the trimmed      *)
(* main code (|- !pc tables. tmc pc tables = ...) and its EXEC, its length;  *)
(* the routines blob (|- mc = ...) at offset roff of the trimmed code with   *)
(* the theorems of its routines; the trimmed-code offsets of the local mul   *)
(* and inv copies with their code and sharpened subroutine theorems; the     *)
(* frame base fb (the main code runs with RSP = stackpointer + fb, the       *)
(* routines use the fb bytes below); the table data, bytes-loaded and table  *)
(* lemmas. The main frame (from stackpointer + fb) is laid out as in the     *)
(* code: acc 0, sel 336, the table of P 560, the digits of n 2352 and of m   *)
(* 2801, 3256 bytes in all.                                                  *)
(* ------------------------------------------------------------------------- *)

type edwards448_dm_config =
  {dm_tmc : thm;
   dm_exec : thm * thm option array;
   dm_len : int;
   dm_routines : thm;
   dm_roff : int;
   dm_recode : thm;
   dm_dbl : thm;
   dm_add : thm;
   dm_madd : thm;
   dm_selp : thm;
   dm_selb : thm;
   dm_storent : thm;
   dm_mul : int * thm * thm;
   dm_inv : int * thm * thm;
   dm_fb : int;
   dm_data : thm;
   dm_bytes_loaded : thm;
   dm_table : thm};;

(* Instantiate `fb + k` (k a numeral) and `fb` in a term. *)

let edwards448_dm_frame fb =
  let rec inst tm =
    match tm with
      Comb(Comb(Const("+",_),Var("fb",_)),k) ->
        mk_small_numeral(fb + dest_small_numeral k)
    | Var("fb",_) -> mk_small_numeral fb
    | Comb(s,t) -> mk_comb(inst s,inst t)
    | Abs(v,b) -> mk_abs(v,inst b)
    | _ -> tm in
  inst;;

let edwards448_dm_inst cfg tm =
  edwards448_dm_frame cfg.dm_fb
   (subst [mk_small_numeral cfg.dm_len,`len:num`;
           fst(strip_comb(lhs(snd(strip_forall(concl cfg.dm_tmc))))),
           `tmc:num->num->byte list`;
           lhs(concl cfg.dm_data),`data:byte list`] tm);;

(* The calls in the main code: the routines of the blob and the local mul    *)
(* and inv copies, by subroutine simulation at the state number argument.   *)

let edwards448_dm_call_tacs cfg =
  let tmc' = SPECL [`pc:num`; `tables:num`] cfg.dm_tmc
  and execth = cfg.dm_exec and mc = cfg.dm_routines in
  let pcr = mk_binop `(+):num->num->num` `pc:num`
                     (mk_small_numeral cfg.dm_roff) in
  let rsim th args = X86_SUBROUTINE_SIM_TAC (tmc',execth,cfg.dm_roff,mc,th)
                       (args @ [pcr; `read RSP s`;
                                `read (memory :> bytes64(read RSP s)) s`]) in
  let rd k = subst [mk_small_numeral k,`k:num`]
   `read(memory :> bytes(word_add (read RSP s) (word k),8 * 7)) s` in
  let rcx k = if k = 0 then `read(memory :> bytes(read RCX s,8 * 7)) s` else
              subst [mk_small_numeral k,`k:num`]
   `read(memory :> bytes(word_add (read RCX s) (word k),8 * 7)) s` in
  let lsim (off,tmc,th) args =
    X86_SUBROUTINE_SIM_TAC (tmc',execth,off,tmc,th)
     (args @ [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
              `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]) in
  let recsim w k =
    X86_SUBROUTINE_SIM_TAC (tmc',execth,cfg.dm_roff,mc,cfg.dm_recode)
     [`read RDI s`; `read RSI s`; w; k; pcr; `read RSP s`;
      `read (memory :> bytes64(read RSP s)) s`; `read events s`] in
  (recsim,
   rsim cfg.dm_dbl (map rd [8;64;120]),
   rsim cfg.dm_add (map rd [8;64;120;176;344;400;456;512]),
   rsim cfg.dm_madd (map rd [8;64;120;176;344;400;456]),
   rsim cfg.dm_selp [`read RCX s`; `read R9 s`; rcx 0; rcx 56; rcx 112; rcx 168],
   rsim cfg.dm_selb [`read RCX s`; `read R9 s`; rcx 0; rcx 56; rcx 112],
   rsim cfg.dm_storent
    [`read RDI s`; `read RDX s`; rd 8; rd 64; rd 120; rd 176;
     `read(memory :> bytes(read RDX s,8 * 7)) s`],
   lsim cfg.dm_mul
    [`read RDI s`; `read RSI s`; `read RDX s`;
     `read(memory :> bytes(read RSI s,8 * 7)) s`;
     `read(memory :> bytes(read RDX s,8 * 7)) s`],
   lsim cfg.dm_inv
    [`read RDI s`; `read RSI s`; `read(memory :> bytes(read RSI s,8 * 7)) s`]);;

(* Names for the 7-word values at the frame offsets (fb + off) in state n. *)

let EDWARDS448_DM_ABBREV_TAC fb n names offs =
  MAP_EVERY (fun (nm,off) ->
    let sv = mk_var("s"^string_of_int n,`:x86state`) in
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      vsubst [mk_small_numeral (fb + off),`off:num`; sv,`s:x86state`]
       `read (memory :> bytes(word_add stackpointer (word off),8 * 7)) s`)))
   (zip names offs);;

(* ------------------------------------------------------------------------- *)
(* The code offsets of the main code (the same in both functions, whose     *)
(* main codes differ only in the call targets): the end of the recoding     *)
(* (after the table pointer), the start of the main loop (the accumulator   *)
(* initialization), the loop head, the two digit labels, the loop branch,   *)
(* the end of the loop and the start of the epilogue.                        *)
(* ------------------------------------------------------------------------- *)

let edwards448_dm_pre = 0x110
and edwards448_dm_mlinit = 0x3b8
and edwards448_dm_loop = 0x44e
and edwards448_dm_skipp = 0x4b8
and edwards448_dm_skipb = 0x51a
and edwards448_dm_back = 0x51e
and edwards448_dm_mlend = 0x524
and edwards448_dm_end = 0x560;;

let edwards448_dm_pcoff n =
  mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral n);;

let edwards448_dm_offs tm =
  subst [mk_small_numeral edwards448_dm_pre,`pre:num`;
         mk_small_numeral edwards448_dm_mlinit,`mlinit:num`;
         mk_small_numeral edwards448_dm_mlend,`mlend:num`;
         mk_small_numeral edwards448_dm_end,`endpc:num`] tm;;

(* ------------------------------------------------------------------------- *)
(* The table of P, pc + pre .. pc + mlinit.                                  *)
(* ------------------------------------------------------------------------- *)

let edwards448_dm_precomp_goal cfg =
  edwards448_dm_inst cfg (edwards448_dm_offs
 `!ok P x y point tables pc stackpointer.
     nonoverlapping (stackpointer,fb + 3256) (word pc,len) /\
     nonoverlapping (stackpointer,fb + 3256) (word tables,10808) /\
     nonoverlapping (point,112) (stackpointer,fb + 3256) /\
     paired (modular_decode (448,p_448)) (x,y) = P /\
     (ok ==> P IN group_carrier edwards448_group)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) (tmc pc tables) /\
               read RIP s = word(pc + pre) /\
               read RSP s = word_add stackpointer (word fb) /\
               read RBX s = word tables /\
               read R14 s = point /\
               read (memory :> bytes(word tables,10808)) s =
               num_of_bytelist data /\
               bignum_from_memory (point,7) s = x /\
               bignum_from_memory (word_add point (word 56),7) s = y)
          (\s. read RIP s = word(pc + mlinit) /\
               read RSP s = word_add stackpointer (word fb) /\
               edwards448_dm_ptable ok P
                (read (memory :> bytes(word_add stackpointer (word(fb + 560)),
                                       1792)) s))
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,fb + 2352)])`);;

(* The state number of the current state. *)

let edwards448_dm_n (asl,w) = edwards448_cb_state_num (asl,w);;

(* The 7-word value 1 written by mov qword [rsp+k],1 and six zero stores. *)

let EDWARDS448_DM_ONE_TAC fb (asl,w) =
  let n = edwards448_dm_n (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let tm = vsubst [mk_small_numeral(fb + 112),`k:num`; sv,`s:x86state`]
    `read (memory :> bytes(word_add stackpointer (word k),8 * 7)) s = 1` in
  (SUBGOAL_THEN tm ASSUME_TAC THENL
    [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
     REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_REDUCE_CONV THEN
     CONV_TAC NUM_REDUCE_CONV;
     ALL_TAC]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The main loop, pc + mlinit (the neutral point) .. pc + mlend, with its    *)
(* body segments: the doubling and the P digit (loop head .. skipp), the B  *)
(* digit (skipp .. skipb) and the counter (skipb .. the loop branch).        *)
(* ------------------------------------------------------------------------- *)

let edwards448_dm_mframe =
 `read RSP s = word_add stackpointer (word fb) /\
  read RBX s = word tables /\
  read R12 s = word_add stackpointer (word(fb + 2352)) /\
  read R13 s = word_add stackpointer (word(fb + 2801)) /\
  read (memory :> bytes(word tables,10808)) s = num_of_bytelist data /\
  read (memory :> bytes(word_add stackpointer (word(fb + 2352)),449)) s =
    wnaf_bytes 5 n 449 /\
  read (memory :> bytes(word_add stackpointer (word(fb + 2801)),449)) s =
    wnaf_bytes 8 m 449 /\
  read (memory :> bytes(word_add stackpointer (word(fb + 560)),1792)) s =
    ptv`;;

let edwards448_dm_acc3 =
 `(read (memory :> bytes(word_add stackpointer (word fb),8 * 7)) s,
   read (memory :> bytes(word_add stackpointer (word(fb + 56)),8 * 7)) s,
   read (memory :> bytes(word_add stackpointer (word(fb + 112)),8 * 7)) s)`;;

let edwards448_dm_acc4 =
 `(read (memory :> bytes(word_add stackpointer (word fb),8 * 7)) s,
   read (memory :> bytes(word_add stackpointer (word(fb + 56)),8 * 7)) s,
   read (memory :> bytes(word_add stackpointer (word(fb + 112)),8 * 7)) s,
   (read (memory :> bytes(word_add stackpointer (word(fb + 224)),8 * 7)) s *
    read (memory :> bytes(word_add stackpointer (word(fb + 280)),8 * 7)) s)
   MOD p_448)`;;

let edwards448_dm_accpt a b =
  subst [a,`a:int`; b,`b:int`]
   `group_mul edwards448_group (group_zpow edwards448_group P a)
                               (group_zpow edwards448_group F_448 b)`;;

let edwards448_dm_loopinv cfg =
  edwards448_dm_inst cfg
   (list_mk_abs([`i:num`; `s:x86state`],
     mk_conj(list_mk_conj
       (conjuncts edwards448_dm_mframe @
        [`read RBP s = word_sub (word i) (word 1)`;
         mk_imp(`ok:bool`,
          list_mk_comb(`edwards448_projective`,
           [edwards448_dm_accpt `wnaf_top448 5 n i` `wnaf_top448 8 m i`;
            edwards448_dm_acc3]))]),
       `read CF s <=> i = 0`)));;

let edwards448_dm_mid cfg a b =
  edwards448_dm_inst cfg
   (mk_abs(`s:x86state`,
     list_mk_conj
      (conjuncts edwards448_dm_mframe @
       [`read RBP s = word i`;
        mk_imp(`ok:bool`,
         list_mk_comb(`edwards448_exprojective`,
          [edwards448_dm_accpt a b; edwards448_dm_acc4]))])));;

let edwards448_dm_mainloop_goal cfg =
  edwards448_dm_inst cfg (edwards448_dm_offs
 `!ok P n m ptv tables pc stackpointer.
     nonoverlapping (stackpointer,fb + 3256) (word pc,len) /\
     nonoverlapping (stackpointer,fb + 3256) (word tables,10808) /\
     n < 2 EXP 448 /\ m < 2 EXP 448 /\
     (ok ==> P IN group_carrier edwards448_group) /\
     edwards448_dm_ptable ok P ptv
     ==> ensures x86
          (\s. bytes_loaded s (word pc) (tmc pc tables) /\
               read RIP s = word(pc + mlinit) /\
               read RSP s = word_add stackpointer (word fb) /\
               read RBX s = word tables /\
               read (memory :> bytes(word tables,10808)) s =
               num_of_bytelist data /\
               read (memory :> bytes(word_add stackpointer (word(fb + 2352)),
                                     449)) s =
               wnaf_bytes 5 n 449 /\
               read (memory :> bytes(word_add stackpointer (word(fb + 2801)),
                                     449)) s =
               wnaf_bytes 8 m 449 /\
               read (memory :> bytes(word_add stackpointer (word(fb + 560)),
                                     1792)) s = ptv)
          (\s. read RIP s = word(pc + mlend) /\
               read RSP s = word_add stackpointer (word fb) /\
               (ok ==> edwards448_projective
                        (group_mul edwards448_group
                          (group_pow edwards448_group P n)
                          (group_pow edwards448_group F_448 m))
                        (read (memory :> bytes(word_add stackpointer
                                (word fb),8 * 7)) s,
                         read (memory :> bytes(word_add stackpointer
                                (word(fb + 56)),8 * 7)) s,
                         read (memory :> bytes(word_add stackpointer
                                (word(fb + 112)),8 * 7)) s)))
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11;
                      RBP; R12; R13] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,fb + 560)])`);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the steps of the loop.                                        *)
(* ------------------------------------------------------------------------- *)

let edwards448_dm_sv n = mk_var("s"^string_of_int n,`:x86state`);;

(* Replace the assumption read r s_n = ... by read r s_n = tm, by tac. *)

let EDWARDS448_DM_REG_TAC r n tm (tac:tactic) =
  let ltm = vsubst [edwards448_dm_sv n,`s:x86state`]
    (mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,r),
             `s:x86state`)) in
  SUBGOAL_THEN (mk_eq(ltm,tm)) MP_TAC THENL [tac; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = ltm)) THEN
  DISCH_TAC;;

(* Ghosts for the 7-word values at the frame offsets, then the initial      *)
(* state.                                                                    *)

let EDWARDS448_DM_GHOST_TAC fb names offs =
  MAP_EVERY (fun (nm,off) ->
    GHOST_INTRO_TAC (mk_var(nm,`:num`))
     (vsubst [mk_small_numeral (fb + off),`off:num`]
       `\s. read (memory :> bytes(word_add stackpointer (word off),8 * 7)) s`))
   (zip names offs) THEN
  ENSURES_INIT_TAC "s0";;

(* The digit of width w of k at the digit array a, at the movzx (state n + 1,
   the next instruction), then the test and the branch (states n + 2, n + 3)
   with the branch condition as wnaf_digit w k i = &0. *)

let EDWARDS448_DM_DIGIT_LOAD_TAC execth w k a n =
  let bth = prove(vsubst [w,`w:num`; k,`k:num`] `abs(wnaf_digit w k i) < &128`,
                  MATCH_MP_TAC DMUL_DIGIT_SMALL THEN
                  CONV_TAC NUM_REDUCE_CONV) in
  MP_TAC(SPECL [a; w; k; `449`; `i:num`; edwards448_dm_sv n]
         EDWARDS448_DM_READ_WNAF_BYTE_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  X86_STEPS_TAC execth [n+1;n+2] THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[CONJUNCT1(MATCH_MP EDWARDS448_DM_DIGIT_LOAD bth)] o
    check (can (term_match [] (vsubst [edwards448_dm_sv(n+2),`s:x86state`]
                                 `read ZF s <=> a`)) o concl)) THEN
  X86_STEPS_TAC execth [n+3];;

(* For a nonzero digit, the reload (state n + 1) and the sign extension in   *)
(* the next two instructions: RSI = iword d at state n + 3.                  *)

let EDWARDS448_DM_DIGIT_EXTEND_TAC execth w k a n =
  let bth = prove(vsubst [w,`w:num`; k,`k:num`] `abs(wnaf_digit w k i) < &128`,
                  MATCH_MP_TAC DMUL_DIGIT_SMALL THEN
                  CONV_TAC NUM_REDUCE_CONV) in
  MP_TAC(SPECL [a; w; k; `449`; `i:num`; edwards448_dm_sv n]
         EDWARDS448_DM_READ_WNAF_BYTE_1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  X86_STEPS_TAC execth [n+1;n+2;n+3] THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[CONJUNCT2(MATCH_MP EDWARDS448_DM_DIGIT_LOAD bth)] o
    check (can (term_match [] (vsubst [edwards448_dm_sv(n+3),`s:x86state`]
                                 `read RSI s = a`)) o concl));;

let EDWARDS448_DM_WORD_BITVAL_NE_0 = prove
 (`!b. ~(word(bitval b):int64 = word 0) <=> b`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* After the seven instructions from mov r9,rsi to imul (states n + 1 ..    *)
(* n + 7) for the nonzero digit d = +/-(2 * idx + 1) in RSI: R9 = the sign   *)
(* and RCX = word(sz * idx), sz = 224 (offth = FST EDWARDS448_DM_SIGN_OFFSET) *)
(* or 168 (SND).                                                             *)

let EDWARDS448_DM_SIGN_TAC execth offth sz w k idx n =
  let dtm = list_mk_comb(`wnaf_digit`,[w; k; `i:num`]) in
  let s = edwards448_dm_sv (n+7) in
  let goal = subst [s,`s:x86state`; dtm,`d:int`; idx,`idx:num`;
                    mk_small_numeral sz,`sz:num`]
   `read R9 s = word(bitval((d:int) < &0)) /\
    read RCX s = word(sz * idx)` in
  X86_STEPS_TAC execth ((n+1)--(n+7)) THEN
  SUBGOAL_THEN goal MP_TAC THENL
   [MP_TAC(SPECL [dtm; idx] DMUL_IWORD_SIGNED_ODD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) =
        mk_comb(`iword:int->int64`,dtm))) THEN
    DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    MP_TAC(SPECL [mk_binop `(<):int->int->bool` dtm `&0:int`; idx] offth) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY (fun r ->
    let ltm = vsubst [s,`s:x86state`]
      (mk_comb(mk_comb(`read:(x86state,int64)component->x86state->int64`,r),
               `s:x86state`)) in
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = ltm))) [`R9`; `RCX`] THEN
  STRIP_TAC;;

(* ------------------------------------------------------------------------- *)
(* The end, pc + mlend .. pc + endpc: the inverse of Z into sel and the      *)
(* products X * zi, Y * zi into res.                                         *)
(* ------------------------------------------------------------------------- *)

let edwards448_dm_final_goal cfg =
  edwards448_dm_inst cfg (edwards448_dm_offs
 `!ok Q x y z res (tables:num) pc stackpointer.
     nonoverlapping (stackpointer,fb + 3256) (word pc,len) /\
     nonoverlapping (res,112) (word pc,len) /\
     nonoverlapping (res,112) (stackpointer,fb + 3256) /\
     (ok ==> edwards448_projective Q (x,y,z))
     ==> ensures x86
          (\s. bytes_loaded s (word pc) (tmc pc tables) /\
               read RIP s = word(pc + mlend) /\
               read RSP s = word_add stackpointer (word fb) /\
               read R15 s = res /\
               read (memory :> bytes(word_add stackpointer (word fb),8 * 7)) s =
               x /\
               read (memory :> bytes(word_add stackpointer (word(fb + 56)),
                                     8 * 7)) s = y /\
               read (memory :> bytes(word_add stackpointer (word(fb + 112)),
                                     8 * 7)) s = z)
          (\s. read RIP s = word(pc + endpc) /\
               (ok ==> bignum_pair_from_memory(res,7) s =
                       paired (modular_encode (448,p_448)) Q))
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(res,112);
                      memory :> bytes(stackpointer,fb + 560)])`);;

let EDWARDS448_DM_FINAL_TAC cfg =
  let (_,_,_,_,_,_,_,mulsim,invsim) = edwards448_dm_call_tacs cfg in
  let execth = cfg.dm_exec and fb = cfg.dm_fb in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC execth (1--3) THEN invsim 4 THEN
  ABBREV_TAC(mk_eq(`zi:num`,
    subst [mk_small_numeral(fb + 336),`k:num`]
     `read (memory :> bytes(word_add stackpointer (word k),8 * 7)) s4`)) THEN
  X86_STEPS_TAC execth (5--8) THEN mulsim 9 THEN
  X86_STEPS_TAC execth (10--13) THEN mulsim 14 THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[bignum_pair_from_memory; BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `ok:bool`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP EDWARDS448_DM_AFFINE th]);;

(* ------------------------------------------------------------------------- *)
(* The whole main code, pc + 0x11 (after the register saves) .. pc + endpc.  *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_DM_WORDLIST8_0 = prove
 (`!a0 a1 a2 a3 a4 a5 a6:int64.
     bignum_of_wordlist [a0;a1;a2;a3;a4;a5;a6;word 0] =
     bignum_of_wordlist [a0;a1;a2;a3;a4;a5;a6]`,
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC);;

(* The proof: the copies of the scalars with a zero top word (steps 1..32), *)
(* the two recodings (calls at steps 36 and 41), the table pointer (43),    *)
(* then the three pieces, as subroutine simulations of the main code        *)
(* itself: the table of P (44), the main loop (45) and the end (46), with   *)
(* ok := P IN group_carrier edwards448_group.                               *)

let EDWARDS448_DM_CORRECT_TAC cfg (precomp,mainloop,final) =
  let (recsim,_,_,_,_,_,_,_,_) = edwards448_dm_call_tacs cfg in
  let execth = cfg.dm_exec and fb = cfg.dm_fb in
  let tmc' = SPECL [`pc:num`; `tables:num`] cfg.dm_tmc in
  let psim th args = X86_SUBROUTINE_SIM_TAC (tmc',execth,0,tmc',th) args in
  let w56 = AP_TERM `word:num->int64` (NUM_REDUCE_CONV `8 * 7`) in
  let rd k len = subst [mk_small_numeral(fb + k),`k:num`; len,`len:num`]
    `read (memory :> bytes(word_add stackpointer (word k),len)) s` in
  let scopy k v n =
    vsubst [edwards448_dm_sv n,`s:x86state`] (mk_eq(rd k `8 * 8`,v)) in
  let ok = `P IN group_carrier edwards448_group` in
  MAP_EVERY X_GEN_TAC [`res:int64`; `scalar:int64`; `point:int64`;
                       `bscalar:int64`; `n:num`] THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `y:num`; `m:num`; `tables:num`; `pc:num`;
                       `stackpointer:int64`] THEN
  REWRITE_TAC[ALL; C_ARGUMENTS; NONOVERLAPPING_CLAUSES; SOME_FLAGS;
              cfg.dm_bytes_loaded] THEN
  STRIP_TAC THEN
  ABBREV_TAC `P = paired (modular_decode (448,p_448)) (x,y)` THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[PAIR_EQ; w56] o
    check (fun th -> is_eq(concl th) && is_pair(lhs(concl th)))) THEN
  MP_TAC(SPECL [`7`; `scalar:int64`; `s0:x86state`]
         BIGNUM_FROM_MEMORY_BOUND) THEN
  MP_TAC(SPECL [`7`; `bscalar:int64`; `s0:x86state`]
         BIGNUM_FROM_MEMORY_BOUND) THEN
  ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES; ARITH_RULE `64 * 7 = 448`] THEN
  REPEAT DISCH_TAC THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 7)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes (bscalar,8 * 7)) s0` THEN
  X86_STEPS_TAC execth (1--36) THEN
  SUBGOAL_THEN (scopy 560 `n:num` 36) ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[EDWARDS448_DM_WORDLIST8_0];
    ALL_TAC] THEN
  recsim `5` `n:num` 37 THEN
  X86_STEPS_TAC execth (38--41) THEN
  SUBGOAL_THEN (scopy 624 `m:num` 41) ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[EDWARDS448_DM_WORDLIST8_0];
    ALL_TAC] THEN
  recsim `8` `m:num` 42 THEN
  X86_STEPS_TAC execth [43] THEN
  FIRST_X_ASSUM(MP_TAC o
    check (can (term_match [] `read RBX s43 = a`) o concl)) THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  psim precomp [ok; `P:int#int`; `x:num`; `y:num`; `point:int64`;
                `tables:num`; `pc:num`; `stackpointer:int64`] 44 THEN
  psim mainloop [ok; `P:int#int`; `n:num`; `m:num`; rd 560 `1792`;
                 `tables:num`; `pc:num`; `stackpointer:int64`] 45 THEN
  psim final
   [ok; `group_mul edwards448_group (group_pow edwards448_group P n)
                   (group_pow edwards448_group F_448 m)`;
    rd 0 `8 * 7`; rd 56 `8 * 7`; rd 112 `8 * 7`;
    `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`] 46 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P':int#int` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = ok)) THEN
  FIRST_ASSUM ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* The proof of the table of P.                                              *)
(* ------------------------------------------------------------------------- *)

(* The hypotheses of a step lemma, from the assumptions: exactly, up to     *)
(* matching, or by rewriting with them.                                      *)

let EDWARDS448_DM_ANTS_TAC =
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM MATCH_ACCEPT_TAC;
         ASM_REWRITE_TAC[] THEN NO_TAC];;

let EDWARDS448_DM_PTABLE_FINAL_TAC fb n =
  let s = edwards448_dm_sv n in
  let ptv = vsubst [s,`s:x86state`; mk_small_numeral(fb + 560),`k:num`]
    `read (memory :> bytes(word_add stackpointer (word k),1792)) s` in
  REWRITE_TAC[edwards448_dm_ptable] THEN CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun i ->
    MP_TAC(REWRITE_RULE[] (CONV_RULE NUM_REDUCE_CONV
     (SPECL [`stackpointer:int64`; mk_small_numeral(fb + 560); ptv;
             mk_small_numeral i; s] EDWARDS448_DM_READ_PENTRY)))) (0--7) THEN
  REPEAT(DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])) THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  ASM_REWRITE_TAC[];;

let EDWARDS448_DM_PRECOMP_TAC cfg =
  let (_,dblsim,addsim,_,_,_,stsim,mulsim,_) = edwards448_dm_call_tacs cfg in
  let execth = cfg.dm_exec and fb = cfg.dm_fb in
  let abv = EDWARDS448_DM_ABBREV_TAC fb in
  let steps l = X86_STEPS_TAC execth l in
  let v s = mk_var(s,`:num`) in
  let gpow k = mk_comb(`group_pow edwards448_group P`,mk_small_numeral k) in
  let sp k = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                             `stackpointer:int64`),
                     mk_comb(`word:num->int64`,mk_small_numeral(fb + k))) in
  (* The value facts v = ... of the field operations are wrapped, so that   *)
  (* the simulations do not expand the named values; they are unwrapped     *)
  (* locally to apply the lemmas.                                            *)
  let wrap names = MAP_EVERY EDWARDS448_CB_WRAP_TAC names in
  let unwrap_tac = RULE_ASSUM_TAC(REWRITE_RULE[edwards448_cb_val]) in
  let ants_tac = unwrap_tac THEN ASM_REWRITE_TAC[] in
  (* The load of P: states n + 1 .. n + 23, X, Y, T named with suffix sfx,   *)
  (* then the representation of group_pow P 1.                              *)
  let load n sfx =
    steps ((n+1)--(n+8)) THEN EDWARDS448_DM_ONE_TAC fb THEN
    steps ((n+9)--(n+12)) THEN mulsim (n+13) THEN
    abv (n+13) ["LX"^sfx] [0] THEN wrap ["LX"^sfx] THEN
    steps ((n+14)--(n+17)) THEN mulsim (n+18) THEN
    abv (n+18) ["LY"^sfx] [56] THEN wrap ["LY"^sfx] THEN
    steps ((n+19)--(n+22)) THEN mulsim (n+23) THEN
    abv (n+23) ["LT"^sfx] [168] THEN wrap ["LT"^sfx] THEN
    MP_TAC(SPECL [`P:int#int`; `x:num`; `y:num`; v("LX"^sfx); v("LY"^sfx);
                  v("LT"^sfx)] EDWARDS448_DM_LOADPT) THEN
    ANTS_TAC THENL [ants_tac; DISCH_TAC] THEN
    MP_TAC(SPECL [`ok:bool`; `P:int#int`;
                  edwards448_cb_mk_tuple
                   [v("LX"^sfx); v("LY"^sfx); `1`; v("LT"^sfx)]]
                 EDWARDS448_DM_POW1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] in
  (* The store of the accumulator into dst (offset k of the frame): states  *)
  (* n + 1 .. n + 4 with K named kn, then the entry representation.         *)
  let store n k kn q (x,y,z,t) =
    steps ((n+1)--(n+3)) THEN stsim (n+4) THEN
    ABBREV_TAC(mk_eq(v kn,
      vsubst [sp(k + 168),`a:int64`; edwards448_dm_sv(n+4),`s:x86state`]
       `read (memory :> bytes(a,8 * 7)) s`)) THEN
    wrap [kn] THEN
    MP_TAC(SPECL [`ok:bool`; q; x; y; z; t; v kn] EDWARDS448_DM_STORE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ants_tac];
      DISCH_TAC] in
  let tmul n tn q (x,y,z,e,h) =
    steps ((n+1)--(n+4)) THEN mulsim (n+5) THEN abv (n+5) [tn] [168] THEN
    wrap [tn] THEN
    MP_TAC(SPECL [`ok:bool`; q; x; y; z; e; h; v tn] EDWARDS448_DM_TMUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ants_tac];
      DISCH_TAC] in
  (* Block j = 1 .. 7: entry j := entry (j - 1) + 2 P at states b + 1 ..   *)
  (* b + 11, b = 61 + 11 * (j - 1).                                         *)
  let block j (ax,ay,az,at) =
    let b = 61 + 11 * (j - 1) in
    let nm s = s ^ string_of_int j in
    steps [b+1] THEN
    addsim (b+2) THEN
    abv (b+2) [nm "px"; nm "py"; nm "pz"; nm "pe"; nm "ph"]
              [0;56;112;224;280] THEN
    MP_TAC(CONV_RULE NUM_REDUCE_CONV
     (SPECL [`ok:bool`; `P:int#int`; mk_small_numeral(j - 1); ax; ay; az; at;
             `qx:num`; `qy:num`; `qz:num`; `qk:num`;
             v(nm "px"); v(nm "py"); v(nm "pz"); v(nm "pe"); v(nm "ph")]
            EDWARDS448_DM_PRE_ADD)) THEN
    ANTS_TAC THENL
     [EDWARDS448_DM_ANTS_TAC;
      DISCH_TAC] THEN
    tmul (b+2) (nm "pt") (gpow(2 * j + 1))
      (v(nm "px"),v(nm "py"),v(nm "pz"),v(nm "pe"),v(nm "ph")) THEN
    store (b+7) (560 + 224 * j) (nm "pk") (gpow(2 * j + 1))
      (v(nm "px"),v(nm "py"),v(nm "pz"),v(nm "pt")) in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  (* The value d_448 at the end of the table of B *)
  MP_TAC(INST [`word tables:int64`,`wpc:int64`; `s0:x86state`,`s:x86state`]
         cfg.dm_table) THEN
  ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  (* P, its extended form and entry 0 *)
  load 0 "" THEN
  store 23 560 "pk0" (gpow 1) (`LX:num`,`LY:num`,`1`,`LT:num`) THEN
  (* 2 P into sel *)
  steps [28] THEN dblsim 29 THEN
  abv 29 ["qx";"qy";"qz";"qe";"qh"] [0;56;112;224;280] THEN
  MP_TAC(SPECL [`ok:bool`; `P:int#int`; `LX:num`; `LY:num`; `1`; `LT:num`;
                `qx:num`; `qy:num`; `qz:num`; `qe:num`; `qh:num`]
               EDWARDS448_DM_PRE_DBL) THEN
  ANTS_TAC THENL
   [EDWARDS448_DM_ANTS_TAC;
    DISCH_TAC] THEN
  tmul 29 "qt" (gpow 2) (`qx:num`,`qy:num`,`qz:num`,`qe:num`,`qh:num`) THEN
  store 34 336 "qk" (gpow 2) (`qx:num`,`qy:num`,`qz:num`,`qt:num`) THEN
  (* P again *)
  load 38 "2" THEN
  (* the odd multiples 3 P, ..., 15 P into entries 1, ..., 7 *)
  block 1 (`LX2:num`,`LY2:num`,`1`,`LT2:num`) THEN
  EVERY (map (fun j ->
    let v s = mk_var(s ^ string_of_int j,`:num`) in
    block (j + 1) (v "px",v "py",v "pz",v "pt")) (1--6)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  EDWARDS448_DM_PTABLE_FINAL_TAC fb 138;;

(* ------------------------------------------------------------------------- *)
(* The main loop proof.                                                      *)
(* ------------------------------------------------------------------------- *)

(* Simulation of a routine of the blob with explicit arguments (before the  *)
(* pc, stackpointer and return address ones).                                *)

let EDWARDS448_DM_RSIM cfg th args =
  let tmc' = SPECL [`pc:num`; `tables:num`] cfg.dm_tmc in
  let pcr = mk_binop `(+):num->num->num` `pc:num`
                     (mk_small_numeral cfg.dm_roff) in
  X86_SUBROUTINE_SIM_TAC (tmc',cfg.dm_exec,cfg.dm_roff,cfg.dm_routines,th)
   (args @ [pcr; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]);;

let EDWARDS448_DM_INT_TOP_STEP = prove
 (`!w k i. i < 449
           ==> wnaf_top448 w k i =
               &2 * wnaf_top448 w k (i + 1) + wnaf_digit w k i`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC WNAF_TOP448_STEP THEN ASM_ARITH_TAC);;

(* Rewrite the (conditional) RIP of state n with the theorems ths, keeping   *)
(* the new assumption free of hypotheses (X86_THM would not instantiate its  *)
(* own variables if they were free in those hypotheses).                     *)

let EDWARDS448_DM_RIP_TAC n ths =
  let pat = vsubst [edwards448_dm_sv n,`s:x86state`] `read RIP s = a` in
  FIRST_X_ASSUM(MP_TAC o check (can (term_match [] pat) o concl)) THEN
  REWRITE_TAC ths THEN DISCH_TAC;;

let EDWARDS448_DM_MAINLOOP_TAC cfg =
  let (_,_,_,_,_,_,_,mulsim,_) = edwards448_dm_call_tacs cfg in
  let execth = cfg.dm_exec and fb = cfg.dm_fb in
  let abv = EDWARDS448_DM_ABBREV_TAC fb in
  let steps l = X86_STEPS_TAC execth l in
  let sp k = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                             `stackpointer:int64`),
                     mk_comb(`word:num->int64`,mk_small_numeral(fb + k))) in
  let ndig = sp 2352 and mdig = sp 2801 in
  let wrap names = MAP_EVERY EDWARDS448_CB_WRAP_TAC names in
  let unwrap_tac = RULE_ASSUM_TAC(REWRITE_RULE[edwards448_cb_val]) in
  let ants_tac = unwrap_tac THEN ASM_REWRITE_TAC[] in
  let dblsim = EDWARDS448_DM_RSIM cfg cfg.dm_dbl [`x:num`; `y:num`; `z:num`]
  and addsim = EDWARDS448_DM_RSIM cfg cfg.dm_add
                [`dx2:num`; `dy2:num`; `dz2:num`; `dt2:num`;
                 `sx2:num`; `pey:num`; `pez:num`; `sk2:num`]
  and maddsim = EDWARDS448_DM_RSIM cfg cfg.dm_madd
                [`x:num`; `y:num`; `z:num`; `bt2:num`;
                 `bx2:num`; `bey:num`; `bk2:num`] in
  let selpsim = EDWARDS448_DM_RSIM cfg cfg.dm_selp
   [`read RCX s`; `read R9 s`; `pex:num`; `pey:num`; `pez:num`; `pek:num`]
  and selbsim = EDWARDS448_DM_RSIM cfg cfg.dm_selb
   [`read RCX s`; `read R9 s`; `bex:num`; `bey:num`; `bek:num`] in
  let accpt a b = edwards448_dm_accpt a b in
  let final_tac =
    ENSURES_FINAL_STATE_TAC THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN ASM_REWRITE_TAC[] in
  (* The doubling and the P digit: loop head .. skipp *)
  let pseg =
    EDWARDS448_DM_GHOST_TAC fb ["x";"y";"z"] [0;56;112] THEN
    steps [1] THEN dblsim 2 THEN
    abv 2 ["dx2";"dy2";"dz2";"de2";"dh2"] [0;56;112;224;280] THEN
    MP_TAC(SPECL [`ok:bool`; `P:int#int`; `wnaf_top448 5 n (i + 1)`;
                  `wnaf_top448 8 m (i + 1)`; `x:num`; `y:num`; `z:num`;
                  `dx2:num`; `dy2:num`; `dz2:num`; `de2:num`; `dh2:num`]
                 EDWARDS448_DM_LOOP_DBL) THEN
    ANTS_TAC THENL [EDWARDS448_DM_ANTS_TAC; DISCH_TAC] THEN
    EDWARDS448_DM_DIGIT_LOAD_TAC execth `5` `n:num` ndig 2 THEN
    MP_TAC(SPECL [`5`; `n:num`; `i:num`] EDWARDS448_DM_INT_TOP_STEP) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `wnaf_digit 5 n i = &0` THENL
     [EDWARDS448_DM_RIP_TAC 5 [ASSUME `wnaf_digit 5 n i = &0`] THEN
      final_tac THEN ASM_REWRITE_TAC[INT_ADD_RID];
      ALL_TAC] THEN
    EDWARDS448_DM_RIP_TAC 5 [ASSUME `~(wnaf_digit 5 n i = &0)`] THEN
    MP_TAC(SPECL [`5`; `n:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `idx:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
    steps (6--9) THEN mulsim 10 THEN abv 10 ["dt2"] [168] THEN wrap ["dt2"] THEN
    MP_TAC(SPECL [`ok:bool`;
                  accpt `&2 * wnaf_top448 5 n (i + 1)`
                        `&2 * wnaf_top448 8 m (i + 1)`;
                  `dx2:num`; `dy2:num`; `dz2:num`; `de2:num`; `dh2:num`;
                  `dt2:num`] EDWARDS448_DM_TMUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ants_tac];
      DISCH_TAC] THEN
    EDWARDS448_DM_DIGIT_EXTEND_TAC execth `5` `n:num` ndig 10 THEN
    EDWARDS448_DM_SIGN_TAC execth (fst EDWARDS448_DM_SIGN_OFFSET) 224
      `5` `n:num` `idx:num` 13 THEN
    steps [21] THEN
    EDWARDS448_DM_REG_TAC `RCX` 21
     (subst [mk_small_numeral(fb + 560),`k:num`]
       `word_add stackpointer (word(k + 224 * idx)):int64`)
     (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE) THEN
    steps [22] THEN
    MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral(fb + 560); `ptv:num`;
                  `idx:num`; `s22:x86state`] EDWARDS448_DM_READ_PENTRY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      STRIP_TAC] THEN
    ABBREV_TAC `pex = edwards448_dm_tent ptv idx 0` THEN
    ABBREV_TAC `pey = edwards448_dm_tent ptv idx 1` THEN
    ABBREV_TAC `pez = edwards448_dm_tent ptv idx 2` THEN
    ABBREV_TAC `pek = edwards448_dm_tent ptv idx 3` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_ASSOC]) THEN
    selpsim 23 THEN
    abv 23 ["sx2";"sk2"] [336;504] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EDWARDS448_DM_WORD_BITVAL_NE_0]) THEN
    MP_TAC(SPECL [`ok:bool`; `group_pow edwards448_group P (2 * idx + 1)`;
                  `pex:num`; `pey:num`; `pez:num`; `pek:num`;
                  `sx2:num`; `sk2:num`; `wnaf_digit 5 n i < &0`]
                 EDWARDS448_DM_PSEL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `idx:num` o
        GEN_REWRITE_RULE I [edwards448_dm_ptable]) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
      DISCH_TAC] THEN
    steps [24] THEN addsim 25 THEN
    abv 25 ["ax2";"ay2";"az2";"ae2";"ah2"] [0;56;112;224;280] THEN
    MP_TAC(SPECL [`ok:bool`; `P:int#int`; `&2 * wnaf_top448 5 n (i + 1)`;
                  `&2 * wnaf_top448 8 m (i + 1)`; `wnaf_digit 5 n i`;
                  `idx:num`; `dx2:num`; `dy2:num`; `dz2:num`; `dt2:num`;
                  `sx2:num`; `pey:num`; `pez:num`; `sk2:num`;
                  `ax2:num`; `ay2:num`; `az2:num`; `ae2:num`; `ah2:num`]
                 EDWARDS448_DM_LOOP_PADD) THEN
    ANTS_TAC THENL [EDWARDS448_DM_ANTS_TAC; DISCH_TAC] THEN
    final_tac in
  (* The B digit: skipp .. skipb *)
  let bseg =
    EDWARDS448_DM_GHOST_TAC fb ["x";"y";"z";"e";"h"] [0;56;112;224;280] THEN
    EDWARDS448_DM_DIGIT_LOAD_TAC execth `8` `m:num` mdig 0 THEN
    MP_TAC(SPECL [`8`; `m:num`; `i:num`] EDWARDS448_DM_INT_TOP_STEP) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
    ASM_CASES_TAC `wnaf_digit 8 m i = &0` THENL
     [EDWARDS448_DM_RIP_TAC 3 [ASSUME `wnaf_digit 8 m i = &0`] THEN
      final_tac THEN ASM_REWRITE_TAC[INT_ADD_RID];
      ALL_TAC] THEN
    EDWARDS448_DM_RIP_TAC 3 [ASSUME `~(wnaf_digit 8 m i = &0)`] THEN
    MP_TAC(SPECL [`8`; `m:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `idx:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
    steps (4--7) THEN mulsim 8 THEN abv 8 ["bt2"] [168] THEN wrap ["bt2"] THEN
    MP_TAC(SPECL [`ok:bool`;
                  accpt `wnaf_top448 5 n i` `&2 * wnaf_top448 8 m (i + 1)`;
                  `x:num`; `y:num`; `z:num`; `e:num`; `h:num`; `bt2:num`]
                 EDWARDS448_DM_TMUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ants_tac];
      DISCH_TAC] THEN
    EDWARDS448_DM_DIGIT_EXTEND_TAC execth `8` `m:num` mdig 8 THEN
    EDWARDS448_DM_SIGN_TAC execth (snd EDWARDS448_DM_SIGN_OFFSET) 168
      `8` `m:num` `idx:num` 11 THEN
    steps [19] THEN
    EDWARDS448_DM_REG_TAC `RCX` 19
      `word_add (word tables) (word(168 * idx)):int64`
     (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE) THEN
    steps [20] THEN
    MP_TAC(INST [`word tables:int64`,`wpc:int64`; `s20:x86state`,`s:x86state`]
            cfg.dm_table) THEN
    ASM_REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
    DISCH_THEN(MP_TAC o SPEC `idx:num` o CONJUNCT1) THEN
    ANTS_TAC THENL
     [ASM_ARITH_TAC;
      DISCH_TAC] THEN
    ABBREV_TAC `bex = read (memory :> bytes(word_add (word tables)
                       (word(168 * idx)),8 * 7)) s20` THEN
    ABBREV_TAC `bey = read (memory :> bytes(word_add (word tables)
                       (word(168 * idx + 56)),8 * 7)) s20` THEN
    ABBREV_TAC `bek = read (memory :> bytes(word_add (word tables)
                       (word(168 * idx + 112)),8 * 7)) s20` THEN
    selbsim 21 THEN
    abv 21 ["bx2";"bk2"] [336;448] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[EDWARDS448_DM_WORD_BITVAL_NE_0]) THEN
    MP_TAC(SPECL [`group_pow edwards448_group F_448 (2 * idx + 1)`;
                  `bex:num`; `bey:num`; `bek:num`; `bx2:num`; `bk2:num`;
                  `wnaf_digit 8 m i < &0`] EDWARDS448_DM_BSEL) THEN
    ANTS_TAC THENL [EDWARDS448_DM_ANTS_TAC; DISCH_TAC] THEN
    steps [22] THEN maddsim 23 THEN
    abv 23 ["mx2";"my2";"mz2";"me2";"mh2"] [0;56;112;224;280] THEN
    MP_TAC(SPECL [`ok:bool`; `P:int#int`; `wnaf_top448 5 n i`;
                  `&2 * wnaf_top448 8 m (i + 1)`; `wnaf_digit 8 m i`;
                  `idx:num`; `x:num`; `y:num`; `z:num`; `bt2:num`;
                  `bx2:num`; `bey:num`; `bk2:num`;
                  `mx2:num`; `my2:num`; `mz2:num`; `me2:num`; `mh2:num`]
                 EDWARDS448_DM_LOOP_BADD) THEN
    ANTS_TAC THENL [EDWARDS448_DM_ANTS_TAC; DISCH_TAC] THEN
    final_tac in
  let next =
    ENSURES_INIT_TAC "s0" THEN steps [1] THEN final_tac THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(ACCEPT_TAC o MATCH_MP EDWARDS448_DM_PROJ);
      ARITH_TAC] in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_WHILE_PDOWN_TAC `449` (edwards448_dm_pcoff edwards448_dm_loop)
    (edwards448_dm_pcoff edwards448_dm_back) (edwards448_dm_loopinv cfg) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization: the neutral point and j := 448 ***)

    ENSURES_INIT_TAC "s0" THEN steps (1--25) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
    REWRITE_TAC[WNAF_TOP448_449; GROUP_ZPOW_0] THEN
    SIMP_TAC[GROUP_MUL_LID; GROUP_ID] THEN DISCH_TAC THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_REDUCE_CONV THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[EDWARDS448_DM_PROJECTIVE_NEUTRAL];

    (*** Loop body: the doubling and the two digits ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_RULE
     `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
    VAL_INT64_TAC `i:num` THEN
    ENSURES_SEQUENCE_TAC (edwards448_dm_pcoff edwards448_dm_skipb)
     (edwards448_dm_mid cfg `wnaf_top448 5 n i` `wnaf_top448 8 m i`) THEN
    CONJ_TAC THENL
     [ENSURES_SEQUENCE_TAC (edwards448_dm_pcoff edwards448_dm_skipp)
       (edwards448_dm_mid cfg `wnaf_top448 5 n i`
                              `&2 * wnaf_top448 8 m (i + 1)`) THEN
      CONJ_TAC THENL [pseg; bseg];
      next];

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN steps [1] THEN final_tac;

    (*** Exit ***)

    ENSURES_INIT_TAC "s0" THEN steps [1] THEN final_tac THEN
    SUBGOAL_THEN `wnaf_top448 5 n 0 = &n /\ wnaf_top448 8 m 0 = &m`
     (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; GROUP_ZPOW_POW])) THENL
     [CONJ_TAC THEN MATCH_MP_TAC WNAF_TOP448_0 THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[]]];;

(* ========================================================================= *)
(* Memory safety. The function is not constant-time, so as for the other     *)
(* VARIABLE_TIME double scalar multiplications only memory safety is proved, *)
(* with postconditions exists e2. read events s = APPEND e2 e /\             *)
(* memaccess_inbounds e2 R W, and the callee theorems are used in that form  *)
(* (DMUL_MEMSAFE_OF_SAFE). The proofs of the segments of the main code       *)
(* follow their correctness proofs.                                          *)
(* ========================================================================= *)

(* The local copies of the field operations: their safety theorems,        *)
(* sharpened as for the correctness theorems, without the trace function.  *)

let EDWARDS448_DM_LOCAL_MS (tmc,noibtth,safeth,stk) =
  DMUL_MEMSAFE_OF_SAFE
   (EDWARDS448_CB_LOCAL_SAFE
     (tmc,noibtth,safeth,`[RBX; RBP; R12; R13; R14; R15]`,stk));;

(* The point operations: reads within the routine frame, the return address *)
(* and the accumulator and selected entry of the caller, writes to the      *)
(* frame, X, Y, Z and E, H.                                                  *)

let edwards448_dm_point_ms_goal mc off frame =
  edwards448_dm_subst mc off frame
 `!e pc stackpointer returnaddress.
     nonoverlapping (word_sub stackpointer (word frame),region)
                    (word pc,LENGTH (mc:byte list))
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read events s = e)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  memaccess_inbounds e2
                   [(word_sub stackpointer (word frame),region)]
                   [(word_sub stackpointer (word frame),frame);
                    (word_add stackpointer (word 8),168);
                    (word_add stackpointer (word 232),112)]))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(word_add stackpointer (word 8),168);
             memory :> bytes(word_add stackpointer (word 232),112);
             memory :> bytes(word_sub stackpointer (word frame),frame)])`;;

(* The selections: reads of the entry (nb bytes at ent), the frame and the  *)
(* caller's frame, writes to sel and the frame.                              *)

let edwards448_dm_sel_ms_goal mc off nb =
  edwards448_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`;
                            mk_small_numeral nb,`nb:num`]
 `!e ent pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word 8),576))
         [(word pc,LENGTH (mc:byte list)); (ent,nb)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RCX s = ent /\
               read events s = e)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  memaccess_inbounds e2
                   [(ent,nb); (word_sub stackpointer (word 8),576)]
                   [(word_add stackpointer (word 344),nb);
                    (word_sub stackpointer (word 8),8)]))
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add stackpointer (word 344),nb);
                      memory :> bytes(word_sub stackpointer (word 8),8)])`);;

(* The store of a table entry. *)

let edwards448_dm_storent_ms_goal mc off =
  edwards448_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
 `!e dst dptr pc stackpointer returnaddress.
     ALL (nonoverlapping (dst,224))
         [(word pc,LENGTH (mc:byte list));
          (word_sub stackpointer (word 120),352); (dptr,56)] /\
     ALL (nonoverlapping (word_sub stackpointer (word 120),352))
         [(word pc,LENGTH (mc:byte list)); (dptr,56)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDI s = dst /\ read RDX s = dptr /\
               read events s = e)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  memaccess_inbounds e2
                   [(dst,224); (dptr,56);
                    (word_sub stackpointer (word 120),352)]
                   [(dst,224); (word_sub stackpointer (word 120),120)]))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(dst,224);
                      memory :> bytes(word_sub stackpointer (word 120),120)])`);;

(* A call of the code at offset off (code subtmc, theorem th, pointer       *)
(* arguments args) of the code (mc,exec), at the state number argument.     *)

let EDWARDS448_DM_MS_CALL_TAC (mc,exec) (off,subtmc,args,th) =
  X86_SUBROUTINE_SIM_TAC (mc,exec,off,subtmc,th)
    ([`read events s`] @ args @
     [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
      `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]);;

(* A routine of the blob (mc,exec) with frame bytes below the return        *)
(* address, stepped to its return, the calls (offset, code, pointer         *)
(* arguments, theorem) simulated by their memory safety theorems.            *)

let EDWARDS448_DM_MS_ROUTINE_TAC (mc,exec) calls frame =
  let tacs = map (fun (off,subtmc,args,th) ->
    edwards448_cb_entry off,
    EDWARDS448_DM_MS_CALL_TAC (mc,exec) (off,subtmc,args,th)) calls in
  REPEAT(W(fun (asl,w) ->
    if name_of(fst(dest_forall w)) = "stackpointer" then NO_TAC
    else GEN_TAC)) THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_SAFE_RUN_TAC exec tacs `returnaddress:int64` THEN
  DMUL_MS_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The main code. The callee theorems are instantiated with `read events s`, *)
(* whose addresses are first normalized as those of the instantiated         *)
(* precondition will be.                                                     *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_DM_NORMALIZE_EVENTS_TAC n =
  let pat = vsubst [edwards448_dm_sv n,`s:x86state`]
                   `read events s = e:(uarch_event)list` in
  TRY(FIRST_X_ASSUM(ASSUME_TAC o
    CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) o
    check (can (term_match [] pat) o concl)));;

(* The memory safety theorems of the routines and of the local mul and inv *)
(* copies, for a configuration: the routine theorems with their blob        *)
(* offsets, and the trimmed-code offsets of the mul and inv copies.         *)

type edwards448_dm_ms_config =
  {ms_dbl : int * thm;
   ms_add : int * thm;
   ms_madd : int * thm;
   ms_selp : int * thm;
   ms_selb : int * thm;
   ms_storent : int * thm;
   ms_mul : int * thm * thm;
   ms_inv : int * thm * thm};;

(* The calls of the main code as (entry, simulation tactic) pairs. *)

let edwards448_dm_ms_calls cfg mcfg =
  let tmc' = SPECL [`pc:num`; `tables:num`] cfg.dm_tmc
  and execth = cfg.dm_exec and roff = cfg.dm_roff in
  let sim off subtmc th args n =
    EDWARDS448_DM_NORMALIZE_EVENTS_TAC (n - 1) THEN
    X86_SUBROUTINE_SIM_TAC (tmc',execth,off,subtmc,th)
     ([`read events s`] @ args @
      [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
       `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]) n in
  let rcall (off,th) args =
    edwards448_cb_entry (roff + off),sim roff cfg.dm_routines th args
  and lcall (off,tmc,th) args = edwards448_cb_entry off,sim off tmc th args in
  [rcall mcfg.ms_dbl [];
   rcall mcfg.ms_add [];
   rcall mcfg.ms_madd [];
   rcall mcfg.ms_selp [`read RCX s`];
   rcall mcfg.ms_selb [`read RCX s`];
   rcall mcfg.ms_storent [`read RDI s`; `read RDX s`];
   lcall mcfg.ms_mul [`read RDI s`; `read RSI s`; `read RDX s`];
   lcall mcfg.ms_inv [`read RDI s`; `read RSI s`]];;

(* The table of P. *)

let edwards448_dm_precomp_ms_goal cfg =
  edwards448_dm_inst cfg (edwards448_dm_offs
 `!point tables pc stackpointer e.
     nonoverlapping (stackpointer,fb + 3256) (word pc,len) /\
     nonoverlapping (stackpointer,fb + 3256) (word tables,10808) /\
     nonoverlapping (point,112) (stackpointer,fb + 3256)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) (tmc pc tables) /\
               read RIP s = word(pc + pre) /\
               read RSP s = word_add stackpointer (word fb) /\
               read RBX s = word tables /\
               read R14 s = point /\
               read events s = e)
          (\s. read RIP s = word(pc + mlinit) /\
               read RSP s = word_add stackpointer (word fb) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2
                  [point,112; word tables,10808; stackpointer,fb + 3256]
                  [stackpointer,fb + 2352])
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,fb + 2352)])`);;

let EDWARDS448_DM_PRECOMP_MS_TAC cfg mcfg =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  EDWARDS448_CB_SAFE_RUN_TAC cfg.dm_exec (edwards448_dm_ms_calls cfg mcfg)
   (edwards448_cb_entry edwards448_dm_mlinit) THEN
  DMUL_MS_FINAL_TAC;;

(* The main loop: the invariant and the midpoints of the body. *)

let edwards448_dm_ms_mframe =
 `read RSP s = word_add stackpointer (word fb) /\
  read RBX s = word tables /\
  read R12 s = word_add stackpointer (word(fb + 2352)) /\
  read R13 s = word_add stackpointer (word(fb + 2801)) /\
  read (memory :> bytes(word_add stackpointer (word(fb + 2352)),449)) s =
    wnaf_bytes 5 n 449 /\
  read (memory :> bytes(word_add stackpointer (word(fb + 2801)),449)) s =
    wnaf_bytes 8 m 449`;;

let edwards448_dm_ms_events =
 `exists ea. read events s = APPEND ea e /\
             memaccess_inbounds ea
              [word tables,10808; stackpointer,fb + 3256]
              [stackpointer,fb + 560]`;;

let edwards448_dm_ms_loopinv cfg =
  edwards448_dm_inst cfg
   (list_mk_abs([`i:num`; `s:x86state`],
     mk_conj(list_mk_conj
       (conjuncts edwards448_dm_ms_mframe @
        [`read RBP s = word_sub (word i) (word 1)`; edwards448_dm_ms_events]),
       `read CF s <=> i = 0`)));;

let edwards448_dm_ms_mid cfg =
  edwards448_dm_inst cfg
   (mk_abs(`s:x86state`,
     list_mk_conj
      (conjuncts edwards448_dm_ms_mframe @
       [`read RBP s = word i`; edwards448_dm_ms_events])));;

let edwards448_dm_mainloop_ms_goal cfg =
  edwards448_dm_inst cfg (edwards448_dm_offs
 `!n m tables pc stackpointer e.
     nonoverlapping (stackpointer,fb + 3256) (word pc,len) /\
     nonoverlapping (stackpointer,fb + 3256) (word tables,10808)
     ==> ensures x86
          (\s. bytes_loaded s (word pc) (tmc pc tables) /\
               read RIP s = word(pc + mlinit) /\
               read RSP s = word_add stackpointer (word fb) /\
               read RBX s = word tables /\
               read (memory :> bytes(word_add stackpointer (word(fb + 2352)),
                                     449)) s =
               wnaf_bytes 5 n 449 /\
               read (memory :> bytes(word_add stackpointer (word(fb + 2801)),
                                     449)) s =
               wnaf_bytes 8 m 449 /\
               read events s = e)
          (\s. read RIP s = word(pc + mlend) /\
               read RSP s = word_add stackpointer (word fb) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2
                  [word tables,10808; stackpointer,fb + 3256]
                  [stackpointer,fb + 560])
          (MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11;
                      RBP; R12; R13] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,fb + 560)])`);;

let EDWARDS448_DM_MAINLOOP_MS_TAC cfg mcfg =
  let execth = cfg.dm_exec and fb = cfg.dm_fb in
  let steps l = X86_STEPS_TAC execth l in
  let calls = edwards448_dm_ms_calls cfg mcfg in
  let call k n = snd(el k calls) n in
  let dblms = call 0 and addms = call 1 and maddms = call 2
  and selpms = call 3 and selbms = call 4 and mulms = call 6 in
  let sp k = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                             `stackpointer:int64`),
                     mk_comb(`word:num->int64`,mk_small_numeral(fb + k))) in
  let ndig = sp 2352 and mdig = sp 2801 in
  let final_tac =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DMUL_MEMSAFE_CONJ_TAC in
  let pseg =
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    steps [1] THEN dblms 2 THEN
    EDWARDS448_DM_DIGIT_LOAD_TAC execth `5` `n:num` ndig 2 THEN
    ASM_CASES_TAC `wnaf_digit 5 n i = &0` THENL
     [EDWARDS448_DM_RIP_TAC 5 [ASSUME `wnaf_digit 5 n i = &0`] THEN
      final_tac;
      ALL_TAC] THEN
    EDWARDS448_DM_RIP_TAC 5 [ASSUME `~(wnaf_digit 5 n i = &0)`] THEN
    MP_TAC(SPECL [`5`; `n:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `idx:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
    steps (6--9) THEN mulms 10 THEN
    EDWARDS448_DM_DIGIT_EXTEND_TAC execth `5` `n:num` ndig 10 THEN
    EDWARDS448_DM_SIGN_TAC execth (fst EDWARDS448_DM_SIGN_OFFSET) 224
      `5` `n:num` `idx:num` 13 THEN
    steps [21] THEN
    EDWARDS448_DM_REG_TAC `RCX` 21
     (subst [mk_small_numeral(fb + 560),`k:num`]
       `word_add stackpointer (word(k + 224 * idx)):int64`)
     (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE) THEN
    steps [22] THEN selpms 23 THEN steps [24] THEN addms 25 THEN
    final_tac in
  let bseg =
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    EDWARDS448_DM_DIGIT_LOAD_TAC execth `8` `m:num` mdig 0 THEN
    ASM_CASES_TAC `wnaf_digit 8 m i = &0` THENL
     [EDWARDS448_DM_RIP_TAC 3 [ASSUME `wnaf_digit 8 m i = &0`] THEN
      final_tac;
      ALL_TAC] THEN
    EDWARDS448_DM_RIP_TAC 3 [ASSUME `~(wnaf_digit 8 m i = &0)`] THEN
    MP_TAC(SPECL [`8`; `m:num`; `i:num`] DMUL_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `idx:num` (CONJUNCTS_THEN ASSUME_TAC)) THEN
    steps (4--7) THEN mulms 8 THEN
    EDWARDS448_DM_DIGIT_EXTEND_TAC execth `8` `m:num` mdig 8 THEN
    EDWARDS448_DM_SIGN_TAC execth (snd EDWARDS448_DM_SIGN_OFFSET) 168
      `8` `m:num` `idx:num` 11 THEN
    steps [19] THEN
    EDWARDS448_DM_REG_TAC `RCX` 19
      `word_add (word tables) (word(168 * idx)):int64`
     (ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE) THEN
    steps [20] THEN selbms 21 THEN steps [22] THEN maddms 23 THEN
    final_tac in
  let next =
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    steps [1] THEN final_tac THEN ARITH_TAC in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_WHILE_PDOWN_TAC `449` (edwards448_dm_pcoff edwards448_dm_loop)
    (edwards448_dm_pcoff edwards448_dm_back) (edwards448_dm_ms_loopinv cfg) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization: the neutral point and j := 448 ***)

    ENSURES_INIT_TAC "s0" THEN steps (1--25) THEN final_tac THEN
    CONV_TAC WORD_REDUCE_CONV;

    (*** Loop body: the doubling and the two digits ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_RULE
     `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
    VAL_INT64_TAC `i:num` THEN
    ENSURES_SEQUENCE_TAC (edwards448_dm_pcoff edwards448_dm_skipb)
     (edwards448_dm_ms_mid cfg) THEN
    CONJ_TAC THENL
     [ENSURES_SEQUENCE_TAC (edwards448_dm_pcoff edwards448_dm_skipp)
       (edwards448_dm_ms_mid cfg) THEN
      CONJ_TAC THENL [pseg; bseg];
      next];

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    steps [1] THEN final_tac;

    (*** Exit ***)

    ENSURES_INIT_TAC "s0" THEN DMUL_STRIP_EVENTS_TAC THEN
    steps [1] THEN final_tac];;

(* The whole main code, pc + 0x11 .. pc + endpc, as the correctness proof:  *)
(* the copies of the scalars, the recodings, the table pointer, the table   *)
(* of P (44), the main loop (45) and the end.                                *)

let EDWARDS448_DM_MEMSAFE_TAC cfg mcfg (precomp,mainloop) =
  let (recsim,_,_,_,_,_,_,_,_) = edwards448_dm_call_tacs cfg in
  let execth = cfg.dm_exec and fb = cfg.dm_fb in
  let tmc' = SPECL [`pc:num`; `tables:num`] cfg.dm_tmc in
  let psim th args n =
    EDWARDS448_DM_NORMALIZE_EVENTS_TAC (n - 1) THEN
    X86_SUBROUTINE_SIM_TAC (tmc',execth,0,tmc',th) args n in
  let rsim w k n =
    EDWARDS448_DM_NORMALIZE_EVENTS_TAC (n - 1) THEN recsim w k n in
  let scopy k v n =
    vsubst [edwards448_dm_sv n,`s:x86state`]
     (mk_eq(subst [mk_small_numeral(fb + k),`k:num`]
       `read (memory :> bytes(word_add stackpointer (word k),8 * 8)) s`,v)) in
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; cfg.dm_bytes_loaded] THEN
  GHOST_INTRO_TAC `n:num` `bignum_from_memory (scalar,7)` THEN
  GHOST_INTRO_TAC `m:num` `bignum_from_memory (bscalar,7)` THEN
  BIGNUM_TERMRANGE_TAC `7` `n:num` THEN BIGNUM_TERMRANGE_TAC `7` `m:num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ARITH_RULE `64 * 7 = 448`]) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 7)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes (bscalar,8 * 7)) s0` THEN
  X86_STEPS_TAC execth (1--36) THEN
  SUBGOAL_THEN (scopy 560 `n:num` 36) ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[EDWARDS448_DM_WORDLIST8_0];
    ALL_TAC] THEN
  rsim `5` `n:num` 37 THEN
  X86_STEPS_TAC execth (38--41) THEN
  SUBGOAL_THEN (scopy 624 `m:num` 41) ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[EDWARDS448_DM_WORDLIST8_0];
    ALL_TAC] THEN
  rsim `8` `m:num` 42 THEN
  X86_STEPS_TAC execth [43] THEN
  FIRST_X_ASSUM(MP_TAC o
    check (can (term_match [] `read RBX s43 = a`) o concl)) THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  psim precomp [`point:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
                `read events s`] 44 THEN
  psim mainloop [`n:num`; `m:num`; `tables:num`; `pc:num`;
                 `stackpointer:int64`; `read events s`] 45 THEN
  EDWARDS448_CB_SAFE_RUN_TAC execth (edwards448_dm_ms_calls cfg mcfg)
   (edwards448_cb_entry edwards448_dm_end) THEN
  DMUL_MS_FINAL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The subroutine forms. As on ARM and for P-384, the register saves and the *)
(* frame are stepped by hand around the theorem of the main code, applied to *)
(* the trace after them.                                                     *)
(* ------------------------------------------------------------------------- *)

let EDWARDS448_DM_SPEC_EVENTS_TAC n th0 rest =
  let pat = vsubst [edwards448_dm_sv n,`s:x86state`]
                   `read events s = e:(uarch_event)list` in
  FIRST_ASSUM(fun th ->
    if can (term_match [edwards448_dm_sv n] pat) (concl th)
    then MP_TAC(SPECL (rand(concl th)::rest) th0)
    else NO_TAC);;

(* The standard ABI: the saves and the frame (steps 1 .. 7), the main code  *)
(* by its memory safety theorem, the restores and the return (9 .. 16).     *)

let EDWARDS448_DM_NOIBT_SAFE_TAC execth bldth memsafe frame =
  REWRITE_TAC[bldth; fst execth] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `res:int64`; `scalar:int64`; `point:int64`;
    `bscalar:int64`; `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC execth (1--7) THEN
  EDWARDS448_DM_SPEC_EVENTS_TAC 7 (REWRITE_RULE[bldth] memsafe)
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`;
    `tables:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  ASM_REWRITE_TAC[] THEN
  TRY(ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_X_ASSUM ACCEPT_TAC) THEN
    NONOVERLAPPING_TAC;
    ALL_TAC]) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  X86_BIGSTEP_TAC execth "s8" THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  X86_STEPS_TAC execth (9--16) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DMUL_DISCHARGE_MEMSAFE_TAC;;

(* The Windows ABI: the saves of rdi and rsi, the moves of the arguments    *)
(* and the call (steps 1 .. 7), the standard ABI code at offset 0x16 by its *)
(* sharpened subroutine theorem subth, the restores and the return (9 ..    *)
(* 11).                                                                      *)

let EDWARDS448_DM_WINDOWS_SAFE_TAC (wtmc,wexec) (tmc,execth) bldth subth
                                   frame =
  REWRITE_TAC[bldth; fst wexec] THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `res:int64`; `scalar:int64`; `point:int64`;
    `bscalar:int64`; `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALL] THEN
  REWRITE_TAC[WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC wexec (1--7) THEN
  EDWARDS448_DM_SPEC_EVENTS_TAC 7 subth
   [`read RDI s7`; `read RSI s7`; `read RDX s7`; `read RCX s7`;
    `tables:num`; `pc + 0x16`; `read RSP s7`;
    `read (memory :> bytes64 (read RSP s7)) s7`] THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; NONOVERLAPPING_CLAUSES; ALL] THEN
  TRY(ANTS_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_ADD_ADD_CONV) THEN
    REWRITE_TAC[LENGTH_APPEND; fst execth] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_X_ASSUM ACCEPT_TAC) THEN
    NONOVERLAPPING_TAC;
    ALL_TAC]) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV RIP_PLUS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  X86_BIGSTEP_TAC wexec "s8" THENL
   [FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP
     (BYTES_LOADED_SUBPROGRAM_RULE wtmc tmc 0x16));
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV RIP_PLUS_CONV))] THEN
  X86_STEPS_TAC wexec (9--11) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DMUL_DISCHARGE_MEMSAFE_TAC;;
