(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared part of the proofs of the ARM fixed-base scalar multiplications on *)
(* edwards448 by a signed comb (5 blocks of 6 teeth, spacing 15):            *)
(* edwards448_scalarmulbase, curve448_x448base and their _alt versions. The  *)
(* mathematics of the comb is in common/edwards448_signed_comb.ml (shared    *)
(* with the x86 proofs) and the radix-2^56 field arithmetic support in       *)
(* arm/proofs/utils/p448_radix56.ml; this file has                           *)
(*                                                                           *)
(*  - the point representations (extended coordinates and the table form     *)
(*    (x,y,d*x*y), with radix-2^56 values taken modulo p_448) and the point  *)
(*    steps on them;                                                         *)
(*  - the entries of the table and the windows of the table (the 32          *)
(*    entries of a block);                                                   *)
(*  - the statements and tactics of the pieces of the code that are proved   *)
(*    separately: the recoding of the scalar (with clamping for x448), the   *)
(*    digits and the shift of the scalar word of a comb that selects from    *)
(*    a window for each addition, the conversions to 7 words and the final   *)
(*    multiplications;                                                       *)
(*  - the start and the end of the proofs of the main code, and the safety   *)
(*    of the main loop of a comb that selects from a window for each         *)
(*    addition.                                                              *)
(*                                                                           *)
(* The non-alt proofs add arm/proofs/utils/edwards448_scalarmulbase_r28.ml   *)
(* and the _alt ones arm/proofs/utils/edwards448_scalarmulbase_hybrid.ml.    *)
(* All names are c448_* / C448_*.                                            *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/x448.ml";;

do_list hide_constant ["X1";"X2";"X3";"X4";"X5"];;
needs "EC/exprojective.ml";;
do_list unhide_constant ["X1";"X2";"X3";"X4";"X5"];;

needs "common/edwards448_signed_comb.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/bignum_inv_p448.ml";;
needs "arm/proofs/utils/p448_radix56.ml";;
needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

(* ------------------------------------------------------------------------- *)
(* Point representations for the ARM comb, in congruence form: coordinates   *)
(* are radix-2^56 values (numbers, not reduced) taken modulo p_448.          *)
(* ------------------------------------------------------------------------- *)

let c448_exprojective = define
 `c448_exprojective P (X,Y,Z,W) <=>
    exprojective (integer_mod_ring p_448) P
     (&X rem &p_448,&Y rem &p_448,&Z rem &p_448,&W rem &p_448)`;;

let c448_niels = define
 `c448_niels P (x,y,k) <=>
    P = (&x rem &p_448,&y rem &p_448) /\
    (&k:int == &d_448 * &x * &y) (mod &p_448)`;;

let C448_P448_NZ = prove
 (`~(&p_448:int = &0) /\ ~(p_448 = 0) /\ 1 < p_448`,
  REWRITE_TAC[INT_OF_NUM_EQ; p_448] THEN CONV_TAC NUM_REDUCE_CONV);;

let C448_REM_IN = prove
 (`!x. x rem &p_448 IN ring_carrier (integer_mod_ring p_448)`,
  GEN_TAC THEN REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER] THEN DISJ2_TAC THEN
  MP_TAC(SPECL [`x:int`; `&p_448:int`] INT_DIVISION) THEN
  REWRITE_TAC[C448_P448_NZ; INT_ABS_NUM] THEN SIMP_TAC[]);;

let C448_ONE_REM = prove
 (`&1 rem &p_448 = &1`,
  REWRITE_TAC[p_448] THEN CONV_TAC INT_REDUCE_CONV);;

let C448_CARRIER_CURVE = prove
 (`!P. P IN group_carrier edwards448_group
       ==> edwards_curve (integer_mod_ring p_448,&1,&d_448) P`,
  REWRITE_TAC[EDWARDS448_GROUP; e_448] THEN SET_TAC[]);;

let C448_FIELD_FACTS = prove
 (`field (integer_mod_ring p_448) /\
   &1 IN ring_carrier (integer_mod_ring p_448) /\
   &d_448 IN ring_carrier (integer_mod_ring p_448) /\
   edwards_nonsingular (integer_mod_ring p_448,&1,&d_448)`,
  REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
  REWRITE_TAC[GSYM e_448; EDWARDS_NONSINGULAR_448] THEN
  REWRITE_TAC[IN_INTEGER_MOD_RING_CARRIER; e_448; d_448; p_448] THEN
  CONV_TAC INT_REDUCE_CONV);;

let C448_EXPROJECTIVE_PROJECTIVE = prove
 (`!(f:A ring) P X Y Z W.
        exprojective f P (X,Y,Z,W) ==> projective f P (X,Y,Z)`,
  REWRITE_TAC[FORALL_PAIR_THM; exprojective; projective] THEN SIMP_TAC[]);;

let C448_AFFINE_EXPROJECTIVE = prove
 (`!a b. exprojective (integer_mod_ring p_448) (a rem &p_448,b rem &p_448)
          (a rem &p_448,b rem &p_448,&1,
           (a rem &p_448 * b rem &p_448) rem &p_448)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[EXPROJECTIVE_ALT; FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
  REWRITE_TAC[C448_REM_IN; C448_FIELD_FACTS; INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_MUL_RID; INT_OF_NUM_EQ; ARITH_EQ]);;

(* The final step of the point lemmas: a goal (q == &V) (mod &p_448) from    *)
(* the hypothesis about V and the one about k (if any).                      *)

let C448_CONG_TAC : tactic = fun (asl,w as gl) ->
  let pat = `(a:int == b) (mod n)` in
  let tgt = rand(rator w) in
  let ok th =
    let c = concl th in
    can (term_match [] pat) c &&
    (lhand(rator c) = tgt || lhand(rator c) = `&k:int`) in
  let ths = map snd (filter (ok o snd) asl) in
  (POP_ASSUM_LIST(K ALL_TAC) THEN MAP_EVERY MP_TAC ths THEN
   CONV_TAC INTEGER_RULE) gl;;

(* The mixed addition of an affine point in Niels form (k = d * x * y). *)

let C448_MADD_LEMMA = prove
 (`!P Q X Y Z W x y k X3 Y3 Z3 W3.
     P IN group_carrier edwards448_group /\
     Q IN group_carrier edwards448_group /\
     c448_exprojective P (X,Y,Z,W) /\ c448_niels Q (x,y,k) /\
     (&X3:int == ((&X + &Y) * (&x + &y) - (&X * &x + &Y * &y)) *
                 (&Z - &W * &k)) (mod &p_448) /\
     (&Y3:int == (&Z + &W * &k) * (&Y * &y - &X * &x)) (mod &p_448) /\
     (&Z3:int == (&Z - &W * &k) * (&Z + &W * &k)) (mod &p_448) /\
     (&W3:int == ((&X + &Y) * (&x + &y) - (&X * &x + &Y * &y)) *
                 (&Y * &y - &X * &x)) (mod &p_448)
     ==> c448_exprojective (group_mul edwards448_group P Q) (X3,Y3,Z3,W3)`,
  REWRITE_TAC[c448_exprojective; c448_niels] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check
   (fun th -> is_eq(concl th) && lhs(concl th) = `Q:int#int`)) THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_448`; `&1:int`; `&d_448:int`;
    `FST(P:int#int)`; `SND(P:int#int)`;
    `&X rem &p_448`; `&Y rem &p_448`; `&Z rem &p_448`; `&W rem &p_448`;
    `&x rem &p_448`; `&y rem &p_448`;
    `&x rem &p_448`; `&y rem &p_448`; `&1:int`;
    `(&x rem &p_448 * &y rem &p_448) rem &p_448`]
   EDWARDS_EXPROJADD) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[C448_FIELD_FACTS; C448_AFFINE_EXPROJECTIVE] THEN
    ASM_SIMP_TAC[C448_CARRIER_CURVE];
    ALL_TAC] THEN
  REWRITE_TAC[EDWARDS448_GROUP; e_448] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[edwards_exprojadd; INTEGER_MOD_RING_CLAUSES; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  REPEAT CONJ_TAC THEN C448_CONG_TAC);;

(* The doubling of a projective point (the T coordinate is not used). *)

let C448_DBL_LEMMA = prove
 (`!P X Y Z W X3 Y3 Z3 W3.
     P IN group_carrier edwards448_group /\
     c448_exprojective P (X,Y,Z,W) /\
     (&X3:int == ((&X + &Y) pow 2 - (&X pow 2 + &Y pow 2)) *
                 (&2 * &Z pow 2 - (&X pow 2 + &Y pow 2))) (mod &p_448) /\
     (&Y3:int == (&X pow 2 + &Y pow 2) * (&Y pow 2 - &X pow 2))
     (mod &p_448) /\
     (&Z3:int == (&X pow 2 + &Y pow 2) *
                 (&2 * &Z pow 2 - (&X pow 2 + &Y pow 2))) (mod &p_448) /\
     (&W3:int == ((&X + &Y) pow 2 - (&X pow 2 + &Y pow 2)) *
                 (&Y pow 2 - &X pow 2)) (mod &p_448)
     ==> c448_exprojective (group_mul edwards448_group P P) (X3,Y3,Z3,W3)`,
  REWRITE_TAC[c448_exprojective] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_448`; `&1:int`; `&d_448:int`;
    `FST(P:int#int)`; `SND(P:int#int)`;
    `&X rem &p_448`; `&Y rem &p_448`; `&Z rem &p_448`]
   EDWARDS_PREXPROJDOUBLE) THEN
  REWRITE_TAC[PAIR] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[C448_FIELD_FACTS; C448_CARRIER_CURVE] THEN
    FIRST_ASSUM(ACCEPT_TAC o MATCH_MP C448_EXPROJECTIVE_PROJECTIVE);
    ALL_TAC] THEN
  REWRITE_TAC[EDWARDS448_GROUP; e_448] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[edwards_prexprojdouble; INTEGER_MOD_RING_CLAUSES; PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  REPEAT CONJ_TAC THEN C448_CONG_TAC);;

(* The first accumulator: an entry (x,y,k) as (X,Y,1,W), X, Y, W congruent  *)
(* to x, y, x * y.                                                          *)

let C448_FIRST_LEMMA = prove
 (`!Q x y k X Y Z W.
     c448_niels Q (x,y,k) /\
     (&X:int == &x) (mod &p_448) /\ (&Y:int == &y) (mod &p_448) /\
     Z = 1 /\ (&W:int == &x * &y) (mod &p_448)
     ==> c448_exprojective Q (X,Y,Z,W)`,
  REWRITE_TAC[c448_exprojective; c448_niels] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[EXPROJECTIVE_ALT; FIELD_INTEGER_MOD_RING; PRIME_P448] THEN
  REWRITE_TAC[C448_REM_IN; C448_FIELD_FACTS; INTEGER_MOD_RING_CLAUSES;
              C448_ONE_REM] THEN
  REWRITE_TAC[INT_OF_NUM_EQ; ARITH_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `(a:int == b) (mod n)`) o concl))) THEN
  CONV_TAC INTEGER_RULE);;

(* Negation of a Niels entry: x and k replaced by congruent negations. *)

let C448_NIELS_NEG = prove
 (`!P x y k x' k'.
     c448_niels P (x,y,k) /\
     (&x' + &x:int == &0) (mod &p_448) /\ (&k' + &k:int == &0) (mod &p_448)
     ==> c448_niels (group_inv edwards448_group P) (x',y,k')`,
  REWRITE_TAC[c448_niels] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[EDWARDS448_GROUP; edwards_neg; INTEGER_MOD_RING_CLAUSES;
                  PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (can (term_match [] `(a:int == b) (mod n)`) o concl))) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* The entries of a window t (32 entries of 24 words: x, y, k as 8 words     *)
(* each): limb j of entry e, its y coordinate as a number, and the negation  *)
(* c - x of a limb x under nb.                                               *)
(* ------------------------------------------------------------------------- *)

let c448_limb = new_definition
 `c448_limb (t:num) (e:num) (j:num) =
  (t DIV 2 EXP (64 * (24 * e + j))) MOD 2 EXP 64`;;

let c448_negw = new_definition
 `c448_negw nb (c:num) (x:num) : int64 =
    if nb then word_sub (word c) (word x) else word x`;;

let c448_sely = new_definition
 `c448_sely t e =
    bignum_of_wordlist
     [word(c448_limb t e 8); word(c448_limb t e 9); word(c448_limb t e 10);
      word(c448_limb t e 11); word(c448_limb t e 12); word(c448_limb t e 13);
      word(c448_limb t e 14); word(c448_limb t e 15)]`;;

(* ------------------------------------------------------------------------- *)
(* Representations of the accumulator and the selected entry, the            *)
(* selection of a (possibly negated) table entry and the comb steps on       *)
(* them.                                                                     *)
(* ------------------------------------------------------------------------- *)

let c448_selrep = define
 `c448_selrep Q (sx,sy,sk) <=>
    r56_bounded 144115188075855870 sx /\
    r56_bounded 72057594037927935 sy /\
    r56_bounded 144115188075855870 sk /\
    c448_niels Q (r56_value sx,r56_value sy,r56_value sk)`;;

let c448_accrep = define
 `c448_accrep P (x,y,z,w) <=>
    r56_bounded 72058693549555711 x /\ r56_bounded 72058693549555711 y /\
    r56_bounded 72058693549555711 z /\ r56_bounded 72058693549555711 w /\
    c448_exprojective P (r56_value x,r56_value y,r56_value z,r56_value w)`;;

(* The postconditions of the mixed addition, the doubling and the first     *)
(* accumulator, as relations between the inputs and the outputs.            *)

let c448_maddpost = define
 `c448_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3) <=>
    r56_bounded 72058693549555711 x3 /\ r56_bounded 72058693549555711 y3 /\
    r56_bounded 72058693549555711 z3 /\ r56_bounded 72058693549555711 t3 /\
    (&(r56_value x3):int ==
     ((&(r56_value x) + &(r56_value y)) *
      (&(r56_value sx) + &(r56_value sy)) -
      (&(r56_value x) * &(r56_value sx) +
       &(r56_value y) * &(r56_value sy))) *
     (&(r56_value z) - &(r56_value t) * &(r56_value sk))) (mod &p_448) /\
    (&(r56_value y3):int ==
     (&(r56_value z) + &(r56_value t) * &(r56_value sk)) *
     (&(r56_value y) * &(r56_value sy) -
      &(r56_value x) * &(r56_value sx))) (mod &p_448) /\
    (&(r56_value z3):int ==
     (&(r56_value z) - &(r56_value t) * &(r56_value sk)) *
     (&(r56_value z) + &(r56_value t) * &(r56_value sk))) (mod &p_448) /\
    (&(r56_value t3):int ==
     ((&(r56_value x) + &(r56_value y)) *
      (&(r56_value sx) + &(r56_value sy)) -
      (&(r56_value x) * &(r56_value sx) +
       &(r56_value y) * &(r56_value sy))) *
     (&(r56_value y) * &(r56_value sy) -
      &(r56_value x) * &(r56_value sx))) (mod &p_448)`;;

let c448_dblpost = define
 `c448_dblpost (x,y,z) (x3,y3,z3,t3) <=>
    r56_bounded 72058693549555711 x3 /\ r56_bounded 72058693549555711 y3 /\
    r56_bounded 72058693549555711 z3 /\ r56_bounded 72058693549555711 t3 /\
    (&(r56_value x3):int ==
     ((&(r56_value x) + &(r56_value y)) pow 2 -
      (&(r56_value x) pow 2 + &(r56_value y) pow 2)) *
     (&2 * &(r56_value z) pow 2 -
      (&(r56_value x) pow 2 + &(r56_value y) pow 2))) (mod &p_448) /\
    (&(r56_value y3):int ==
     (&(r56_value x) pow 2 + &(r56_value y) pow 2) *
     (&(r56_value y) pow 2 - &(r56_value x) pow 2)) (mod &p_448) /\
    (&(r56_value z3):int ==
     (&(r56_value x) pow 2 + &(r56_value y) pow 2) *
     (&2 * &(r56_value z) pow 2 -
      (&(r56_value x) pow 2 + &(r56_value y) pow 2))) (mod &p_448) /\
    (&(r56_value t3):int ==
     ((&(r56_value x) + &(r56_value y)) pow 2 -
      (&(r56_value x) pow 2 + &(r56_value y) pow 2)) *
     (&(r56_value y) pow 2 - &(r56_value x) pow 2)) (mod &p_448)`;;

let c448_firstpost = define
 `c448_firstpost (sx,sy) (x,y,z,t) <=>
    r56_bounded 72058693549555711 x /\ r56_bounded 72058693549555711 y /\
    z = 1 /\ r56_bounded 72058693549555711 t /\
    (&(r56_value x):int == &(r56_value sx)) (mod &p_448) /\
    (&(r56_value y):int == &(r56_value sy)) (mod &p_448) /\
    (&(r56_value t):int == &(r56_value sx) * &(r56_value sy)) (mod &p_448)`;;

(* ------------------------------------------------------------------------- *)
(* The negation of an entry: x and k replaced by 2p - x, 2p - k limbwise     *)
(* under nb, for the inverse point.                                          *)
(* ------------------------------------------------------------------------- *)

let C448_NEGW_VAL = prove
 (`!nb c x. x <= c /\ c < 2 EXP 64
            ==> val(c448_negw nb c x) = if nb then c - x else x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c448_negw] THEN
  BOOL_CASES_TAC `nb:bool` THEN REWRITE_TAC[] THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `x MOD 2 EXP 64 = x /\ c MOD 2 EXP 64 = c`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

let C448_NIELS_NEG_IMP = prove
 (`!P x y k. c448_niels P (x,y,k)
             ==> !x' k'. (&x' + &x:int == &0) (mod &p_448) /\
                         (&k' + &k:int == &0) (mod &p_448)
                         ==> c448_niels (group_inv edwards448_group P)
                                        (x',y,k')`,
  MESON_TAC[C448_NIELS_NEG]);;

(* ------------------------------------------------------------------------- *)
(* The point steps on the representations.                                   *)
(* ------------------------------------------------------------------------- *)

let C448_ZPOW_IN = prove
 (`!a. group_zpow edwards448_group F_448 a IN group_carrier edwards448_group`,
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448]);;

let C448_ACCREP_DBL = prove
 (`!P x y z t x3 y3 z3 t3.
     P IN group_carrier edwards448_group /\
     c448_accrep P (x,y,z,t) /\ c448_dblpost (x,y,z) (x3,y3,z3,t3)
     ==> c448_accrep (group_mul edwards448_group P P) (x3,y3,z3,t3)`,
  REWRITE_TAC[c448_accrep; c448_dblpost] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C448_DBL_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value x`; `r56_value y`; `r56_value z`; `r56_value t`] THEN
  ASM_REWRITE_TAC[]);;

let C448_R56_ONE = prove
 (`r56_value 1 = 1 /\ !k. r56_bounded k 1 <=> 1 <= k`,
  REWRITE_TAC[r56_value; r56_bounded; bigdigit] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[LE_0]);;

(* The digit of w = 2^(14 - i) * u is the comb digit of u in round i. *)

let C448_DIV_SHIFT = prove
 (`!u a k. (2 EXP a * u) DIV 2 EXP (a + k) = u DIV 2 EXP k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ]);;

let C448_SBIT_SHIFT = prove
 (`!u j p. edwards448_comb_sbit (2 EXP j * u) (p + j) =
           edwards448_comb_sbit u p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[edwards448_comb_sbit] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[C448_DIV_SHIFT]);;

let C448_COMB_SHIFT = prove
 (`!u m i. i <= 14
           ==> edwards448_comb_comb (2 EXP (14 - i) * u) m 14 =
               edwards448_comb_comb u m i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[edwards448_comb_comb] THEN
  MATCH_MP_TAC ISUM_EQ_NUMSEG THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `90 * m + 15 * t + 14 = (90 * m + 15 * t + i) + (14 - i)`
  SUBST1_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[C448_SBIT_SHIFT]]);;

(* The doubling step of the comb. *)

let C448_DOUBLE_STEP_W = prove
 (`!a x y z t x3 y3 z3 t3.
     c448_accrep (group_zpow edwards448_group F_448 a) (x,y,z,t) /\
     c448_dblpost (x,y,z) (x3,y3,z3,t3)
     ==> c448_accrep
          (group_mul edwards448_group (group_zpow edwards448_group F_448 a)
                                      (group_zpow edwards448_group F_448 a))
          (x3,y3,z3,t3)`,
  MESON_TAC[C448_ACCREP_DBL; C448_ZPOW_IN]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the table (6144 bytes each).                               *)
(* ------------------------------------------------------------------------- *)

let c448_win = new_definition
 `c448_win t m = (t DIV 2 EXP (8 * (6144 * (4 - m)))) MOD 2 EXP (8 * 6144)`;;

let C448_WIN_READ = prove
 (`!s tab t m.
     read (memory :> bytes(tab,30720)) s = t /\ m <= 4
     ==> read (memory :> bytes(word_add tab (word(6144 * (4 - m))),6144)) s =
         c448_win t m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[c448_win] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The final conversion: the affine form of an extended point, from Z        *)
(* inverted modulo p_448 (after a reduction to 7 words congruent to Z).      *)
(* ------------------------------------------------------------------------- *)

let C448_INVMOD = prove
 (`!z. z < p_448
       ==> ring_inv (integer_mod_ring p_448) (&z) =
           &(if p_448 divides z then 0 else inverse_mod p_448 z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RING_INV_INTEGER_MOD_RING] THEN
  ASM_REWRITE_TAC[C448_P448_NZ; ARITH_RULE `1 < p ==> ~(p = 1)`] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 < p ==> ~(p = 1)`; C448_P448_NZ] THEN
  MP_TAC PRIME_P448 THEN DISCH_TAC THEN
  ASM_CASES_TAC `p_448 divides z` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~coprime(z,p_448)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[COPRIME_SYM; COPRIME_DIVPROD; DIVIDES_REFL; COPRIME_REFL;
                  PRIME_1; COPRIME_DIVISORS; DIVIDES_ANTISYM; PRIME_0];
    SUBGOAL_THEN `coprime(z,p_448)` (fun th -> REWRITE_TAC[th]) THEN
    ONCE_REWRITE_TAC[COPRIME_SYM] THEN ASM_SIMP_TAC[PRIME_COPRIME_EQ]]);;

let C448_AFFINE = prove
 (`!P X Y Z W zw xz yz.
     c448_exprojective P (X,Y,Z,W) /\
     (zw == Z) (mod p_448) /\
     (&xz:int == &X * &(if p_448 divides zw then 0 else inverse_mod p_448 zw))
     (mod &p_448) /\
     (&yz:int == &Y * &(if p_448 divides zw then 0 else inverse_mod p_448 zw))
     (mod &p_448)
     ==> paired (modular_encode (448,p_448)) P =
         (xz MOD p_448,yz MOD p_448)`,
  REWRITE_TAC[FORALL_PAIR_THM; c448_exprojective; exprojective] THEN
  MAP_EVERY X_GEN_TAC
   [`x:int`; `y:int`; `X:num`; `Y:num`; `Z:num`; `W:num`;
    `zw:num`; `xz:num`; `yz:num`] THEN
  REWRITE_TAC[INT_OF_NUM_REM; INTEGER_MOD_RING_CLAUSES;
              INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[GSYM num_congruent] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(p_448 divides zw)` ASSUME_TAC THENL
   [REWRITE_TAC[DIVIDES_MOD] THEN UNDISCH_TAC `(zw == Z) (mod p_448)` THEN
    REWRITE_TAC[CONG] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ring_inv (integer_mod_ring p_448) (&(Z MOD p_448)) =
    &(inverse_mod p_448 zw)` ASSUME_TAC THENL
   [SIMP_TAC[C448_INVMOD; MOD_LT_EQ; C448_P448_NZ] THEN
    ASM_REWRITE_TAC[DIVIDES_MOD; MOD_MOD_REFL] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC INVERSE_MOD_CONG THEN
    UNDISCH_TAC `(zw == Z) (mod p_448)` THEN
    REWRITE_TAC[CONG; MOD_MOD_REFL] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    (rhs(concl th) = `x:int` || rhs(concl th) = `y:int`)))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(p_448 divides zw)`; CONG]) THEN
  ASM_REWRITE_TAC[paired; modular_encode; PAIR_EQ; ring_div;
                  INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[INT_REM_REM; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM;
              NUM_OF_INT_OF_NUM; MOD_MULT_LMOD] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The entries of the table: the limbs of an entry of a window as memory     *)
(* reads, and the 160 entries as c448_niels theorems with numerals           *)
(* (c448_table_entries, from EDWARDS448_COMB_ENTRY_THM).                     *)
(* ------------------------------------------------------------------------- *)

(* the limbs of an entry of a window as memory reads *)
let C448_LIMB_READ = prove
 (`!(row:int64) s e j.
     24 * e + j < 768
     ==> c448_limb (read (memory :> bytes(row,6144)) s) e j =
         val(read (memory :> bytes64 (word_add row (word(192 * e + 8 * j))))
                  s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c448_limb] THEN
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPECL [`row:int64`; `6144`; `192 * e + 8 * j`;
                 `read memory s`] READ_BYTES_DIV) THEN
  REWRITE_TAC[ARITH_RULE `8 * (192 * e + 8 * j) = 64 * (24 * e + j)`] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`word_add row (word(192 * e + 8 * j)):int64`;
                 `6144 - (192 * e + 8 * j)`; `8`;
                 `read memory s`] READ_BYTES_MOD) THEN
  REWRITE_TAC[ARITH_RULE `8 * 8 = 64`] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `MIN (6144 - (192 * e + 8 * j)) 8 = 8` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPECL [`word_add row (word(192 * e + 8 * j)):int64`; `8`;
                 `read memory s`] READ_BYTES_BOUND) THEN
  REWRITE_TAC[ARITH_RULE `8 * 8 = 64`]);;

let C448_LIMB_READ_CONV tm =
  match tm with
    Comb(Comb(Comb(Const("c448_limb",_),
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
        Comb(Const("bytes",_),Comb(Comb(Const(",",_),row),_)))),s)),e),j) ->
      let th = SPECL [row; s; e; j] C448_LIMB_READ in
      MP th (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th))))
  | _ -> failwith "C448_LIMB_READ_CONV";;

(* |- c448_niels (zpow entry) (x,y,k) with numerals, k = d * x * y mod p *)
let c448_niels_rule th =
  let l,r = dest_eq(concl th) in
  let x = rand(lhand r) and y = rand(rand r) in
  let xn = dest_numeral x and yn = dest_numeral y in
  let kn = mod_num (dest_numeral(rand(concl d_448)) */ xn */ yn)
                   (dest_numeral(rand(concl p_448))) in
  let tm = list_mk_comb(`c448_niels`,
             [l; mk_pair(x,mk_pair(y,mk_numeral kn))]) in
  prove(tm,
   REWRITE_TAC[c448_niels; th; PAIR_EQ] THEN
   REWRITE_TAC[GSYM INT_REM_EQ] THEN
   REWRITE_TAC[p_448; d_448] THEN CONV_TAC INT_REDUCE_CONV);;

let c448_table_entries () =
  flat(map (fun m -> map (fun idx ->
                            c448_niels_rule (EDWARDS448_COMB_ENTRY_THM m idx))
                         (0--31))
           (0--4));;

(* The 8 limb atoms of a radix-2^56 field element, named s0 ... s7. *)

let c448_r56_atoms s =
  map (fun i -> mk_var(s ^ string_of_int i, `:int64`)) (0--7);;

(* ------------------------------------------------------------------------- *)
(* The digit code of block m: from the scalar word w (8 words at sp + 1024)  *)
(* and the table pointer (at sp + 1104), X2 = index + 1, X3 = the negation   *)
(* mask, X1 = the window of block m.                                         *)
(* ------------------------------------------------------------------------- *)

let C448_MOD2_TRUNC = prove
 (`!x k n. k < n
           ==> ((x MOD 2 EXP n) DIV 2 EXP k) MOD 2 = (x DIV 2 EXP k) MOD 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DIV_MOD] THEN
  SUBGOAL_THEN `2 EXP k * 2 = 2 EXP (k + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN n (k + 1) = k + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

let C448_WL_BIT = prove
 (`!(l:int64 list) q r.
     q < LENGTH l /\ r < 64
     ==> (bignum_of_wordlist l DIV 2 EXP (64 * q + r)) MOD 2 =
         bitval(bit r (EL q l))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  MP_TAC(SPECL [`bignum_of_wordlist l DIV 2 EXP (64 * q)`; `r:num`; `64`]
    C448_MOD2_TRUNC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_SIMP_TAC[GSYM bigdigit; BIGDIGIT_BIGNUM_OF_WORDLIST] THEN
  REWRITE_TAC[BIT_VAL; BITVAL_ODD]);;

(* (bignum_of_wordlist [...] DIV 2 EXP p) MOD 2 for a numeral p *)
let C448_WL_BIT_CONV tm =
  match tm with
    Comb(Comb(Const("MOD",_),
      Comb(Comb(Const("DIV",_),(Comb(Const("bignum_of_wordlist",_),l) as bn)),
           Comb(Comb(Const("EXP",_),two),p))),two') when
      is_numeral p && two = `2` && two' = `2` ->
      let pn = dest_small_numeral p in
      let q = pn / 64 and r = pn mod 64 in
      let qt = mk_small_numeral q and rt = mk_small_numeral r in
      let eqth = NUM_REDUCE_CONV
        (mk_binary "+" (mk_binary "*" (`64`,qt),rt)) in
      let th0 = SPECL [l; qt; rt] C448_WL_BIT in
      let ante = lhand(concl th0) in
      let th1 = MP th0 (EQT_ELIM((DEPTH_CONV LENGTH_CONV THENC
                                  NUM_REDUCE_CONV) ante)) in
      let th2 = CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV
                  (K eqth))))) th1 in
      CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV EL_CONV))) th2
  | _ -> failwith "C448_WL_BIT_CONV";;

let c448_digit_goal mc m =
  let mt = mk_small_numeral m in
  let x1 = if m = 4 then `tab:int64` else
           subst [mk_small_numeral(6144*(4-m)),`k:num`]
             `word_add tab (word k):int64` in
  let body = subst [mc,`mc:byte list`; mt,`m:num`; x1,`x1:int64`]
   `aligned 16 stackpointer ==>
    ensures arm
     (\s. aligned_bytes_loaded s (word pc) mc /\
          read PC s = word pc /\
          read SP s = stackpointer /\
          bignum_from_memory (word_add stackpointer (word 1024),8) s = w /\
          read (memory :> bytes64 (word_add stackpointer (word 1104))) s = tab)
     (\s. read PC s = word(pc + 80) /\
          read X1 s = x1 /\
          read X2 s = word(edwards448_comb_idx w m 14 + 1) /\
          read X3 s = word_neg(word(bitval(edwards448_comb_neg w m 14))))
     (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9] ,,
      MAYCHANGE [events])` in
  list_mk_forall([`stackpointer:int64`; `w:num`; `tab:int64`; `pc:num`],body);;
let C448_SUBWORD_BIT = prove
 (`!(x:int64) r. word_subword x (r,1):int64 = word(bitval(bit r x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD_BITVAL; DIMINDEX_64] THEN
  REWRITE_TAC[ARITH_RULE `MIN 1 64 = 1`; EXP_1; BIT_VAL; BITVAL_ODD]);;

let C448_DIGIT_TAC execth : tactic =
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "w_"
   `bignum_from_memory (word_add stackpointer (word 1024),8) s0` THEN
  ARM_STEPS_TAC execth (1--20) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `w:num`)) THEN
  REWRITE_TAC[edwards448_comb_idx; edwards448_comb_neg;
              edwards448_comb_window] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
  CONV_TAC(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV)) THEN
  CONV_TAC(DEPTH_CONV C448_WL_BIT_CONV) THEN
  REWRITE_TAC[C448_SUBWORD_BIT] THEN
  REPEAT(W(fun (asl,w) ->
    let t = find_term (fun t -> match t with
        Comb(Comb(Const("bit",_),_),Var(_,_)) -> true | _ -> false) w in
    SPEC_TAC(t,genvar `:bool`))) THEN
  REPEAT GEN_TAC THEN
  REPEAT(W(fun (asl,w) -> BOOL_CASES_TAC(hd(frees w)))) THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC WORD_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The doubling of the scalar word w (8 words at sp + 1024) by lsl / extr.   *)
(* ------------------------------------------------------------------------- *)

let C448_SHL1_VAL = prove
 (`!a:int64. val(word_shl a 1) = 2 * (val a MOD 2 EXP 63)`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_SHL; DIMINDEX_64; EXP_1] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 * 2 EXP 63`; MOD_MULT2]);;

let C448_EXTR63_VAL = prove
 (`!(a:int64) (b:int64).
     val(word_subword (word_join a b:int128) (63,64):int64) =
               2 * (val a MOD 2 EXP 63) + val b DIV 2 EXP 63`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `word_subword (word_join a b:int128) (63,64):int64 =
    word_or (word_shl a 1) (word_ushr b 63)`
  SUBST1_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_OR_DISJOINT o lhand o snd) THEN
  ANTS_TAC THENL [CONV_TAC WORD_BLAST; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[C448_SHL1_VAL; VAL_WORD_USHR]);;

let c448_shiftw_goal mc = vsubst [mc,`mc:byte list`]
 `!stackpointer w pc.
     nonoverlapping (word pc,68) (word_add stackpointer (word 1024),64) /\
     w < 2 EXP 511
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read SP s = stackpointer /\
               bignum_from_memory (word_add stackpointer (word 1024),8) s = w)
          (\s. read PC s = word(pc + 68) /\
               bignum_from_memory (word_add stackpointer (word 1024),8) s =
               2 * w)
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(word_add stackpointer (word 1024),64)])`;;

let C448_SHIFT_TAC execth : tactic =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "w_"
   `bignum_from_memory (word_add stackpointer (word 1024),8) s0` THEN
  ARM_STEPS_TAC execth (1--17) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `w:num`)) THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `bignum_of_wordlist l < 2 EXP 511`) (concl th))) THEN
  REWRITE_TAC[bignum_of_wordlist; C448_SHL1_VAL; C448_EXTR63_VAL] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(w_7:int64) MOD 2 EXP 63 = val w_7` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
    POP_ASSUM(K ALL_TAC)] THEN
  MAP_EVERY (fun i ->
    let w = mk_var("w_" ^ string_of_int i,`:int64`) in
    let v = mk_comb(`val:int64->num`,w) in
    MP_TAC(SPECL [v; `2 EXP 63`] DIVISION) THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
    SPEC_TAC(mk_binop `(DIV):num->num->num` v `2 EXP 63`,
             mk_var("h" ^ string_of_int i,`:num`)) THEN
    SPEC_TAC(mk_binop `(MOD):num->num->num` v `2 EXP 63`,
             mk_var("l" ^ string_of_int i,`:num`)) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) (0--6) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The scalar preparation: u = edwards448_comb_u n at sp + 1024 (8 words).   *)
(* ------------------------------------------------------------------------- *)

let C448_E_BIT = prove
 (`!n0 n1 n2 n3 n4 n5 n6:int64.
     edwards448_comb_e (bignum_of_wordlist [n0;n1;n2;n3;n4;n5;n6]) =
     if bit 0 n0 then 0 else 1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[edwards448_comb_e; bignum_of_wordlist; BIT_LSB; MOD_2_CASES] THEN
  REWRITE_TAC[CONJUNCT1 EDWARDS448_COMB_C0; EVEN_ADD; EVEN_MULT; EVEN_EXP] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[NOT_EVEN] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

let C448_EXTR1_VAL = prove
 (`!(a:int64) (b:int64).
     val(word_subword (word_join a b:int128) (1,64):int64) =
     val b DIV 2 + 2 EXP 63 * (val a MOD 2)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `word_subword (word_join a b:int128) (1,64):int64 =
    word_or (word_ushr b 1) (word_shl a 63)`
  SUBST1_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_OR_DISJOINT o lhand o snd) THEN
  ANTS_TAC THENL [CONV_TAC WORD_BLAST; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[VAL_WORD_USHR; VAL_WORD_SHL; DIMINDEX_64; EXP_1] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 63 * 2`; MOD_MULT2]);;

let C448_SHR1_8 = prove
 (`!(x0:int64) (x1:int64) (x2:int64) (x3:int64) (x4:int64) (x5:int64)
    (x6:int64) (x7:int64).
     bignum_of_wordlist
      [word_subword (word_join x1 x0:int128) (1,64);
       word_subword (word_join x2 x1:int128) (1,64);
       word_subword (word_join x3 x2:int128) (1,64);
       word_subword (word_join x4 x3:int128) (1,64);
       word_subword (word_join x5 x4:int128) (1,64);
       word_subword (word_join x6 x5:int128) (1,64);
       word_subword (word_join x7 x6:int128) (1,64);
       word_ushr x7 1] =
     bignum_of_wordlist [x0;x1;x2;x3;x4;x5;x6;x7] DIV 2`,
  REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `val(x0:int64) MOD 2` THEN
  REWRITE_TAC[bignum_of_wordlist; C448_EXTR1_VAL; VAL_WORD_USHR; EXP_1] THEN
  CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  MAP_EVERY (fun i ->
    let w = mk_var("x" ^ string_of_int i,`:int64`) in
    let v = mk_comb(`val:int64->num`,w) in
    MP_TAC(SPECL [v; `2`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
    SPEC_TAC(mk_binop `(DIV):num->num->num` v `2`,
             mk_var("q" ^ string_of_int i,`:num`)) THEN
    SPEC_TAC(mk_binop `(MOD):num->num->num` v `2`,
             mk_var("r" ^ string_of_int i,`:num`)) THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) (0--7) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* The equality of an 8-word accumulated sum with a number below 2^512      *)
(* (as EDWARDS448_CB_SUM_EQ_TAC of the x86 proofs).                         *)

let C448_VAL_NOT_GE = prove
 (`!x:int64. (2 EXP 64 <= val x) <=> F`,
  REWRITE_TAC[NOT_LE; VAL_BOUND_64]);;

let C448_SUM_EQ_TAC =
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`512`; `&0:real`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_POS];
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN
    W(fun (asl,w) ->
      MP_TAC(ISPEC (rand(lhand w)) BIGNUM_OF_WORDLIST_BOUND_LENGTH)) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[REAL_POS];
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN
    W(fun (asl,w) ->
      let l = find_term (fun t -> is_comb t &&
                rator t = `bignum_of_wordlist` && is_list(rand t)) (lhand w) in
      MP_TAC(ISPEC (rand l) BIGNUM_OF_WORDLIST_BOUND_LENGTH)) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    REAL_INTEGER_TAC;
    RULE_ASSUM_TAC(REWRITE_RULE[ADD_CLAUSES; C448_VAL_NOT_GE;
                                BITVAL_CLAUSES; VAL_WORD_BITVAL]) THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES;
                VAL_WORD_BITVAL; VAL_WORD_0] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; VAL_WORD_BITVAL]) THEN
    REAL_INTEGER_TAC];;

let c448_recode_goal mc = vsubst [mc,`mc:byte list`]
 `!stackpointer scalar n pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,300) (word_add stackpointer (word 1024),64)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read SP s = stackpointer /\
               read X1 s = scalar /\
               bignum_from_memory (scalar,7) s = n)
          (\s. read PC s = word(pc + 300) /\
               bignum_from_memory (word_add stackpointer (word 1024),8) s =
               edwards448_comb_u n)
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                      X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(word_add stackpointer (word 1024),64)])`;;

let C448_RECODE_TAC execth : tactic =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `bignum_from_memory (scalar,7) s0` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `n:num`)) THEN
  ARM_STEPS_TAC execth (1--6) THEN
  ASM_CASES_TAC `bit 0 (n_0:int64)` THEN
  POP_ASSUM(fun bth ->
    RULE_ASSUM_TAC(CONV_RULE(TRY_CONV(RAND_CONV
     (REWRITE_CONV[WORD_AND_1_BITVAL; bth; BITVAL_CLAUSES] THENC
      WORD_REDUCE_CONV)))) THEN ASSUME_TAC bth) THEN
  ARM_ACCSTEPS_TAC execth [22;23;24;25;26;27;28;55;56;57;58;59;60;61;62]
   (7--75) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[C448_SHR1_8; edwards448_comb_u] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[C448_E_BIT] THEN
  REWRITE_TAC[CONJUNCT1 EDWARDS448_COMB_C0; n_448; MULT_CLAUSES;
              ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  C448_SUM_EQ_TAC;;

(* ------------------------------------------------------------------------- *)
(* The end of the main code: tozinv (Z, or X for x448, to 7 words at         *)
(* sp + 1120), and after the inversion the final products and the full       *)
(* reductions into res.                                                      *)
(* ------------------------------------------------------------------------- *)

(* the coordinate read by tozinv: st + 128 (Z, ed) or st + 0 (X, x448) *)
let c448_tozinv_goal mc zoff =
  let body = subst [mc,`mc:byte list`]
   (if zoff = 0 then
   `aligned 16 stackpointer /\
    nonoverlapping (word pc,176) (word_add stackpointer (word 1120),56)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) mc /\
              read PC s = word pc /\
              read SP s = stackpointer /\
              read X0 s = st /\
              bignum_from_memory (st,8) s = zn)
         (\s. read PC s = word(pc + 176) /\
              (bignum_from_memory (word_add stackpointer (word 1120),7) s ==
               r56_value zn) (mod p_448))
         (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(word_add stackpointer (word 1120),56)])`
   else
   `aligned 16 stackpointer /\
    nonoverlapping (word pc,176) (word_add stackpointer (word 1120),56)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) mc /\
              read PC s = word pc /\
              read SP s = stackpointer /\
              read X0 s = st /\
              bignum_from_memory (word_add st (word 128),8) s = zn)
         (\s. read PC s = word(pc + 176) /\
              (bignum_from_memory (word_add stackpointer (word 1120),7) s ==
               r56_value zn) (mod p_448))
         (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE
           [memory :> bytes(word_add stackpointer (word 1120),56)])`) in
  list_mk_forall([`stackpointer:int64`; `st:int64`; `zn:num`; `pc:num`],body);;

let C448_TOZINV_TAC execth bn : tactic =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  TO7_WEAK_TAC execth bn `zn:num` THEN
  ARM_STEPS_TAC execth (40--44) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `r56_value zn`)) THEN
  REWRITE_TAC[CONG] THEN ONCE_REWRITE_TAC[ADD_SYM] THEN
  REWRITE_TAC[MOD_MULT_ADD];;

(* The products X * zi, Y * zi (ed) into sp + 192, sp + 256 and res in x4.  *)

let c448_final_mul_goal mc = vsubst [mc,`mc:byte list`]
 `!stackpointer st x y zi res pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,2864) (stackpointer,512) /\
     nonoverlapping (st,128) (stackpointer,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read SP s = stackpointer /\
               read X0 s = st /\
               bignum_from_memory (st,8) s = x /\
               bignum_from_memory (word_add st (word 64),8) s = y /\
               r56_bounded 72058693549555711 x /\
               r56_bounded 72058693549555711 y /\
               bignum_from_memory (word_add stackpointer (word 1120),7) s = zi
                 /\
               read (memory :> bytes64(word_add stackpointer (word 1096))) s =
               res)
          (\s. read PC s = word(pc + 2392) /\
               read X4 s = res /\
               (&(r56_value(bignum_from_memory
                  (word_add stackpointer (word 192),8) s)):int ==
                &(r56_value x) * &zi) (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add stackpointer (word 256),8) s)):int ==
                &(r56_value y) * &zi) (mod &p_448))
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                      X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26;
                      X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512)])`;;

let C448_FINAL_MUL_TAC execth hints nlast : tactic =
  let ws = map (fun i -> mk_var("w_" ^ string_of_int i, `:int64`)) (0--6) in
  let ls = map (subst (zip ws r56_f7_vars)) r56_f7_limbs in
  let is = c448_r56_atoms "i_" in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (st,8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `bignum_from_memory (word_add st (word 64),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "w_"
   `bignum_from_memory (word_add stackpointer (word 1120),7) s0` THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> is_eq(concl th) && rand(concl th) = v)))
    [`x:num`; `y:num`; `zi:num`] THEN
  R56_EXPAND_BOUNDS_TAC THEN
  (fun g -> r56_fe := [("X", c448_r56_atoms "x_");
                       ("Y", c448_r56_atoms "y_")];
            r56_m := 0; lc_count := 0; lin_count := 0; lc_atoms := [];
            n28_reset(); ALL_TAC g) THEN
  N28_STEPS_TAC execth (1--23) THEN
  MP_TAC(SPECL ws R56_FROM7_LEMMA) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun (v, l) -> ABBREV_TAC (mk_eq(v, l))) (zip is ls) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (term_match [] `val(x:int64) < 2 EXP 56`) (concl th)
    then MATCH_MP (ARITH_RULE `x < 2 EXP 56 ==> x <= 72057594037927935`) th
    else th) THEN
  (fun g -> r56_fe := [("X", c448_r56_atoms "x_");
                       ("Y", c448_r56_atoms "y_"); ("I56", is)];
            ALL_TAC g) THEN
  R56N_HINTS_TAC execth 23 (filter (fun (_,p,_,_,_) -> 23 < p) hints) THEN
  ARM_STEPS_TAC execth [nlast] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN R56_FINISH_TAC;;

(* The full reduction of the 8 limbs at sp + src into 7 words at res + dst,  *)
(* the code at offset off (59 instructions, res in x4) of a piece of len     *)
(* bytes.                                                                    *)

let c448_to7full_goal mc len off src dst =
  let ot = mk_small_numeral off and et = mk_small_numeral (off + 236)
  and st = mk_small_numeral src in
  let dt = if dst = 0 then `res:int64` else
           mk_comb(mk_comb(`word_add:int64->int64->int64`,`res:int64`),
                   mk_comb(`word:num->int64`,mk_small_numeral dst)) in
  let body = subst [mc,`mc:byte list`; mk_small_numeral len,`len:num`;
                    ot,`off:num`; et,`endoff:num`;
                    st,`src:num`; dt,`dst:int64`]
   `aligned 16 stackpointer /\
    nonoverlapping (word pc,len) (dst,56)
    ==> ensures arm
         (\s. aligned_bytes_loaded s (word pc) mc /\
              read PC s = word(pc + off) /\
              read SP s = stackpointer /\
              read X4 s = res /\
              bignum_from_memory (word_add stackpointer (word src),8) s = xz)
         (\s. read PC s = word(pc + endoff) /\
              bignum_from_memory (dst,7) s = r56_value xz MOD p_448)
         (MAYCHANGE [PC; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14; X15;
                     X16; X17; X19] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
          MAYCHANGE [memory :> bytes(dst,56)])` in
  list_mk_forall([`stackpointer:int64`; `xz:num`; `res:int64`; `pc:num`],
                 body);;

let C448_TO7FULL_TAC execth src : tactic =
  let w = `bignum_of_wordlist [sum_s36; sum_s37; sum_s38; sum_s39; sum_s32;
                               sum_s33; sum_s34]`
  and u = `bignum_of_wordlist [sum_s42; sum_s43; sum_s44; sum_s45; sum_s46;
                               sum_s47; sum_s48]` in
  let idt = vsubst [w, `w:num`; u, `u:num`]
    `&u:real = &2 pow 448 * &(bitval carry_s48) + &w - &p_448` in
  let bn = subst [mk_small_numeral src,`src:num`]
    `bignum_from_memory (word_add stackpointer (word src),8) s0` in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  TO7_WEAK_TAC execth bn `xz:num` THEN
  ARM_ACCSTEPS_TAC execth (42--48) (40--48) THEN
  SUBGOAL_THEN idt ASSUME_TAC THENL
   [REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
    (vsubst [w, `w:num`] `carry_s48 <=> w < p_448`) SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `448` THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> concl th = idt)) THEN
    REWRITE_TAC[REAL_POS; REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN
    ACCEPT_TAC(BOUND_WORDLIST_RULE
               `[sum_s42; sum_s43; sum_s44; sum_s45; sum_s46; sum_s47;
                 sum_s48]:int64 list`);
    ALL_TAC] THEN
  ARM_STEPS_TAC execth (49--59) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `r56_value xz`)) THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[MOD_MULT_ADD] THEN
  MP_TAC(SPECL [w; `p_448`] MOD_CASES) THEN ANTS_TAC THENL
   [MP_TAC(BOUND_WORDLIST_RULE
           `[sum_s36; sum_s37; sum_s38; sum_s39; sum_s32; sum_s33;
             sum_s34]:int64 list`) THEN
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC (vsubst [w, `w:num`] `w < p_448`) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = mk_comb(`(&):num->real`, u))) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_LT]) THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB] THEN
  REAL_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The clamping of the x448 scalar (copied from the x86 proofs).             *)
(* ------------------------------------------------------------------------- *)

let C448_CLAMP_ARITH = prove
 (`!q0 r0 r q6 r6.
     r0 < 4 /\ r < 2 EXP 320 /\ r6 < 2 EXP 63 /\ q0 * 4 + r0 < 2 EXP 64
     ==> ((q0 * 4 + r0) + 2 EXP 64 * r + 2 EXP 384 * (q6 * 2 EXP 63 + r6))
         MOD 2 EXP 447 =
         (q0 * 4 + r0) + 2 EXP 64 * r + 2 EXP 384 * r6 /\
         ((q0 * 4 + r0) + 2 EXP 64 * r + 2 EXP 384 * (q6 * 2 EXP 63 + r6))
         MOD 4 = r0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC MOD_UNIQ THENL
   [EXISTS_TAC `q6:num`;
    EXISTS_TAC `q0 + 2 EXP 62 * r + 2 EXP 382 * (q6 * 2 EXP 63 + r6)`] THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let C448_CLAMP = prove
 (`!k0 k1 k2 k3 k4 k5 k6:int64.
     bignum_of_wordlist
      [word_and k0 (word 18446744073709551612); k1; k2; k3; k4; k5;
       word_or k6 (word 9223372036854775808)] =
     2 EXP 447 +
     (bignum_of_wordlist [k0; k1; k2; k3; k4; k5; k6] MOD 2 EXP 447 -
      bignum_of_wordlist [k0; k1; k2; k3; k4; k5; k6] MOD 4)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `val(word_and k0 (word 18446744073709551612):int64) =
    val k0 - val k0 MOD 4 /\
    val(word_or k6 (word 9223372036854775808):int64) =
    2 EXP 63 + val k6 MOD 2 EXP 63`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN
       `word_and k0 (word 18446744073709551612):int64 =
        word_sub k0 (word_and k0 (word(2 EXP 2 - 1)))`
      SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
      REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD_AND_MASK_WORD] THEN
      REWRITE_TAC[ARITH_RULE `2 EXP 2 = 4`] THEN
      SIMP_TAC[MOD_LE];
      SUBGOAL_THEN
       `word_or k6 (word 9223372036854775808):int64 =
        word_add (word_and k6 (word(2 EXP 63 - 1))) (word(2 EXP 63))`
      SUBST1_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_BLAST; ALL_TAC] THEN
      REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_AND_MASK_WORD; VAL_WORD;
                  DIMINDEX_64] THEN
      MP_TAC(SPECL [`val(k6:int64)`; `2 EXP 63`] MOD_LT_EQ) THEN
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
      ASM_SIMP_TAC[MOD_LT; ARITH_RULE
       `x < 9223372036854775808
        ==> x + 9223372036854775808 < 18446744073709551616`] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REWRITE_RULE[APPEND; LENGTH]
   (ISPECL [`[k0; k1; k2; k3; k4; k5]:int64 list`; `[k6]:int64 list`]
     BIGNUM_OF_WORDLIST_APPEND)] THEN
  REWRITE_TAC[REWRITE_RULE[APPEND; LENGTH]
   (ISPECL [`[word_and k0 (word 18446744073709551612); k1; k2; k3; k4; k5]
             :int64 list`;
            `[word_or k6 (word 9223372036854775808)]:int64 list`]
     BIGNUM_OF_WORDLIST_APPEND)] THEN
  ONCE_REWRITE_TAC[bignum_of_wordlist] THEN
  REWRITE_TAC[CONJUNCT1 bignum_of_wordlist; MULT_CLAUSES; ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `[k1; k2; k3; k4; k5]:int64 list`
    BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  SPEC_TAC(`bignum_of_wordlist [k1; k2; k3; k4; k5]`,`r:num`) THEN
  MP_TAC(ISPEC `k0:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `k6:int64` VAL_BOUND_64) THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  SPEC_TAC(`val(k0:int64)`,`v0:num`) THEN
  SPEC_TAC(`val(k6:int64)`,`v6:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `v0:num` (MATCH_MP DIVISION (ARITH_RULE `~(4 = 0)`))) THEN
  MP_TAC(SPEC `v6:num` (MATCH_MP DIVISION (ARITH_RULE `~(2 EXP 63 = 0)`))) THEN
  SPEC_TAC(`v0 MOD 4`,`r0:num`) THEN SPEC_TAC(`v0 DIV 4`,`q0:num`) THEN
  SPEC_TAC(`v6 MOD 2 EXP 63`,`r6:num`) THEN
  SPEC_TAC(`v6 DIV 2 EXP 63`,`q6:num`) THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL [`q0:num`; `r0:num`; `r:num`; `q6:num`; `r6:num`]
    C448_CLAMP_ARITH) THEN
  ANTS_TAC THENL
   [POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[GSYM ADD_ASSOC; MOD_MULT_ADD] THEN
  SUBGOAL_THEN `r6 MOD 9223372036854775808 = r6` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The x448 scalar preparation: the clamped scalar                           *)
(* k = 2^447 + (n MOD 2^447 - n MOD 4), then u = edwards448_comb_u k at      *)
(* sp + 1024 (8 words).                                                      *)
(* ------------------------------------------------------------------------- *)

let C448_AND_FC_1 = prove
 (`!x:int64. word_and (word_and x (word 18446744073709551612)) (word 1) =
             word 0`,
  GEN_TAC THEN CONV_TAC WORD_BLAST);;

let C448_BIT0_FC = prove
 (`!x:int64. bit 0 (word_and x (word 18446744073709551612)) <=> F`,
  GEN_TAC THEN REWRITE_TAC[BIT_WORD_AND] THEN
  CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN REWRITE_TAC[]);;

let c448_xrecode_goal mc = vsubst [mc,`mc:byte list`]
 `!stackpointer scalar n pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,308) (word_add stackpointer (word 1024),64)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read SP s = stackpointer /\
               read X1 s = scalar /\
               bignum_from_memory (scalar,7) s = n)
          (\s. read PC s = word(pc + 308) /\
               bignum_from_memory (word_add stackpointer (word 1024),8) s =
               edwards448_comb_u (2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4)))
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                      X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(word_add stackpointer (word 1024),64)])`;;

let C448_XRECODE_TAC execth : tactic =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `bignum_from_memory (scalar,7) s0` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `n:num`)) THEN
  ARM_STEPS_TAC execth (1--8) THEN
  RULE_ASSUM_TAC(CONV_RULE(TRY_CONV(RAND_CONV
   (REWRITE_CONV[C448_AND_FC_1] THENC WORD_REDUCE_CONV)))) THEN
  ARM_ACCSTEPS_TAC execth [24;25;26;27;28;29;30;57;58;59;60;61;62;63;64]
   (9--77) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM C448_CLAMP] THEN
  REWRITE_TAC[C448_SHR1_8; edwards448_comb_u] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[C448_E_BIT; C448_BIT0_FC] THEN
  REWRITE_TAC[CONJUNCT1 EDWARDS448_COMB_C0; n_448; MULT_CLAUSES;
              ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  C448_SUM_EQ_TAC;;

(* ------------------------------------------------------------------------- *)
(* The x448 end: after tozinv (X to 7 words at sp + 1120) and the inverse,   *)
(* T1 = Y * zi at sp + 192, T2 = T1^2 at sp + 256 (res in x4), then the      *)
(* full reduction of T2 into res.                                            *)
(* ------------------------------------------------------------------------- *)

let c448_xfinal_mul_goal mc = vsubst [mc,`mc:byte list`]
 `!stackpointer st y zi res pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,2336) (stackpointer,512) /\
     nonoverlapping (st,128) (stackpointer,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read SP s = stackpointer /\
               read X0 s = st /\
               bignum_from_memory (word_add st (word 64),8) s = y /\
               r56_bounded 72058693549555711 y /\
               bignum_from_memory (word_add stackpointer (word 1120),7) s = zi
                 /\
               read (memory :> bytes64(word_add stackpointer (word 1096))) s =
               res)
          (\s. read PC s = word(pc + 2100) /\
               read X4 s = res /\
               (&(r56_value(bignum_from_memory
                  (word_add stackpointer (word 256),8) s)):int ==
                (&(r56_value y) * &zi) pow 2) (mod &p_448))
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                      X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26;
                      X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512)])`;;

let C448_XFINAL_MUL_TAC execth hints nlast : tactic =
  let ws = map (fun i -> mk_var("w_" ^ string_of_int i, `:int64`)) (0--6) in
  let ls = map (subst (zip ws r56_f7_vars)) r56_f7_limbs in
  let is = c448_r56_atoms "i_" in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `bignum_from_memory (word_add st (word 64),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "w_"
   `bignum_from_memory (word_add stackpointer (word 1120),7) s0` THEN
  MAP_EVERY (fun v -> FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> is_eq(concl th) && rand(concl th) = v)))
    [`y:num`; `zi:num`] THEN
  R56_EXPAND_BOUNDS_TAC THEN
  (fun g -> r56_fe := [("Y", c448_r56_atoms "y_")];
            r56_m := 0; lc_count := 0; lin_count := 0; lc_atoms := [];
            n28_reset(); ALL_TAC g) THEN
  N28_STEPS_TAC execth (1--23) THEN
  MP_TAC(SPECL ws R56_FROM7_LEMMA) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
  MAP_EVERY (fun (v, l) -> ABBREV_TAC (mk_eq(v, l))) (zip is ls) THEN
  RULE_ASSUM_TAC(fun th ->
    if can (term_match [] `val(x:int64) < 2 EXP 56`) (concl th)
    then MATCH_MP (ARITH_RULE `x < 2 EXP 56 ==> x <= 72057594037927935`) th
    else th) THEN
  (fun g -> r56_fe := [("Y", c448_r56_atoms "y_"); ("I56", is)];
            ALL_TAC g) THEN
  R56N_HINTS_TAC execth 23 (filter (fun (_,p,_,_,_) -> 23 < p) hints) THEN
  ARM_STEPS_TAC execth [nlast] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN R56_FINISH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The main code (edwards448_scalarmulbase and, with the clamping recode and *)
(* the u-coordinate end, curve448_x448base, and their _alt versions), from   *)
(* the end of the prologue to the epilogue, with SP = stackpointer + 304     *)
(* (the inverse uses the 304 bytes below it). The frame, relative to         *)
(* stackpointer, has the scratch area of the point operations at 304, x0 =   *)
(* stackpointer + 816: ACC X, Y, Z, T at 816, 880, 944, 1008, the selected   *)
(* entry SEL X, Y, K at 1072, 1136, 1200 (in a comb that selects from a      *)
(* window for each addition), the scalar word (or the recoded scalar) at     *)
(* 1328, res at 1400, the table pointer (or the pointer to the next selected *)
(* entry) at 1408, the round counter at 1416 and the 7-word Z (X for x448),  *)
(* then its inverse, at 1424.                                                *)
(*                                                                           *)
(* Offsets in the code: k >= 0x14c is shifted by c448_sh (c448_o), and the   *)
(* end (C448_EXIT_TAC, C448_XEXIT_TAC) has tozinv at 0xad0 and the final     *)
(* code at 0xb90 before that shift.                                          *)
(* ------------------------------------------------------------------------- *)

type c448_config =
  { c448_cmc : thm;                       (* SPECL [pc; tables] mc *)
    c448_cexec : thm * thm option array;
    c448_xv : bool;                       (* the x448 variant *)
    c448_sh : int;
    c448_subs : int * int * int * int;    (* select, madd_scan, dbl, inverse *)
    c448_recode : thm * thm;
    c448_digits : (thm * thm) array;
    c448_initacc : thm * thm;
    c448_shiftw : thm * thm;
    c448_select : thm * thm;
    c448_madd : thm * thm;
    c448_dbl : thm * thm;
    c448_tozinv : thm * thm;
    c448_final : thm * thm list;
    c448_winsel : thm;
    c448_endth : thm };;                  (* C448_AFFINE or C448_X448_FINAL *)

let c448_o cfg k = if k >= 0x14c then k + cfg.c448_sh else k;;

let c448_pcp k = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral k);;

let c448_pco cfg k = c448_pcp (c448_o cfg k);;

let c448_rd k = subst [mk_small_numeral k,`k:num`]
  `read (memory :> bytes(word_add stackpointer (word k),8 * 8)) s`;;

let c448_tuple l = end_itlist (curry mk_pair) l;;

let c448_zpow a = mk_comb(`group_zpow edwards448_group F_448`,a);;

let c448_wt jj =
  mk_binop `( * ):num->num->num` (mk_binop `EXP` `2` jj) `u:num`;;

let c448_accv jj m =
  list_mk_comb(`edwards448_comb_acc`,
   [`u:num`; mk_binop `(-):num->num->num` `14` jj; mk_small_numeral m]);;

let c448_common loop t =
  [`read SP s = word_add stackpointer (word 304)`;
   `read X0 s = word_add stackpointer (word 816)`;
   subst [t,`t:num`] `read (memory :> bytes(word tables,30720)) s = t`;
   `read (memory :> bytes64 (word_add stackpointer (word 1400))) s = res`;
   `read (memory :> bytes64 (word_add stackpointer (word 1408))) s =
    word tables`] @
  (if loop then
    [`read (memory :> bytes64 (word_add stackpointer (word 1416))) s =
      word_sub (word 13) (word j)`] else []);;

let c448_accfact a =
  list_mk_comb(`c448_accrep`,[a;
                              c448_tuple (map c448_rd [816;880;944;1008])]);;

(* ------------------------------------------------------------------------- *)
(* Tactics.                                                                  *)
(* ------------------------------------------------------------------------- *)

let C448_ABBREV_READS_TAC sv l =
  MAP_EVERY (fun (v,a) ->
    ABBREV_TAC(mk_eq(mk_var(v,`:num`),
      subst [mk_small_numeral a,`k:num`; sv,`s:armstate`]
       `read (memory :> bytes(word_add stackpointer (word k),8 * 8)) s`))) l;;

let c448_acc_names p =
  map (fun (v,k) -> v^p,k) ["x",816; "y",880; "z",944; "w",1008];;
let c448_sel_names p =
  map (fun (v,k) -> v^p,k) ["x",1072; "y",1136; "k",1200];;

let C448_REP_BOUNDS_TAC (asl,w) =
  let ths = mapfilter (fun (_,th) ->
     let c = concl th in
     if can (term_match [] `c448_accrep P (x,y,z,w)`) c
     then GEN_REWRITE_RULE I [c448_accrep] th
     else if can (term_match [] `c448_selrep P (x,y,z)`) c
     then GEN_REWRITE_RULE I [c448_selrep] th
     else failwith "") asl in
  MAP_EVERY STRIP_ASSUME_TAC ths (asl,w);;

let C448_VAL_WORD_IDX = prove
 (`!u m i. val(word(edwards448_comb_idx u m i + 1):int64) =
           edwards448_comb_idx u m i + 1 /\
           1 <= edwards448_comb_idx u m i + 1 /\
           edwards448_comb_idx u m i + 1 <= 32`,
  REPEAT GEN_TAC THEN
  ASSUME_TAC(SPECL [`u:num`; `m:num`; `i:num`] EDWARDS448_COMB_IDX_BOUND) THEN
  REPEAT CONJ_TAC THENL [ALL_TAC; ARITH_TAC; ASM_ARITH_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

let C448_IDX_TAC wt m =
  MP_TAC(SPECL [wt; mk_small_numeral m; `14`] C448_VAL_WORD_IDX) THEN
  STRIP_TAC;;

let C448_SHIFT_BOUND = prove
 (`!j u. j <= 15 /\ u < 2 EXP 450 ==> 2 EXP j * u < 2 EXP 511`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  TRANS_TAC LET_TRANS `2 EXP 15 * u` THEN CONJ_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL; LE_EXP] THEN ASM_ARITH_TAC;
    UNDISCH_TAC `u < 2 EXP 450` THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC]);;

let c448_neg wt m =
  list_mk_comb(`edwards448_comb_neg`,[wt; mk_small_numeral m; `14`]);;

let C448_ANTS_TAC =
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC));
    DISCH_TAC];;

let c448_vars4 p = map (fun v -> mk_var(v^p,`:num`)) ["x";"y";"z";"w"];;
let c448_vars3 p = map (fun v -> mk_var(v^p,`:num`)) ["x";"y";"k"];;

(* The loop counter at the end of the body. *)

let C448_COUNTER_LEMMA = prove
 (`!j. j < 14
       ==> val(word_sub (word 13) (word j):int64) = 13 - j /\
           word_sub (word_sub (word 13) (word j)) (word 1):int64 =
           word_sub (word 13) (word(j + 1))`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `j MOD 2 EXP 64 = j /\ 13 MOD 2 EXP 64 = 13`
     (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      COND_CASES_TAC THEN ASM_ARITH_TAC];
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE]);;

(* The common start of the exit: the inversion of the 7-word reduction zw   *)
(* of Z (X for x448) into zi at sp + 1424, then x0 := sp + 816.             *)

let C448_EXIT_INV_TAC cfg =
  let _,_,_,ioff = cfg.c448_subs and mc,th = cfg.c448_tozinv in
  let zc = if cfg.c448_xv then `xa:num` else `za:num` in
  REWRITE_TAC[ARITH_RULE `14 - 14 = 0`] THEN
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate` (c448_acc_names "a") THEN
  C448_REP_BOUNDS_TAC THEN
  ARM_STEPS_TAC cfg.c448_cexec [1] THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448_cmc,cfg.c448_cexec,c448_o cfg 0xad0,mc,th)
   [`read SP s`; `read X0 s`; zc; c448_pco cfg 0xad0] 2 THEN
  ABBREV_TAC `zw = read (memory :> bytes
    (word_add stackpointer (word 1424),8 * 7)) s2` THEN
  ARM_STEPS_TAC cfg.c448_cexec (3--5) THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448_cmc,cfg.c448_cexec,ioff,bignum_inv_p448_mc,
    BIGNUM_INV_P448_SUBROUTINE_CORRECT)
   [`read X0 s`; `read X1 s`; `zw:num`; c448_pcp ioff; `read SP s`;
    `read X30 s`] 6 THEN
  ABBREV_TAC `zi = if p_448 divides zw then 0 else inverse_mod p_448 zw` THEN
  ARM_STEPS_TAC cfg.c448_cexec [7];;

let C448_FINAL_GROUP_TAC k =
  MP_TAC(SPEC k EDWARDS448_COMB_FINAL_GROUP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]));;

(* The ed end: (x,y) = (X / Z, Y / Z) into res and res + 56. *)

let C448_EXIT_TAC cfg =
  let fmc,fths = cfg.c448_final in
  let fmul = el 0 fths and fto7a = el 1 fths and fto7b = el 2 fths in
  let foff = c448_o cfg 0xb90 in
  C448_EXIT_INV_TAC cfg THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448_cmc,cfg.c448_cexec,foff,fmc,fmul)
   [`read SP s`; `read X0 s`; `xa:num`; `ya:num`; `zi:num`; `res:int64`;
    c448_pcp foff] 8 THEN
  ABBREV_TAC `xz = read (memory :> bytes
    (word_add stackpointer (word 496),8 * 8)) s8` THEN
  ABBREV_TAC `yz = read (memory :> bytes
    (word_add stackpointer (word 560),8 * 8)) s8` THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448_cmc,cfg.c448_cexec,foff,fmc,fto7a)
   [`read SP s`; `xz:num`; `res:int64`; c448_pcp foff] 9 THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448_cmc,cfg.c448_cexec,foff,fmc,fto7b)
   [`read SP s`; `yz:num`; `res:int64`; c448_pcp foff] 10 THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[] THEN
  C448_FINAL_GROUP_TAC `n:num` THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC cfg.c448_endth THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value xa`; `r56_value ya`; `r56_value za`; `r56_value wa`;
    `zw:num`] THEN
  ASM_REWRITE_TAC[];;

(* The x448 end: (Y / X)^2 into res. *)

let C448_XEXIT_TAC cfg =
  let fmc,fths = cfg.c448_final in
  let fmul = el 0 fths and fto7 = el 1 fths in
  let foff = c448_o cfg 0xb90 in
  C448_EXIT_INV_TAC cfg THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448_cmc,cfg.c448_cexec,foff,fmc,fmul)
   [`read SP s`; `read X0 s`; `ya:num`; `zi:num`; `res:int64`;
    c448_pcp foff] 8 THEN
  ABBREV_TAC `tz = read (memory :> bytes
    (word_add stackpointer (word 560),8 * 8)) s8` THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448_cmc,cfg.c448_cexec,foff,fmc,fto7)
   [`read SP s`; `tz:num`; `res:int64`; c448_pcp foff] 9 THEN
  ENSURES_FINAL_STATE_TAC THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ASM_REWRITE_TAC[] THEN
  C448_FINAL_GROUP_TAC `2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4)` THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC cfg.c448_endth THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value xa`; `r56_value ya`; `r56_value za`; `r56_value wa`;
    `zw:num`] THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The start of the proof of the main code: the scalar (clamped for x448),   *)
(* the recoded scalar u and its bound.                                       *)
(* ------------------------------------------------------------------------- *)

let C448_CLAMP_BOUND = prove
 (`!n. 2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4) < 2 EXP 448`,
  GEN_TAC THEN MP_TAC(SPECL [`n:num`; `2 EXP 447`] MOD_LT_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN ARITH_TAC);;

let C448_OPEN_TAC cfg =
  let k = if cfg.c448_xv then `2 EXP 447 + (n MOD 2 EXP 447 - n MOD 4)`
          else `n:num` in
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; GSYM SEQ_ASSOC;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  BIGNUM_TERMRANGE_TAC `7` `n:num` THEN
  SUBGOAL_THEN (mk_comb(mk_comb(`(<):num->num->bool`,k),`2 EXP 448`))
  ASSUME_TAC THENL
   [REWRITE_TAC[C448_CLAMP_BOUND] THEN
    ASM_REWRITE_TAC[ARITH_RULE `2 EXP 448 = 2 EXP (64 * 7)`];
    ALL_TAC] THEN
  ABBREV_TAC (mk_eq(`u:num`,mk_comb(`edwards448_comb_u`,k))) THEN
  SUBGOAL_THEN `u < 2 EXP 450` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC EDWARDS448_COMB_U_BOUND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Safety: the invariant of the main loop, the calls of the local            *)
(* subroutines select, madd_scan and dbl and of the inverse (their safety    *)
(* theorems assumed as H_SELECT, H_MADD, H_DBL and H_INV), and one iteration *)
(* of the main loop (a doubling and five mixed additions).                   *)
(* ------------------------------------------------------------------------- *)

let c448_safe_inv =
 `\i s. read SP s = word_add stackpointer (word 304) /\
        read X0 s = word_add stackpointer (word 816) /\
        read (memory :> bytes64 (word_add stackpointer (word 1400))) s = res /\
        read (memory :> bytes64 (word_add stackpointer (word 1408))) s =
        word tables /\
        read (memory :> bytes64 (word_add stackpointer (word 1416))) s =
        word_sub (word 13) (word i)`;;

let c448_safe_allowed = ref
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `i:num`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`;
   `f_ev_pre:int64->int64->num->num->int64->(uarch_event)list`];;

let C448_SAFETY_SIM_TAC (mc,execth) off submc insts asmname n =
  REMOVE_THEN asmname (fun safety_th ->
    ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
        (mc,execth,off,submc,safety_th)
        (`e:(uarch_event)list` :: insts) n THENL
     [EXISTS_E2_TAC(ref (!c448_safe_allowed));
      LABEL_TAC asmname safety_th]);;

let C448_SELECT_SAFETY_TAC cfg =
  let off,_,_,_ = cfg.c448_subs and mc,_ = cfg.c448_select in
  C448_SAFETY_SIM_TAC (cfg.c448_cmc,cfg.c448_cexec) off mc
   [`read X0 s`; `read X1 s`; c448_pcp off; `read X30 s`] "H_SELECT";;

let C448_MADD_SAFETY_TAC cfg =
  let _,off,_,_ = cfg.c448_subs and mc,_ = cfg.c448_madd in
  C448_SAFETY_SIM_TAC (cfg.c448_cmc,cfg.c448_cexec) off mc
   [`read X0 s`; `read SP s`; `read X1 s`; c448_pcp off; `read X30 s`]
   "H_MADD";;

let C448_DBL_SAFETY_TAC cfg =
  let _,_,off,_ = cfg.c448_subs and mc,_ = cfg.c448_dbl in
  C448_SAFETY_SIM_TAC (cfg.c448_cmc,cfg.c448_cexec) off mc
   [`read X0 s`; `read SP s`; c448_pcp off; `read X30 s`] "H_DBL";;

let C448_INV_SAFETY_TAC cfg =
  let _,_,_,off = cfg.c448_subs in
  C448_SAFETY_SIM_TAC (cfg.c448_cmc,cfg.c448_cexec) off bignum_inv_p448_mc
   [`read X0 s`; `read X1 s`; c448_pcp off; `read SP s`; `read X30 s`]
   "H_INV";;

(* One iteration of the main loop. *)

let C448_SAFE_BODY_TAC cfg =
  let ex = cfg.c448_cexec in
  REPEAT STRIP_TAC THEN ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC ex [1] THEN C448_DBL_SAFETY_TAC cfg 2 THEN
  ARM_STEPS_TAC ex (3--23) THEN C448_MADD_SAFETY_TAC cfg 24 THEN
  ARM_STEPS_TAC ex (25--45) THEN C448_MADD_SAFETY_TAC cfg 46 THEN
  ARM_STEPS_TAC ex (47--67) THEN C448_MADD_SAFETY_TAC cfg 68 THEN
  ARM_STEPS_TAC ex (69--89) THEN C448_MADD_SAFETY_TAC cfg 90 THEN
  ARM_STEPS_TAC ex (91--128) THEN C448_MADD_SAFETY_TAC cfg 129 THEN
  MP_TAC(SPEC `i:num` C448_COUNTER_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ARM_STEPS_TAC ex (130--133) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= 13 - i <=> i + 1 < 14`] THEN
    COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

