(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared part of the proofs of the two x86 P-256 fixed-base scalar          *)
(* multiplications p256_montjscalarmulbase{_alt,}, which compute n * G by    *)
(* the folded signed comb of common/p256_signed_comb.ml. The two codes have  *)
(* the same main code (up to call targets) and three local routines: a       *)
(* doubling and a mixed addition that also scan a window of the precomputed *)
(* table for the next entry, and a selection that only scans, with SSE2 and *)
(* calls to local copies of bignum_montmul_p256_alt and                      *)
(* bignum_montsqr_p256_alt in the _alt version, with AVX2 and the non-alt    *)
(* field operations in the other.                                            *)
(*                                                                           *)
(* This file has what the two proofs share:                                  *)
(*  - the few definitions and lemmas of the point-operation proofs that are  *)
(*    used, copied (the point operations themselves are not used);           *)
(*  - the Montgomery-Jacobian representation, with the table entries from    *)
(*    P256_HMB_ENTRY_THM;                                                    *)
(*  - the digit computation of the main code, as a function of its EXEC;     *)
(*  - for the local routines: the field-operation macro tactics, the local   *)
(*    call tactics, the SSE2 and AVX2 table scans and the selection, as      *)
(*    functions of the routines blob and its EXEC, and the point algebra;    *)
(*  - the mathematics of the main code and its correctness and safety        *)
(*    proofs, as tactics taking a value of type p256_cb_config.              *)
(* Each proof keeps its code, its statements and its routine proofs. All     *)
(* names are p256_cb_* or P256_CB_*, except for the copied lemmas, which     *)
(* keep their names.                                                         *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp256.ml";;
needs "common/p256_signed_comb.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

(* ------------------------------------------------------------------------- *)
(* Definitions and lemmas of the point-operation proofs p256_montjdouble.ml  *)
(* and p256_montjmixadd.ml (identical in their _alt versions), copied: the   *)
(* representations, the field-level lemmas used by the macro tactics and the *)
(* point algebra.                                                            *)
(* ------------------------------------------------------------------------- *)

let p256shortishredlemma = prove
 (`!n. n < 24 * 2 EXP 256
       ==> let q = n DIV 2 EXP 256 + 1 in
           q <= 24 /\
           q < 2 EXP 64 /\
           q * p_256 <= n + p_256 /\
           n < q * p_256 + p_256`,
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[p_256] THEN ARITH_TAC);;

let FORALL_INT_CASES' = prove
 (`!P. (!x:int. P x) <=> (!n. P(&n)) /\ (!n. ~(n = 0) ==> P(-- &n))`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [FORALL_INT_CASES] THEN
  MESON_TAC[INT_NEG_EQ_0; INT_OF_NUM_EQ]);;

let p256shortintredlemma = prove
 (`!n. --(&p_256) <= n /\ n <= &4 * &2 pow 256
       ==> let q = (&2 pow 256 + n) div &2 pow 256 in
           &0 <= q /\ q < &6 /\
           q < &2 pow 64 /\
           q * &p_256 <= n + &p_256 /\
           n < q * &p_256 + &p_256`,
  ONCE_REWRITE_TAC[INT_ARITH `&2 pow 256 + n:int = &1 * &2 pow 256 + n`] THEN
  SIMP_TAC[INT_DIV_MUL_ADD; INT_POW_EQ_0; INT_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[FORALL_INT_CASES'; INT_DIV_LNEG] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_DIV; INT_OF_NUM_REM] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_256] THEN ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REWRITE_TAC[INT_LE_NEG2; INT_OF_NUM_CLAUSES] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `n < 2 EXP 256` ASSUME_TAC THENL
   [UNDISCH_TAC `n <= p_256` THEN REWRITE_TAC[p_256] THEN ARITH_TAC;
    ASM_SIMP_TAC[DIV_LT; MOD_LT]] THEN
  UNDISCH_TAC `n <= p_256` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[p_256] THEN INT_ARITH_TAC);;

let DESUM_RULE' = cache DESUM_RULE and DECARRY_RULE' = cache DECARRY_RULE;;

let unilemma0 = prove
 (`x = a MOD p_256 ==> x < p_256 /\ &x = &a rem &p_256`,
  REWRITE_TAC[INT_OF_NUM_REM; p_256] THEN ARITH_TAC);;

let unilemma1 = prove
 (`&x = a rem &p_256 ==> x < p_256 /\ &x = a rem &p_256`,
  SIMP_TAC[GSYM INT_OF_NUM_LT; INT_LT_REM_EQ; p_256] THEN INT_ARITH_TAC);;

let lemont = prove
 (`(&i * x * y) rem &p_256 = (&i * x rem &p_256 * y rem &p_256) rem &p_256`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let demont = prove
 (`(&(NUMERAL n) * &x) rem &p_256 = (&(NUMERAL n) * &x rem &p_256) rem &p_256`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let pumont = prove
 (`(&(inverse_mod p_256 (2 EXP 256)) *
    (&2 pow 256 * x) rem &p_256 * (&2 pow 256 * y) rem &p_256) rem &p_256 =
   (&2 pow 256 * x * y) rem &p_256`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(i * t:int == &1) (mod p)
    ==> (i * (t * x) * (t * y) == t * x * y) (mod p)`) THEN
  REWRITE_TAC[GSYM num_congruent; INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[INVERSE_MOD_LMUL_EQ; COPRIME_REXP; COPRIME_2; p_256] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let dismont = prove
 (`((&2 pow 256 * x) rem &p_256 + (&2 pow 256 * y) rem &p_256) rem &p_256 =
   (&2 pow 256 * (x + y)) rem &p_256 /\
   ((&2 pow 256 * x) rem &p_256 - (&2 pow 256 * y) rem &p_256) rem &p_256 =
   (&2 pow 256 * (x - y)) rem &p_256 /\
   (&(NUMERAL n) * (&2 pow 256 * x) rem &p_256) rem &p_256 =
   (&2 pow 256 * (&(NUMERAL n) * x)) rem &p_256`,
  REPEAT CONJ_TAC THEN CONV_TAC INT_REM_DOWN_CONV THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC);;

let unmont = prove
 (`(&(inverse_mod p_256 (2 EXP 256)) * (&2 pow 256 * x) rem &p_256) rem &p_256 =
   x rem &p_256`,
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(i * e:int == &1) (mod p) ==> (i * e * x == x) (mod p)`) THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; GSYM num_congruent; INVERSE_MOD_LMUL_EQ] THEN
  REWRITE_TAC[COPRIME_REXP; COPRIME_2; p_256] THEN CONV_TAC NUM_REDUCE_CONV);;

let unreplemma = prove
 (`!x. x < p_256
         ==> x =
             (2 EXP 256 * (inverse_mod p_256 (2 EXP 256) * x) MOD p_256) MOD
             p_256`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  ASM_REWRITE_TAC[MOD_UNIQUE] THEN
  REWRITE_TAC[CONG] THEN CONV_TAC MOD_DOWN_CONV THEN
  REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
   `(i * e == 1) (mod p) ==> (i * e * x == x) (mod p)`) THEN
  REWRITE_TAC[INVERSE_MOD_RMUL_EQ] THEN
  REWRITE_TAC[COPRIME_REXP; COPRIME_2; p_256] THEN CONV_TAC NUM_REDUCE_CONV);;

let weierstrass_of_jacobian_p256_double = prove
 (`!P1 P2 x1 y1 z1 x3 y3 z3.
        jacobian_double_unexceptional nistp256
         (x1 rem &p_256,y1 rem &p_256,z1 rem &p_256) =
        (x3 rem &p_256,y3 rem &p_256,z3 rem &p_256)
        ==> weierstrass_of_jacobian (integer_mod_ring p_256)
                (x1 rem &p_256,y1 rem &p_256,z1 rem &p_256) = P1
            ==> weierstrass_of_jacobian (integer_mod_ring p_256)
                  (x3 rem &p_256,y3 rem &p_256,z3 rem &p_256) =
                group_mul p256_group P1 P1`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[nistp256; P256_GROUP] THEN
  MATCH_MP_TAC WEIERSTRASS_OF_JACOBIAN_DOUBLE_UNEXCEPTIONAL THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256] THEN
  ASM_REWRITE_TAC[jacobian_point; INTEGER_MOD_RING_CHAR;
                  INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p_256; b_256] THEN CONV_TAC INT_REDUCE_CONV);;

let weierstrass_of_affine_p256 = prove
 (`weierstrass_of_jacobian (integer_mod_ring p_256)
                           (x rem &p_256,y rem &p_256,&1 rem &p_256) =
   SOME(x rem &p_256,y rem &p_256)`,
  MP_TAC(ISPEC `integer_mod_ring p_256` RING_INV_1) THEN
  REWRITE_TAC[weierstrass_of_jacobian; ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_256] THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[GSYM p_256; option_INJ; PAIR_EQ; INT_MUL_RID; INT_REM_REM]);;

let weierstrass_of_jacobian_p256_add = prove
 (`!P1 P2 x1 y1 z1 x2 y2 z2 x3 y3 z3.
        ~(weierstrass_of_jacobian (integer_mod_ring p_256)
           (x1 rem &p_256,y1 rem &p_256,z1 rem &p_256) =
          weierstrass_of_jacobian (integer_mod_ring p_256)
           (x2 rem &p_256,y2 rem &p_256,z2 rem &p_256)) /\
        jacobian_add_unexceptional nistp256
         (x1 rem &p_256,y1 rem &p_256,z1 rem &p_256)
         (x2 rem &p_256,y2 rem &p_256,z2 rem &p_256) =
        (x3 rem &p_256,y3 rem &p_256,z3 rem &p_256)
        ==> weierstrass_of_jacobian (integer_mod_ring p_256)
                (x1 rem &p_256,y1 rem &p_256,z1 rem &p_256) = P1 /\
            weierstrass_of_jacobian (integer_mod_ring p_256)
                (x2 rem &p_256,y2 rem &p_256,z2 rem &p_256) = P2
            ==> weierstrass_of_jacobian (integer_mod_ring p_256)
                  (x3 rem &p_256,y3 rem &p_256,z3 rem &p_256) =
                group_mul p256_group P1 P2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[nistp256; P256_GROUP] THEN
  MATCH_MP_TAC WEIERSTRASS_OF_JACOBIAN_ADD_UNEXCEPTIONAL THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [ALL_TAC;
    W(MP_TAC o PART_MATCH (rand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o
      rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256] THEN
  ASM_REWRITE_TAC[jacobian_point; INTEGER_MOD_RING_CHAR;
                  INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p_256; b_256] THEN CONV_TAC INT_REDUCE_CONV);;

let represents_p256 = new_definition
 `represents_p256 P (x,y,z) <=>
        x < p_256 /\ y < p_256 /\ z < p_256 /\
        weierstrass_of_jacobian (integer_mod_ring p_256)
         (tripled (montgomery_decode (256,p_256)) (x,y,z)) = P`;;

let represents2_p256 = new_definition
 `represents2_p256 P (x,y) <=>
        x < p_256 /\ y < p_256 /\
        SOME(paired (montgomery_decode (256,p_256)) (x,y)) = P`;;

(* ------------------------------------------------------------------------- *)
(* Facts about the representation: negation of an affine and of a Jacobian  *)
(* point, an affine point as a Jacobian one (z = 2^256 MOD p_256, i.e. 1 in *)
(* Montgomery form), the point at infinity, and the Montgomery form of      *)
(* SOME(&x,&y).                                                              *)
(* ------------------------------------------------------------------------- *)

let P256_CB_P256_NZ = prove
 (`~(&p_256:int = &0) /\ ~(p_256 = 0) /\ ODD p_256`,
  REWRITE_TAC[INT_OF_NUM_EQ; p_256] THEN CONV_TAC NUM_REDUCE_CONV);;

let P256_CB_REPRESENTS2_NEG = prove
 (`!P x y. represents2_p256 P (x,y) /\ ~(y = 0)
           ==> represents2_p256 (group_inv p256_group P) (x,p_256 - y)`,
  REWRITE_TAC[represents2_p256; paired] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[P256_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; montgomery_decode] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE; GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INTEGER_RULE);;

let P256_CB_REPRESENTS_NEG = prove
 (`!P x y z.
        represents_p256 P (x,y,z)
        ==> P IN group_carrier p256_group
            ==> represents_p256 (group_inv p256_group P)
                   (x,(if y = 0 then 0 else p_256 - y),z)`,
  REWRITE_TAC[represents_p256] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_256`; `ring_neg (integer_mod_ring p_256) (&3)`;
    `&b_256:int`;
    `tripled (montgomery_decode (256,p_256)) (x,y,z)`]
   WEIERSTRASS_OF_JACOBIAN_NEG) THEN
  ASM_REWRITE_TAC[jacobian_point; GSYM nistp256; P256_GROUP; tripled] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P256] THEN
    REWRITE_TAC[b_256; IN_INTEGER_MOD_RING_CARRIER; p_256;
                INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[GSYM p_256] THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC] THEN
    MATCH_MP_TAC MONTGOMERY_DECODE THEN
    REWRITE_TAC[p_256] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[jacobian_neg; INTEGER_MOD_RING_CLAUSES; nistp256] THEN
    REWRITE_TAC[PAIR_EQ] THEN REWRITE_TAC[montgomery_decode] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN
    REWRITE_TAC[INT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC(INTEGER_RULE
     `(--x:int == y) (mod n) ==> (--(a * x) == a * y) (mod n)`) THEN
    REWRITE_TAC[GSYM INT_REM_EQ; INT_REM_LNEG] THEN
    REWRITE_TAC[INT_ABS_NUM; INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN
    ASM_SIMP_TAC[MOD_LT] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[MOD_0] THEN
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; LT_IMP_LE] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

(* The Montgomery form of 1, as the code writes it (words 1,           *)
(* 0xffffffff00000000, 0xffffffffffffffff, 0x00000000fffffffe).        *)

let p256_cb_mont1 = new_definition
 `p256_cb_mont1 =
  0x00000000fffffffeffffffffffffffffffffffff000000000000000000000001`;;

let P256_CB_MONT1 = prove
 (`p256_cb_mont1 = 2 EXP 256 MOD p_256 /\ p256_cb_mont1 < p_256 /\
   montgomery_decode (256,p_256) p256_cb_mont1 = &1`,
  REWRITE_TAC[p256_cb_mont1; montgomery_decode; p_256] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV INVERSE_MOD_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let P256_CB_REPRESENTS_AFFINE = prove
 (`!P x y. represents2_p256 P (x,y)
           ==> represents_p256 P (x,y,p256_cb_mont1)`,
  REWRITE_TAC[represents2_p256; represents_p256; paired; tripled] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[P256_CB_MONT1] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[montgomery_decode] THEN
  SUBGOAL_THEN `&1:int = &1 rem &p_256` SUBST1_TAC THENL
   [REWRITE_TAC[p_256] THEN CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; weierstrass_of_affine_p256]);;

(* The Montgomery forms (2^256 * x MOD p_256, 2^256 * y MOD p_256) of       *)
(* SOME(&x,&y) for x, y < p_256.                                             *)

let P256_CB_REPRESENTS2 = prove
 (`!P x y. x < p_256 /\ y < p_256 /\ P = SOME(&x,&y)
           ==> represents2_p256 P ((2 EXP 256 * x) MOD p_256,
                                   (2 EXP 256 * y) MOD p_256)`,
  SUBGOAL_THEN
   `!x. x < p_256
        ==> montgomery_decode (256,p_256) ((2 EXP 256 * x) MOD p_256) = &x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`256`; `p_256`; `&x:int`] MONTGOMERY_DECODE_ENCODE) THEN
    REWRITE_TAC[montgomery_encode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM;
                NUM_OF_INT_OF_NUM; P256_CB_P256_NZ; INT_POS] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[represents2_p256; paired] THEN
    REWRITE_TAC[MOD_LT_EQ; P256_CB_P256_NZ]]);;

(* From |- P = SOME(&x,&y) with numerals x, y < p_256,                      *)
(* P256_CB_REPRESENTS2_RULE gives |- represents2_p256 P (x',y') with x', y'  *)
(* the Montgomery forms.                                                     *)

let P256_CB_REPRESENTS2_RULE =
  let red = REWRITE_CONV[p_256] THENC NUM_REDUCE_CONV in
  fun th ->
    let p,r = dest_eq(concl th) in
    let x,y = dest_pair(rand r) in
    let th1 = SPECL [p; rand x; rand y] P256_CB_REPRESENTS2 in
    let ant = lhand(concl th1) in
    let th2 = MP th1 (CONJ (EQT_ELIM(red(lhand ant)))
                       (CONJ (EQT_ELIM(red(lhand(rand ant)))) th)) in
    CONV_RULE(RAND_CONV(BINOP_CONV red)) th2;;

(* ------------------------------------------------------------------------- *)
(* The precomputed table (41024 bytes) has entries of 64 bytes (x then y, 4  *)
(* little-endian words each, in Montgomery form): 128 for the top block      *)
(* m = 8, then 64 for each block m = 7, 6, ..., 0, then -G. Entry idx of     *)
(* block m is the affine form of p256_hmb_entry m idx * G                    *)
(* (P256_HMB_ENTRY_THM). The table lemma of each proof states this, with     *)
(* y <> 0 for each entry, and is proved by P256_CB_TABLE_TAC.                *)
(* ------------------------------------------------------------------------- *)

let P256_CB_BYTES_LOADED_TAC datadef =
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num` datadef)];;

(* The Montgomery forms of all the entries and of -G. *)

let p256_cb_table_entries () =
  P256_CB_REPRESENTS2_RULE
   (SIMP_RULE[GROUP_ZPOW_NEG; GROUP_ZPOW_1; GENERATOR_IN_GROUP_CARRIER_256]
     P256_HMB_NEG_G_THM) ::
  flat(map (fun m ->
              map (fun idx ->
                P256_CB_REPRESENTS2_RULE(P256_HMB_ENTRY_THM m idx))
                  (0--(1 lsl (p256_hmb_teeth_ml m - 1) - 1)))
           (0--8));;

(* The proof of the table lemma, for the table data definition datadef and   *)
(* its bytes-loaded lemma bldth. The 5128 word reads are resolved through a  *)
(* hash table keyed on the read term: rewriting with the read facts by       *)
(* REWRITE_TAC would be quadratic.                                           *)

let P256_CB_TABLE_TAC bldth datadef =
  let tbl = Hashtbl.create 10000 in
  let is_read64 tm =
    match tm with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                     Comb(Const("bytes64",_),_))),_) -> true
    | _ -> false in
  let READ_CONV tm =
    if is_read64 tm then
      try Hashtbl.find tbl (string_of_term tm)
      with Not_found -> failwith "P256_CB_TABLE_TAC: read not found"
    else failwith "P256_CB_TABLE_TAC" in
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
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC(p256_cb_table_entries ()) THEN CONV_TAC NUM_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The comb digits as computed by the main code. Each digit reads two words  *)
(* a, b of the scalar word w and gathers T teeth at stride 4 from the        *)
(* 64-bit chunk c = word_subword (word_join b a) (r,64); the result is r9 =  *)
(* the negation flag and r8 = index + 1. The values of r8 and r9 in terms    *)
(* of c are taken from a simulation of one occurrence of the code for each   *)
(* T (7 and 8); every occurrence computes the same terms from its own        *)
(* chunk.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p256_cb_dwin = new_definition
 `p256_cb_dwin x nt =
    nsum (0..nt-1) (\t. ((x DIV 2 EXP (4 * t)) MOD 2) * 2 EXP t)`;;

let p256_cb_dneg = new_definition
 `p256_cb_dneg v nt = if v < 2 EXP (nt - 1) then 1 else 0`;;

let p256_cb_didx = new_definition
 `p256_cb_didx v nt =
    if v < 2 EXP (nt - 1) then 2 EXP (nt - 1) - 1 - v
    else v - 2 EXP (nt - 1)`;;

let P256_CB_VAL_BIT = prove
 (`!(x:N word) k. (val x DIV 2 EXP k) MOD 2 = bitval(bit k x)`,
  REWRITE_TAC[BIT_VAL; BITVAL_ODD]);;

let P256_CB_DIGIT_TAC teeth =
  REWRITE_TAC[p256_cb_dwin; p256_cb_dneg; p256_cb_didx; P256_CB_VAL_BIT] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV EXPAND_NSUM_CONV THENC
           DEPTH_CONV BETA_CONV THENC NUM_REDUCE_CONV) THEN
  REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; BIT_WORD_USHR;
              DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun k ->
    BOOL_CASES_TAC (subst [mk_small_numeral k,`k:num`] `bit k (c:int64)`))
   (map (fun t -> 4 * t) (0--(teeth-1))) THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV);;

(* The r8 and r9 terms of the digit code at pc + off (len bytes, n           *)
(* instructions) reading the scalar words at [rsp + qoff], [rsp + qoff + 8]  *)
(* and shifting by r, as functions of the chunk c, for the trimmed code      *)
(* tmc with its EXEC.                                                        *)

let p256_cb_digit_terms (tmc,execth) (off,len,qoff,r,n) =
  let tm = subst [tmc,`tmc:num->num->byte list`;
                  mk_small_numeral off,`off:num`;
                  mk_small_numeral (off + len),`offe:num`;
                  mk_small_numeral qoff,`qoff:num`;
                  mk_small_numeral (qoff + 8),`qoff8:num`]
   `!pc tables sp a b.
     ensures x86
      (\s. bytes_loaded s (word pc) (tmc pc (tables:num)) /\
           read RIP s = word(pc + off) /\
           read RSP s = sp /\
           read (memory :> bytes64 (word_add sp (word qoff))) s = a /\
           read (memory :> bytes64 (word_add sp (word qoff8))) s = b)
      (\s. read RIP s = word(pc + offe))
      (MAYCHANGE [RIP; RAX; RCX; RDX; R8; R9] ,, MAYCHANGE SOME_FLAGS)` in
  let _,gls,_ = (REPEAT GEN_TAC THEN REWRITE_TAC[SOME_FLAGS] THEN
                 ENSURES_INIT_TAC "s0" THEN
                 X86_STEPS_TAC execth (1--n)) ([],tm) in
  let asl = map (concl o snd) (fst(hd gls)) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let get r = rand(find (fun t -> is_eq t &&
     lhand t = list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                            [r;sv])) asl) in
  let ctm = subst [mk_small_numeral r,`r:num`]
    `word_subword (word_join (b:int64) (a:int64):int128) (r,64):int64` in
  subst [`c:int64`,ctm] (get `R8`), subst [`c:int64`,ctm] (get `R9`);;

(* From the digit chunks to the comb mathematics: with w = 2^(3-i) * u as    *)
(* the 5 words of the scalar word, the chunk of block m gives                *)
(* p256_hmb_window u m i, hence p256_hmb_idx and p256_hmb_neg.               *)

let P256_CB_MOD2_TRUNC = prove
 (`!x k n. k < n
           ==> ((x MOD 2 EXP n) DIV 2 EXP k) MOD 2 = (x DIV 2 EXP k) MOD 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DIV_MOD] THEN
  SUBGOAL_THEN `2 EXP k * 2 = 2 EXP (k + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN n (k + 1) = k + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

let P256_CB_VAL_JOIN_64 = prove
 (`!(a:int64) (b:int64).
     val(word_join b a:int128) = val a + 2 EXP 64 * val b`,
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_64; DIMINDEX_128; ARITH; ADD_SYM]);;

let P256_CB_JOIN_BIT = prove
 (`!(a:int64) (b:int64) k. k < 128
     ==> ((val a + 2 EXP 64 * val b) DIV 2 EXP k) MOD 2 =
         bitval(if k < 64 then bit k a else bit (k - 64) b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM P256_CB_VAL_JOIN_64; P256_CB_VAL_BIT] THEN
  ASM_REWRITE_TAC[BIT_WORD_JOIN; DIMINDEX_64; DIMINDEX_128]);;

let P256_CB_CHUNK_BIT = prove
 (`!W q r t (a:int64) (b:int64).
     (W DIV 2 EXP (64 * q)) MOD 2 EXP 128 = val a + 2 EXP 64 * val b /\
     r < 64 /\ t < 64 /\ r + t < 128
     ==> (val(word_subword (word_join b a:int128) (r,64):int64) DIV
          2 EXP t) MOD 2 =
         (W DIV 2 EXP (64 * q + r + t)) MOD 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[P256_CB_VAL_BIT] THEN
  REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int64`; `b:int64`; `r + t:num`] P256_CB_JOIN_BIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  MP_TAC(SPECL [`W DIV 2 EXP (64 * q)`; `r + t:num`; `128`]
    P256_CB_MOD2_TRUNC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD; ADD_ASSOC]);;

let P256_CB_DIV_SHIFT = prove
 (`!u a k. (2 EXP a * u) DIV 2 EXP (a + k) = u DIV 2 EXP k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ]);;

let P256_CB_DWIN_WINDOW = prove
 (`!W u i m (a:int64) (b:int64) q r.
     i <= 3 /\ W = 2 EXP (3 - i) * u /\
     (W DIV 2 EXP (64 * q)) MOD 2 EXP 128 = val a + 2 EXP 64 * val b /\
     64 * q + r = 3 + 28 * m /\ r < 64 /\
     r + 4 * (p256_hmb_teeth m - 1) < 128 /\ 4 * (p256_hmb_teeth m - 1) < 64
     ==> p256_cb_dwin (val(word_subword (word_join b a:int128) (r,64):int64))
                      (p256_hmb_teeth m) = p256_hmb_window u m i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_cb_dwin; p256_hmb_window] THEN
  MATCH_MP_TAC NSUM_EQ_NUMSEG THEN X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`W:num`; `q:num`; `r:num`; `4 * t`; `a:int64`; `b:int64`]
    P256_CB_CHUNK_BIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `64 * q + r + 4 * t = (3 - i) + (28 * m + 4 * t + i)`
  SUBST1_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[P256_CB_DIV_SHIFT]]);;

let P256_CB_DIGIT_IDX_NEG = prove
 (`!u m i. p256_cb_didx (p256_hmb_window u m i) (p256_hmb_teeth m) =
           p256_hmb_idx u m i /\
           p256_cb_dneg (p256_hmb_window u m i) (p256_hmb_teeth m) =
           (if p256_hmb_neg u m i then 1 else 0)`,
  REWRITE_TAC[p256_cb_didx; p256_cb_dneg; p256_hmb_idx; p256_hmb_neg] THEN
  MESON_TAC[]);;

let P256_CB_WL_CHUNK = prove
 (`!(l:int64 list) a b r.
     (bignum_of_wordlist (APPEND l (CONS a (CONS b r))) DIV
      2 EXP (64 * LENGTH l)) MOD 2 EXP 128 =
     val a + 2 EXP 64 * val b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BIGNUM_OF_WORDLIST_APPEND] THEN
  SUBGOAL_THEN
   `(bignum_of_wordlist l +
     2 EXP (64 * LENGTH l) * bignum_of_wordlist (CONS a (CONS b r))) DIV
    2 EXP (64 * LENGTH l) =
    bignum_of_wordlist (CONS a (CONS b r))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `bignum_of_wordlist (l:int64 list)` THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_BOUND_LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  MATCH_MP_TAC MOD_UNIQ THEN
  EXISTS_TAC `bignum_of_wordlist (r:int64 list)` THEN
  MP_TAC(ISPEC `a:int64` VAL_BOUND_64) THEN
  MP_TAC(ISPEC `b:int64` VAL_BOUND_64) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let P256_CB_VAL_IMP_WORD = prove
 (`!(t:int64) n. val t = n ==> t = word n`,
  MESON_TAC[WORD_VAL]);;

(* The digit theorems of the main code (trimmed code tmcth with EXEC         *)
(* execth), one for each block m: in comb round 3 - j the window of block m  *)
(* starts at bit r of the scalar word h_q, 64 * q + r = 3 + 28 * m, and      *)
(*   bignum_of_wordlist [h0; ...; h4] = 2 EXP j * u /\ j <= 3                *)
(*   ==> r8 = word(p256_hmb_idx u m (3 - j) + 1) /\                          *)
(*       r9 = word(if p256_hmb_neg u m (3 - j) then 1 else 0).               *)
(* d7 and d8 are (offset, length, number of instructions) of an occurrence  *)
(* of the 7-tooth and of the 8-tooth digit code in the trimmed code, with    *)
(* the scalar word at [rsp + scalarw].                                       *)

let P256_CB_DIGIT_THMS tmcth execth scalarw (off7,len7,n7) (off8,len8,n8) =
  let tmc = repeat rator (lhs(snd(strip_forall(concl tmcth)))) in
  let occ m =
    let p = 3 + 28 * m in let q,r = p / 64,p mod 64 in
    scalarw + 8 * q, r in
  let q7,r7 = occ 7 and q8,r8 = occ 8 in
  let r8_7,r9_7 = p256_cb_digit_terms (tmc,execth) (off7,len7,q7,r7,n7)
  and r8_8,r9_8 = p256_cb_digit_terms (tmc,execth) (off8,len8,q8,r8,n8) in
  let digth teeth r8 r9 =
    let inst = subst [mk_small_numeral teeth,`t:num`] in
    prove(mk_conj(mk_eq(mk_comb(`val:int64->num`,r8),
                    inst `p256_cb_didx (p256_cb_dwin (val(c:int64)) t) t + 1`),
                  mk_eq(mk_comb(`val:int64->num`,r9),
                    inst `p256_cb_dneg (p256_cb_dwin (val(c:int64)) t) t`)),
          P256_CB_DIGIT_TAC teeth) in
  let digit7 = digth 7 r8_7 r9_7 and digit8 = digth 8 r8_8 r9_8 in
  let lemma m =
    let p = 3 + 28 * m in
    let q,r = p / 64,p mod 64 in
    let hs = map (fun k -> mk_var("h"^string_of_int k,`:int64`)) (0--4) in
    let ctm = list_mk_comb(`word_subword:int128->num#num->int64`,
                [list_mk_comb(`word_join:int64->int64->int128`,
                              [el (q+1) hs; el q hs]);
                 mk_pair(mk_small_numeral r,`64`)]) in
    let r8t,r9t,dth = if m = 8 then r8_8,r9_8,digit8 else r8_7,r9_7,digit7 in
    let mt = mk_small_numeral m in
    let wl = mk_list(hs,`:int64`) in
    let tm = subst [wl,`wl:int64 list`; mt,`m:num`;
                    vsubst[ctm,`c:int64`] r8t,`r8t:int64`;
                    vsubst[ctm,`c:int64`] r9t,`r9t:int64`]
     `!u j. bignum_of_wordlist wl = 2 EXP j * u /\ j <= 3
            ==> (r8t:int64) = word(p256_hmb_idx u m (3 - j) + 1) /\
                (r9t:int64) =
                word(if p256_hmb_neg u m (3 - j) then 1 else 0)` in
    let chunkth =
      let l = mk_list(fst(chop_list q hs),`:int64`)
      and rest = mk_list(snd(chop_list (q+2) hs),`:int64`) in
      CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV)
       (REWRITE_RULE[APPEND]
         (ISPECL [l; el q hs; el (q+1) hs; rest] P256_CB_WL_CHUNK)) in
    prove(tm,
     REPEAT GEN_TAC THEN STRIP_TAC THEN
     CONJ_TAC THEN MATCH_MP_TAC P256_CB_VAL_IMP_WORD THEN
     REWRITE_TAC[INST [ctm,`c:int64`] dth] THEN
     (MP_TAC(SPECL [mk_comb(`bignum_of_wordlist`,wl); `u:num`; `3 - j`; mt;
                    el q hs; el (q+1) hs;
                    mk_small_numeral q; mk_small_numeral r]
              P256_CB_DWIN_WINDOW) THEN
      REWRITE_TAC[chunkth; p256_hmb_teeth] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `3 - (3 - j) = j` (fun th -> REWRITE_TAC[th]) THEN
        ASM_ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(SPECL [`u:num`; mt; `3 - j`] P256_CB_DIGIT_IDX_NEG) THEN
      REWRITE_TAC[p256_hmb_teeth] THEN CONV_TAC NUM_REDUCE_CONV THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[])) in
  map lemma (0--8);;

(* ------------------------------------------------------------------------- *)
(* The local routines are verified on their own byte list, the routines      *)
(* blob (the code after the main code, which has no relocations), with its   *)
(* own EXEC. In the routines the stack pointer is word_add stackpointer      *)
(* (word k), and ACCUMULATE_ARITH_TAC would take that sum for the result     *)
(* of a step that computes nothing (it picks the first arithmetic register   *)
(* fact), so the accumulating steps here exclude RSP.                        *)
(* ------------------------------------------------------------------------- *)

let P256_CB_ACCSTEP_TAC th aflag s =
  X86_SINGLE_STEP_TAC th s THEN
  (if aflag then TRY(ACCUMULATEX_ARITH_TAC [`RSP`] s THEN CLARIFY_TAC)
   else ALL_TAC);;

let P256_CB_ACCSTEPS_TAC th anums snums =
  MAP_EVERY (fun n ->
    P256_CB_ACCSTEP_TAC th (mem n anums) ("s"^string_of_int n))
            snums;;

(* The same for X86_GEN_ACCSTEPS_TAC (with a preprocessing tactic before     *)
(* each accumulation), used by some of the _alt macro proofs.                *)

let P256_CB_GEN_ACCSTEP_TAC acc_preproc th aflag s =
  X86_SINGLE_STEP_TAC th s THEN
  (if aflag then
     acc_preproc THEN TRY(ACCUMULATEX_ARITH_TAC [`RSP`] s THEN CLARIFY_TAC)
   else ALL_TAC);;

let P256_CB_GEN_ACCSTEPS_TAC acc_preproc th anums snums =
  MAP_EVERY (fun n ->
    let sn = "s"^string_of_int n in
    P256_CB_GEN_ACCSTEP_TAC (acc_preproc sn) th (mem n anums) sn) snums;;

(* ------------------------------------------------------------------------- *)
(* The inline field-operation macros of the point operations, as the macro   *)
(* tactics of p256_montjdouble{_alt,}.ml and p256_montjmixadd{_alt,}.ml on   *)
(* the routines blob. Each takes the partial application                     *)
(* X86_MACRO_SIM_ABBREV_TAC mc of the blob mc, its EXEC and the local        *)
(* variables of the routine; p256_cb_blob_inst puts the blob and its length *)
(* into the template. The doubling macros are the same in the two versions   *)
(* except the three cmsub ones; the mixed addition subtraction (MSUB) also   *)
(* keeps RBP, its pointer to the affine point.                               *)
(* ------------------------------------------------------------------------- *)

let p256_cb_blob_inst execth tm =
  let lth = fst execth in
  subst [rand(lhs(concl lth)),`mc:byte list`; rhs(concl lth),`len:num`] tm;;
let P256_CB_SUB_P256_TAC msim execth lvs =
  msim 21 lvs (p256_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),32)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              n)
             (\s. read RIP s = pcout /\
                  (m < p_256 /\ n < p_256
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 4)) s) = (&m - &n) rem &p_256))
          (MAYCHANGE [RIP; RAX; RDX; RCX; R8; R9; R10; R11] ,,
           MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  P256_CB_ACCSTEPS_TAC execth (1--8) (1--8) THEN

  SUBGOAL_THEN `carry_s8 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  P256_CB_ACCSTEPS_TAC execth (14--21) (9--21) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s21" THEN

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN
  EXISTS_TAC `--(&(bitval(m < n))):int` THEN REWRITE_TAC[INT_ABS_NUM] THEN
  REWRITE_TAC[INT_ARITH `m - n:int = --b * p + z <=> z = b * p + m - n`] THEN
  REWRITE_TAC[int_eq; int_le; int_lt] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; int_sub_th] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC(REAL_ARITH
  `!t:real. p < t /\
            (&0 <= a /\ a < p) /\
            (&0 <= z /\ z < t) /\
            ((&0 <= z /\ z < t) /\ (&0 <= a /\ a < t) ==> z = a)
            ==> z = a /\ &0 <= z /\ z < p`) THEN
  EXISTS_TAC `(&2:real) pow 256` THEN

  CONJ_TAC THENL [REWRITE_TAC[p_256] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_256`; `n < p_256`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    ASM_CASES_TAC `&m:real < &n` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[p_256] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; STRIP_TAC] THEN

  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_256] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P256_CB_WEAKADD_P256_TAC msim execth lvs =
  msim 21 lvs (p256_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),32)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              n)
             (\s. read RIP s = pcout /\
                  (m + n < 2 EXP 256 + p_256
                   ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 4)) s < 2 EXP 256 /\
                       (&(read(memory :> bytes(word_add (read p3 t) (word n3),
                               8 * 4)) s):int == &m + &n) (mod &p_256)))
            (MAYCHANGE [RIP; RAX; RCX; RDX; R8; R9; R10; R11] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  P256_CB_ACCSTEPS_TAC execth [2;4;6;8] (1--8) THEN
  SUBGOAL_THEN `carry_s8 <=> 2 EXP 256 <= m + n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `256` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  P256_CB_ACCSTEPS_TAC execth [14;16;18;20] (9--21) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(MESON[]
   `!x. (x < 2 EXP 256 /\ P x) /\ y = x ==> y < 2 EXP 256 /\ P y`) THEN
  EXISTS_TAC `if m + n < 2 EXP 256 then m + n else (m + n) - p_256` THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `m + n < 2 EXP 256 + p_256` THEN
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    COND_CASES_TAC THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; INT_CONG_REFL] THEN
    MATCH_MP_TAC(INTEGER_RULE `y - p:int = x ==> (x == y) (mod p)`) THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN MATCH_MP_TAC INT_OF_NUM_SUB THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [NOT_LT]) THEN
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SYM(NUM_REDUCE_CONV `2 EXP 256`)]) THEN
  ABBREV_TAC `b <=> 2 EXP 256 <= m + n` THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN
  ASM_REWRITE_TAC[GSYM NOT_LE] THEN DISCARD_STATE_TAC "s21" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; COND_SWAP] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    UNDISCH_TAC `m + n < 2 EXP 256 + p_256` THEN
    EXPAND_TAC "b" THEN ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  SUBGOAL_THEN
   `&(if b then (m + n) - p_256 else m + n):real =
    if b then (&m + &n) - &p_256 else &m + &n`
  SUBST1_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC(GSYM REAL_OF_NUM_SUB) THEN
    UNDISCH_TAC `b:bool` THEN EXPAND_TAC "b" THEN
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_256] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN REAL_INTEGER_TAC);;

let P256_CB_ADD_P256_TAC msim execth lvs =
  msim 27 lvs (p256_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),32)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              n)
         (\s. read RIP s = pcout /\
              (m < p_256 /\ n < p_256
               ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                        8 * 4)) s = (m + n) MOD p_256))
         (MAYCHANGE [RIP; RAX; RDX; RCX; R8; R9; R10; R11] ,,
          MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  P256_CB_ACCSTEPS_TAC execth (1--27) (1--27) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN

  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s27" THEN
  ASM_SIMP_TAC[MOD_CASES; ARITH_RULE `m < p /\ n < p ==> m + n < 2 * p`] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD] THEN
  ONCE_REWRITE_TAC[COND_RAND] THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM REAL_OF_NUM_ADD; GSYM NOT_LT] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_256`; `n < p_256`] THEN
    REWRITE_TAC[p_256; GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN

  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN

  SUBGOAL_THEN
   `sum_s17:int64 = word_neg(word(bitval(m + n < p_256))) /\
    (carry_s17 <=> m + n < p_256)`
  (CONJUNCTS_THEN SUBST_ALL_TAC) THENL
   [MATCH_MP_TAC FLAG_AND_MASK_FROM_CARRY_LT THEN
    EXISTS_TAC `256` THEN REWRITE_TAC[GSYM REAL_OF_NUM_MUL] THEN
    GEN_REWRITE_TAC I [CONJ_ASSOC] THEN CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m < p_256`; `n < p_256`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256] THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
      REWRITE_TAC[p_256; GSYM REAL_OF_NUM_CLAUSES] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_BITVAL]) THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[]];
    ALL_TAC] THEN

  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD_BITVAL; BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THENL
   [ALL_TAC;
    REWRITE_TAC[REAL_ARITH `p * &0 + &0:real = x - &0 - y <=> x = y`] THEN
    REWRITE_TAC[REAL_EQ_BITVAL] THEN
    ASM_CASES_TAC `carry_s16 <=> carry_s9` THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[p_256; REAL_RAT_REDUCE_CONV `(&2 pow 64 - &1) * &1:real`] THEN
  DISCH_THEN(MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P256_CB_CMSUBC9_P256_TAC msim execth lvs =
  msim 57 lvs (p256_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),32)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              n)
             (\s. read RIP s = pcout /\
                  (n <= p_256
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 4)) s) = (&12 * &m - &9 * &n) rem &p_256))
            (MAYCHANGE [RIP; RAX; RCX; RDX; R8; R9; R10; R11; R12] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  ASM_CASES_TAC `n <= p_256` THENL
   [ASM_REWRITE_TAC[]; X86_SIM_TAC execth (1--57)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  SUBGOAL_THEN
   `(&12 * &m - &9 * &n) rem &p_256 =
    (&12 * &m + &9 * (&p_256 - &n)) rem &p_256`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** Initial negation of n ***)

  P256_CB_ACCSTEPS_TAC execth [3;5;6;8] (1--8) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist[sum_s3; sum_s5; sum_s6; sum_s8]` THEN
  SUBGOAL_THEN `p_256 - n = n'` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_SUB] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN CONJ_TAC THENL
     [UNDISCH_TAC `n <= p_256` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256] THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["n"; "n'"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES]] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[INTEGER_CLOSED]] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; p_256]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Intermediate result from multiply-add block including top +1 ***)

  P256_CB_ACCSTEPS_TAC execth (9--33) (9--33) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s22; sum_s25; sum_s28; sum_s31; sum_s33] =
    2 EXP 256 + (12 * m + 9 * n')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 320` THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN BOUNDER_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_CONGRUENCE] THEN CONV_TAC NUM_REDUCE_CONV  THEN
    MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCARD_FLAGS_TAC] THEN

  (*** Properties of quotient estimate q = h + 1 ***)

  ABBREV_TAC `h = (12 * m + 9 * n') DIV 2 EXP 256` THEN
  SUBGOAL_THEN `h < 24` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV  THEN
    MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum_s33:int64 = word(h + 1)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[ARITH_RULE
     `ca DIV 2 EXP 256 + 1 = (2 EXP 256 + ca) DIV 2 EXP 256`] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV) [SYM th]) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  MP_TAC(SPEC `12 * m + 9 * n'` p256shortishredlemma) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "h" THEN SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV  THEN
    MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN BOUNDER_TAC[];
    CONV_TAC(LAND_CONV let_CONV) THEN STRIP_TAC] THEN

  (*** Computation of 12 * m + 9 * n' - (h + 1) * p_256 ***)

  P256_CB_ACCSTEPS_TAC execth
    [34; 37; 38; 39; 40; 43; 44; 45] (34--45) THEN
  MP_TAC(SPECL
   [`sum_s45:int64`;
    `&(bignum_of_wordlist[sum_s34; sum_s39; sum_s40; sum_s43]):real`;
    `256`; `12 * m + 9 * n'`; `(h + 1) * p_256`]
   MASK_AND_VALUE_FROM_CARRY_LT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(h + 1) * p_256 <= (12 * m + 9 * n') + p_256`;
        `12 * m + 9 * n' < (h + 1) * p_256 + p_256`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN

    SUBGOAL_THEN
     `&(12 * m + 9 * n'):real =
      &(bignum_of_wordlist [sum_s22; sum_s25; sum_s28; sum_s31; word (h + 1)]) -
      &2 pow 256`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN

    REWRITE_TAC[p_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    REWRITE_TAC[DIMINDEX_64] THEN UNDISCH_TAC `h < 24` THEN
    SPEC_TAC(`h:num`,`h:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV ORELSEC
                        GEN_REWRITE_CONV I [BITVAL_CLAUSES])) THEN
    REPEAT CONJ_TAC THEN
    DISCH_THEN(fun th ->
      (MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) th THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      (MP_TAC o end_itlist CONJ o
       filter (is_ratconst o rand o concl) o DECARRY_RULE o CONJUNCTS) th THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCARD_FLAGS_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
    REWRITE_TAC[MESON[REAL_MUL_RZERO; REAL_MUL_RID; REAL_ADD_RID; bitval]
     `(if p then x + a else x):real = x + a * &(bitval p)`] THEN
    DISCH_TAC] THEN

  (*** Final corrective masked addition ***)

  P256_CB_ACCSTEPS_TAC execth [50;52;54;56] (46--57) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`h + 1`; `256`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `topcar <=> 12 * m + 9 * n' < (h + 1) * p_256` THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (REAL_ARITH
   `x:real = &(12 * m + 9 * n') - y + z
    ==> &(12 * m + 9 * n') = x + y - z`)) THEN
  REWRITE_TAC[p_256] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  BOOL_CASES_TAC `topcar:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P256_CB_CMSUB41_P256_TAC msim execth lvs =
  msim 40 lvs (p256_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),32)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              n)
         (\s. read RIP s = pcout /\
              (n < p_256
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                          8 * 4)) s) = (&4 * &m - &n) rem &p_256))
         (MAYCHANGE [RIP; RAX; RCX; RDX; R8; R9; R10; R11; R12] ,,
          MAYCHANGE
            [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the n < p_256 assumption ***)

  ASM_CASES_TAC `n < p_256` THENL
   [ASM_REWRITE_TAC[]; X86_SIM_TAC execth (1--40)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  (*** Instantiate the (integer) quotient approximation lemma ***)

  MP_TAC(SPEC `&4 * &m - &n:int` p256shortintredlemma) THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_LT; INT_ARITH
     `n:int < p ==> --p <= &4 * &m - n`] THEN
    MATCH_MP_TAC(INT_ARITH `x:int <= a ==> x - &n <= a`) THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN EXPAND_TAC "m" THEN BOUNDER_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN

  (*** Main shift-subtract block ***)

  P256_CB_ACCSTEPS_TAC execth (11--16) (1--16) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s12; sum_s13; sum_s14; sum_s15; sum_s16]` THEN
  SUBGOAL_THEN `&2 pow 256 + &4 * &m - &n:int = &ca`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)
  THENL
   [REWRITE_TAC[int_eq; int_add_th; int_sub_th; int_pow_th;
                int_mul_th; int_of_num_th] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`320`; `&0:real`] THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "n"; "ca"] THEN BOUNDER_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [EXPAND_TAC "ca" THEN BOUNDER_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&4 * &m:real =
      &(bignum_of_wordlist
         [word_shl m_0 2;
          word_subword ((word_join:int64->int64->int128) m_1 m_0) (62,64);
          word_subword ((word_join:int64->int64->int128) m_2 m_1) (62,64);
          word_subword ((word_join:int64->int64->int128) m_3 m_2) (62,64);
          word_ushr m_3 62])`
    SUBST1_TAC THENL
     [EXPAND_TAC "m" THEN
      REWRITE_TAC[bignum_of_wordlist; REAL_OF_NUM_CLAUSES] THEN
      REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
      MAP_EVERY EXPAND_TAC ["n"; "ca"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_BITVAL_NOT] THEN REAL_INTEGER_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s16` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s16:int64` o concl))) THEN
  SUBGOAL_THEN `&ca div &2 pow 256 = &(val(q:int64))` SUBST_ALL_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_DIV] THEN
    EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The subtraction of the provisional quotient estimate ***)

  P256_CB_ACCSTEPS_TAC execth
    [17; 20; 21; 22; 23; 26; 27; 28] (17--28) THEN
  MP_TAC(SPECL
   [`sum_s28:int64`;
    `&(bignum_of_wordlist[sum_s17; sum_s22; sum_s23; sum_s26]):real`;
    `256`; `4 * m + (2 EXP 256 - n)`; `2 EXP 256 + val(q:int64) * p_256`]
   MASK_AND_VALUE_FROM_CARRY_LT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`&(val(q:int64)) * &p_256:int <= &4 * &m - &n + &p_256`;
        `&4 * &m - &n < &(val(q:int64)):int * &p_256 + &p_256`] THEN
      REWRITE_TAC[INT_ARITH `a - b + c:int = (a + c) - b`] THEN
      REWRITE_TAC[INT_LE_SUB_LADD; INT_LT_SUB_RADD] THEN
      REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN
      SUBGOAL_THEN `n <= 2 EXP 256` MP_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV THEN EXPAND_TAC "n" THEN
        BOUNDER_TAC[];
        SIMP_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_SUB]] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&(4 * m + 2 EXP 256 - n):real =
      &(bignum_of_wordlist [sum_s12; sum_s13; sum_s14; sum_s15; q])`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
      SUBGOAL_THEN `n <= 2 EXP 256` MP_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV THEN EXPAND_TAC "n" THEN
        BOUNDER_TAC[];
        SIMP_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_SUB]] THEN
      UNDISCH_TAC `&2 pow 256 + &4 * &m - &n:int = &ca` THEN
      REWRITE_TAC[REAL_ARITH `a + b - c:real = d <=> a + b = c + d`] THEN
      REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[p_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBST1_TAC(SYM(ISPEC `q:int64` WORD_VAL)) THEN
    UNDISCH_TAC `&(val(q:int64)):int < &6` THEN
    GEN_REWRITE_TAC LAND_CONV [INT_OF_NUM_LT] THEN
    SPEC_TAC(`val(q:int64)`,`h:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV ORELSEC
                        GEN_REWRITE_CONV I [BITVAL_CLAUSES])) THEN
    REPEAT CONJ_TAC THEN
    DISCH_THEN(fun th ->
      (MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) th THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      (MP_TAC o end_itlist CONJ o
       filter (is_ratconst o rand o concl) o DECARRY_RULE o CONJUNCTS) th THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCARD_FLAGS_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN `n <= 2 EXP 256` MP_TAC THENL
   [EXPAND_TAC "n" THEN BOUNDER_TAC[]; SIMP_TAC[GSYM REAL_OF_NUM_SUB]] THEN
  REWRITE_TAC[MESON[REAL_MUL_RZERO; REAL_MUL_RID; REAL_ADD_RID; bitval]
   `(if p then x + a else x):real = x + a * &(bitval p)`] THEN
  DISCH_THEN(K ALL_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[REAL_ARITH `m + e - n:real < e + qp <=> m - n < qp`] THEN
  ABBREV_TAC `topcar <=> &4 * &m - &n:real < &(val(q:int64)) * &p_256` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
  REWRITE_TAC[REAL_ARITH `(m + e - n) - (e + qp):real = m - n - qp`] THEN
  DISCH_TAC THEN

  (*** Final corrective masked addition ***)

  P256_CB_ACCSTEPS_TAC execth [33;35;37;39] (29--40) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ_BALANCED_MOD THEN
  MAP_EVERY EXISTS_TAC [`&(val(q:int64)):int`; `256`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_CLAUSES; p_256] THEN BOUNDER_TAC[]; ALL_TAC]) THEN
  REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[int_lt; int_sub_th; int_of_num_th; int_add_th] THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (REAL_ARITH
   `x:real = &4 * m - n - q * p + eb
    ==> &4 * m - n = x + q * p - eb`)) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  BOOL_CASES_TAC `topcar:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P256_CB_CMSUB38_P256_TAC msim execth lvs =
  msim 53 lvs (p256_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),32)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              n)
             (\s. read RIP s = pcout /\
                  (n <= p_256
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 4)) s) = (&3 * &m - &8 * &n) rem &p_256))
            (MAYCHANGE [RIP; RAX; RCX; RDX; R8; R9; R10; R11; R12] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  ASM_CASES_TAC `n <= p_256` THENL
   [ASM_REWRITE_TAC[]; X86_SIM_TAC execth (1--53)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  SUBGOAL_THEN
   `(&3 * &m - &8 * &n) rem &p_256 =
    (&3 * &m + &8 * (&p_256 - &n)) rem &p_256`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** Initial negation of n ***)

  P256_CB_ACCSTEPS_TAC execth [3;5;6;8] (1--8) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist[sum_s3; sum_s5; sum_s6; sum_s8]` THEN
  SUBGOAL_THEN `p_256 - n = n'` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_SUB] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN CONJ_TAC THENL
     [UNDISCH_TAC `n <= p_256` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256] THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["n"; "n'"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES]] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[INTEGER_CLOSED]] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; p_256]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Intermediate result from multiply-add block including top +1 ***)

  P256_CB_ACCSTEPS_TAC execth (17--29) (9--29) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s18; sum_s21; sum_s24; sum_s27; sum_s29] =
    2 EXP 256 + (3 * m + 8 * n')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 320` THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN BOUNDER_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `8 * n' =
      bignum_of_wordlist
       [word_shl sum_s3 3;
        word_subword ((word_join:int64->int64->int128) sum_s5 sum_s3) (61,64);
        word_subword ((word_join:int64->int64->int128) sum_s6 sum_s5) (61,64);
        word_subword ((word_join:int64->int64->int128) sum_s8 sum_s6) (61,64);
        word_ushr sum_s8 61]`
    SUBST1_TAC THENL
     [EXPAND_TAC "n'" THEN REWRITE_TAC[bignum_of_wordlist] THEN
      CONV_TAC WORD_BLAST;
      REWRITE_TAC[REAL_CONGRUENCE] THEN CONV_TAC NUM_REDUCE_CONV  THEN
      MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCARD_FLAGS_TAC] THEN

  (*** Properties of quotient estimate q = h + 1 ***)

  ABBREV_TAC `h = (3 * m + 8 * n') DIV 2 EXP 256` THEN
  SUBGOAL_THEN `h < 24` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV  THEN
    MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum_s29:int64 = word(h + 1)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[ARITH_RULE
     `ca DIV 2 EXP 256 + 1 = (2 EXP 256 + ca) DIV 2 EXP 256`] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV) [SYM th]) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  MP_TAC(SPEC `3 * m + 8 * n'` p256shortishredlemma) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "h" THEN SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV  THEN
    MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN BOUNDER_TAC[];
    CONV_TAC(LAND_CONV let_CONV) THEN STRIP_TAC] THEN

  (*** Computation of 3 * m + 8 * n' - (h + 1) * p_256 ***)

  P256_CB_ACCSTEPS_TAC execth
    [30; 33; 34; 35; 36; 39; 40; 41] (30--41) THEN
  MP_TAC(SPECL
   [`sum_s41:int64`;
    `&(bignum_of_wordlist[sum_s30; sum_s35; sum_s36; sum_s39]):real`;
    `256`; `3 * m + 8 * n'`; `(h + 1) * p_256`]
   MASK_AND_VALUE_FROM_CARRY_LT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(h + 1) * p_256 <= (3 * m + 8 * n') + p_256`;
        `3 * m + 8 * n' < (h + 1) * p_256 + p_256`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN

    SUBGOAL_THEN
     `&(3 * m + 8 * n'):real =
      &(bignum_of_wordlist [sum_s18; sum_s21; sum_s24; sum_s27; word (h + 1)]) -
      &2 pow 256`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN

    REWRITE_TAC[p_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    REWRITE_TAC[DIMINDEX_64] THEN UNDISCH_TAC `h < 24` THEN
    SPEC_TAC(`h:num`,`h:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV ORELSEC
                        GEN_REWRITE_CONV I [BITVAL_CLAUSES])) THEN
    REPEAT CONJ_TAC THEN
    DISCH_THEN(fun th ->
      (MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) th THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      (MP_TAC o end_itlist CONJ o
       filter (is_ratconst o rand o concl) o DECARRY_RULE o CONJUNCTS) th THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCARD_FLAGS_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
    REWRITE_TAC[MESON[REAL_MUL_RZERO; REAL_MUL_RID; REAL_ADD_RID; bitval]
     `(if p then x + a else x):real = x + a * &(bitval p)`] THEN
    DISCH_TAC] THEN

  (*** Final corrective masked addition ***)

  P256_CB_ACCSTEPS_TAC execth [46;48;50;53] (42--53) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`h + 1`; `256`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `topcar <=> 3 * m + 8 * n' < (h + 1) * p_256` THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (REAL_ARITH
   `x:real = &(3 * m + 8 * n') - y + z
    ==> &(3 * m + 8 * n') = x + y - z`)) THEN
  REWRITE_TAC[p_256] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  BOOL_CASES_TAC `topcar:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P256_CB_CMSUBC9_P256_ALT_TAC msim execth lvs =
  msim 75 lvs (p256_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),32)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              n)
             (\s. read RIP s = pcout /\
                  (n <= p_256
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 4)) s) = (&12 * &m - &9 * &n) rem &p_256))
            (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9; R10; R11; R12] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  ASM_CASES_TAC `n <= p_256` THENL
   [ASM_REWRITE_TAC[]; X86_SIM_TAC execth (1--75)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  SUBGOAL_THEN
   `(&12 * &m - &9 * &n) rem &p_256 =
    (&12 * &m + &9 * (&p_256 - &n)) rem &p_256`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** Initial negation of n ***)

  P256_CB_ACCSTEPS_TAC execth [3;5;6;8] (1--8) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist[sum_s3; sum_s5; sum_s6; sum_s8]` THEN
  SUBGOAL_THEN `p_256 - n = n'` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_SUB] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN CONJ_TAC THENL
     [UNDISCH_TAC `n <= p_256` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256] THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["n"; "n'"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES]] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[INTEGER_CLOSED]] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; p_256]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Intermediate result from multiply-add block including top +1 ***)

  P256_CB_GEN_ACCSTEPS_TAC
    (fun _ -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
                `word_sub x (word_neg y):int64 = word_add x y`]))
    execth (9--52) (9--52) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s32; sum_s38; sum_s44; sum_s50; sum_s52] =
    2 EXP 256 + (12 * m + 9 * n')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 320` THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN BOUNDER_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_CONGRUENCE] THEN CONV_TAC NUM_REDUCE_CONV  THEN
    MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    ACCUMULATOR_POP_ASSUM_LIST
     (MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCARD_FLAGS_TAC] THEN

  (*** Properties of quotient estimate q = h + 1 ***)

  ABBREV_TAC `h = (12 * m + 9 * n') DIV 2 EXP 256` THEN
  SUBGOAL_THEN `h < 24` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV  THEN
    MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum_s52:int64 = word(h + 1)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[ARITH_RULE
     `ca DIV 2 EXP 256 + 1 = (2 EXP 256 + ca) DIV 2 EXP 256`] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV) [SYM th]) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  MP_TAC(SPEC `12 * m + 9 * n'` p256shortishredlemma) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "h" THEN SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV  THEN
    MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN BOUNDER_TAC[];
    CONV_TAC(LAND_CONV let_CONV) THEN STRIP_TAC] THEN

  (*** Computation of 12 * m + 9 * n' - (h + 1) * p_256 ***)

  P256_CB_ACCSTEPS_TAC execth
    [54;56;57;58;59;60;61;62;63] (53--63) THEN
  MP_TAC(SPECL
   [`sum_s63:int64`;
    `&(bignum_of_wordlist[sum_s57; sum_s59; sum_s60; sum_s61]):real`;
    `256`; `12 * m + 9 * n'`; `(h + 1) * p_256`]
   MASK_AND_VALUE_FROM_CARRY_LT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(h + 1) * p_256 <= (12 * m + 9 * n') + p_256`;
        `12 * m + 9 * n' < (h + 1) * p_256 + p_256`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN

    SUBGOAL_THEN
     `&(12 * m + 9 * n'):real =
      &(bignum_of_wordlist[sum_s32; sum_s38; sum_s44; sum_s50; word(h + 1)]) -
      &2 pow 256`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN

    REWRITE_TAC[p_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    REWRITE_TAC[DIMINDEX_64] THEN UNDISCH_TAC `h < 24` THEN
    SPEC_TAC(`h:num`,`h:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV ORELSEC
                        GEN_REWRITE_CONV I [BITVAL_CLAUSES])) THEN
    REPEAT CONJ_TAC THEN
    DISCH_THEN(fun th ->
      (MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) th THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      (MP_TAC o end_itlist CONJ o
       filter (is_ratconst o rand o concl) o DECARRY_RULE o CONJUNCTS) th THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCARD_FLAGS_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
    REWRITE_TAC[MESON[REAL_MUL_RZERO; REAL_MUL_RID; REAL_ADD_RID; bitval]
     `(if p then x + a else x):real = x + a * &(bitval p)`] THEN
    DISCH_TAC] THEN

  (*** Final corrective masked addition ***)

  P256_CB_ACCSTEPS_TAC execth [68;70;72;74] (64--75) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`h + 1`; `256`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `topcar <=> 12 * m + 9 * n' < (h + 1) * p_256` THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (REAL_ARITH
   `x:real = &(12 * m + 9 * n') - y + z
    ==> &(12 * m + 9 * n') = x + y - z`)) THEN
  REWRITE_TAC[p_256] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  BOOL_CASES_TAC `topcar:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P256_CB_CMSUB41_P256_ALT_TAC msim execth lvs =
  msim 39 lvs (p256_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),32)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              n)
         (\s. read RIP s = pcout /\
              (n < p_256
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                          8 * 4)) s) = (&4 * &m - &n) rem &p_256))
         (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9; R10; R11; R12] ,,
          MAYCHANGE
            [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the n < p_256 assumption ***)

  ASM_CASES_TAC `n < p_256` THENL
   [ASM_REWRITE_TAC[]; X86_SIM_TAC execth (1--39)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  (*** Instantiate the (integer) quotient approximation lemma ***)

  MP_TAC(SPEC `&4 * &m - &n:int` p256shortintredlemma) THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_LT; INT_ARITH
     `n:int < p ==> --p <= &4 * &m - n`] THEN
    MATCH_MP_TAC(INT_ARITH `x:int <= a ==> x - &n <= a`) THEN
    REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN EXPAND_TAC "m" THEN BOUNDER_TAC[];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC] THEN

  (*** Main shift-subtract block ***)

  P256_CB_ACCSTEPS_TAC execth (11--16) (1--16) THEN
  ABBREV_TAC `ca = bignum_of_wordlist
   [sum_s12; sum_s13; sum_s14; sum_s15; sum_s16]` THEN
  SUBGOAL_THEN `&2 pow 256 + &4 * &m - &n:int = &ca`
   (fun th -> SUBST_ALL_TAC th THEN ASSUME_TAC th)
  THENL
   [REWRITE_TAC[int_eq; int_add_th; int_sub_th; int_pow_th;
                int_mul_th; int_of_num_th] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`320`; `&0:real`] THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "n"; "ca"] THEN BOUNDER_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL [EXPAND_TAC "ca" THEN BOUNDER_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&4 * &m:real =
      &(bignum_of_wordlist
         [word_shl m_0 2;
          word_subword ((word_join:int64->int64->int128) m_1 m_0) (62,64);
          word_subword ((word_join:int64->int64->int128) m_2 m_1) (62,64);
          word_subword ((word_join:int64->int64->int128) m_3 m_2) (62,64);
          word_ushr m_3 62])`
    SUBST1_TAC THENL
     [EXPAND_TAC "m" THEN
      REWRITE_TAC[bignum_of_wordlist; REAL_OF_NUM_CLAUSES] THEN
      REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
      REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
      REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
      REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_USHR;
                  BIT_WORD_SHL; DIMINDEX_64; DIMINDEX_128] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      ONCE_REWRITE_TAC[BIT_GUARD] THEN REWRITE_TAC[DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_RING;
      MAP_EVERY EXPAND_TAC ["n"; "ca"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[REAL_BITVAL_NOT] THEN REAL_INTEGER_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Quotient estimate is just the top word after the +1 ***)

  ABBREV_TAC `q:int64 = sum_s16` THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (vfree_in `sum_s16:int64` o concl))) THEN
  SUBGOAL_THEN `&ca div &2 pow 256 = &(val(q:int64))` SUBST_ALL_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_DIV] THEN
    EXPAND_TAC "ca" THEN CONV_TAC(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REFL_TAC;
    ALL_TAC] THEN

  (*** The subtraction of the provisional quotient estimate ***)

  P256_CB_ACCSTEPS_TAC execth
    [18; 20; 21; 22; 23; 24; 25; 26; 27] (17--27) THEN
  MP_TAC(SPECL
   [`sum_s27:int64`;
    `&(bignum_of_wordlist[sum_s21; sum_s23; sum_s24; sum_s25]):real`;
    `256`; `4 * m + (2 EXP 256 - n)`; `2 EXP 256 + val(q:int64) * p_256`]
   MASK_AND_VALUE_FROM_CARRY_LT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`&(val(q:int64)) * &p_256:int <= &4 * &m - &n + &p_256`;
        `&4 * &m - &n < &(val(q:int64)):int * &p_256 + &p_256`] THEN
      REWRITE_TAC[INT_ARITH `a - b + c:int = (a + c) - b`] THEN
      REWRITE_TAC[INT_LE_SUB_LADD; INT_LT_SUB_RADD] THEN
      REWRITE_TAC[INT_OF_NUM_CLAUSES] THEN
      SUBGOAL_THEN `n <= 2 EXP 256` MP_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV THEN EXPAND_TAC "n" THEN
        BOUNDER_TAC[];
        SIMP_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_SUB]] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `&(4 * m + 2 EXP 256 - n):real =
      &(bignum_of_wordlist [sum_s12; sum_s13; sum_s14; sum_s15; q])`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
      SUBGOAL_THEN `n <= 2 EXP 256` MP_TAC THENL
       [CONV_TAC NUM_REDUCE_CONV THEN EXPAND_TAC "n" THEN
        BOUNDER_TAC[];
        SIMP_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_SUB]] THEN
      UNDISCH_TAC `&2 pow 256 + &4 * &m - &n:int = &ca` THEN
      REWRITE_TAC[REAL_ARITH `a + b - c:real = d <=> a + b = c + d`] THEN
      REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
      REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN INT_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[p_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    SUBST1_TAC(SYM(ISPEC `q:int64` WORD_VAL)) THEN
    UNDISCH_TAC `&(val(q:int64)):int < &6` THEN
    GEN_REWRITE_TAC LAND_CONV [INT_OF_NUM_LT] THEN
    SPEC_TAC(`val(q:int64)`,`h:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV ORELSEC
                        GEN_REWRITE_CONV I [BITVAL_CLAUSES])) THEN
    REPEAT CONJ_TAC THEN
    DISCH_THEN(fun th ->
      (MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) th THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      (MP_TAC o end_itlist CONJ o
       filter (is_ratconst o rand o concl) o DECARRY_RULE o CONJUNCTS) th THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCARD_FLAGS_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  SUBGOAL_THEN `n <= 2 EXP 256` MP_TAC THENL
   [EXPAND_TAC "n" THEN BOUNDER_TAC[]; SIMP_TAC[GSYM REAL_OF_NUM_SUB]] THEN
  REWRITE_TAC[MESON[REAL_MUL_RZERO; REAL_MUL_RID; REAL_ADD_RID; bitval]
   `(if p then x + a else x):real = x + a * &(bitval p)`] THEN
  DISCH_THEN(K ALL_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[REAL_ARITH `m + e - n:real < e + qp <=> m - n < qp`] THEN
  ABBREV_TAC `topcar <=> &4 * &m - &n:real < &(val(q:int64)) * &p_256` THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
  REWRITE_TAC[REAL_ARITH `(m + e - n) - (e + qp):real = m - n - qp`] THEN
  DISCH_TAC THEN

  (*** Final corrective masked addition ***)

  P256_CB_ACCSTEPS_TAC execth [32;34;36;38] (28--39) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ_BALANCED_MOD THEN
  MAP_EVERY EXISTS_TAC [`&(val(q:int64)):int`; `256`] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL
   [REWRITE_TAC[INT_OF_NUM_CLAUSES; p_256] THEN BOUNDER_TAC[]; ALL_TAC]) THEN
  REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
  REWRITE_TAC[INT_OF_NUM_CLAUSES; EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[int_lt; int_sub_th; int_of_num_th; int_add_th] THEN
  ASM_REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (REAL_ARITH
   `x:real = &4 * m - n - q * p + eb
    ==> &4 * m - n = x + q * p - eb`)) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  BOOL_CASES_TAC `topcar:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P256_CB_CMSUB38_P256_ALT_TAC msim execth lvs =
  msim 61 lvs (p256_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),32)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              n)
             (\s. read RIP s = pcout /\
                  (n <= p_256
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 4)) s) = (&3 * &m - &8 * &n) rem &p_256))
            (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9; R10; R11; R12] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  ASM_CASES_TAC `n <= p_256` THENL
   [ASM_REWRITE_TAC[]; X86_SIM_TAC execth (1--61)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  SUBGOAL_THEN
   `(&3 * &m - &8 * &n) rem &p_256 =
    (&3 * &m + &8 * (&p_256 - &n)) rem &p_256`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** Initial negation of n ***)

  P256_CB_ACCSTEPS_TAC execth [3;5;6;8] (1--8) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist[sum_s3; sum_s5; sum_s6; sum_s8]` THEN
  SUBGOAL_THEN `p_256 - n = n'` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_OF_NUM_CLAUSES; GSYM REAL_OF_NUM_SUB] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN CONJ_TAC THENL
     [UNDISCH_TAC `n <= p_256` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256] THEN REAL_ARITH_TAC;
      MAP_EVERY EXPAND_TAC ["n"; "n'"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES]] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; REWRITE_TAC[INTEGER_CLOSED]] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; p_256]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Intermediate result from multiply-add block including top +1 ***)

  P256_CB_GEN_ACCSTEPS_TAC
    (fun _ -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
                `word_sub x (word_neg y):int64 = word_add x y`]))
    execth [17;18;19;22;23;24;25;28;29;30;31;34;35;36;37;38]
    (9--38) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [sum_s18; sum_s24; sum_s30; sum_s36; sum_s38] =
    2 EXP 256 + (3 * m + 8 * n')`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 320` THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN BOUNDER_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `8 * n' =
      bignum_of_wordlist
       [word_shl sum_s3 3;
        word_subword ((word_join:int64->int64->int128) sum_s5 sum_s3) (61,64);
        word_subword ((word_join:int64->int64->int128) sum_s6 sum_s5) (61,64);
        word_subword ((word_join:int64->int64->int128) sum_s8 sum_s6) (61,64);
        word_ushr sum_s8 61]`
    SUBST1_TAC THENL
     [EXPAND_TAC "n'" THEN REWRITE_TAC[bignum_of_wordlist] THEN
      REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
      REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
      REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
      REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_USHR;
                  BIT_WORD_SHL; DIMINDEX_64; DIMINDEX_128] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      ONCE_REWRITE_TAC[BIT_GUARD] THEN REWRITE_TAC[DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
      CONV_TAC NUM_RING;
      REWRITE_TAC[REAL_CONGRUENCE] THEN CONV_TAC NUM_REDUCE_CONV  THEN
      MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      ACCUMULATOR_POP_ASSUM_LIST
       (MP_TAC o end_itlist CONJ o
        filter (is_ratconst o rand o concl) o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCARD_FLAGS_TAC] THEN

  (*** Properties of quotient estimate q = h + 1 ***)

  ABBREV_TAC `h = (3 * m + 8 * n') DIV 2 EXP 256` THEN
  SUBGOAL_THEN `h < 24` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV  THEN
    MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sum_s38:int64 = word(h + 1)` SUBST_ALL_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[ARITH_RULE
     `ca DIV 2 EXP 256 + 1 = (2 EXP 256 + ca) DIV 2 EXP 256`] THEN
    FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o LAND_CONV) [SYM th]) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[WORD_VAL];
    ALL_TAC] THEN
  MP_TAC(SPEC `3 * m + 8 * n'` p256shortishredlemma) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [EXPAND_TAC "h" THEN SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV  THEN
    MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN BOUNDER_TAC[];
    CONV_TAC(LAND_CONV let_CONV) THEN STRIP_TAC] THEN

  (*** Computation of 3 * m + 8 * n' - (h + 1) * p_256 ***)

  P256_CB_ACCSTEPS_TAC execth
    [40; 42; 43; 44; 45; 46; 47; 48; 49] (39--49) THEN

  MP_TAC(SPECL
   [`sum_s49:int64`;
    `&(bignum_of_wordlist[sum_s43; sum_s45; sum_s46; sum_s47]):real`;
    `256`; `3 * m + 8 * n'`; `(h + 1) * p_256`]
   MASK_AND_VALUE_FROM_CARRY_LT) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`(h + 1) * p_256 <= (3 * m + 8 * n') + p_256`;
        `3 * m + 8 * n' < (h + 1) * p_256 + p_256`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN

    SUBGOAL_THEN
     `&(3 * m + 8 * n'):real =
      &(bignum_of_wordlist[sum_s18; sum_s24; sum_s30; sum_s36; word (h + 1)]) -
      &2 pow 256`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN

    REWRITE_TAC[p_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
    REWRITE_TAC[DIMINDEX_64] THEN UNDISCH_TAC `h < 24` THEN
    SPEC_TAC(`h:num`,`h:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV ORELSEC
                        GEN_REWRITE_CONV I [BITVAL_CLAUSES])) THEN
    REPEAT CONJ_TAC THEN
    DISCH_THEN(fun th ->
      (MP_TAC o end_itlist CONJ o DESUM_RULE o CONJUNCTS) th THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
      (MP_TAC o end_itlist CONJ o
       filter (is_ratconst o rand o concl) o DECARRY_RULE o CONJUNCTS) th THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN DISCARD_FLAGS_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC MP_TAC) THEN
    REWRITE_TAC[MESON[REAL_MUL_RZERO; REAL_MUL_RID; REAL_ADD_RID; bitval]
     `(if p then x + a else x):real = x + a * &(bitval p)`] THEN
    DISCH_TAC] THEN

  (*** Final corrective masked addition ***)

  P256_CB_ACCSTEPS_TAC execth [54;56;58;60] (50--61) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_EXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_UNIQ_BALANCED_REAL THEN
  MAP_EVERY EXISTS_TAC [`h + 1`; `256`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `topcar <=> 3 * m + 8 * n' < (h + 1) * p_256` THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (REAL_ARITH
   `x:real = &(3 * m + 8 * n') - y + z
    ==> &(3 * m + 8 * n') = x + y - z`)) THEN
  REWRITE_TAC[p_256] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_256; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  BOOL_CASES_TAC `topcar:bool` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P256_CB_MSUB_P256_TAC msim execth lvs =
  msim 21 lvs (p256_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),32)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read RBP s = read RBP t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 4)) s =
              n)
             (\s. read RIP s = pcout /\
                  (m < p_256 /\ n < p_256
                   ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                            8 * 4)) s) = (&m - &n) rem &p_256))
          (MAYCHANGE [RIP; RAX; RDX; RCX; R8; R9; R10; R11] ,,
           MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  P256_CB_ACCSTEPS_TAC execth (1--8) (1--8) THEN

  SUBGOAL_THEN `carry_s8 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  P256_CB_ACCSTEPS_TAC execth (14--21) (9--21) THEN

  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV(RAND_CONV BIGNUM_EXPAND_CONV)) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s21" THEN

  CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN
  EXISTS_TAC `--(&(bitval(m < n))):int` THEN REWRITE_TAC[INT_ABS_NUM] THEN
  REWRITE_TAC[INT_ARITH `m - n:int = --b * p + z <=> z = b * p + m - n`] THEN
  REWRITE_TAC[int_eq; int_le; int_lt] THEN
  REWRITE_TAC[int_add_th; int_mul_th; int_of_num_th; int_sub_th] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL;
              GSYM REAL_OF_NUM_POW] THEN
  MATCH_MP_TAC(REAL_ARITH
  `!t:real. p < t /\
            (&0 <= a /\ a < p) /\
            (&0 <= z /\ z < t) /\
            ((&0 <= z /\ z < t) /\ (&0 <= a /\ a < t) ==> z = a)
            ==> z = a /\ &0 <= z /\ z < p`) THEN
  EXISTS_TAC `(&2:real) pow 256` THEN

  CONJ_TAC THENL [REWRITE_TAC[p_256] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_256`; `n < p_256`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN
    ASM_CASES_TAC `&m:real < &n` THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[p_256] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; STRIP_TAC] THEN

  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REAL_INTEGER_TAC; ALL_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  REWRITE_TAC[WORD_AND_MASK] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW; p_256] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

(* The copy of a staged result to the output at the end of the mixed         *)
(* addition (with the frame of p256_montjmixadd: RBP points to the affine    *)
(* point and is kept).                                                       *)

let P256_CB_COPY4_TAC msim execth lvs =
  msim 8 lvs (p256_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) t = a
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),32) /\
    nonoverlapping (word_add (read p1 t) (word n1),32)
                   (word_add (read p3 t) (word n3),32)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read RBP s = read RBP t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 4)) s =
              a)
         (\s. read RIP s = pcout /\
              read(memory :> bytes(word_add (read p3 t) (word n3),8 * 4)) s =
              a)
         (MAYCHANGE [RIP; R8; R9; R10; R11] ,,
          MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 4)] ,,
          MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "a_" o lhand o concl) THEN
  X86_STEPS_TAC execth (1--8) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The calls of the local copies of the field multiplication and squaring    *)
(* in the routines blob (mc,execth): the callee at offset off with trimmed   *)
(* code tmc, NOIBT subroutine theorem noibtth, core theorem coreth, its      *)
(* callee-saved registers regs and stack use stk, promoted to the return     *)
(* stack again with a frame that leaves the vector registers alone (they     *)
(* hold the table scan state across the calls).                              *)
(* ------------------------------------------------------------------------- *)

let P256_CB_LOCAL_CALL_TAC (mc,execth) off (tmc,noibtth,coreth,regs,stk) args =
  let th =
    X86_SIMD_SHARPEN_RULE noibtth
     (X86_PROMOTE_RETURN_STACK_TAC tmc coreth regs stk) in
  X86_SUBROUTINE_SIM_TAC (mc,execth,off,tmc,th)
   (args @ [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
            `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]);;

let P256_CB_LOCAL_MUL_TAC blob off callee =
  P256_CB_LOCAL_CALL_TAC blob off callee
   [`read RDI s`; `read RSI s`; `read RDX s`;
    `read(memory :> bytes(read RSI s,8 * 4)) s`;
    `read(memory :> bytes(read RDX s,8 * 4)) s`];;

let P256_CB_LOCAL_SQR_TAC blob off callee =
  P256_CB_LOCAL_CALL_TAC blob off callee
   [`read RDI s`; `read RSI s`;
    `read(memory :> bytes(read RSI s,8 * 4)) s`];;

(* ------------------------------------------------------------------------- *)
(* The SSE2 table scan of the _alt routines. The routine interleaves the     *)
(* scan of its table window with its field arithmetic, in groups of 60       *)
(* instructions (59 in the selection routine, which has no window pointer    *)
(* load): mov rax,[rsp+winoff], then for entries 4g..4g+3 the masks from     *)
(* xmm6 = bf against the index vectors xmm7 = [4g..4g+3] and                 *)
(* xmm12 = [4g+1..4g+4], which advance by xmm8 = [4;4;4;4], and four         *)
(* movdqu/pand/pxor per entry into xmm0..xmm3, at displacements 256 * g      *)
(* from rax. After the last group xmm0..xmm3 hold entry bf - 1 (or zero).    *)
(* ------------------------------------------------------------------------- *)

(* The four dword lanes [n; n+1; n+2; n+3] (n lowest) of a 128-bit word.     *)

let p256_cb128_cvec = new_definition
 `p256_cb128_cvec n =
    word_join (word_join (word(n + 3):int32) (word(n + 2):int32):int64)
              (word_join (word(n + 1):int32) (word n:int32):int64):int128`;;

let p256_cb128_chunk = new_definition
 `p256_cb128_chunk (w:num) k =
    (word((w DIV 2 EXP (8 * k)) MOD 2 EXP 128):int128)`;;

let p256_cb128_scan = new_definition
 `p256_cb128_scan (w:num) (bf:int64) n c =
    if 0 < val bf /\ val bf <= n
    then p256_cb128_chunk w (64 * (val bf - 1) + 16 * c) else word 0`;;

let P256_CB128_READ_BYTES128 = prove
 (`!win n w s k.
     read (memory :> bytes(win,n)) s = w /\ k + 16 <= n
     ==> read (memory :> bytes128 (word_add win (word k))) s =
         p256_cb128_chunk w k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p256_cb128_chunk] THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `128 = 8 * 16`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let P256_CB128_SCAN_STEP = prove
 (`!w bf n c.
     word_xor
      (word_xor
        (word_xor
          (word_xor (p256_cb128_scan w bf n c)
           (if val bf = n + 1 then p256_cb128_chunk w (64 * n + 16 * c)
            else word 0))
          (if val bf = n + 2 then p256_cb128_chunk w (64 * (n + 1) + 16 * c)
           else word 0))
        (if val bf = n + 3 then p256_cb128_chunk w (64 * (n + 2) + 16 * c)
         else word 0))
      (if val bf = n + 4 then p256_cb128_chunk w (64 * (n + 3) + 16 * c)
       else word 0) =
     p256_cb128_scan w bf (n + 4) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_cb128_scan] THEN
  SUBGOAL_THEN
   `val(bf:int64) <= n \/ val bf = n + 1 \/ val bf = n + 2 \/
    val bf = n + 3 \/ val bf = n + 4 \/ n + 4 < val bf`
  MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN STRIP_TAC THENL
   [SUBGOAL_THEN
     `~(val(bf:int64) = n + 1) /\ ~(val bf = n + 2) /\
      ~(val bf = n + 3) /\ ~(val bf = n + 4) /\ val bf <= n + 4`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[WORD_XOR_0]];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC;
    SUBGOAL_THEN
     `~(val(bf:int64) = n + 1) /\ ~(val bf = n + 2) /\
      ~(val bf = n + 3) /\ ~(val bf = n + 4) /\ ~(val bf <= n + 4) /\
      ~(val bf <= n)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[WORD_XOR_0]]] THEN
  ASM_REWRITE_TAC[EQ_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `~(n + 1 <= n) /\ ~(n + 2 <= n) /\
                          ~(n + 3 <= n) /\ ~(n + 4 <= n)`;
              ARITH_RULE `0 < n + 1 /\ 0 < n + 2 /\ 0 < n + 3 /\ 0 < n + 4`;
              ARITH_RULE `n + 1 <= n + 4 /\ n + 2 <= n + 4 /\
                          n + 3 <= n + 4 /\ n + 4 <= n + 4`;
              ARITH_RULE `(n + 1) - 1 = n /\ (n + 2) - 1 = n + 1 /\
                          (n + 3) - 1 = n + 2 /\ (n + 4) - 1 = n + 3`] THEN
  REWRITE_TAC[WORD_XOR_0]);;

(* The signed dword compare of the zero-extended index with a lane value,    *)
(* the XOR of two compare results, the broadcast of one lane and the mask    *)
(* of a table word.                                                          *)

let P256_CB128_IGT_ZX = prove
 (`!bf:int64 x. val bf <= 128 /\ x < 2 EXP 31
                ==> (word_igt (word_zx bf:int32) (word x) <=> x < val bf)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_igt; irelational2; INT_GT] THEN
  SUBGOAL_THEN
   `val(word_zx (bf:int64):int32) = val bf /\ val(word x:int32) = x`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32] THEN
    CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `word_zx (bf:int64):int32` IVAL_EQ_VAL) THEN
  MP_TAC(ISPEC `word x:int32` IVAL_EQ_VAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[INT_OF_NUM_LT]);;

let P256_CB128_XOR_COND = prove
 (`!c d. word_xor (if c then word 4294967295 else word 0:int32)
                  (if d then word 4294967295 else word 0) =
         if (c <=> ~d) then word 4294967295 else word 0`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`c:bool`; `d:bool`] THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let P256_CB128_BCAST = prove
 (`!b. word_join (word_join (if b then word 4294967295 else word 0:int32)
                            (if b then word 4294967295 else word 0:int32)
                            :int64)
                 (word_join (if b then word 4294967295 else word 0:int32)
                            (if b then word 4294967295 else word 0:int32)
                            :int64)
       :int128 =
       if b then word 340282366920938463463374607431768211455 else word 0`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let P256_CB128_AND_MASK = prove
 (`!b x:int128.
     word_and x (if b then word 340282366920938463463374607431768211455
                 else word 0) =
     if b then x else word 0`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[WORD_AND_0] THEN CONV_TAC WORD_BLAST);;

let P256_CB128_ZX_JOIN = prove
 (`!(h:N word) (l:int128). word_zx (word_join h l:int256):int128 = l`,
  CONV_TAC WORD_BLAST);;

let P256_CB128_SUBWORD_XOR_CONV =
  GEN_REWRITE_CONV I [WORD_SUBWORD_XOR] THENC
  BINOP_CONV (TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THENC
  TRY_CONV (GEN_REWRITE_CONV I [P256_CB128_XOR_COND]);;

let P256_CB128_SEL_CONVS =
  [P256_CB128_SUBWORD_XOR_CONV;
   GEN_REWRITE_CONV I [P256_CB128_BCAST; P256_CB128_AND_MASK];
   WORD_SIMPLE_SUBWORD_CONV];;

(* (n < b <=> ~(n + 1 < b)) as b = n + 1, for numerals n. *)

let P256_CB128_EQ_CONV tm =
  match tm with
    Comb(Comb(Const("=",_),l),Comb(Const("~",_),r))
      when is_binary "<" l && is_binary "<" r &&
           is_numeral(lhand l) && is_numeral(lhand r) &&
           rand l = rand r ->
      let n = dest_small_numeral(lhand l) in
      if dest_small_numeral(lhand r) <> n + 1
      then failwith "P256_CB128_EQ_CONV" else
      let tm' = mk_eq(tm, mk_eq(rand l, mk_small_numeral(n + 1))) in
      ARITH_RULE tm'
  | _ -> failwith "P256_CB128_EQ_CONV";;

(* Mapping XMM assumptions into YMM ones, as XMM_EXISTSTOP in                *)
(* mlkem_rej_uniform_VARIABLE_TIME.ml.                                       *)

let P256_CB128_XMM_EXISTSTOP = prove
 (`forall c s:S. read (c :> zerotop_128) s = l
           ==> exists h. read c s = (word_join:int128->int128->int256) h l`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `word_subword (read c (s:S):int256) (128,128):int128` THEN
  REWRITE_TAC[READ_ZEROTOP_128] THEN CONV_TAC WORD_BLAST);;

let P256_CB128_XMM_EXISTSTOP_TAC n =
  let y = mk_const("YMM"^string_of_int n,[])
  and top = mk_var("top"^string_of_int n,`:int128`) in
  let th = REWRITE_RULE (map GSYM
   [XMM0; XMM1; XMM2; XMM3; XMM4; XMM5; XMM6; XMM7;
    XMM8; XMM9; XMM10; XMM11; XMM12; XMM13; XMM14; XMM15])
   (ISPEC y P256_CB128_XMM_EXISTSTOP) in
  FIRST_X_ASSUM(MP_TAC o MATCH_MP th) THEN
  DISCH_THEN(X_CHOOSE_TAC top);;

let P256_CB128_GHOST_YMM_TAC n =
  GHOST_INTRO_TAC (mk_var("ymm"^string_of_int n^"_init",`:int256`))
   (mk_comb(`read:(x86state,int256)component->x86state->int256`,
            mk_const("YMM"^string_of_int n,[])));;

let P256_CB128_XMM_READ_TAC =
  REWRITE_TAC[XMM0; XMM1; XMM2; XMM3; XMM4; XMM5; XMM6; XMM7;
              XMM8; XMM9; XMM10; XMM11; XMM12; READ_ZEROTOP_128] THEN
  ASM_REWRITE_TAC[P256_CB128_ZX_JOIN];;

let p256_cb128_bfvec = `word_join (word_join (word_zx (bf:int64):int32)
                                             (word_zx bf:int32):int64)
                                  (word_join (word_zx bf:int32)
                                             (word_zx bf:int32):int64):int128`;;

(* The statement for group g at offset off (len bytes) of the routines       *)
(* blob mc, window pointer at [rsp + winoff] (or in RAX already if winoff    *)
(* is negative, as in the selection routine), window of nb entries.          *)

let p256_cb128_group_goal mc (off,len) g winoff nb =
  let num n = mk_small_numeral n in
  let tmpl = if winoff >= 0 then
  `!pc stp win w bf.
     val (bf:int64) <= nb
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = stp /\
           read (memory :> bytes64 (word_add stp (word winoff))) s = win /\
           read (memory :> bytes(win,nw)) s = w /\
           read XMM6 s = word_join (word_join (word_zx bf:int32)
                                              (word_zx bf:int32):int64)
                                   (word_join (word_zx bf:int32)
                                              (word_zx bf:int32):int64) /\
           read XMM7 s = p256_cb128_cvec n0 /\
           read XMM12 s = p256_cb128_cvec n1 /\
           read XMM8 s = word 316912650130844326686193876996 /\
           read XMM0 s = p256_cb128_scan w bf n0 0 /\
           read XMM1 s = p256_cb128_scan w bf n0 1 /\
           read XMM2 s = p256_cb128_scan w bf n0 2 /\
           read XMM3 s = p256_cb128_scan w bf n0 3)
      (\s. read RIP s = word(pc + offe) /\
           read RAX s = win /\
           read XMM7 s = p256_cb128_cvec n4 /\
           read XMM12 s = p256_cb128_cvec n5 /\
           read XMM0 s = p256_cb128_scan w bf n4 0 /\
           read XMM1 s = p256_cb128_scan w bf n4 1 /\
           read XMM2 s = p256_cb128_scan w bf n4 2 /\
           read XMM3 s = p256_cb128_scan w bf n4 3)
      (MAYCHANGE [RIP; RAX] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM7;
                  ZMM9; ZMM10; ZMM11; ZMM12] ,,
       MAYCHANGE [events])`
  else
  `!pc stp win w bf.
     val (bf:int64) <= nb
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = stp /\
           read RAX s = win /\
           read (memory :> bytes(win,nw)) s = w /\
           read XMM6 s = word_join (word_join (word_zx bf:int32)
                                              (word_zx bf:int32):int64)
                                   (word_join (word_zx bf:int32)
                                              (word_zx bf:int32):int64) /\
           read XMM7 s = p256_cb128_cvec n0 /\
           read XMM12 s = p256_cb128_cvec n1 /\
           read XMM8 s = word 316912650130844326686193876996 /\
           read XMM0 s = p256_cb128_scan w bf n0 0 /\
           read XMM1 s = p256_cb128_scan w bf n0 1 /\
           read XMM2 s = p256_cb128_scan w bf n0 2 /\
           read XMM3 s = p256_cb128_scan w bf n0 3)
      (\s. read RIP s = word(pc + offe) /\
           read RAX s = win /\
           read XMM7 s = p256_cb128_cvec n4 /\
           read XMM12 s = p256_cb128_cvec n5 /\
           read XMM0 s = p256_cb128_scan w bf n4 0 /\
           read XMM1 s = p256_cb128_scan w bf n4 1 /\
           read XMM2 s = p256_cb128_scan w bf n4 2 /\
           read XMM3 s = p256_cb128_scan w bf n4 3)
      (MAYCHANGE [RIP; RAX] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM7;
                  ZMM9; ZMM10; ZMM11; ZMM12] ,,
       MAYCHANGE [events])` in
  subst [mc,`mc:byte list`; num off,`off:num`; num (off+len),`offe:num`;
         num (4*g),`n0:num`; num (4*g+1),`n1:num`;
         num (4*g+4),`n4:num`; num (4*g+5),`n5:num`;
         num (max winoff 0),`winoff:num`; num (64*nb),`nw:num`; num nb,`nb:num`]
  tmpl;;

let P256_CB128_GROUP_READS_TAC g nw =
  let mk (j,c) =
    let k = 64 * (4 * g + j) + 16 * c in
    let th0 = SPECL [`win:int64`; mk_small_numeral nw; `w:num`;
                     `s0:x86state`; mk_small_numeral k]
                    P256_CB128_READ_BYTES128 in
    let th1 = CONV_RULE(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) th0 in
    let th2 = REWRITE_RULE[] th1 in
    k,CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) th2 in
  let pairs = allpairs (fun j c -> (j,c)) (0--3) (0--3) in
  MAP_EVERY (fun p ->
    FIRST_ASSUM(fun wth ->
      if can (term_match [] `read (memory :> bytes(win,n)) s0 = w`) (concl wth)
      then let k,ith = mk p in
           let th = MP ith wth in
           ASSUME_TAC th THEN
           (if k = 0 then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] th) else ALL_TAC)
      else NO_TAC)) pairs;;

let P256_CB128_SCAN_STEP_INST g c =
  let th = SPECL [`w:num`; `bf:int64`; mk_small_numeral (4 * g);
                  mk_small_numeral c] P256_CB128_SCAN_STEP in
  CONV_RULE(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) th;;

let P256_CB128_GROUP_TAC execth g nw ni =
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[p256_cb128_cvec] THEN
  MAP_EVERY P256_CB128_GHOST_YMM_TAC [9;10;11] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY P256_CB128_XMM_EXISTSTOP_TAC [0;1;2;3;6;7;8;12] THEN
  P256_CB128_GROUP_READS_TAC g nw THEN
  X86_STEPS_TAC execth (1--ni) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  P256_CB128_XMM_READ_TAC THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`bf:int64`; t] P256_CB128_IGT_ZX) THEN
                      ANTS_TAC THENL [ASM_ARITH_TAC;
                                      DISCH_THEN(fun th -> REWRITE_TAC[th])])
   (map (fun k -> mk_small_numeral(4 * g + k)) (0--4)) THEN
  CONV_TAC(DEPTH_CONV P256_CB128_EQ_CONV) THEN
  REWRITE_TAC(map (P256_CB128_SCAN_STEP_INST g) (0--3));;

(* The group theorems of a routine, for the EXEC execth of the routines      *)
(* blob: groups is the list of (offset,length) of its groups, winoff the     *)
(* offset of the window pointer from the routine's RSP (negative for the     *)
(* selection), nb the number of table entries. The simulation needs the      *)
(* selection conversions in extra_word_CONV; they are there only during      *)
(* these proofs.                                                             *)

let P256_CB128_GROUPS execth groups winoff nb =
  let mc = rand(lhs(concl(fst execth))) in
  let ni = if winoff >= 0 then 60 else 59 in
  let saved = !extra_word_CONV in
  extra_word_CONV := P256_CB128_SEL_CONVS @ saved;
  let prove_group (g,offlen) =
    prove(p256_cb128_group_goal mc offlen g winoff nb,
          P256_CB128_GROUP_TAC execth g (64 * nb) ni) in
  try let ths = map prove_group (zip (0--(length groups - 1)) groups) in
      extra_word_CONV := saved; Array.of_list ths
  with e -> extra_word_CONV := saved; raise e;;

(* ------------------------------------------------------------------------- *)
(* The AVX2 table scan of the non-alt routines, in groups of 25              *)
(* instructions (24 in the selection routine) for entries 4g..4g+3 of the    *)
(* window, as for SSE2 above. The scan state: the lane counter               *)
(* p256_cb256_cvec (n + 1) in YMM14 for the next entry n, the step           *)
(* p256_cb256_cvec 1 in YMM13, the broadcast index bf in YMM15, and the      *)
(* accumulators YMM0, YMM1 holding chunk c of the selected entry once the    *)
(* first n entries have been scanned.                                        *)
(* ------------------------------------------------------------------------- *)

let p256_cb256_cvec = new_definition
 `p256_cb256_cvec n = (word_duplicate (word n:int16)):int256`;;

let p256_cb256_chunk = new_definition
 `p256_cb256_chunk (w:num) k =
    (word((w DIV 2 EXP (8 * k)) MOD 2 EXP 256):int256)`;;

let p256_cb256_scan = new_definition
 `p256_cb256_scan (w:num) (bf:int64) n c =
    if 0 < val bf /\ val bf <= n
    then p256_cb256_chunk w (64 * (val bf - 1) + 32 * c) else word 0`;;

let P256_CB256_READ_BYTES256 = prove
 (`!win n w s k.
     read (memory :> bytes(win,n)) s = w /\ k + 32 <= n
     ==> read (memory :> bytes256 (word_add win (word k))) s =
         p256_cb256_chunk w k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p256_cb256_chunk] THEN
  REWRITE_TAC[bytes256; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `256 = 8 * 32`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let P256_CB256_WORD16_EQ = prove
 (`!bf:int64 n.
        val bf < 65536 /\ n < 65536
        ==> ((word n:int16) = word_zx bf <=> val bf = n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[EQ_SYM_EQ]);;

(* One group of four entries. Each VPXOR adds a masked entry to an
   accumulator, with the masked entry (YMM11) as the first source operand:
   in that order both GNU as and clang use the two-byte VEX prefix. *)

let P256_CB256_SCAN_STEP = prove
 (`!w bf n c.
     word_xor
      (if val bf = n + 4 then p256_cb256_chunk w (64 * (n + 3) + 32 * c)
       else word 0)
      (word_xor
        (if val bf = n + 3 then p256_cb256_chunk w (64 * (n + 2) + 32 * c)
         else word 0)
        (word_xor
          (if val bf = n + 2 then p256_cb256_chunk w (64 * (n + 1) + 32 * c)
           else word 0)
          (word_xor
            (if val bf = n + 1 then p256_cb256_chunk w (64 * n + 32 * c)
             else word 0)
            (p256_cb256_scan w bf n c)))) =
     p256_cb256_scan w bf (n + 4) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p256_cb256_scan] THEN
  SUBGOAL_THEN
   `val(bf:int64) <= n \/ val bf = n + 1 \/ val bf = n + 2 \/
    val bf = n + 3 \/ val bf = n + 4 \/ n + 4 < val bf`
  MP_TAC THENL [ARITH_TAC; ALL_TAC] THEN STRIP_TAC THENL
   [SUBGOAL_THEN
     `~(val(bf:int64) = n + 1) /\ ~(val bf = n + 2) /\
      ~(val bf = n + 3) /\ ~(val bf = n + 4) /\ val bf <= n + 4`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[WORD_XOR_0]];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC;
    SUBGOAL_THEN
     `~(val(bf:int64) = n + 1) /\ ~(val bf = n + 2) /\
      ~(val bf = n + 3) /\ ~(val bf = n + 4) /\ ~(val bf <= n + 4) /\
      ~(val bf <= n)`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[WORD_XOR_0]]] THEN
  ASM_REWRITE_TAC[EQ_ADD_LCANCEL] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `~(n + 1 <= n) /\ ~(n + 2 <= n) /\
                          ~(n + 3 <= n) /\ ~(n + 4 <= n)`;
              ARITH_RULE `0 < n + 1 /\ 0 < n + 2 /\ 0 < n + 3 /\ 0 < n + 4`;
              ARITH_RULE `n + 1 <= n + 4 /\ n + 2 <= n + 4 /\
                          n + 3 <= n + 4 /\ n + 4 <= n + 4`;
              ARITH_RULE `(n + 1) - 1 = n /\ (n + 2) - 1 = n + 1 /\
                          (n + 3) - 1 = n + 2 /\ (n + 4) - 1 = n + 3`] THEN
  REWRITE_TAC[WORD_XOR_0]);;

(* The 16 lanes of a compare result with a common condition, and the mask
   applied to a table word. *)

let P256_CB256_BCAST16 = prove
 (`!b. (word_join:int128->int128->int256)
        (word_join
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64)
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64))
        (word_join
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64)
         (word_join
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32)
          (word_join (if b then word 65535 else word 0:int16)
                     (if b then word 65535 else word 0:int16):int32):int64)) =
       if b then word_not(word 0) else word 0`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let P256_CB256_AND_MASK = prove
 (`!b x:int256.
     word_and (if b then word_not(word 0) else word 0) x =
     if b then x else word 0`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[WORD_AND_0] THEN CONV_TAC WORD_BLAST);;

(* One AVX2 scan group: entries 4g..4g+3 of the window. *)

let p256_cb256_group_goal mc (off,len) g winoff nb =
  let num n = mk_small_numeral n in
  let tmpl = if winoff >= 0 then
  `!pc stp win w bf.
     val (bf:int64) <= nb
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = stp /\
           read (memory :> bytes64 (word_add stp (word winoff))) s = win /\
           read (memory :> bytes(win,nw)) s = w /\
           read YMM13 s = p256_cb256_cvec 1 /\
           read YMM14 s = p256_cb256_cvec n1 /\
           read YMM15 s = word_duplicate (word_zx bf:int16) /\
           read YMM0 s = p256_cb256_scan w bf n0 0 /\
           read YMM1 s = p256_cb256_scan w bf n0 1)
      (\s. read RIP s = word(pc + offe) /\
           read RAX s = win /\
           read YMM14 s = p256_cb256_cvec n5 /\
           read YMM0 s = p256_cb256_scan w bf n4 0 /\
           read YMM1 s = p256_cb256_scan w bf n4 1)
      (MAYCHANGE [RIP; RAX] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM11; ZMM12; ZMM14] ,,
       MAYCHANGE [events])`
  else
  `!pc stp win w bf.
     val (bf:int64) <= nb
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = stp /\
           read RAX s = win /\
           read (memory :> bytes(win,nw)) s = w /\
           read YMM13 s = p256_cb256_cvec 1 /\
           read YMM14 s = p256_cb256_cvec n1 /\
           read YMM15 s = word_duplicate (word_zx bf:int16) /\
           read YMM0 s = p256_cb256_scan w bf n0 0 /\
           read YMM1 s = p256_cb256_scan w bf n0 1)
      (\s. read RIP s = word(pc + offe) /\
           read RAX s = win /\
           read YMM14 s = p256_cb256_cvec n5 /\
           read YMM0 s = p256_cb256_scan w bf n4 0 /\
           read YMM1 s = p256_cb256_scan w bf n4 1)
      (MAYCHANGE [RIP; RAX] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM11; ZMM12; ZMM14] ,,
       MAYCHANGE [events])` in
  subst [mc,`mc:byte list`; num off,`off:num`; num (off+len),`offe:num`;
         num (4*g),`n0:num`; num (4*g+1),`n1:num`;
         num (4*g+4),`n4:num`; num (4*g+5),`n5:num`;
         num (max winoff 0),`winoff:num`; num (64*nb),`nw:num`; num nb,`nb:num`]
  tmpl;;

let P256_CB256_GROUP_READS_TAC g nw =
  let mk (j,c) =
    let k = 64 * (4 * g + j) + 32 * c in
    let th0 = SPECL [`win:int64`; mk_small_numeral nw; `w:num`;
                     `s0:x86state`; mk_small_numeral k]
                    P256_CB256_READ_BYTES256 in
    let th1 = CONV_RULE(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) th0 in
    let th2 = REWRITE_RULE[] th1 in
    k,CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) th2 in
  let pairs = allpairs (fun j c -> (j,c)) (0--3) (0--1) in
  MAP_EVERY (fun p ->
    FIRST_ASSUM(fun wth ->
      if can (term_match [] `read (memory :> bytes(win,n)) s0 = w`) (concl wth)
      then let k,ith = mk p in
           let th = MP ith wth in
           ASSUME_TAC th THEN
           (if k = 0 then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] th) else ALL_TAC)
      else NO_TAC)) pairs;;

let P256_CB256_SCAN_STEP_INST g c =
  let th = SPECL [`w:num`; `bf:int64`; mk_small_numeral (4 * g);
                  mk_small_numeral c] P256_CB256_SCAN_STEP in
  CONV_RULE(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) th;;

let P256_CB256_GROUP_TAC execth g nw ni =
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[p256_cb256_cvec] THEN
  ENSURES_INIT_TAC "s0" THEN
  P256_CB256_GROUP_READS_TAC g nw THEN
  X86_STEPS_TAC execth (1--ni) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[P256_CB256_BCAST16; P256_CB256_AND_MASK] THEN
  SUBGOAL_THEN `val(bf:int64) < 65536` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[P256_CB256_WORD16_EQ; ARITH] THEN
  REWRITE_TAC[P256_CB256_SCAN_STEP_INST g 0; P256_CB256_SCAN_STEP_INST g 1];;

(* The group theorems of a routine, as P256_CB128_GROUPS. *)

let P256_CB256_GROUPS execth groups winoff nb =
  let mc = rand(lhs(concl(fst execth))) in
  let ni = if winoff >= 0 then 25 else 24 in
  let prove_group (g,offlen) =
    prove(p256_cb256_group_goal mc offlen g winoff nb,
          P256_CB256_GROUP_TAC execth g (64 * nb) ni) in
  Array.of_list(map prove_group (zip (0--(length groups - 1)) groups));;

(* ------------------------------------------------------------------------- *)
(* The selection computed by the routines.                                   *)
(* ------------------------------------------------------------------------- *)

(* The selection result for a window w (a number, entry j at bits 512 * j),  *)
(* index bf (entry bf - 1, nothing if bf = 0) and negation flag neg, exactly *)
(* as the code computes it.                                                  *)

let p256_cb_comb_sel = new_definition
 `p256_cb_comb_sel (w:num) bf neg =
    let X = if bf = 0 then 0 else (w DIV 2 EXP (512 * (bf - 1))) MOD 2 EXP 256
    and Y = if bf = 0 then 0
            else (w DIV 2 EXP (512 * (bf - 1) + 256)) MOD 2 EXP 256 in
    (X, if neg = 0 then Y else ((2 EXP 256 + p_256) - Y) MOD 2 EXP 256)`;;

(* ------------------------------------------------------------------------- *)
(* The routine proofs follow the code as a list of actions: plain steps,     *)
(* scan groups (by their group theorems), local mul/sqr calls with the       *)
(* output named, field-operation macros and the copies of the staged result. *)
(* ------------------------------------------------------------------------- *)

type p256_cb_action =
    P256cb_steps of int
  | P256cb_group of thm
  | P256cb_mul of string * int
  | P256cb_sqr of string * int
  | P256cb_macro of (int -> string list -> tactic) * string list;;

let p256_cb_state_num (asl,w) =
  let fils = can (term_match [] `read RIP s = a`) o concl o snd in
  let rips = concl(snd(find fils asl)) in
  let sv = rand(lhand rips) in
  int_of_string(implode(tl(explode(fst(dest_var sv)))));;

(* Apply a scan-group lemma as one big step from the current state, with the *)
(* pc of the blob, the current RSP, the window ghost and bf.                 *)

let P256_CB_GEN_GROUP_STEP_TAC exec th (asl,w) =
  let n = p256_cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let rspth = find (fun th -> let c = concl th in
     is_eq c && lhand c = mk_comb(`read RSP`,sv)) (map snd asl) in
  let sp = rand(concl rspth) in
  let gth = SPECL [`pc:num`; sp; `win:int64`; `w:num`; `bf:int64`] th in
  let gth' = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) gth in
  (FIRST_ASSUM(fun bth ->
     if concl bth = lhand(concl gth') then MP_TAC(MP gth' bth)
     else NO_TAC) THEN
   X86_BIGSTEP_TAC exec
     ("s"^string_of_int(n+1)))
  (asl,w);;

(* Name the output of a local mul/sqr call, a stack temporary at offset off  *)
(* from the routine's RSP = stackpointer + base.                             *)

let P256_CB_ABBREV_OUT_TAC base v off n (asl,w) =
  let addr = subst [mk_small_numeral(base + off),`k:num`]
               `word_add stackpointer (word k):int64` in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let rd = subst [addr,`a:int64`; sv,`s:x86state`]
             `read (memory :> bytes(a,8 * 4)) s` in
  let avoids = itlist (union o thm_frees o snd) asl (frees w) in
  let abv = mk_primed_var avoids (mk_var(v,`:num`)) in
  ABBREV_TAC(mk_eq(abv,rd)) (asl,w);;

(* The actions, for the routines EXEC, the local mul and sqr call tactics    *)
(* and the base of the routine frame (see P256_CB_ABBREV_OUT_TAC).           *)

let P256_CB_ACTIONS_TAC exec (multac,sqrtac,base) =
  let act a (asl,w) =
    let n = p256_cb_state_num (asl,w) in
    let out v off = P256_CB_ABBREV_OUT_TAC base v off (n+1) in
    match a with
      P256cb_steps k -> X86_STEPS_TAC exec ((n+1)--(n+k)) (asl,w)
    | P256cb_macro(tac,args) -> tac 0 args (asl,w)
    | P256cb_mul(v,off) -> (multac (n+1) THEN out v off) (asl,w)
    | P256cb_sqr(v,off) -> (sqrtac (n+1) THEN out v off) (asl,w)
    | P256cb_group th -> P256_CB_GEN_GROUP_STEP_TAC exec th (asl,w) in
  MAP_EVERY act;;

let P256_CB_MOD_DIV = prove
 (`!x a b. b <= a
           ==> (x MOD 2 EXP a) DIV 2 EXP b =
               (x DIV 2 EXP b) MOD 2 EXP (a - b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP a = 2 EXP b * 2 EXP (a - b)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[GSYM DIV_MOD]]);;

let P256_CB_JOIN4_0 = prove
 (`!x. bignum_of_wordlist
         [word(x MOD 2 EXP 64):int64;
          word((x DIV 2 EXP 64) MOD 2 EXP 64);
          word((x DIV 2 EXP 128) MOD 2 EXP 64);
          word((x DIV 2 EXP 192) MOD 2 EXP 64)] =
       x MOD 2 EXP 256`,
  GEN_TAC THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD; DIMINDEX_64; MOD_MOD_REFL] THEN
  MAP_EVERY (fun k ->
    let tm = if k = 0 then `x:num`
             else subst [mk_small_numeral k,`k:num`] `x DIV 2 EXP k` in
    MP_TAC(SPECL [tm; `2 EXP 64`] (CONJUNCT1 DIVISION_SIMP)))
   [0;64;128;192] THEN
  MP_TAC(SPECL [`x:num`; `2 EXP 256`] (CONJUNCT1 DIVISION_SIMP)) THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let P256_CB_JOIN4 = prove
 (`!x k. bignum_of_wordlist
          [word((x DIV 2 EXP k) MOD 2 EXP 64):int64;
           word((x DIV 2 EXP (k + 64)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 128)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 192)) MOD 2 EXP 64)] =
         (x DIV 2 EXP k) MOD 2 EXP 256`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV; P256_CB_JOIN4_0]);;

(* The halves of the selected entry, against p256_cb_comb_sel. *)

let P256_CB_SEL_XY = prove
 (`!w b. (if b = 0 then 0 else (w DIV 2 EXP (512 * (b - 1))) MOD 2 EXP 512)
         MOD 2 EXP 256 =
         (if b = 0 then 0 else (w DIV 2 EXP (512 * (b - 1))) MOD 2 EXP 256) /\
         ((if b = 0 then 0 else (w DIV 2 EXP (512 * (b - 1))) MOD 2 EXP 512)
          DIV 2 EXP 256) MOD 2 EXP 256 =
         (if b = 0 then 0
          else (w DIV 2 EXP (512 * (b - 1) + 256)) MOD 2 EXP 256)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[MOD_0; DIV_0; MOD_MOD_EXP_MIN;
              ARITH_RULE `MIN 512 256 = 256`] THEN
  SIMP_TAC[P256_CB_MOD_DIV; ARITH_RULE `256 <= 512`] THEN
  REWRITE_TAC[ARITH_RULE `512 - 256 = 256`; MOD_MOD_REFL] THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD]);;

(* Replace e0..e7 by their defining terms (the memory facts about the same
   variables must not be used for this). *)

let P256_CB_EXPAND_E_TAC (asl,w) =
  let ths = filter (fun th ->
     let c = concl th in
     is_eq c && is_var(rhs c) &&
     can (term_match [] `word((E DIV 2 EXP k) MOD 2 EXP 64):int64`) (lhs c))
    (map snd asl) in
  REWRITE_TAC(map SYM ths) (asl,w);;

(* The x and y halves of the stored entry against p256_cb_comb_sel. *)

let P256_CB_SEL_TAC =
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [e0;e1;e2;e3] = E MOD 2 EXP 256 /\
    bignum_of_wordlist [e4;e5;e6;e7] = (E DIV 2 EXP 256) MOD 2 EXP 256`
  STRIP_ASSUME_TAC THENL
   [P256_CB_EXPAND_E_TAC THEN
    REWRITE_TAC[CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                  (SPECL [`E:num`; `0`] P256_CB_JOIN4);
                CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                  (SPECL [`E:num`; `256`] P256_CB_JOIN4)] THEN
    REWRITE_TAC[EXP; DIV_1];
    ALL_TAC] THEN
  REWRITE_TAC[p256_cb_comb_sel] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "E" THEN REWRITE_TAC[P256_CB_SEL_XY] THEN
  SUBGOAL_THEN
   `(E DIV 2 EXP 256) MOD 2 EXP 256 =
    (if val(bf:int64) = 0 then 0
     else (w DIV 2 EXP (512 * (val bf - 1) + 256)) MOD 2 EXP 256)`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[P256_CB_SEL_XY]; ALL_TAC] THEN
  ABBREV_TAC
   `Y = if val(bf:int64) = 0 then 0
        else (w DIV 2 EXP (512 * (val bf - 1) + 256)) MOD 2 EXP 256` THEN
  ASM_CASES_TAC `val(neg:int64) = 0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `bignum_of_wordlist [e4;e5;e6;e7] = Y`
   (SUBST1_TAC o SYM) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
     let c = concl th in is_eq c &&
     (rhs c = `Y:num` ||
      can (term_match []
            `bignum_of_wordlist l = (E DIV 2 EXP 256) MOD 2 EXP 256`)
          c)))) THEN
  MATCH_MP_TAC CONG_IMP_EQ THEN EXISTS_TAC `2 EXP 256` THEN
  REPEAT CONJ_TAC THENL
   [BOUNDER_TAC[];
    REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
    REWRITE_TAC[CONG_RMOD]] THEN
  SUBGOAL_THEN `bignum_of_wordlist [e4;e5;e6;e7] <= 2 EXP 256 + p_256`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `x < 2 EXP 256 ==> x <= 2 EXP 256 + p`) THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB] THEN
  REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
  REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
  REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
  REWRITE_TAC[bignum_of_wordlist; p_256; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

(* The 8 split facts about the selected entry stored at out (2 or 4 stores   *)
(* of the accumulators, then MEMORY_SPLIT_TAC 1 or 0 and 1) as               *)
(* read(bytes64(out + 8i)) = e_i with e_i abbreviating                      *)
(* word((E DIV 2 EXP (64 * i)) MOD 2 EXP 64), given the scan-entry and       *)
(* word-of-entry lemmas of the scan and its number nc of chunks per entry.   *)

let P256_CB_SEL_WORDS_TAC (scanth,wordth,nc) nb outv (asl,w) =
  let n = p256_cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let nbtm = mk_small_numeral nb in
  let bound = subst [nbtm,`nb:num`] `val(bf:int64) <= nb` in
  let bth = find (fun th -> concl th = bound) (map snd asl) in
  let eabbr = find (fun th -> let c = concl th in
                    is_eq c && rhs c = `E:num`) (map snd asl) in
  let scans_tac =
    MAP_EVERY (fun c ->
      let ith = SPECL [`w:num`; `bf:int64`; nbtm; mk_small_numeral c]
                      scanth in
      let cth = ARITH_RULE(mk_binop `(<):num->num->bool`
                           (mk_small_numeral c) (mk_small_numeral nc)) in
      MP_TAC(MP ith (CONJ (ASSUME bound) cth))) (0--(nc-1)) THEN
    REPEAT DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if rhs(concl th) = `E:num`
                            then RULE_ASSUM_TAC(REWRITE_RULE[th])
                            else NO_TAC) THEN
    ASM_REWRITE_TAC[] in
  let addr i = if i = 0 then outv
               else mk_comb(mk_comb(`word_add:int64->int64->int64`,outv),
                            mk_comb(`word:num->int64`,
                                    mk_small_numeral(8*i))) in
  let fix i (asl,w) =
    let lt = list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
              [mk_comb(mk_comb(`(:>):(x86state,(int64->byte))component->
                                   ((int64->byte),int64)component->
                                   (x86state,int64)component`,`memory`),
                       mk_comb(`bytes64:int64->((int64->byte),int64)component`,
                               addr i)); sv]) in
    let th = find (fun th -> let c = concl th in is_eq c && lhs c = lt)
                  (map snd asl) in
    let tm = rhs(concl th) in
    let ev = mk_var("e"^string_of_int i,`:int64`) in
    let target = subst [mk_small_numeral(64*i),`k:num`]
                   `word((E DIV 2 EXP k) MOD 2 EXP 64):int64` in
    let gth = prove(mk_imp(mk_conj(bound,concl eabbr),mk_eq(tm,target)),
       STRIP_TAC THEN scans_tac THEN
       W(fun (_,g) ->
         MP_TAC(PART_MATCH (lhs o rand) wordth (lhs g))) THEN
       CONV_TAC(LAND_CONV(LAND_CONV NUM_REDUCE_CONV)) THEN
       REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
       CONV_TAC(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) THEN
       REFL_TAC) in
    let eth = MP gth (CONJ bth eabbr) in
    (FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
     ASSUME_TAC(TRANS th eth) THEN
     ABBREV_TAC(mk_eq(ev,target))) (asl,w) in
  MAP_EVERY fix (0--7) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The selected entry: 16-byte chunks (the XMM accumulators) and words.      *)
(* ------------------------------------------------------------------------- *)

let P256_CB128_SCAN_ENTRY = prove
 (`!w bf n c. val(bf:int64) <= n /\ c < 4
     ==> p256_cb128_scan w bf n c =
         word(((if val bf = 0 then 0
                else (w DIV 2 EXP (512 * (val bf - 1))) MOD 2 EXP 512)
               DIV 2 EXP (128 * c)) MOD 2 EXP 128)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_cb128_scan; p256_cb128_chunk] THEN
  ASM_CASES_TAC `val(bf:int64) = 0` THEN
  ASM_REWRITE_TAC[LT_REFL; DIV_0; MOD_0] THEN
  SUBGOAL_THEN `0 < val(bf:int64)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 * (64 * b + 16 * c) = 512 * b + 128 * c`] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SUBGOAL_THEN `2 EXP 512 = 2 EXP (128 * c) * 2 EXP (512 - 128 * c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let P256_CB128_WORD_OF_ENTRY = prove
 (`!E c q. c < 4 /\ q + 64 <= 128
           ==> word_subword (word((E DIV 2 EXP (128 * c)) MOD 2 EXP 128)
                             :int128) (q,64):int64 =
               word((E DIV 2 EXP (128 * c + q)) MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_subword; VAL_WORD; DIMINDEX_128] THEN
  AP_TERM_TAC THEN REWRITE_TAC[MOD_MOD_REFL] THEN
  ASM_SIMP_TAC[P256_CB_MOD_DIV; ARITH_RULE `q + 64 <= 128 ==> q <= 128`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; DIV_DIV; GSYM EXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let P256_CB128_SEL_WORDS_TAC =
  P256_CB_SEL_WORDS_TAC (P256_CB128_SCAN_ENTRY,P256_CB128_WORD_OF_ENTRY,4);;

(* ------------------------------------------------------------------------- *)
(* The canonical SSE2 scan state for group 0 after the entry, from the       *)
(* simulated register values (the YMM tops are ghosts).                      *)
(* ------------------------------------------------------------------------- *)

let P256_CB128_FIX_XMM_TAC (reg,target,tac) (asl,w) =
  let n = p256_cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let lt = list_mk_comb(`read:(x86state,int128)component->x86state->int128`,
                        [reg; sv]) in
  (SUBGOAL_THEN (mk_eq(lt,target)) ASSUME_TAC THENL [tac; ALL_TAC]) (asl,w);;

let P256_CB128_SCAN_INIT_TAC =
  let xtac = P256_CB128_XMM_READ_TAC THEN
             CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
             REWRITE_TAC[p256_cb128_cvec; p256_cb128_scan;
                         ARITH_RULE `~(0 < n /\ n <= 0)`] THEN
             CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
             TRY(CONV_TAC WORD_BLAST) in
  MAP_EVERY P256_CB128_FIX_XMM_TAC
   [`XMM6`,p256_cb128_bfvec,xtac;
    `XMM7`,`p256_cb128_cvec 0`,xtac;
    `XMM12`,`p256_cb128_cvec 1`,xtac;
    `XMM8`,`word 316912650130844326686193876996:int128`,xtac;
    `XMM0`,`p256_cb128_scan w bf 0 0`,xtac;
    `XMM1`,`p256_cb128_scan w bf 0 1`,xtac;
    `XMM2`,`p256_cb128_scan w bf 0 2`,xtac;
    `XMM3`,`p256_cb128_scan w bf 0 3`,xtac];;

(* ------------------------------------------------------------------------- *)
(* The canonical AVX2 scan state for group 0 after the entry, and the        *)
(* selected entry: 32-byte chunks (the YMM accumulators) and words.          *)
(* ------------------------------------------------------------------------- *)

(* Put the scan registers into the canonical state for group 0. *)

let P256_CB256_FIX_YMM_TAC (reg,target,tac) (asl,w) =
  let n = p256_cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let lt = list_mk_comb(`read:(x86state,int256)component->x86state->int256`,
                        [reg; sv]) in
  let th = find (fun th -> let c = concl th in is_eq c && lhs c = lt)
                (map snd asl) in
  let eqth = prove(mk_eq(rhs(concl th),target),tac) in
  (FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
   ASSUME_TAC(TRANS th eqth)) (asl,w);;

let P256_CB256_SCAN_INIT_TAC =
  let cvtac = REWRITE_TAC[p256_cb256_cvec] THEN CONV_TAC WORD_REDUCE_CONV
  and bftac = AP_TERM_TAC THEN CONV_TAC WORD_BLAST
  and seltac = REWRITE_TAC[p256_cb256_scan; ARITH_RULE `~(0 < n /\ n <= 0)`] in
  MAP_EVERY P256_CB256_FIX_YMM_TAC
   [`YMM13`,`p256_cb256_cvec 1`,cvtac;
    `YMM14`,`p256_cb256_cvec 1`,cvtac;
    `YMM15`,`word_duplicate (word_zx (bf:int64):int16):int256`,bftac;
    `YMM0`,`p256_cb256_scan w bf 0 0`,seltac;
    `YMM1`,`p256_cb256_scan w bf 0 1`,seltac];;

let P256_CB256_SCAN_ENTRY = prove
 (`!w bf n c. val(bf:int64) <= n /\ c < 2
     ==> p256_cb256_scan w bf n c =
         word(((if val bf = 0 then 0
                else (w DIV 2 EXP (512 * (val bf - 1))) MOD 2 EXP 512)
               DIV 2 EXP (256 * c)) MOD 2 EXP 256)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p256_cb256_scan; p256_cb256_chunk] THEN
  ASM_CASES_TAC `val(bf:int64) = 0` THEN
  ASM_REWRITE_TAC[LT_REFL; DIV_0; MOD_0] THEN
  SUBGOAL_THEN `0 < val(bf:int64)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 * (64 * b + 32 * c) = 512 * b + 256 * c`] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SUBGOAL_THEN `2 EXP 512 = 2 EXP (256 * c) * 2 EXP (512 - 256 * c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let P256_CB256_SUBWORD_ENTRY = prove
 (`!x p q. p + 128 <= 256 /\ q + 64 <= 128
           ==> word_subword
                (word_subword (word x:int256) (p,128):int128) (q,64):int64 =
               word((x DIV 2 EXP (p + q)) MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_subword; VAL_WORD; DIMINDEX_256; DIMINDEX_128] THEN
  AP_TERM_TAC THEN REWRITE_TAC[MOD_MOD_REFL] THEN
  ASM_SIMP_TAC[P256_CB_MOD_DIV; ARITH_RULE `p + 128 <= 256 ==> p <= 256`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN (256 - p) 128 = 128` SUBST1_TAC THENL
   [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[P256_CB_MOD_DIV; ARITH_RULE `q + 64 <= 128 ==> q <= 128`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; DIV_DIV; GSYM EXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let P256_CB256_WORD_OF_ENTRY = prove
 (`!E c p q. c < 2 /\ p + 128 <= 256 /\ q + 64 <= 128
             ==> word_subword
                  (word_subword (word((E DIV 2 EXP (256 * c)) MOD 2 EXP 256)
                                 :int256) (p,128):int128) (q,64):int64 =
                 word((E DIV 2 EXP (256 * c + p + q)) MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[P256_CB256_SUBWORD_ENTRY] THEN
  AP_TERM_TAC THEN
  ASM_SIMP_TAC[P256_CB_MOD_DIV; ARITH_RULE
   `p + 128 <= 256 /\ q + 64 <= 128 ==> p + q <= 256`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; DIV_DIV; GSYM EXP_ADD; ADD_ASSOC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let P256_CB256_SEL_WORDS_TAC =
  P256_CB_SEL_WORDS_TAC (P256_CB256_SCAN_ENTRY,P256_CB256_WORD_OF_ENTRY,2);;

(* ------------------------------------------------------------------------- *)
(* The point algebra at the end of the routine proofs, as in the proofs of   *)
(* P256_MONTJDOUBLE_CORRECT and P256_MONTJMIXADD_CORRECT (identical in the   *)
(* _alt proofs), from DISCARD_STATE_TAC on, for the final state named sname. *)
(* The mixed addition has no z_1 = 0 multiplex: its first point is not the   *)
(* point at infinity, so z_1 is not 0.                                       *)
(* ------------------------------------------------------------------------- *)

let P256_CB_JD_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN

  X_GEN_TAC `P:(int#int)option` THEN
  REWRITE_TAC[represents_p256; tripled] THEN
  REWRITE_TAC[montgomery_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_256] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_256]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (MP_TAC o C SPEC unreplemma) [`z1:num`; `y1:num`; `x1:num`] THEN
  MAP_EVERY (fun t -> ABBREV_TAC t THEN POP_ASSUM(K ALL_TAC))
   [`x1d = inverse_mod p_256 (2 EXP 256) * x1`;
    `y1d = inverse_mod p_256 (2 EXP 256) * y1`;
    `z1d = inverse_mod p_256 (2 EXP 256) * z1`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_ADD_REM; GSYM INT_SUB_REM]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[lemont; demont]) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_REM_REM] THEN
  REWRITE_TAC[pumont; dismont; unmont] THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p256_double THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_double_unexceptional; nistp256;
                  INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

(* A Montgomery-Jacobian point with z = 0 is the point at infinity. *)

let P256_CB_JACOBIAN_Z0 = prove
 (`!x y. weierstrass_of_jacobian (integer_mod_ring p_256)
          (x,y,&(inverse_mod p_256 (2 EXP 256) * 0) rem &p_256) =
         group_id p256_group`,
  REWRITE_TAC[MULT_CLAUSES; INT_REM_ZERO; weierstrass_of_jacobian;
              INTEGER_MOD_RING_CLAUSES; P256_GROUP]);;

let P256_CB_JM_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN

  MAP_EVERY X_GEN_TAC [`P1:(int#int)option`; `P2:(int#int)option`] THEN
  REWRITE_TAC[represents_p256; represents2_p256; tripled; paired] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(z1 = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `~(P1 = group_id p256_group)`)) THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `P1:(int#int)option`)) THEN
    REWRITE_TAC[montgomery_decode; P256_CB_JACOBIAN_Z0];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [montgomery_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM]) THEN
  REWRITE_TAC[montgomery_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_256] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_256]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY (MP_TAC o C SPEC unreplemma)
   [`y2:num`; `x2:num`; `z1:num`; `y1:num`; `x1:num`] THEN
  MAP_EVERY (fun t -> ABBREV_TAC t THEN POP_ASSUM(K ALL_TAC))
   [`x1d = inverse_mod p_256 (2 EXP 256) * x1`;
    `y1d = inverse_mod p_256 (2 EXP 256) * y1`;
    `z1d = inverse_mod p_256 (2 EXP 256) * z1`;
    `x2d = inverse_mod p_256 (2 EXP 256) * x2`;
    `y2d = inverse_mod p_256 (2 EXP 256) * y2`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_ADD_REM; GSYM INT_SUB_REM]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[lemont; demont]) THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_REM_REM] THEN
  REWRITE_TAC[pumont; dismont; unmont] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [GSYM
    weierstrass_of_affine_p256]) THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p256_add THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_add_unexceptional; nistp256;
                  INTEGER_MOD_RING_CLAUSES] THEN
  SUBGOAL_THEN `~(&z1d rem &p_256 = &0)` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `~(&z1:int = &0)` THEN ASM_REWRITE_TAC[CONTRAPOS_THM] THEN
    REWRITE_TAC[INT_REM_EQ_0] THEN CONV_TAC INTEGER_RULE;
    ALL_TAC] THEN
  REWRITE_TAC[p_256] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GSYM p_256] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The statements of the three local routines on the routines blob mc, at    *)
(* offset off, with a stack frame of the given size below the return        *)
(* address (the deepest point being in a call of the field multiplication   *)
(* or squaring). The doubling also scans the 128-entry window win (8192      *)
(* bytes, the top block) for the selected entry, which it stores at out, and *)
(* the mixed addition the 64-entry window win (4096 bytes), storing the      *)
(* entry over the affine point p2 after its use. The selection scans the     *)
(* 128 entries of win.                                                       *)
(* ------------------------------------------------------------------------- *)

let p256_cb_pc0 tm =
  rhs(concl(TRY_CONV(ONCE_DEPTH_CONV
    (GEN_REWRITE_CONV I [ARITH_RULE `x + 0 = x`])) tm));;

let p256_cb_jdouble_goal mc off frame =
  let num n = mk_small_numeral n in
  p256_cb_pc0 (subst [mc,`mc:byte list`; num off,`off:num`;
                      num frame,`frame:num`; num (frame + 8),`frame8:num`]
 `!p3 p1 t1 out win w bf neg pc stackpointer returnaddress.
     val bf <= 128 /\
     ALL (nonoverlapping (word_sub stackpointer (word frame),frame8))
         [(word pc,LENGTH (mc:byte list)); (p1,96); (out,64); (p3,96);
          (win,8192)] /\
     ALL (nonoverlapping (p3,96))
         [(word pc,LENGTH (mc:byte list)); (out,64); (win,8192)] /\
     ALL (nonoverlapping (out,64))
         [(word pc,LENGTH (mc:byte list)); (p1,96); (win,8192)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [p3; p1; out; win; bf; neg] s /\
               bignum_triple_from_memory (p1,4) s = t1 /\
               read (memory :> bytes(win,8192)) s = w)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P. represents_p256 P t1
                    ==> represents_p256 (group_mul p256_group P P)
                          (bignum_triple_from_memory(p3,4) s)) /\
               bignum_pair_from_memory (out,4) s =
               p256_cb_comb_sel w (val bf) (val neg))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(p3,96); memory :> bytes(out,64);
             memory :> bytes(word_sub stackpointer (word frame),frame)])`);;

let p256_cb_jmixadd_goal mc off frame =
  let num n = mk_small_numeral n in
  p256_cb_pc0 (subst [mc,`mc:byte list`; num off,`off:num`;
                      num frame,`frame:num`; num (frame + 8),`frame8:num`]
 `!p3 p1 t1 p2 t2 win w bf neg pc stackpointer returnaddress.
     val bf <= 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word frame),frame8))
         [(word pc,LENGTH (mc:byte list)); (p1,96); (p2,64); (p3,96);
          (win,4096)] /\
     ALL (nonoverlapping (p3,96))
         [(word pc,LENGTH (mc:byte list)); (p2,64); (win,4096)] /\
     ALL (nonoverlapping (p2,64))
         [(word pc,LENGTH (mc:byte list)); (win,4096)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [p3; p1; p2; win; bf; neg] s /\
               bignum_triple_from_memory (p1,4) s = t1 /\
               bignum_pair_from_memory (p2,4) s = t2 /\
               read (memory :> bytes(win,4096)) s = w)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P1 P2. represents_p256 P1 t1 /\
                        represents2_p256 P2 t2 /\
                        ~(P1 = P2) /\ ~(P1 = group_id p256_group)
                        ==> represents_p256 (group_mul p256_group P1 P2)
                              (bignum_triple_from_memory(p3,4) s)) /\
               bignum_pair_from_memory (p2,4) s =
               p256_cb_comb_sel w (val bf) (val neg))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(p3,96); memory :> bytes(p2,64);
             memory :> bytes(word_sub stackpointer (word frame),frame)])`);;

let p256_cb_select_goal mc off =
  p256_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
 `!out win w bf neg pc stackpointer returnaddress.
     val bf <= 128 /\
     ALL (nonoverlapping (out,64))
         [(word pc,LENGTH (mc:byte list)); (win,8192); (stackpointer,8)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDX s = out /\ read RCX s = win /\
               read R8 s = bf /\ read R9 s = neg /\
               read (memory :> bytes(win,8192)) s = w)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               bignum_pair_from_memory (out,4) s =
               p256_cb_comb_sel w (val bf) (val neg))
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; R8; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(out,64)])`);;

(* ------------------------------------------------------------------------- *)
(* The opening of a routine proof: the variables vars of the statement       *)
(* (with the input point split), the frame of the given size below the       *)
(* return address, the callee-saved registers, then the tactic pretac (the   *)
(* ghost YMM registers of the SSE2 routines) and the initial state.          *)
(* ------------------------------------------------------------------------- *)

let p256_cb_jd_vars =
  [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `out:int64`;
   `win:int64`; `w:num`; `bf:int64`; `neg:int64`; `pc:num`];;

let p256_cb_jm_vars =
  [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `p2:int64`;
   `x2:num`; `y2:num`; `win:int64`; `w:num`; `bf:int64`; `neg:int64`;
   `pc:num`];;

let P256_CB_ROUTINE_INTRO_TAC execth vars frame pretac =
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC vars THEN
  WORD_FORALL_OFFSET_TAC frame THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst execth] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ; bignum_triple_from_memory;
              bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_TAC ("init_"^fst(dest_const c)) c)
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  pretac THEN
  ENSURES_INIT_TAC "s0";;

let P256_CB_SELECT_INTRO_TAC execth pretac =
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; SOME_FLAGS; fst execth] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  pretac THEN
  ENSURES_INIT_TAC "s0";;

(* ------------------------------------------------------------------------- *)
(* The end of a routine, from the state k before the stores of the selected *)
(* entry (after the restore of the stack and registers of the point          *)
(* operation, or after the last scan group of the selection routine): the   *)
(* load of the output pointer, the stores of the accumulators, the           *)
(* conditional negation of its y (17 steps, the subtractions at 2, 4, 6 and  *)
(* 8 of them) and the release of the routine frame (nr steps, 2 with the    *)
(* return, or 1 in the selection routine) for the output pointer outv.       *)
(* The AVX2 version also has the vzeroupper after the two stores.            *)
(* ------------------------------------------------------------------------- *)

let P256_CB256_TAIL_TAC execth nb outv nr (asl,w) =
  let k = p256_cb_state_num (asl,w) in
  let neg0 = k + 5 in
  (X86_STEPS_TAC execth ((k+1)--(k+3)) THEN
   MEMORY_SPLIT_TAC 0 THEN MEMORY_SPLIT_TAC 1 THEN
   ABBREV_TAC `E = if val(bf:int64) = 0 then 0
                   else (w DIV 2 EXP (512 * (val bf - 1))) MOD 2 EXP 512` THEN
   P256_CB256_SEL_WORDS_TAC nb outv THEN
   P256_CB_ACCSTEPS_TAC execth (map (fun j -> neg0 + j) [2;4;6;8])
    ((k+4)--(neg0+17+nr))) (asl,w);;

let P256_CB128_TAIL_TAC execth nb outv nr (asl,w) =
  let k = p256_cb_state_num (asl,w) in
  let neg0 = k + 6 in
  (MAP_EVERY P256_CB128_XMM_EXISTSTOP_TAC (0--3) THEN
   X86_STEPS_TAC execth ((k+1)--(k+5)) THEN
   RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
   MEMORY_SPLIT_TAC 1 THEN
   ABBREV_TAC `E = if val(bf:int64) = 0 then 0
                   else (w DIV 2 EXP (512 * (val bf - 1))) MOD 2 EXP 512` THEN
   P256_CB128_SEL_WORDS_TAC nb outv THEN
   P256_CB_ACCSTEPS_TAC execth (map (fun j -> neg0 + j) [2;4;6;8])
    ((k+6)--(neg0+17+nr))) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The mathematics of the main code of the comb.                             *)
(* ------------------------------------------------------------------------- *)

(* The accumulators are never the point at infinity, nor are their doubles   *)
(* (n_256 is an odd prime above 2^255).                                      *)

let P256_CB_ZPOW_NOT_ID = prove
 (`!a. &0 < a /\ a < &2 pow 255
       ==> ~(group_zpow p256_group G_256 a = group_id p256_group) /\
           ~(group_zpow p256_group G_256 (&2 * a) = group_id p256_group)`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(ISPECL [`p256_group`; `G_256`] GROUP_ZPOW_0)] THEN
  REWRITE_TAC[P256_HMB_ZPOW_EQ; INT_CONG_0_DIVIDES; int_divides] THEN
  MP_TAC P256_HMB_N256_HALF THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 pow 255 < &n_256:int /\ &n_256:int < &2 pow 256`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < &n_256` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:int. (&0 < &n_256 * d <=> &0 < d) /\
            (&n_256 * d < &n_256 <=> d < &1) /\
            (&n_256 * d < &2 * &n_256 <=> d < &2)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
       [GSYM(SPEC `&n_256:int` INT_MUL_RZERO)];
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [GSYM(SPEC `&n_256:int` INT_MUL_RID)];
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [INT_MUL_SYM]] THEN
    ASM_SIMP_TAC[INT_LT_LMUL_EQ];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `d:int`) THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `&n_256 * d:int`)) THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `d:int = &1` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `&0 < d /\ d < &2 ==> d:int = &1`) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `&n_256 * d:int`
      then REWRITE_TAC[] THEN
           RULE_ASSUM_TAC(REWRITE_RULE[SYM th]) THEN ASM_INT_ARITH_TAC
      else NO_TAC);
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_MUL_RID]) THEN
  SUBGOAL_THEN `?k. a:int = &k` (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_CLAUSES]) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `EVEN` o check (fun th ->
    concl th = `2 * k = n_256`)) THEN
  REWRITE_TAC[EVEN_MULT; ARITH; n_256] THEN CONV_TAC NUM_REDUCE_CONV);;

(* One routine call of the comb: the first entry (copied with z the          *)
(* Montgomery form of 1), the addition of block m < 8, the doubling and the *)
(* addition of the top block after it, and the fix-up addition of -G.       *)

let P256_CB_FIRST_STEP = prove
 (`!u x y.
     represents2_p256 (group_zpow p256_group G_256 (p256_hmb_comb u 8 3)) (x,y)
     ==> represents_p256 (group_zpow p256_group G_256 (p256_hmb_acc u 3 8))
          (x,y,p256_cb_mont1)`,
  REWRITE_TAC[P256_HMB_ACC_FIRST_GROUP; P256_CB_REPRESENTS_AFFINE]);;

let P256_CB_ADD_STEP = prove
 (`!u i m t1 t2 t3.
     2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254 /\ i < 4 /\ m < 8 /\
     represents_p256 (group_zpow p256_group G_256 (p256_hmb_acc u i (m + 1)))
                     t1 /\
     represents2_p256 (group_zpow p256_group G_256 (p256_hmb_comb u m i)) t2 /\
     (!P1 P2. represents_p256 P1 t1 /\ represents2_p256 P2 t2 /\
              ~(P1 = P2) /\ ~(P1 = group_id p256_group)
              ==> represents_p256 (group_mul p256_group P1 P2) t3)
     ==> represents_p256 (group_zpow p256_group G_256 (p256_hmb_acc u i m)) t3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `m:num`] P256_HMB_ACC_STEP_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC P256_HMB_NO_DOUBLING_STEP_GROUP THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`u:num`; `i:num`; `m + 1`] P256_HMB_ACC_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP P256_CB_ZPOW_NOT_ID) THEN SIMP_TAC[]]);;

let P256_CB_DOUBLE_STEP = prove
 (`!a t1 t3.
     represents_p256 (group_zpow p256_group G_256 a) t1 /\
     (!P. represents_p256 P t1
          ==> represents_p256 (group_mul p256_group P P) t3)
     ==> represents_p256 (group_zpow p256_group G_256 (&2 * a)) t3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM P256_HMB_ZPOW_DOUBLE] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let P256_CB_ADD_TOP = prove
 (`!u i t1 t2 t3.
     2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254 /\ i < 3 /\
     represents_p256
      (group_zpow p256_group G_256 (&2 * p256_hmb_acc u (i + 1) 0)) t1 /\
     represents2_p256 (group_zpow p256_group G_256 (p256_hmb_comb u 8 i)) t2 /\
     (!P1 P2. represents_p256 P1 t1 /\ represents2_p256 P2 t2 /\
              ~(P1 = P2) /\ ~(P1 = group_id p256_group)
              ==> represents_p256 (group_mul p256_group P1 P2) t3)
     ==> represents_p256 (group_zpow p256_group G_256 (p256_hmb_acc u i 8)) t3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`] P256_HMB_ACC_DOUBLE_GROUP) THEN
  ASM_REWRITE_TAC[P256_HMB_ZPOW_DOUBLE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC P256_HMB_NO_DOUBLING_DOUBLE_GROUP THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`u:num`; `i + 1`; `0`] P256_HMB_ACC_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP P256_CB_ZPOW_NOT_ID) THEN SIMP_TAC[]]);;

let P256_CB_GROUP_INV_G = prove
 (`group_inv p256_group G_256 = group_zpow p256_group G_256 (-- &1)`,
  SIMP_TAC[GROUP_ZPOW_NEG; GROUP_ZPOW_1; GENERATOR_IN_GROUP_CARRIER_256]);;

let P256_CB_FIXUP_STEP = prove
 (`!u t1 t2 t3.
     2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254 /\
     represents_p256 (group_zpow p256_group G_256 (p256_hmb_acc u 0 0)) t1 /\
     represents2_p256 (group_inv p256_group G_256) t2 /\
     (!P1 P2. represents_p256 P1 t1 /\ represents2_p256 P2 t2 /\
              ~(P1 = P2) /\ ~(P1 = group_id p256_group)
              ==> represents_p256 (group_mul p256_group P1 P2) t3)
     ==> represents_p256
          (group_zpow p256_group G_256 (p256_hmb_acc u 0 0 + -- &1)) t3`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM P256_HMB_ZPOW_ADD; GSYM P256_CB_GROUP_INV_G] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[P256_CB_GROUP_INV_G] THEN
    MATCH_MP_TAC P256_HMB_NO_DOUBLING_FIXUP_GROUP THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`u:num`; `0`; `0`] P256_HMB_ACC_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP P256_CB_ZPOW_NOT_ID) THEN SIMP_TAC[]]);;

(* The select by the parity and the final negation by the fold.              *)

let P256_CB_SELECT_KF = prove
 (`!n u t a.
     p256_hmb_u n = u /\
     represents_p256 (group_zpow p256_group G_256 (p256_hmb_acc u 0 0)) a /\
     represents_p256
      (group_zpow p256_group G_256 (p256_hmb_acc u 0 0 + -- &1)) t
     ==> represents_p256 (group_zpow p256_group G_256 (&(p256_hmb_kf n)))
          (if p256_hmb_even n then t else a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_eq o concl)) THEN
  ONCE_REWRITE_TAC[GSYM P256_HMB_FIXUP_SCALAR] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let P256_CB_FINAL = prove
 (`!n x y z.
     represents_p256 (group_zpow p256_group G_256 (&(p256_hmb_kf n))) (x,y,z)
     ==> represents_p256 (group_pow p256_group G_256 n)
          (x,(if p256_hmb_fold n then (if y = 0 then 0 else p_256 - y)
              else y),z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_pow p256_group G_256 n =
    group_zpow p256_group G_256
     (if p256_hmb_fold n then --(&(p256_hmb_kf n)) else &(p256_hmb_kf n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM GROUP_NPOW; P256_HMB_ZPOW_EQ] THEN
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN REWRITE_TAC[P256_HMB_FOLD_CONG];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[P256_HMB_ZPOW_NEG] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP P256_CB_REPRESENTS_NEG) THEN
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_256]);;

(* ------------------------------------------------------------------------- *)
(* The table windows of the routine calls and the selected entries.          *)
(* ------------------------------------------------------------------------- *)

(* The byte offset of block m in the table (block 8 first, then blocks       *)
(* 7, ..., 0) and the window of len bytes at offset off of the table t.      *)

let p256_cb_toff = new_definition
 `p256_cb_toff m = if m = 8 then 0 else 8192 + 4096 * (7 - m)`;;

let p256_cb_win = new_definition
 `p256_cb_win t off len = (t DIV 2 EXP (8 * off)) MOD 2 EXP (8 * len)`;;

let P256_CB_WIN_READ = prove
 (`!s tab t off len.
     read (memory :> bytes(tab,41024)) s = t /\ off + len <= 41024
     ==> read (memory :> bytes(word_add tab (word off),len)) s =
         p256_cb_win t off len`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p256_cb_win] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let P256_CB_WIN_XY = prove
 (`!s tab t off len idx.
     read (memory :> bytes(tab,41024)) s = t /\ off + len <= 41024 /\
     64 * (idx + 1) <= len
     ==> (p256_cb_win t off len DIV 2 EXP (512 * idx)) MOD 2 EXP 256 =
         bignum_from_memory (word_add tab (word(off + 64 * idx)),4) s /\
         (p256_cb_win t off len DIV 2 EXP (512 * idx + 256)) MOD 2 EXP 256 =
         bignum_from_memory (word_add tab (word(off + 64 * idx + 32)),4) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:x86state`; `tab:int64`; `t:num`; `off:num`; `len:num`]
    P256_CB_WIN_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES; READ_COMPONENT_COMPOSE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `512 * idx = 8 * (64 * idx)`;
                ARITH_RULE `256 = 8 * 32`];
    REWRITE_TAC[ARITH_RULE `512 * idx + 256 = 8 * (64 * idx + 32)`;
                ARITH_RULE `256 = 8 * 32`]] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN
  (CONJ_TAC THENL [CONV_TAC WORD_RULE; ASM_ARITH_TAC]));;

let P256_CB_NEGY_MOD = prove
 (`!y. ~(y = 0) /\ y < p_256
       ==> ((2 EXP 256 + p_256) - y) MOD 2 EXP 256 = p_256 - y`,
  REWRITE_TAC[p_256] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC MOD_UNIQ THEN
  EXISTS_TAC `1` THEN ASM_ARITH_TAC);;

(* The table entry idx of block m (any block, idx below the number of its   *)
(* entries), from the table lemma tableth of the proof.                      *)

let P256_CB_TABLE_ENTRY tableth =
  let t = rand(lhand(concl tableth)) in
  let tm = subst [t,`t:num`]
   `!s tab m idx.
     read (memory :> bytes(tab,41024)) s = t /\ m <= 8 /\
     idx < 2 EXP (p256_hmb_teeth m - 1)
     ==> represents2_p256 (group_zpow p256_group G_256 (p256_hmb_entry m idx))
          (bignum_from_memory
            (word_add tab (word(p256_cb_toff m + 64 * idx)),4) s,
           bignum_from_memory
            (word_add tab (word(p256_cb_toff m + 64 * idx + 32)),4) s) /\
         ~(bignum_from_memory
            (word_add tab (word(p256_cb_toff m + 64 * idx + 32)),4) s = 0)` in
  prove(tm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP tableth) THEN
  REWRITE_TAC[p256_cb_toff] THEN ASM_CASES_TAC `m = 8` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[p256_hmb_teeth]) THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN
    DISCH_THEN(MP_TAC o SPEC `idx:num` o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `m:num` o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `idx:num`) THEN
    SUBGOAL_THEN `p256_hmb_teeth m = 7` (fun th ->
      RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
     [ASM_REWRITE_TAC[p256_hmb_teeth]; ALL_TAC] THEN
    RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ADD_ASSOC]]);;

(* The entry selected by a routine call represents the signed multiple of    *)
(* G: the window of len bytes at the offset off of block m.                  *)

let P256_CB_WIN_SEL tableth =
  let t = rand(lhand(concl tableth)) in
  let entth = P256_CB_TABLE_ENTRY tableth in
  let tm = subst [t,`t:num`]
   `!s tab m idx neg off len.
     read (memory :> bytes(tab,41024)) s = t /\ m <= 8 /\
     idx < 2 EXP (p256_hmb_teeth m - 1) /\ off = p256_cb_toff m /\
     64 * 2 EXP (p256_hmb_teeth m - 1) <= len /\ off + len <= 41024
     ==> represents2_p256
          (group_zpow p256_group G_256
            (if neg then --(p256_hmb_entry m idx) else p256_hmb_entry m idx))
          (p256_cb_comb_sel (p256_cb_win t off len) (idx + 1)
                            (if neg then 1 else 0))` in
  prove(tm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:x86state`; `tab:int64`; t; `off:num`; `len:num`;
                 `idx:num`] P256_CB_WIN_XY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    TRANS_TAC LE_TRANS `64 * 2 EXP (p256_hmb_teeth m - 1)` THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
    STRIP_TAC] THEN
  REWRITE_TAC[p256_cb_comb_sel; ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:x86state`; `tab:int64`; `m:num`; `idx:num`] entth) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `off:num`)) THEN
  SPEC_TAC
   (`bignum_from_memory (word_add tab (word(off + 64 * idx + 32)),4) s`,
    `y:num`) THEN
  SPEC_TAC
   (`bignum_from_memory (word_add tab (word(off + 64 * idx)),4) s`,
    `x:num`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `neg:bool` THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  REWRITE_TAC[P256_HMB_ZPOW_NEG] THEN
  SUBGOAL_THEN `((2 EXP 256 + p_256) - y) MOD 2 EXP 256 = p_256 - y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC P256_CB_NEGY_MOD THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [represents2_p256]) THEN
    REWRITE_TAC[];
    MATCH_MP_TAC P256_CB_REPRESENTS2_NEG THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The scalar preparation: u = kf DIV 2 + 2^255 from the words of kf (with   *)
(* a zero fifth word), the even mask from the low word.                      *)
(* ------------------------------------------------------------------------- *)

let P256_CB_SHIFT1 = prove
 (`!s0 s1 s2 s3:int64.
     bignum_of_wordlist [s0; s1; s2; s3] < 2 EXP 255
     ==> bignum_of_wordlist
          [word_subword (word_join s1 s0:int128) (1,64);
           word_subword (word_join s2 s1:int128) (1,64);
           word_subword (word_join s3 s2:int128) (1,64);
           word_or (word_ushr s3 1) (word 9223372036854775808);
           word 0] =
         bignum_of_wordlist [s0; s1; s2; s3] DIV 2 + 2 EXP 255`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(s3:int64) < 2 EXP 63` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `x < 2 EXP 255 ==> x DIV 2 EXP 192 < 2 EXP 63`)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_or (word_ushr s3 1) (word 9223372036854775808):int64) =
    val(word_ushr s3 1:int64) + 9223372036854775808`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_OR_DISJOINT o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ARITH_RULE `9223372036854775808 = 2 EXP 63`] THEN
      REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_USHR; BIT_WORD_POW2;
                  BIT_WORD_0; DIMINDEX_64] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `i = 63` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BIT_VAL] THEN
      ASM_SIMP_TAC[DIV_LT; ARITH_RULE `x < 2 EXP 63 ==> x < 2 EXP 64`] THEN
      CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [word_subword (word_join s1 s0:int128) (1,64);
      word_subword (word_join s2 s1:int128) (1,64);
      word_subword (word_join s3 s2:int128) (1,64);
      word_ushr s3 1] =
    bignum_of_wordlist [s0; s1; s2; s3] DIV 2`
  (SUBST1_TAC o SYM) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `val(s0:int64) MOD 2` THEN
    REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let P256_CB_EVEN_WORD = prove
 (`!(f0:int64) l.
     EVEN(bignum_of_wordlist (CONS f0 l)) <=> ~bit 0 f0`,
  REWRITE_TAC[bignum_of_wordlist; EVEN_ADD; EVEN_MULT; EVEN_EXP; ARITH] THEN
  REWRITE_TAC[BIT_LSB; NOT_ODD]);;

(* ------------------------------------------------------------------------- *)
(* The correctness proof of the main code, for a value of type               *)
(* p256_cb_config: the trimmed main code (|- !pc tables. tmc pc tables =     *)
(* ...) and its EXEC; the routines blob (|- mc = ...), at offset 0x1090 of   *)
(* the trimmed code, with the theorems of its three routines and their       *)
(* offsets; the frame base fb (the main code runs with RSP = stackpointer +  *)
(* fb, the routines use the fb bytes below); the bytes-loaded and table      *)
(* lemmas of the table. The main code itself is the same in the two          *)
(* versions, with the same offsets.                                          *)
(* ------------------------------------------------------------------------- *)

type p256_cb_config =
  {p256_cb_tmc : thm;
   p256_cb_exec : thm * thm option array;
   p256_cb_routines : thm;
   p256_cb_jd : thm;
   p256_cb_jm : thm;
   p256_cb_sel : thm;
   p256_cb_jmoff : int;
   p256_cb_seloff : int;
   p256_cb_fb : int;
   p256_cb_bytes_loaded : thm;
   p256_cb_table : thm};;

let p256_cb_roff = 0x1090;;

(* The table as a number, num_of_bytelist of the table data, from the        *)
(* antecedent of the table lemma.                                            *)

let p256_cb_table_num cfg = rand(lhand(concl cfg.p256_cb_table));;

(* The stack frame, relative to stackpointer = the RSP of the main code      *)
(* minus fb: fb the accumulator (x,y,z); fb + 96 the selected entry (x,y);   *)
(* fb + 160 the fix-up sum; fb + 256 the scalar word (5 words); fb + 296     *)
(* res; fb + 304 the even mask; fb + 312 the fold mask. Terms are written    *)
(* with fb + k and instantiated by p256_cb_frame.                            *)

let p256_cb_frame fb =
  let rec inst tm =
    match tm with
      Comb(Comb(Const("+",_),Var("fb",_)),k) ->
        mk_small_numeral(fb + dest_small_numeral k)
    | Var("fb",_) -> mk_small_numeral fb
    | Comb(s,t) -> mk_comb(inst s,inst t)
    | Abs(v,b) -> mk_abs(v,inst b)
    | _ -> tm in
  inst;;

(* The routine calls, at the routine entry just after the call instruction:  *)
(* the doubling at blob offset 0, the mixed addition and the selection.     *)

let p256_cb_call_tacs cfg =
  let tmc' = SPECL [`pc:num`; `tables:num`] cfg.p256_cb_tmc
  and execth = cfg.p256_cb_exec and mc = cfg.p256_cb_routines in
  let prep th = CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
    (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory] th) in
  let pcr = mk_binop `(+):num->num->num` `pc:num`
                     (mk_small_numeral p256_cb_roff) in
  X86_SUBROUTINE_SIM_TAC (tmc',execth,p256_cb_roff,mc,prep cfg.p256_cb_jd)
   [`read RDI s`; `read RSI s`;
    `read(memory :> bytes(read RSI s,8 * 4)) s,
     read(memory :> bytes(word_add (read RSI s) (word 32),8 * 4)) s,
     read(memory :> bytes(word_add (read RSI s) (word 64),8 * 4)) s`;
    `read RDX s`; `read RCX s`; `read(memory :> bytes(read RCX s,8192)) s`;
    `read R8 s`; `read R9 s`;
    pcr; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`],
  X86_SUBROUTINE_SIM_TAC (tmc',execth,p256_cb_roff,mc,prep cfg.p256_cb_jm)
   [`read RDI s`; `read RSI s`;
    `read(memory :> bytes(read RSI s,8 * 4)) s,
     read(memory :> bytes(word_add (read RSI s) (word 32),8 * 4)) s,
     read(memory :> bytes(word_add (read RSI s) (word 64),8 * 4)) s`;
    `read RDX s`;
    `read(memory :> bytes(read RDX s,8 * 4)) s,
     read(memory :> bytes(word_add (read RDX s) (word 32),8 * 4)) s`;
    `read RCX s`; `read(memory :> bytes(read RCX s,4096)) s`;
    `read R8 s`; `read R9 s`;
    pcr; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`],
  X86_SUBROUTINE_SIM_TAC (tmc',execth,p256_cb_roff,mc,prep cfg.p256_cb_sel)
   [`read RDX s`; `read RCX s`; `read(memory :> bytes(read RCX s,8192)) s`;
    `read R8 s`; `read R9 s`;
    pcr; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

(* The table window of len bytes at offset off in memory, as a closed term.  *)

let p256_cb_window_th t off len =
  GEN `s:x86state`
   (REWRITE_RULE[WORD_ADD_0]
     (CONV_RULE NUM_REDUCE_CONV
       (SPECL [`s:x86state`; `word tables:int64`; t; mk_small_numeral off;
               mk_small_numeral len] P256_CB_WIN_READ)));;

let p256_cb_toff_ml m = if m = 8 then 0 else 8192 + 4096 * (7 - m);;

(* The reads of the frame. *)

let p256_cb_acc_rd fb = p256_cb_frame fb
 `read (memory :> bytes(word_add stackpointer (word fb),8 * 4)) s,
  read (memory :> bytes(word_add stackpointer (word(fb + 32)),8 * 4)) s,
  read (memory :> bytes(word_add stackpointer (word(fb + 64)),8 * 4)) s`;;

let p256_cb_tab_rd fb = p256_cb_frame fb
 `read (memory :> bytes(word_add stackpointer (word(fb + 96)),8 * 4)) s,
  read (memory :> bytes(word_add stackpointer (word(fb + 128)),8 * 4)) s`;;

let p256_cb_scalar_rd fb = p256_cb_frame fb
 `read (memory :> bytes(word_add stackpointer (word(fb + 256)),8 * 5)) s`;;

(* The common part of the states after the scalar preparation; the loop      *)
(* states also have the counter and the scalar word 2^jj * u.                *)

let p256_cb_common cfg =
  p256_cb_frame cfg.p256_cb_fb (subst [p256_cb_table_num cfg,`t:num`]
 `read (memory :> bytes(word tables,41024)) s = t /\
  read RSP s = word_add stackpointer (word fb) /\
  read R12 s = word tables /\
  read (memory :> bytes64 (word_add stackpointer (word(fb + 296)))) s = res /\
  read (memory :> bytes64 (word_add stackpointer (word(fb + 304)))) s =
  (if p256_hmb_even n then word 18446744073709551615 else word 0) /\
  read (memory :> bytes64 (word_add stackpointer (word(fb + 312)))) s =
  (if p256_hmb_fold n then word 18446744073709551615 else word 0)`);;

let p256_cb_scalar cfg jj =
  mk_eq(p256_cb_scalar_rd cfg.p256_cb_fb,
        mk_binop `( * ):num->num->num` (mk_binop `EXP` `2` jj) `u:num`);;

let p256_cb_rep cfg a =
  list_mk_comb(`represents_p256`,
   [mk_comb(`group_zpow p256_group G_256`,a); p256_cb_acc_rd cfg.p256_cb_fb]);;

let p256_cb_rep2 cfg a =
  list_mk_comb(`represents2_p256`,
   [mk_comb(`group_zpow p256_group G_256`,a); p256_cb_tab_rd cfg.p256_cb_fb]);;

(* The loop invariant at the loop head (pc + 0x7d2) and at the backedge      *)
(* (pc + 0xe30) of iteration j, which does round i = 2 - j.                  *)

let p256_cb_main_pq cfg =
  list_mk_abs([`j:num`; `s:x86state`],
   mk_conj(list_mk_conj(conjuncts(p256_cb_common cfg) @
                        [`read R13 s = word(3 - j)`;
                         p256_cb_scalar cfg `j + 1`;
                         p256_cb_rep cfg `p256_hmb_acc u (3 - j) 0`]),
           `read ZF s <=> j = 3`));;

(* ------------------------------------------------------------------------- *)
(* Tactics for one routine call. They take a context with the configuration  *)
(* and what P256_CB_DRIVER_TAC derives from it once: the digit theorems, the *)
(* selection theorem P256_CB_WIN_SEL and the call tactics.                   *)
(* ------------------------------------------------------------------------- *)

type p256_cb_context =
  {p256_cb_cfg : p256_cb_config;
   p256_cb_digits : thm list;
   p256_cb_winsel : thm;
   p256_cb_jdcall : int -> tactic;
   p256_cb_jmcall : int -> tactic;
   p256_cb_selcall : int -> tactic};;

let P256_CB_ABBREV_READS_TAC sv l =
  MAP_EVERY (fun (v,a) ->
    ABBREV_TAC(mk_eq(mk_var(v,`:num`),
      subst [mk_small_numeral a,`a:num`; sv,`s:x86state`]
       `read (memory :> bytes(word_add stackpointer (word a),8 * 4)) s`))) l;;

let p256_cb_acc_names fb p =
  map (fun (v,k) -> v^p,fb + k) ["x",0; "y",32; "z",64];;

let p256_cb_tab_names fb p = map (fun (v,k) -> v^p,fb + k) ["x",96; "y",128];;

(* The digit of block m: r8 and r9 become word(idx + 1) and the negation     *)
(* flag, for the scalar word 2 EXP jj * u (jj <= 3), digitized as h_k.       *)

let P256_CB_DIGIT_FIX_TAC ctx m jj =
  let th = INST (map (fun k -> mk_var("h_"^string_of_int k,`:int64`),
                               mk_var("h"^string_of_int k,`:int64`)) (0--4))
                (el m ctx.p256_cb_digits) in
  MP_TAC(SPECL [`u:num`; jj] th) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th]) THEN
                       RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 th])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUB_0]);;

let P256_CB_VAL_WORD_COND = prove
 (`!b. val(word(if b then 1 else 0):int64) = if b then 1 else 0`,
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[VAL_WORD_0; VAL_WORD_1]);;

let P256_CB_VAL_WORD_IDX = prove
 (`!u m i. val(word(p256_hmb_idx u m i + 1):int64) = p256_hmb_idx u m i + 1 /\
           p256_hmb_idx u m i + 1 <= 2 EXP (p256_hmb_teeth m - 1)`,
  REPEAT GEN_TAC THEN
  ASSUME_TAC(SPECL [`u:num`; `m:num`; `i:num`] P256_HMB_IDX_BOUND) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  SUBGOAL_THEN `2 EXP (p256_hmb_teeth m - 1) <= 128` ASSUME_TAC THENL
   [REWRITE_TAC[p256_hmb_teeth] THEN COND_CASES_TAC THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* The bound val bf <= nb needed by the routine call.                        *)

let P256_CB_IDX_BOUND_TAC m it nb =
  let th = SPECL [`u:num`; mk_small_numeral m; it] P256_CB_VAL_WORD_IDX in
  let th1,th2 = CONJ_PAIR th in
  let gl = mk_binop `(<=):num->num->bool` (lhs(concl th1))
                    (mk_small_numeral nb) in
  SUBGOAL_THEN gl ASSUME_TAC THENL
   [REWRITE_TAC[th1] THEN MP_TAC th2 THEN
    REWRITE_TAC[p256_hmb_teeth; ARITH_EQ] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC;
    ALL_TAC];;

(* The selected entry represents the comb value of block m in round it.      *)

let P256_CB_SEL_REP_TAC ctx m it sv (xv,yv) =
  let mt = mk_small_numeral m in
  let decth = CONJ (SPECL [`u:num`; mt; it] P256_HMB_IDX_BOUND)
                   (SPECL [`u:num`; mt; it] P256_HMB_COMB_ENTRY) in
  let valth = CONJUNCT1(SPECL [`u:num`; mt; it] P256_CB_VAL_WORD_IDX) in
  let gl = subst [mt,`m:num`; it,`i:num`; xv,`xv:num`; yv,`yv:num`]
   `represents2_p256
     (group_zpow p256_group G_256 (p256_hmb_comb u m i)) (xv,yv)` in
  SUBGOAL_THEN gl ASSUME_TAC THENL
   [STRIP_ASSUME_TAC decth THEN
    ASM_REWRITE_TAC[valth; P256_CB_VAL_WORD_COND] THEN
    MATCH_MP_TAC(SPECL [sv; `word tables:int64`] ctx.p256_cb_winsel) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[p256_cb_toff; p256_hmb_teeth; ARITH_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV;
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = mk_pair(xv,yv)))];;

(* The accumulator after a mixed addition, from the routine's implication:   *)
(* an addition of block m < 8 in round it, or the addition of the top block  *)
(* after the doubling in round it.                                           *)

let P256_CB_ADD_REP_TAC it m tl =
  let xa,ya,za,xt,yt,xb,yb,zb = tl in
  let t1 = mk_pair(xa,mk_pair(ya,za)) and t2 = mk_pair(xt,yt)
  and t3 = mk_pair(xb,mk_pair(yb,zb)) in
  let gl = list_mk_comb(`represents_p256`,
             [mk_comb(`group_zpow p256_group G_256`,
                list_mk_comb(`p256_hmb_acc`,[`u:num`; it; mk_small_numeral m]));
              t3]) in
  let th =
    if m = 8 then
      SPECL [`u:num`; it; t1; t2; t3] P256_CB_ADD_TOP
    else
      CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
       (SPECL [`u:num`; it; mk_small_numeral m; t1; t2; t3] P256_CB_ADD_STEP) in
  (if m = 8 then
     SUBGOAL_THEN (mk_eq(mk_binop `(+):num->num->num` it `1`,`3 - j`))
       ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]
   else ALL_TAC) THEN
  SUBGOAL_THEN gl ASSUME_TAC THENL
   [MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_ARITH_TAC ORELSE
     (ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC));
    ALL_TAC];;

(* Accumulating steps that never accumulate RSP, R12 or R13.                 *)

let P256_CB_MAIN_ACCSTEPS_TAC execth anums snums =
  MAP_EVERY (fun n ->
    let s = "s"^string_of_int n in
    X86_SINGLE_STEP_TAC execth s THEN
    (if mem n anums then
       TRY(ACCUMULATEX_ARITH_TAC [`RSP`; `R12`; `R13`] s THEN CLARIFY_TAC)
     else ALL_TAC)) snums;;

(* ------------------------------------------------------------------------- *)
(* Before the comb: k = n MOD n_256 into the registers r8, ..., r11 by one   *)
(* conditional subtraction, then the fold (kf and the fold mask), then the   *)
(* even mask, the scalar word u and the table pointer.                       *)
(* ------------------------------------------------------------------------- *)

let p256_cb_regs_wl = `[read R8 s; read R9 s; read R10 s; read R11 s]`;;

let p256_cb_init_a cfg = mk_abs(`s:x86state`, list_mk_conj
 (map (p256_cb_frame cfg.p256_cb_fb o subst [p256_cb_table_num cfg,`t:num`])
   [`read (memory :> bytes(word tables,41024)) s = t`;
    `read RSP s = word_add stackpointer (word fb)`;
    `read (memory :> bytes64 (word_add stackpointer (word(fb + 296)))) s =
     res`] @
  [mk_eq(mk_comb(`bignum_of_wordlist`,p256_cb_regs_wl),`n MOD n_256`)]));;

let p256_cb_init_b cfg = mk_abs(`s:x86state`, list_mk_conj
 (map (p256_cb_frame cfg.p256_cb_fb o subst [p256_cb_table_num cfg,`t:num`])
   [`read (memory :> bytes(word tables,41024)) s = t`;
    `read RSP s = word_add stackpointer (word fb)`;
    `read (memory :> bytes64 (word_add stackpointer (word(fb + 296)))) s =
     res`;
    `read (memory :> bytes64 (word_add stackpointer (word(fb + 312)))) s =
     (if p256_hmb_fold n then word 18446744073709551615 else word 0)`] @
  [mk_eq(mk_comb(`bignum_of_wordlist`,p256_cb_regs_wl),`p256_hmb_kf n`)]));;

let P256_CB_ABBREV_REGS_TAC p =
  MAP_EVERY (fun (k,r) ->
    ABBREV_TAC(mk_eq(mk_var(p^string_of_int k,`:int64`),
      list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                   [r;`s0:x86state`]))))
   [0,`R8`; 1,`R9`; 2,`R10`; 3,`R11`];;

(* The reduction: one conditional subtraction of n_256. *)

let P256_CB_INIT_A_TAC ctx =
  let execth = ctx.p256_cb_cfg.p256_cb_exec in
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (scalar,8 * 4)) s0` THEN
  P256_CB_MAIN_ACCSTEPS_TAC execth [11;13;14;16] (1--20) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `carry_s16 <=> n < n_256` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[n_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o rand o snd) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `n < 2 EXP (64 * 4)` THEN REWRITE_TAC[n_256] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COND_SWAP] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM NOT_LT] THEN
  EXPAND_TAC "n" THEN
  REWRITE_TAC[n_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;;

(* The fold: kf = if k > (n_256 - 1) / 2 then n_256 - k else k into the      *)
(* registers, and the fold mask.                                             *)

let P256_CB_INIT_B_TAC ctx =
  let execth = ctx.p256_cb_cfg.p256_cb_exec in
  ENSURES_INIT_TAC "s0" THEN P256_CB_ABBREV_REGS_TAC "k_" THEN
  P256_CB_MAIN_ACCSTEPS_TAC execth [2;4;6;8;12;14;16;18] (1--23) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_NEG_EQ_0; WORD_BITVAL_EQ_0] THEN
  SUBGOAL_THEN `carry_s8 <=> p256_hmb_fold n` SUBST_ALL_TAC THENL
   [REWRITE_TAC[p256_hmb_fold] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `n MOD n_256`)) THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
    REWRITE_TAC[CONJUNCT1 P256_HMB_N256_HALF] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [BOOL_CASES_TAC `p256_hmb_fold n` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[p256_hmb_kf] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `n MOD n_256`)) THEN
  SUBGOAL_THEN `bignum_of_wordlist [k_0; k_1; k_2; k_3] < n_256`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MOD_LT_EQ; n_256] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~carry_s18` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `carry_s18 <=> n_256 < bignum_of_wordlist [k_0; k_1; k_2; k_3]`
     SUBST1_TAC THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `256` THEN
      REWRITE_TAC[n_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE; ASSUME
   `bignum_of_wordlist [k_0; k_1; k_2; k_3] < n_256`] THEN
  REWRITE_TAC[n_256; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;;

(* The even mask, the scalar word u = kf DIV 2 + 2^255 and the table        *)
(* pointer.                                                                  *)

let P256_CB_INIT_C_TAC ctx =
  let execth = ctx.p256_cb_cfg.p256_cb_exec in
  ENSURES_INIT_TAC "s0" THEN P256_CB_ABBREV_REGS_TAC "f_" THEN
  X86_STEPS_TAC execth (1--17) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     lhand(concl th) = `read R12 s17`)) THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[p256_hmb_even] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `p256_hmb_kf n`)) THEN
    REWRITE_TAC[P256_CB_EVEN_WORD] THEN
    REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; BIT_WORD_NOT; DIMINDEX_32;
                DIMINDEX_64; ARITH] THEN
    BOOL_CASES_TAC `bit 0 (f_0:int64)` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[EXP; MULT_CLAUSES] THEN
  MP_TAC(SPECL [`f_0:int64`; `f_1:int64`; `f_2:int64`; `f_3:int64`]
    P256_CB_SHIFT1) THEN
  ASM_REWRITE_TAC[P256_HMB_KF_LT] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `p256_hmb_u n`)) THEN
  REWRITE_TAC[p256_hmb_u];;

let P256_CB_INIT_TAC ctx =
  let cfg = ctx.p256_cb_cfg in
  ENSURES_SEQUENCE_TAC `pc + 0x6f` (p256_cb_init_a cfg) THEN CONJ_TAC THENL
   [P256_CB_INIT_A_TAC ctx; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0xf2` (p256_cb_init_b cfg) THEN CONJ_TAC THENL
   [P256_CB_INIT_B_TAC ctx; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x157`
   (mk_abs(`s:x86state`,
     list_mk_conj(conjuncts(p256_cb_common cfg) @
                  [p256_cb_scalar cfg `0`]))) THEN
  CONJ_TAC THENL [P256_CB_INIT_C_TAC ctx; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The routine calls of the comb, each from the return of the previous call  *)
(* (or the end of the scalar preparation) to its own return: the digit of    *)
(* the block whose entry the routine selects, the arguments, the call.       *)
(* ------------------------------------------------------------------------- *)

(* The states at the returns. rnd is the round (3, or 3 - (j + 1) in loop    *)
(* iteration j), jj the exponent of the scalar word (0 in round 3, j + 1 in  *)
(* iteration j); acc the accumulator scalar, sel the block of the selected   *)
(* entry (if any).                                                           *)

let p256_cb_mid cfg loop jj acc sel rnd =
  let tabrep =
    match sel with
      Some m -> [p256_cb_rep2 cfg (list_mk_comb(`p256_hmb_comb`,
                     [`u:num`; mk_small_numeral m; rnd]))]
    | None -> [] in
  mk_abs(`s:x86state`,
    list_mk_conj(conjuncts(p256_cb_common cfg) @
                 (if loop then [`read R13 s = word(3 - j)`] else []) @
                 [p256_cb_scalar cfg jj; p256_cb_rep cfg acc] @ tabrep));;

(* The first selection: the entry of block 8 in round 3 into the             *)
(* accumulator, which represents it as an affine point.                      *)

let p256_cb_sel1_state cfg =
  let fb = cfg.p256_cb_fb in
  mk_abs(`s:x86state`,
    list_mk_conj(conjuncts(p256_cb_common cfg) @
                 [p256_cb_scalar cfg `0`;
                  list_mk_comb(`represents2_p256`,
                   [`group_zpow p256_group G_256 (p256_hmb_comb u 8 3)`;
                    p256_cb_frame fb
                     `read (memory :> bytes(word_add stackpointer (word fb),
                                            8 * 4)) s,
                      read (memory :> bytes(word_add stackpointer
                                             (word(fb + 32)),8 * 4)) s`])]));;

let P256_CB_FINISH_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

let P256_CB_SEL1_TAC ctx =
  let cfg = ctx.p256_cb_cfg in
  let fb = cfg.p256_cb_fb in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (subst [`s0:x86state`,`s:x86state`]
    (p256_cb_scalar_rd fb)) THEN
  X86_STEPS_TAC cfg.p256_cb_exec (1--51) THEN
  P256_CB_DIGIT_FIX_TAC ctx 8 `0` THEN
  REWRITE_TAC[SUB_0] THEN RULE_ASSUM_TAC(REWRITE_RULE[SUB_0]) THEN
  P256_CB_IDX_BOUND_TAC 8 `3` 128 THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (p256_cb_window_th (p256_cb_table_num cfg) 0 8192)) THEN
  ctx.p256_cb_selcall 52 THEN
  P256_CB_ABBREV_READS_TAC `s52:x86state` ["xu",fb; "yu",fb + 32] THEN
  P256_CB_SEL_REP_TAC ctx 8 `3` `s52:x86state` (`xu:num`,`yu:num`) THEN
  P256_CB_FINISH_TAC;;

(* The second selection: z = the Montgomery form of 1 makes the accumulator  *)
(* the Jacobian form of the first entry, then the entry of block 7 in round  *)
(* 3 is selected (by the 128-entry selection, its window covering blocks 7  *)
(* and 6).                                                                   *)

let P256_CB_SEL2_TAC ctx =
  let cfg = ctx.p256_cb_cfg in
  let fb = cfg.p256_cb_fb in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (subst [`s0:x86state`,`s:x86state`]
    (p256_cb_scalar_rd fb)) THEN
  P256_CB_ABBREV_READS_TAC `s0:x86state` ["xa",fb; "ya",fb + 32] THEN
  X86_STEPS_TAC cfg.p256_cb_exec (1--52) THEN
  P256_CB_DIGIT_FIX_TAC ctx 7 `0` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUB_0]) THEN
  P256_CB_IDX_BOUND_TAC 7 `3` 128 THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (p256_cb_window_th (p256_cb_table_num cfg) 8192 8192)) THEN
  ctx.p256_cb_selcall 53 THEN
  P256_CB_ABBREV_READS_TAC `s53:x86state`
   (p256_cb_tab_names fb "u") THEN
  P256_CB_SEL_REP_TAC ctx 7 `3` `s53:x86state` (`xu:num`,`yu:num`) THEN
  SUBGOAL_THEN
   (p256_cb_frame fb
     `read (memory :> bytes(word_add stackpointer (word(fb + 64)),8 * 4))
           s53 = p256_cb_mont1`)
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; p256_cb_mont1] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP P256_CB_FIRST_STEP o check (fun th ->
    can (term_match [] `represents2_p256 (group_zpow p256_group G_256
                         (p256_hmb_comb u 8 3)) (x,y)`) (concl th))) THEN
  DISCH_TAC THEN
  P256_CB_FINISH_TAC;;

(* A mixed addition of the entry of block madd in round rnd, selecting the   *)
(* entry of block msel (or nothing, then with k = 6 steps before the call),  *)
(* with k steps before the call; jj the exponent of the scalar word.         *)

let P256_CB_JM_TAC ctx msel madd rnd jj k =
  let cfg = ctx.p256_cb_cfg in
  let fb = cfg.p256_cb_fb in
  let tl = (`xa:num`,`ya:num`,`za:num`,`xt:num`,`yt:num`,
            `xb:num`,`yb:num`,`zb:num`) in
  let sk = mk_var("s"^string_of_int(k+2),`:x86state`) in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (subst [`s0:x86state`,`s:x86state`]
    (p256_cb_scalar_rd fb)) THEN
  P256_CB_ABBREV_READS_TAC `s0:x86state`
   (p256_cb_acc_names fb "a" @ p256_cb_tab_names fb "t") THEN
  X86_STEPS_TAC cfg.p256_cb_exec (1--(k+1)) THEN
  (match msel with
     Some m ->
       P256_CB_DIGIT_FIX_TAC ctx m jj THEN
       P256_CB_IDX_BOUND_TAC m rnd 64 THEN
       FIRST_ASSUM(ASSUME_TAC o MATCH_MP
         (p256_cb_window_th (p256_cb_table_num cfg) (p256_cb_toff_ml m) 4096))
   | None ->
       FIRST_ASSUM(ASSUME_TAC o MATCH_MP
         (p256_cb_window_th (p256_cb_table_num cfg) 0 4096))) THEN
  ctx.p256_cb_jmcall (k+2) THEN
  P256_CB_ABBREV_READS_TAC sk
   (p256_cb_acc_names fb "b" @
    (match msel with Some _ -> p256_cb_tab_names fb "u" | None -> [])) THEN
  (match msel with
     Some m -> P256_CB_SEL_REP_TAC ctx m rnd sk (`xu:num`,`yu:num`)
   | None -> ALL_TAC) THEN
  P256_CB_ADD_REP_TAC rnd madd tl THEN
  P256_CB_FINISH_TAC;;

(* The doubling, selecting the entry of block 8 in round rnd. *)

let P256_CB_JD_TAC ctx rnd jj =
  let cfg = ctx.p256_cb_cfg in
  let fb = cfg.p256_cb_fb in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (subst [`s0:x86state`,`s:x86state`]
    (p256_cb_scalar_rd fb)) THEN
  P256_CB_ABBREV_READS_TAC `s0:x86state` (p256_cb_acc_names fb "a") THEN
  X86_STEPS_TAC cfg.p256_cb_exec (1--53) THEN
  P256_CB_DIGIT_FIX_TAC ctx 8 jj THEN P256_CB_IDX_BOUND_TAC 8 rnd 128 THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (p256_cb_window_th (p256_cb_table_num cfg) 0 8192)) THEN
  ctx.p256_cb_jdcall 54 THEN
  P256_CB_ABBREV_READS_TAC `s54:x86state`
   (p256_cb_acc_names fb "b" @ p256_cb_tab_names fb "u") THEN
  P256_CB_SEL_REP_TAC ctx 8 rnd `s54:x86state` (`xu:num`,`yu:num`) THEN
  SUBGOAL_THEN
   `represents_p256
     (group_zpow p256_group G_256 (&2 * p256_hmb_acc u (3 - j) 0))
     (xb,yb,zb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P256_CB_DOUBLE_STEP THEN
    EXISTS_TAC `(xa,ya,za):num#num#num` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  P256_CB_FINISH_TAC;;

(* The doubling of the scalar word (16 steps, the add/adc at 2, 5, ..., 14). *)

let P256_CB_SHIFT_BOUND = prove
 (`!j u. j <= 3 /\ u < 2 EXP 255 + 2 EXP 254
         ==> 2 * (2 EXP j * u) < 2 EXP 320`,
  REPEAT STRIP_TAC THEN TRANS_TAC LET_TRANS `2 * (2 EXP 3 * u)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL; LE_MULT_RCANCEL; LE_EXP] THEN ASM_ARITH_TAC;
    UNDISCH_TAC `u < 2 EXP 255 + 2 EXP 254` THEN ARITH_TAC]);;

let P256_CB_SHIFT_MATH_TAC jj =
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (mk_eq(mk_binop `( * ):num->num->num`
            (mk_binop `EXP` `2` (mk_binop `(+):num->num->num` jj `1`)) `u:num`,
          `2 * bignum_of_wordlist [h_0; h_1; h_2; h_3; h_4]`))
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`320`; `&0:real`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_POS];
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN
    MP_TAC(ISPEC `[sum_s2; sum_s5; sum_s8; sum_s11; sum_s14]:int64 list`
      BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[REAL_POS];
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC P256_CB_SHIFT_BOUND THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REAL_INTEGER_TAC;
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];;

(* The end of round 3: the scalar word doubled, the counter set. *)

let P256_CB_SHIFT0_TAC ctx =
  let cfg = ctx.p256_cb_cfg in
  let fb = cfg.p256_cb_fb in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (subst [`s0:x86state`,`s:x86state`]
    (p256_cb_scalar_rd fb)) THEN
  P256_CB_ABBREV_READS_TAC `s0:x86state` (p256_cb_acc_names fb "a") THEN
  P256_CB_MAIN_ACCSTEPS_TAC cfg.p256_cb_exec [2;5;8;11;14] (1--16) THEN
  ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[SUB_0] THEN ASM_REWRITE_TAC[] THEN
  P256_CB_SHIFT_MATH_TAC `0`;;

(* The end of a loop iteration: the scalar word doubled, the counter and    *)
(* its zero flag.                                                            *)

let P256_CB_SHIFT_TAC ctx =
  let cfg = ctx.p256_cb_cfg in
  let fb = cfg.p256_cb_fb in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (subst [`s0:x86state`,`s:x86state`]
    (p256_cb_scalar_rd fb)) THEN
  P256_CB_ABBREV_READS_TAC `s0:x86state` (p256_cb_acc_names fb "a") THEN
  P256_CB_MAIN_ACCSTEPS_TAC cfg.p256_cb_exec [2;5;8;11;14] (1--16) THEN
  SUBGOAL_THEN `word_sub (word (3 - j)) (word 1):int64 = word (3 - (j + 1))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[ARITH_RULE `3 - (j + 1) = (3 - j) - 1`] THEN
    MATCH_MP_TAC WORD_SUB2 THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [P256_CB_SHIFT_MATH_TAC `j + 1`;
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `3 - (j + 1) < 2 EXP 64`
     (fun th -> SIMP_TAC[MOD_LT; th]) THENL
     [CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ASM_ARITH_TAC]];;

(* ------------------------------------------------------------------------- *)
(* After the loop: -G, the fix-up call, the select by the parity, the        *)
(* negation by the fold and the output.                                      *)
(* ------------------------------------------------------------------------- *)

let P256_CB_WORD_AND_ONES = prove
 (`!x:int64. word_and x (word 18446744073709551615) = x`,
  CONV_TAC WORD_BLAST);;

(* The final mathematics, the selected point having prefix sp (c or a): the  *)
(* y of the output is p_256 - y if y <> 0 and folded, by the subtraction at *)
(* steps 79-82.                                                              *)

let P256_CB_TAIL_MATH_TAC sp =
  let yv = mk_var("y"^sp,`:num`) in
  let ywl = mk_list(map (fun k -> mk_var("y"^sp^"_"^string_of_int k,`:int64`))
                        (0--3),`:int64`) in
  REWRITE_TAC[bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `u:num`; `(xc,yc,zc):num#num#num`;
                `(xa,ya,za):num#num#num`] P256_CB_SELECT_KF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP P256_CB_FINAL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN
  REWRITE_TAC[WORD_AND_0; P256_CB_WORD_AND_ONES; VAL_WORD_0; VAL_EQ_0;
              WORD_NEG_EQ_0; WORD_BITVAL_EQ_0; COND_SWAP] THEN
  REWRITE_TAC[WORD_OR_EQ_0; GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC ywl BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL] THEN DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  ASM_CASES_TAC (mk_eq(yv,`0`)) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool` yv `p_256`) ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `represents_p256 P (x:num,y:num,z:num)`)
          (concl th) &&
      free_in yv (concl th))) THEN
    SIMP_TAC[represents_p256];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CONG_IMP_EQ THEN
  EXISTS_TAC `2 EXP 256` THEN
  CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC (mk_binop `(<):num->num->bool` yv `p_256`) THEN
    REWRITE_TAC[p_256] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[num_congruent; GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
  REWRITE_TAC[REAL_INT_CONGRUENCE] THEN
  REWRITE_TAC[GSYM REAL_OF_INT_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_POW_EQ_0] THEN
  REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = yv &&
    lhs(concl th) = mk_comb(`bignum_of_wordlist`,ywl))) THEN
  REWRITE_TAC[bignum_of_wordlist; p_256; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;;

let P256_CB_EXIT_TAC ctx =
  let cfg = ctx.p256_cb_cfg in
  let fb = cfg.p256_cb_fb in
  let execth = cfg.p256_cb_exec in
  REWRITE_TAC[ARITH_RULE `3 - 3 = 0`] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o MATCH_MP cfg.p256_cb_table) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN DISCH_TAC THEN
  BIGNUM_LDIGITIZE_TAC "gx_"
   `read (memory :> bytes(word_add (word tables) (word 40960),8 * 4)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gy_"
   `read (memory :> bytes(word_add (word tables) (word 40992),8 * 4)) s0` THEN
  P256_CB_ABBREV_READS_TAC `s0:x86state` (p256_cb_acc_names fb "a") THEN

  (*** Copy -G to the entry, then add it into the fix-up sum ***)

  X86_STEPS_TAC execth (1--24) THEN
  SUBGOAL_THEN (p256_cb_frame fb
   `read (memory :> bytes(word_add stackpointer (word(fb + 96)),8 * 4)) s24 =
    bignum_of_wordlist [gx_0; gx_1; gx_2; gx_3] /\
    read (memory :> bytes(word_add stackpointer (word(fb + 128)),8 * 4)) s24 =
    bignum_of_wordlist [gy_0; gy_1; gy_2; gy_3]`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (p256_cb_window_th (p256_cb_table_num cfg) 0 4096)) THEN
  ctx.p256_cb_jmcall 25 THEN
  P256_CB_ABBREV_READS_TAC `s25:x86state`
   (p256_cb_acc_names (fb + 160) "c") THEN
  SUBGOAL_THEN
   `represents_p256 (group_zpow p256_group G_256 (p256_hmb_acc u 0 0))
     (xa,ya,za)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (free_in `p256_hmb_acc u 0 0` o concl)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `represents_p256
     (group_zpow p256_group G_256 (p256_hmb_acc u 0 0 + -- &1)) (xc,yc,zc)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P256_CB_FIXUP_STEP THEN
    MAP_EVERY EXISTS_TAC
     [`(xa,ya,za):num#num#num`;
      `(bignum_of_wordlist [gx_0; gx_1; gx_2; gx_3],
        bignum_of_wordlist [gy_0; gy_1; gy_2; gy_3]):num#num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (p,a) ->
    BIGNUM_LDIGITIZE_TAC p
     (subst [mk_small_numeral a,`a:num`]
       `read (memory :> bytes(word_add stackpointer (word a),8 * 4)) s25`))
   (p256_cb_acc_names fb "a_" @ p256_cb_acc_names (fb + 160) "c_") THEN

  (*** The select by the parity, the negation by the fold, the output ***)

  FIRST_X_ASSUM(MP_TAC o check (free_in `p256_hmb_even n` o concl)) THEN
  COND_CASES_TAC THEN DISCH_TAC THEN
  X86_STEPS_TAC execth (26--63) THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `p256_hmb_fold n` o concl)) THEN
  COND_CASES_TAC THEN DISCH_TAC THEN
  P256_CB_MAIN_ACCSTEPS_TAC execth [79;80;81;82] (64--108) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    P256_CB_TAIL_MATH_TAC
     (if exists (fun (_,th) -> concl th = `p256_hmb_even n`) asl then "c"
      else "a"));;

(* ------------------------------------------------------------------------- *)
(* The correctness of the main code from pc + 0x11 to pc + 0x107e.           *)
(* ------------------------------------------------------------------------- *)

(* The loop body: the doubling and the nine mixed additions of round         *)
(* 3 - (j + 1), then the doubling of the scalar word and the counter.        *)

let p256_cb_body_ret =
  [0x882; 0x928; 0x9ce; 0xa74; 0xb1a; 0xbc0; 0xc66; 0xd0c; 0xdb2; 0xdcd];;

let P256_CB_BODY_TAC ctx =
  let cfg = ctx.p256_cb_cfg in
  let rnd = `3 - (j + 1)` and jj = `j + 1` in
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC
   (mk_binop `(+):num->num->num` `pc:num`
      (mk_small_numeral(hd p256_cb_body_ret)))
   (p256_cb_mid cfg true jj `&2 * p256_hmb_acc u (3 - j) 0` (Some 8) rnd) THEN
  CONJ_TAC THENL [P256_CB_JD_TAC ctx rnd jj; ALL_TAC] THEN
  MAP_EVERY (fun c ->
    let m = 8 - c in
    let acc = list_mk_comb(`p256_hmb_acc`,[`u:num`; rnd; mk_small_numeral m]) in
    ENSURES_SEQUENCE_TAC
     (mk_binop `(+):num->num->num` `pc:num`
        (mk_small_numeral(el (c+1) p256_cb_body_ret)))
     (p256_cb_mid cfg true jj acc (if m > 0 then Some (m-1) else None) rnd) THEN
    CONJ_TAC THENL
     [P256_CB_JM_TAC ctx (if m > 0 then Some (m-1) else None) m rnd jj
        (if m > 0 then 47 else 6);
      ALL_TAC])
   (0--8) THEN
  P256_CB_SHIFT_TAC ctx;;

(* The back edge of the loop. *)

let P256_CB_BACKEDGE_TAC ctx =
  let cfg = ctx.p256_cb_cfg in
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN
  P256_CB_ABBREV_READS_TAC `s0:x86state`
   (p256_cb_acc_names cfg.p256_cb_fb "a") THEN
  X86_STEPS_TAC cfg.p256_cb_exec (1--1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* Round 3, before the loop: the two selections and eight mixed additions,   *)
(* then the doubling of the scalar word and the counter.                     *)

let P256_CB_ROUND3_TAC ctx =
  let cfg = ctx.p256_cb_cfg in
  ENSURES_SEQUENCE_TAC `pc + 0x1fe` (p256_cb_sel1_state cfg) THEN
  CONJ_TAC THENL [P256_CB_SEL1_TAC ctx; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x2c7`
   (p256_cb_mid cfg false `0` `p256_hmb_acc u 3 8` (Some 7) `3`) THEN
  CONJ_TAC THENL [P256_CB_SEL2_TAC ctx; ALL_TAC] THEN
  MAP_EVERY (fun (m,r) ->
    ENSURES_SEQUENCE_TAC
     (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral r))
     (p256_cb_mid cfg false `0`
       (list_mk_comb(`p256_hmb_acc`,[`u:num`; `3`; mk_small_numeral m]))
       (if m > 0 then Some (m-1) else None) `3`) THEN
    CONJ_TAC THENL
     [P256_CB_JM_TAC ctx (if m > 0 then Some (m-1) else None) m `3` `0`
        (if m > 0 then 47 else 6);
      ALL_TAC])
   [7,0x36d; 6,0x413; 5,0x4b9; 4,0x55f; 3,0x605; 2,0x6ab; 1,0x751; 0,0x76c] THEN
  P256_CB_SHIFT0_TAC ctx;;

let P256_CB_OPEN_TAC cfg =
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; cfg.p256_cb_bytes_loaded] THEN
  BIGNUM_TERMRANGE_TAC `4` `n:num` THEN
  ABBREV_TAC `u = p256_hmb_u n` THEN
  SUBGOAL_THEN `2 EXP 255 <= u /\ u < 2 EXP 255 + 2 EXP 254`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[P256_HMB_U_BOUNDS]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP`;;

let P256_CB_CONTEXT cfg =
  let jd,jm,sel = p256_cb_call_tacs cfg in
  {p256_cb_cfg = cfg;
   p256_cb_digits = P256_CB_DIGIT_THMS cfg.p256_cb_tmc cfg.p256_cb_exec 256
                      (0x229,140,43) (0x157,155,48);
   p256_cb_winsel = P256_CB_WIN_SEL cfg.p256_cb_table;
   p256_cb_jdcall = jd; p256_cb_jmcall = jm; p256_cb_selcall = sel};;

let P256_CB_DRIVER_TAC cfg =
  let ctx = P256_CB_CONTEXT cfg in
  P256_CB_OPEN_TAC cfg THEN
  P256_CB_INIT_TAC ctx THEN
  ENSURES_SEQUENCE_TAC `pc + 0x7d2`
   (mk_abs(`s:x86state`,
      list_mk_conj(conjuncts(p256_cb_common cfg) @
                   [`read R13 s = word(3 - 0)`;
                    p256_cb_scalar cfg `0 + 1`;
                    p256_cb_rep cfg `p256_hmb_acc u (3 - 0) 0`]))) THEN
  CONJ_TAC THENL [P256_CB_ROUND3_TAC ctx; ALL_TAC] THEN
  ENSURES_WHILE_PUP_TAC `3` `pc + 0x7d2` `pc + 0xe30`
   (p256_cb_main_pq cfg) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    P256_CB_BODY_TAC ctx; P256_CB_BACKEDGE_TAC ctx; P256_CB_EXIT_TAC ctx];;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety of the three local routines. Each routine *)
(* is simulated instruction by instruction from its entry to its return,     *)
(* the calls of the local field operations being simulated with their        *)
(* safety theorems. No address and no branch depends on bf or neg: the scan  *)
(* loads every table entry and bf only enters the masks.                     *)
(* ------------------------------------------------------------------------- *)

(* The safety of a local copy of a field operation (trimmed code tmc,        *)
(* NOIBT subroutine safety theorem noibtth, safety theorem safeth,           *)
(* callee-saved registers regs, stack use stk), sharpened as the correctness *)
(* theorems used for the calls.                                              *)

let P256_CB_LOCAL_SAFE (tmc,noibtth,safeth,regs,stk) =
  X86_SIMD_SHARPEN_RULE noibtth
   (X86_PROMOTE_RETURN_STACK_TAC tmc safeth regs stk THEN
    DISCHARGE_SAFETY_PROPERTY_TAC);;

(* The variables allowed in the event traces passed to the callees.          *)

let p256_cb_safe_allowed =
  [`p3:int64`; `p1:int64`; `p2:int64`; `out:int64`; `win:int64`;
   `pc:num`; `stackpointer:int64`; `returnaddress:int64`];;

(* Simulate a call of the local routine at blob offset off at step n, with   *)
(* the callee safety theorem in the assumption assump_name.                  *)

let P256_CB_SAFE_CALL_TAC mc exec off subtmc args assump_name n =
  REMOVE_THEN assump_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (mc,exec,off,subtmc,safety_th)
      ([`e:(uarch_event)list`] @ args @
       [mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral off);
        `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]) n
    THENL [EXISTS_E2_TAC(ref p256_cb_safe_allowed);
           LABEL_TAC assump_name safety_th]);;

(* Step from the current state until RIP = stop, simulating a call with the  *)
(* tactic paired with the callee entry address whenever RIP reaches it.      *)

let P256_CB_SAFE_RUN_TAC exec calls stop =
  let ripof (asl,w) =
    let th = snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl) in
    rand(concl th) in
  let rec loop (asl,w) =
    let r = ripof (asl,w) in
    if r = stop then ALL_TAC (asl,w) else
    let n = p256_cb_state_num (asl,w) in
    let tac = match List.filter (fun (r',_) -> r' = r) calls with
        (_,t)::_ -> t (n+1)
      | [] -> X86_STEPS_TAC exec [n+1] in
    (tac THEN loop) (asl,w) in
  loop;;

(* The whole proof for a routine of the blob (mc,exec) with a frame of the   *)
(* given size below the return address, calling the local multiplication     *)
(* and squaring, each given as (offset, trimmed code, safety theorem from    *)
(* P256_CB_LOCAL_SAFE), with the ghost tactic pretac (the YMM registers of   *)
(* the SSE2 routines). The f_events of the statement takes the entry stack   *)
(* pointer; it is expressed through f_ev_body of the frame bottom, which is  *)
(* the stack pointer variable after WORD_FORALL_OFFSET_TAC.                  *)

let P256_CB_SAFE_ROUTINE_TAC (mc,exec) (muloff,multmc,multh)
                             (sqroff,sqrtmc,sqrth) pretac frame =
  let entry off =
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)) in
  let calls =
   [entry muloff,
    P256_CB_SAFE_CALL_TAC mc exec muloff multmc
      [`read RDI s`; `read RSI s`; `read RDX s`] "H_MUL_SAFE";
    entry sqroff,
    P256_CB_SAFE_CALL_TAC mc exec sqroff sqrtmc
      [`read RDI s`; `read RSI s`] "H_SQR_SAFE"]
  and callees = [multh,"H_MUL_SAFE"; sqrth,"H_SQR_SAFE"] in
  MAP_EVERY (fun (th,nm) -> ASSUME_CALLEE_SAFETY_TAILED_TAC th nm) callees THEN
  CONCRETIZE_F_EVENTS_TAC
   (subst [mk_small_numeral frame,`n:num`]
     `\(p3:int64) (p1:int64) (p2:int64) (win:int64) (pc:num)
       (stackpointer:int64) (returnaddress:int64).
        f_ev_body p3 p1 p2 win pc (word_sub stackpointer (word n))
          returnaddress :(uarch_event)list`) THEN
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
   [`RBX`; `RBP`; `R12`; `R13`; `R14`; `R15`] THEN
  pretac THEN
  ENSURES_INIT_TAC "s0" THEN
  P256_CB_SAFE_RUN_TAC exec calls `returnaddress:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* The selection routine: no frame, no calls. *)

let P256_CB_SAFE_SELECT_TAC (mc,exec) pretac =
  CONCRETIZE_F_EVENTS_TAC
   `\(out:int64) (win:int64) (pc:num) (stackpointer:int64)
     (returnaddress:int64).
      f_ev_sel out win pc stackpointer returnaddress :(uarch_event)list` THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  pretac THEN
  ENSURES_INIT_TAC "s0" THEN
  P256_CB_SAFE_RUN_TAC exec [] `returnaddress:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* The statements, with the same frames as the correctness theorems.         *)

let p256_cb_jdouble_safe_goal mc off frame =
  let num n = mk_small_numeral n in
  p256_cb_pc0 (subst [mc,`mc:byte list`; num off,`off:num`;
                      num frame,`frame:num`; num (frame + 8),`frame8:num`]
 `exists f_events.
    forall e p3 p1 out win bf neg pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word frame),frame8))
         [(word pc,LENGTH (mc:byte list)); (p1,96); (out,64); (p3,96);
          (win,8192)] /\
     ALL (nonoverlapping (p3,96))
         [(word pc,LENGTH (mc:byte list)); (out,64); (win,8192)] /\
     ALL (nonoverlapping (out,64))
         [(word pc,LENGTH (mc:byte list)); (p1,96); (win,8192)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [p3; p1; out; win; bf; neg] s /\
               read events s = e)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events p3 p1 out win pc stackpointer returnaddress /\
                  memaccess_inbounds e2
                   [(p1,96); (out,64); (p3,96); (win,8192);
                    (word_sub stackpointer (word frame),frame8)]
                   [(p3,96); (out,64);
                    (word_sub stackpointer (word frame),frame)]))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(p3,96); memory :> bytes(out,64);
             memory :> bytes(word_sub stackpointer (word frame),frame)])`);;

let p256_cb_jmixadd_safe_goal mc off frame =
  let num n = mk_small_numeral n in
  p256_cb_pc0 (subst [mc,`mc:byte list`; num off,`off:num`;
                      num frame,`frame:num`; num (frame + 8),`frame8:num`]
 `exists f_events.
    forall e p3 p1 p2 win bf neg pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word frame),frame8))
         [(word pc,LENGTH (mc:byte list)); (p1,96); (p2,64); (p3,96);
          (win,4096)] /\
     ALL (nonoverlapping (p3,96))
         [(word pc,LENGTH (mc:byte list)); (p2,64); (win,4096)] /\
     ALL (nonoverlapping (p2,64))
         [(word pc,LENGTH (mc:byte list)); (win,4096)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [p3; p1; p2; win; bf; neg] s /\
               read events s = e)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events p3 p1 p2 win pc stackpointer returnaddress /\
                  memaccess_inbounds e2
                   [(p1,96); (p2,64); (p3,96); (win,4096);
                    (word_sub stackpointer (word frame),frame8)]
                   [(p3,96); (p2,64);
                    (word_sub stackpointer (word frame),frame)]))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(p3,96); memory :> bytes(p2,64);
             memory :> bytes(word_sub stackpointer (word frame),frame)])`);;

let p256_cb_select_safe_goal mc off =
  p256_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
 `exists f_events.
    forall e out win bf neg pc stackpointer returnaddress.
     ALL (nonoverlapping (out,64))
         [(word pc,LENGTH (mc:byte list)); (win,8192); (stackpointer,8)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDX s = out /\ read RCX s = win /\
               read R8 s = bf /\ read R9 s = neg /\
               read events s = e)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events out win pc stackpointer returnaddress /\
                  memaccess_inbounds e2
                   [(out,64); (win,8192); (stackpointer,8)]
                   [(out,64)]))
          (MAYCHANGE [RSP; RIP; RAX; RCX; RDX; RSI; R8; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(out,64)])`);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety of the main code, for a p256_cb_config    *)
(* and the safety theorems of the three routines. The calls are simulated   *)
(* by the callee safety theorems whenever RIP reaches a callee entry.       *)
(* ------------------------------------------------------------------------- *)

let p256_cb_safe_main_allowed_body =
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `i:num`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`];;

let p256_cb_safe_main_allowed =
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`];;

(* A call in the main code at step n, with the callee safety theorem in the  *)
(* assumption th_name, the callee at offset off of the trimmed code (code    *)
(* subtmc), the arguments args after e and before pc + off.                  *)

let P256_CB_MAIN_SAFE_CALL_TAC (tmc',execth) (off,subtmc) args th_name
                               allowed n =
  REMOVE_THEN th_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (tmc',execth,off,subtmc,safety_th)
      ([`e:(uarch_event)list`] @ args @
       [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
        `read RSP s`; `read (memory :> bytes64(read RSP s)) s`])
      n THENL
     [EXISTS_E2_TAC(ref allowed); LABEL_TAC th_name safety_th]);;

(* Run until RIP = stop, the calls simulated when RIP reaches their entry.   *)

let P256_CB_MAIN_SAFE_RUN_TAC = P256_CB_SAFE_RUN_TAC;;

(* The RIP after the jne closing the loop, counted down in r13 from 3:       *)
(* back to the loop head unless i + 1 = 3.                                   *)

let P256_CB_LOOP_PC_TAC k =
  let tm = subst [k,`k:num`]
    `~(val (word_sub (word (k - i)) (word 1):int64) = 0) <=> i + 1 < k` in
  fun i ->
    let tm' = subst [i,`i:num`] tm in
    SUBGOAL_THEN tm' SUBST1_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_EQ_0; VAL_WORD_1] THEN
      W(fun (asl,w) ->
        let t = lhand(rand(lhand w)) in
        SUBGOAL_THEN (mk_eq(t,rand(rand t))) SUBST1_TAC) THENL
       [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
        ASM_ARITH_TAC;
        ASM_ARITH_TAC];
      GEN_REWRITE_TAC RAND_CONV [COND_RAND] THEN REFL_TAC];;

let P256_CB_COUNTER_TAC =
  IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];;

let p256_cb_safe_inv fb = p256_cb_frame fb
 `\i s. read RSP s = word_add stackpointer (word fb) /\
        read R12 s = word tables /\
        read R13 s = word(3 - i) /\
        read (memory :> bytes64 (word_add stackpointer (word(fb + 296)))) s =
        res`;;

let p256_cb_f_events =
 `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
    APPEND (f_ev_post scalar res tables pc stackpointer)
     (APPEND
       (ENUMERATEL 3 (\i. f_ev_body scalar res tables pc stackpointer i))
       (f_ev_pre scalar res tables pc stackpointer))
    :(uarch_event)list`;;

let P256_CB_MAIN_SAFE_TAC cfg jdth jmth selth =
  let execth = cfg.p256_cb_exec in
  let tmc' = SPECL [`pc:num`; `tables:num`] cfg.p256_cb_tmc in
  let r = p256_cb_roff in
  let entry off =
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)) in
  let rcall off nm args allowed =
    entry(r + off),
    P256_CB_MAIN_SAFE_CALL_TAC (tmc',execth) (r,cfg.p256_cb_routines)
      args nm allowed in
  let calls allowed =
   [rcall 0 "H_JD_SAFE"
      [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`;
       `read R8 s`; `read R9 s`] allowed;
    rcall cfg.p256_cb_jmoff "H_JM_SAFE"
      [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`;
       `read R8 s`; `read R9 s`] allowed;
    rcall cfg.p256_cb_seloff "H_SEL_SAFE"
      [`read RDX s`; `read RCX s`; `read R8 s`; `read R9 s`] allowed] in
  ASSUME_CALLEE_SAFETY_TAILED_TAC jdth "H_JD_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC jmth "H_JM_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC selth "H_SEL_SAFE" THEN
  CONCRETIZE_F_EVENTS_TAC p256_cb_f_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; ALL; fst execth] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; cfg.p256_cb_bytes_loaded] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `3` `pc + 0x7d2` `pc + 0xe36`
    (p256_cb_safe_inv cfg.p256_cb_fb) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Before the loop ***)

    ENSURES_INIT_TAC "s0" THEN
    P256_CB_MAIN_SAFE_RUN_TAC execth (calls p256_cb_safe_main_allowed)
     (entry 0x150) THEN
    W(fun (asl,w) ->
      X86_STEPS_TAC execth [p256_cb_state_num (asl,w) + 1]) THEN
    FIRST_X_ASSUM(fun th ->
      if can (term_match [] `read R12 s = a`) (concl th)
      then MP_TAC th else NO_TAC) THEN
    IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    P256_CB_MAIN_SAFE_RUN_TAC execth (calls p256_cb_safe_main_allowed)
     (entry 0x7d2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The loop body: the routine calls, the scalar word, the jne ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    P256_CB_MAIN_SAFE_RUN_TAC execth (calls p256_cb_safe_main_allowed_body)
     (entry 0xe30) THEN
    W(fun (asl,w) ->
      X86_STEPS_TAC execth [p256_cb_state_num (asl,w) + 1]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [P256_CB_LOOP_PC_TAC `3` `i:num`; ALL_TAC] THEN
    CONJ_TAC THENL [P256_CB_COUNTER_TAC; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** After the loop ***)

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    P256_CB_MAIN_SAFE_RUN_TAC execth (calls p256_cb_safe_main_allowed)
     (entry 0x107e) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC];;

(* ------------------------------------------------------------------------- *)
(* The subroutine wrappers. The standard ABI subroutine theorems are first   *)
(* proved with the precise SIMD frame ZMM0, ..., ZMMk (k = 15), which the    *)
(* Windows wrappers need since they save only xmm6, ..., xmm15, and the     *)
(* usual theorems with MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI follow by  *)
(* frame weakening.                                                          *)
(* ------------------------------------------------------------------------- *)

let p256_cb_simd_frame k =
  let zmms =
    String.concat "; " (map (fun i -> "ZMM"^string_of_int i) (0--k)) in
  let fr = parse_term
   ("MAYCHANGE [RIP] ,,
     MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
     MAYCHANGE [" ^ zmms ^ "] ,,
     MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events]") in
  subst [fr,`MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI`];;

let P256_CB_FRAME_WEAKEN_TAC th =
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC_ALL o MATCH_MP th) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_FRAME_SUBSUMED) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  SUBSUMED_MAYCHANGE_TAC;;

let P256_CB_FRAME_WEAKEN_SAFE_TAC th =
  MP_TAC th THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> (p ==> q) ==> (p ==> r)`) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_FRAME_SUBSUMED) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  SUBSUMED_MAYCHANGE_TAC;;

(* The Windows entry saves rdi, rsi and xmm6, ..., xmmk, moves the two       *)
(* arguments, calls the standard entry at offset off (step n1) and restores  *)
(* them (up to step n2).                                                     *)

let P256_CB_WINDOWS_PRESERVE_TAC k =
  let ymmths = fst(chop_list (k - 5)
    [YMM6; YMM7; YMM8; YMM9; YMM10; YMM11; YMM12; YMM13; YMM14; YMM15]) in
  ENSURES_PRESERVED_TAC "rsi_init" `RSI` THEN
  ENSURES_PRESERVED_TAC "rdi_init" `RDI` THEN
  MAP_EVERY (fun i ->
    ENSURES_PRESERVED_TAC ("init_xmm"^string_of_int i)
     (parse_term("ZMM"^string_of_int i^" :> bottomhalf :> bottomhalf")))
   (6--k) THEN
  REWRITE_TAC[READ_ZMM_BOTTOM_QUARTER'] THEN
  REWRITE_TAC(map GSYM ymmths) THEN
  MAP_EVERY (fun i ->
    GHOST_INTRO_TAC (mk_var("init_ymm"^string_of_int i,`:int256`))
     (mk_comb(`read:(x86state,int256)component->x86state->int256`,
              mk_const("YMM"^string_of_int i,[]))))
   (6--k) THEN
  GLOBALIZE_PRECONDITION_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0";;

let P256_CB_WINDOWS_EPILOG_TAC k n =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  MAP_EVERY (fun i ->
    ABBREV_TAC(mk_eq(mk_var("ymm"^string_of_int i^"_epilog",`:int256`),
      list_mk_comb(`read:(x86state,int256)component->x86state->int256`,
                   [mk_const("YMM"^string_of_int i,[]); sv])))) (6--k);;

let P256_CB_WINDOWS_TAIL_TAC wexec k (n1,n2) =
  P256_CB_WINDOWS_EPILOG_TAC k n1 THEN
  X86_STEPS_TAC wexec ((n1+1)--n2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC;;

let P256_CB_WINDOWS_CORRECT_TAC (wtmc,wexec) (tmc,execth,th) bldth frame
                                (k,off,n1,n2) =
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  REWRITE_TAC[bldth; fst wexec] THEN
  REPLICATE_TAC 5 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  P256_CB_WINDOWS_PRESERVE_TAC k THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  X86_SUBROUTINE_SIM_TAC (wtmc,wexec,off,tmc,REWRITE_RULE[bldth] th)
    [`read RDI s`; `read RSI s`;
     `read (memory :> bytes (read RSI s,8 * 4)) s`; `tables:num`;
     pcoff; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] n1 THEN
  P256_CB_WINDOWS_TAIL_TAC wexec k (n1,n2) THEN CONV_TAC WORD_BLAST;;

let P256_CB_WINDOWS_SAFE_TAC (wtmc,wexec) (tmc,execth,th) bldth frame
                             (k,off,n1,n2) =
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  ASSUME_CALLEE_SAFETY_TAILED_TAC
   (REWRITE_RULE[bldth; fst execth] th) "H_CALLEE" THEN
  META_EXISTS_TAC THEN GEN_TAC THEN
  REWRITE_TAC[bldth; fst wexec] THEN
  REPLICATE_TAC 4 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  P256_CB_WINDOWS_PRESERVE_TAC k THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  REMOVE_THEN "H_CALLEE" (fun subth ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (wtmc,wexec,off,tmc,subth)
      [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `tables:num`;
       pcoff; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
      n1) THENL
   [EXISTS_E2_TAC(ref [`tables:num`; `pc:num`; `stackpointer:int64`]);
    ALL_TAC] THEN
  P256_CB_WINDOWS_TAIL_TAC wexec k (n1,n2) THEN TRY(CONV_TAC WORD_BLAST) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;
