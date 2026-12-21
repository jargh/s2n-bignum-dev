(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared part of the proofs of the ARM fixed-base scalar multiplications    *)
(* on edwards448 by a signed comb: edwards448_scalarmulbase_alt and          *)
(* curve448_x448base_alt. The mathematics of the comb is in                  *)
(* common/edwards448_signed_comb.ml (shared with the x86 proofs) and the     *)
(* radix-2^56 field arithmetic support in arm/proofs/utils/p448_radix56.ml;  *)
(* this file has what the two proofs share:                                  *)
(*                                                                           *)
(*  - the point representations (extended coordinates and the table form     *)
(*    (x,y,d*x*y), with radix-2^56 values taken modulo p_448) and the point  *)
(*    steps on them;                                                         *)
(*  - the constant-time table scan (NEON) and the selected entry;            *)
(*  - the table lemma tactic and the reads of the table windows;             *)
(*  - the statements and tactics of the pieces of the code that are proved   *)
(*    separately: the recoding of the scalar (with clamping for x448), the   *)
(*    digits, the first accumulator, the shift of the scalar word, the       *)
(*    local subroutines (table selection, mixed addition with the scan of    *)
(*    the next entry, doubling), the conversions to 7 words and the final    *)
(*    multiplications;                                                       *)
(*  - the main-code driver and the safety machinery.                         *)
(*                                                                           *)
(* Offsets in the code are those of edwards448_scalarmulbase_alt; the main   *)
(* code of curve448_x448base_alt is the same apart from the recoding (8      *)
(* bytes longer) and the end. All names are c448_* / C448_*.                 *)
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
(* The constant-time table scan of the edwards448 comb.                      *)
(* A window of the table has 32 entries of 192 bytes (x, y, k as 8 words     *)
(* each), twelve 16-byte chunks per entry. The scan selects entry bf - 1     *)
(* (1 <= bf <= 32): entry 0 is loaded into the 12 accumulators, and for      *)
(* e = 1, ..., 31 each chunk of entry e replaces its accumulator under the   *)
(* mask "bf > e" (cmhi on a counter). Then chunks 0..3 (x) and 8..11 (k)     *)
(* are replaced by 2p - chunk (lanewise, the radix-2^56 limbs of 2 p_448)    *)
(* under the negation mask, and the 12 chunks are stored.                    *)
(* ------------------------------------------------------------------------- *)

let c448_scan_ent = new_definition
 `c448_scan_ent (t:num) (e:num) (k:num) : int128 =
    word (t DIV 2 EXP (128 * (12 * e + k)))`;;

let c448_scan_sel = new_definition
 `c448_scan_sel (t:num) (bf:int64) (e:num) (k:num) : int128 =
    if MIN (val bf) e = 0 then word 0
    else c448_scan_ent t (MIN (val bf) e - 1) k`;;

let C448_SCAN_READ_BYTES_SLICE16 = prove
 (`!(a:A word) n m s t.
      read (bytes(a,m)) s = t /\ n + 16 <= m
      ==> read (bytes(word_add a (word n),16)) s =
          (t DIV 2 EXP (8 * n)) MOD 2 EXP 128`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add a (word n):A word`; `m - n:num`; `16`;
                 `s:A word->byte`] READ_BYTES_MOD) THEN
  MP_TAC(ISPECL [`a:A word`; `m:num`; `n:num`; `s:A word->byte`]
    READ_BYTES_DIV) THEN
  ASM_SIMP_TAC[ARITH_RULE `n + 16 <= m ==> MIN (m - n) 16 = 16`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ARITH_RULE `8 * 16 = 128`]);;

let C448_SCAN_ROW_READ = prove
 (`!(row:int64) t s n e k.
     read (memory :> bytes(row,6144)) s = t /\ 12 * e + k < 384 /\
     n = 192 * e + 16 * k
     ==> read (memory :> bytes128 (word_add row (word n))) s =
         c448_scan_ent t e k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[c448_scan_ent] THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  MP_TAC(ISPECL [`row:int64`; `192 * e + 16 * k`; `6144`; `read memory s`;
                 `t:num`] C448_SCAN_READ_BYTES_SLICE16) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_X_ASSUM(ACCEPT_TAC o REWRITE_RULE[READ_COMPONENT_COMPOSE]);
      ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ARITH_RULE `8 * (192 * e + 16 * k) = 128 * (12 * e + k)`] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_128; MOD_MOD_REFL]);;

let C448_SCAN_ROW_READ_0 = prove
 (`!(row:int64) t s.
     read (memory :> bytes(row,6144)) s = t
     ==> read (memory :> bytes128 row) s = c448_scan_ent t 0 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`row:int64`; `t:num`; `s:armstate`; `0`; `0`; `0`]
    C448_SCAN_ROW_READ) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN CONV_TAC NUM_REDUCE_CONV);;

let C448_SCAN_DUP_SUBWORD = prove
 (`!x:int64. word_subword (word_duplicate x:int128) (64,64):int64 = x /\
             word_subword (word_duplicate x:int128) (0,64):int64 = x`,
  CONV_TAC WORD_BLAST);;

let C448_SCAN_JOIN_SUBWORD = prove
 (`!x y:int64. word_subword (word_join x y:int128) (64,64):int64 = x /\
               word_subword (word_join x y:int128) (0,64):int64 = y`,
  CONV_TAC WORD_BLAST);;

let C448_SCAN_JOIN_DUP = prove
 (`!x:int64. word_join x x:int128 = word_duplicate x`,
  CONV_TAC WORD_BLAST);;

let C448_SCAN_BIT_MASK = prove
 (`!b (d:int128) (n:int128).
     word_or (word_and d
               (word_not (word_join (word_neg (word (bitval b)):int64)
                                    (word_neg (word (bitval b)):int64))))
             (word_and n (word_join (word_neg (word (bitval b)):int64)
                                    (word_neg (word (bitval b)):int64))) =
     if b then n else d`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_BLAST);;

let C448_SCAN_BIT_DUP = prove
 (`!b (d:int128) (n:int128).
     word_or (word_and d
               (word_not (word_duplicate (word_neg (word (bitval b)):int64))))
             (word_and n (word_duplicate (word_neg (word (bitval b)):int64))) =
     if b then n else d`,
  REWRITE_TAC[GSYM C448_SCAN_JOIN_DUP; C448_SCAN_BIT_MASK]);;

let C448_SCAN_SEL_1 = prove
 (`!t bf k. 1 <= val bf
            ==> c448_scan_ent t 0 k = c448_scan_sel t bf 1 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c448_scan_sel] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= a ==> MIN a 1 = 1`] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let C448_SCAN_SEL_STEP = prove
 (`!t bf e k.
     e < 2 EXP 64
     ==> word_or
          (word_and (c448_scan_sel t bf e k)
            (word_not
              (word_join
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
               :int128)))
          (word_and (c448_scan_ent t e k)
              (word_join
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
                (word_neg (word (bitval (word_ugt bf (word e:int64)))):int64)
               :int128)) =
         c448_scan_sel t bf (e + 1) k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[C448_SCAN_BIT_MASK] THEN
  REWRITE_TAC[WORD_UGT; GT] THEN
  SUBGOAL_THEN `val(word e:int64) = e` SUBST1_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN ASM_REWRITE_TAC[DIMINDEX_64]; ALL_TAC] THEN
  REWRITE_TAC[c448_scan_sel] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `MIN (val(bf:int64)) (e + 1) = e + 1` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[ADD_EQ_0; ARITH_EQ; ADD_SUB]];
    SUBGOAL_THEN `MIN (val(bf:int64)) (e + 1) = MIN (val bf) e` SUBST1_TAC
    THENL [ASM_ARITH_TAC; REWRITE_TAC[]]]);;

(* After all 32 entries: chunk k of entry bf - 1. *)

let C448_SCAN_SEL_32 = prove
 (`!t bf k. 1 <= val bf /\ val bf <= 32
            ==> c448_scan_sel t bf 32 k = c448_scan_ent t (val bf - 1) k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[c448_scan_sel] THEN
  SUBGOAL_THEN `MIN (val(bf:int64)) 32 = val bf` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= a ==> ~(a = 0)`]);;

(* ------------------------------------------------------------------------- *)
(* The scan-aware stepper. A scan instruction is one that mentions a Q       *)
(* register; scan steps name their states v<n>, n the instruction index,     *)
(* and keep the scan registers in closed forms:                              *)
(*   ldr q (entry 0)    c448_scan_sel tt bf 1 k                              *)
(*   ldr q (entry e)    c448_scan_ent tt e k                                 *)
(*   dup (counter 1)    word_duplicate (word 1), and bf, the negation mask   *)
(*   cmhi               word_join m m, m = word_neg(word(bitval(bf > e)))    *)
(*   add (counter)      word_duplicate (word e)                              *)
(*   bit (mask)         c448_scan_sel tt bf (e + 1) k                        *)
(*   bit (negation)     if nb then .. else ..                                *)
(* The window is the fact read (memory :> bytes(row,6144)) s = tt with row   *)
(* the value of X1.                                                          *)
(* ------------------------------------------------------------------------- *)

let c448_is_qreg t =
  match t with
    Const(c,_) ->
      String.length c >= 2 && c.[0] = 'Q' &&
      (try ignore(int_of_string (String.sub c 1 (String.length c - 1))); true
       with _ -> false)
  | _ -> false;;

let c448_qnum t =
  if c448_is_qreg t then
    let c = fst(dest_const t) in
    int_of_string (String.sub c 1 (String.length c - 1))
  else failwith "c448_qnum";;

let c448_inst_at execth off =
  if off < 0 || off >= Array.length (snd execth) then None else
  match (snd execth).(off) with
    Some th -> Some (rand (snd (dest_imp (snd (strip_forall (concl th))))))
  | None -> None;;

let c448_is_scan_inst inst = can (find_term c448_is_qreg) inst;;

let c448_pc_offset (asl,w) =
  let s = rand w in
  let pcth = snd (find (fun (_,th) ->
    let c = concl th in
    is_eq c && is_read_pc (lhs c) && rand (lhs c) = s) asl) in
  match rand (concl pcth) with
    Comb(Const("word",_),Var("pc",_)) -> 0
  | Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n)) ->
      dest_small_numeral n
  | _ -> failwith "c448_pc_offset";;

let c448_scan_imm tm =
  match tm with
    Comb(Const("word",_),n) -> dest_small_numeral n
  | Comb(Const("iword",_),Comb(Const("int_of_num",_),n)) ->
      dest_small_numeral n
  | _ -> failwith "c448_scan_imm";;

let c448_scan_offset tm =
  match tm with
    Comb(Const("Immediate_Offset",_),w) -> c448_scan_imm w
  | _ -> failwith "c448_scan_offset: addressing mode";;

let c448_is_read_of names tm =
  is_eq tm &&
  (match lhs tm with
     Comb(Comb(Const("read",_),Const(c,_)),Var(_,_)) -> mem c names
   | _ -> false);;

let c448_find_row (asl:(string*thm) list) (s:term) =
  let pat = `read (memory :> bytes(p:int64,6144)) s = t:num` in
  let ok th =
    try let i = term_match [] pat (concl th) in
        rand(lhand(instantiate i pat)) = s
    with Failure _ -> false in
  snd (find (fun (_,th) -> ok th) asl);;

let c448_reg_value (asl:(string*thm) list) r s =
  rhs(concl(snd(find (fun (_,th) ->
    c448_is_read_of [r] (concl th) && rand(lhs(concl th)) = s) asl)));;

let c448_address ptr off =
  if off = 0 then ptr else
  let tm = mk_comb(mk_comb(`word_add:int64->int64->int64`,ptr),
                   mk_comb(`word:num->int64`,mk_small_numeral off)) in
  try rhs(concl(NORMALIZE_RELATIVE_ADDRESS_CONV tm)) with Failure _ -> tm;;

(* before a load of the chunk at offset off of the row (in X1) *)
let C448_SCAN_READ_CHUNK_TAC off : tactic =
  fun (asl,w) ->
    let s = rand w in
    let rowth = c448_find_row asl s in
    let row = lhand(rand(rand(lhand(lhand(concl rowth))))) in
    let tt = rand(concl rowth) in
    let ptr = c448_reg_value asl "X1" s in
    if ptr <> row then failwith "C448_SCAN_READ_CHUNK_TAC: row pointer" else
    let e = off / 192 and k = (off mod 192) / 16 in
    if off mod 16 <> 0 || e >= 32
    then failwith "C448_SCAN_READ_CHUNK_TAC: offset"
    else
    let th =
      if off = 0 then MP (SPECL [row; tt; s] C448_SCAN_ROW_READ_0) rowth
      else
        let n = mk_small_numeral off in
        let ee = mk_small_numeral e and kk = mk_small_numeral k in
        let bnd = EQT_ELIM(NUM_REDUCE_CONV
          (mk_binary "<" (mk_binary "+" (mk_binary "*" (`12`,ee),kk),`384`)))
        and eqn = EQT_ELIM(NUM_REDUCE_CONV
          (mk_eq(n,mk_binary "+" (mk_binary "*" (`192`,ee),
                                  mk_binary "*" (`16`,kk))))) in
        MP (SPECL [row; tt; s; n; ee; kk] C448_SCAN_ROW_READ)
           (CONJ rowth (CONJ bnd eqn)) in
    ASSUME_TAC th (asl,w);;

let c448_is_entry_read tm =
  is_eq tm &&
  (match lhs tm, rhs tm with
     Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
          Comb(Const("bytes128",_),_))),_),
     Comb(Comb(Comb(Const("c448_scan_ent",_),_),_),_) -> true
   | _ -> false);;

let C448_SCAN_DROP_READS_TAC =
  DISCARD_ASSUMPTIONS_TAC (c448_is_entry_read o concl);;

let C448_SCAN_REG_CONV_TAC r conv : tactic =
  fun (asl,w) ->
    let s = rand w in
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if c448_is_read_of [r] c && rand(lhs c) = s
      then CONV_RULE (RAND_CONV conv) th else th) (asl,w);;

(* after cmhi: the mask in canonical form *)
let C448_SCAN_MASK_CONV =
  REWRITE_CONV[C448_SCAN_DUP_SUBWORD; C448_SCAN_JOIN_SUBWORD];;

(* after the counter increment: word_duplicate (word (j + 1)) from the form
   the simulator gives, built from word_duplicate (word j) and
   word_duplicate (word 1) *)
let C448_SCAN_CNT_CONV tm =
  let th1 = WORD_REDUCE_CONV tm in
  let n = dest_numeral(rand(rhs(concl th1))) in
  let j = mod_num n (pow2 64) in
  let target = mk_comb(`word_duplicate:int64->int128`,
                       mk_comb(`word:num->int64`, mk_numeral j)) in
  let th2 = WORD_REDUCE_CONV target in
  if rhs(concl th2) <> rhs(concl th1) then failwith "C448_SCAN_CNT_CONV"
  else TRANS th1 (SYM th2);;

(* after bit v_d: the selection for one more entry, or the negation *)
let C448_SCAN_FOLD_RULE th =
  let c = concl th in
  try let th1 = PART_MATCH (lhs o rand) C448_SCAN_SEL_STEP (rhs c) in
      let th2 = MP th1 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl th1)))) in
      CONV_RULE (RAND_CONV (LAND_CONV NUM_REDUCE_CONV)) (TRANS th th2)
  with Failure _ ->
  try TRANS th (PART_MATCH lhs C448_SCAN_BIT_MASK (rhs c))
  with Failure _ ->
  try TRANS th (PART_MATCH lhs C448_SCAN_BIT_DUP (rhs c))
  with Failure _ ->
    failwith ("C448_SCAN_FOLD_RULE: cannot fold " ^ string_of_term c);;

let C448_SCAN_FOLD_TAC d : tactic =
  fun (asl,w) ->
    let s = rand w in
    let qd = "Q" ^ string_of_int d in
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if c448_is_read_of [qd] c && rand(lhs c) = s then C448_SCAN_FOLD_RULE th
      else th) (asl,w);;

(* the fact 1 <= val bf used by C448_SCAN_DIRECT_TAC (set by the proof, since
   the arithmetic assumptions are hidden while stepping) *)
let c448_bf_th = ref TRUTH;;

let C448_SCAN_DIRECT_TAC d : tactic =
  fun (asl,w) ->
    let s = rand w in
    let qd = "Q" ^ string_of_int d in
    RULE_ASSUM_TAC (fun th ->
      let c = concl th in
      if c448_is_read_of [qd] c && rand(lhs c) = s then
        match rhs c with
          Comb(Comb(Comb(Const("c448_scan_ent",_),tt),e),kk)
            when e = `0` ->
              let bfth = !c448_bf_th in
              let bf = rand(rand(concl bfth)) in
              TRANS th (MP (SPECL [tt; bf; kk] C448_SCAN_SEL_1) bfth)
        | _ -> th
      else th) (asl,w);;

let C448_SCAN_CONST_CONV = WORD_REDUCE_CONV;;

let C448_SCAN_STEP_TAC execth : tactic =
  fun (asl,w as gl) ->
    let off = c448_pc_offset gl in
    let inst = match c448_inst_at execth off with
        Some i -> i | None -> failwith "C448_SCAN_STEP_TAC: no instruction" in
    if not (c448_is_scan_inst inst)
    then failwith "C448_SCAN_STEP_TAC: not a scan"
    else
    let sname = "v" ^ string_of_int (off / 4) in
    let f,args = strip_comb inst in
    let opc = fst(dest_const f) in
    let qd() = "Q" ^ string_of_int (c448_qnum (el 0 args)) in
    let pre,post =
      if opc = "arm_LDR" then
        let ldoff = c448_scan_offset (el 2 args) in
        C448_SCAN_READ_CHUNK_TAC ldoff,
        (C448_SCAN_DROP_READS_TAC THEN
         (if ldoff < 192 then C448_SCAN_DIRECT_TAC (c448_qnum (el 0 args))
          else ALL_TAC))
      else if opc = "arm_CMHI_VEC" then
        ALL_TAC, C448_SCAN_REG_CONV_TAC (qd()) C448_SCAN_MASK_CONV
      else if opc = "arm_ADD_VEC" then
        ALL_TAC, C448_SCAN_REG_CONV_TAC (qd()) C448_SCAN_CNT_CONV
      else if opc = "arm_BIT" then
        ALL_TAC, C448_SCAN_FOLD_TAC (c448_qnum (el 0 args))
      else if opc = "arm_SUB_VEC" then
        ALL_TAC, C448_SCAN_REG_CONV_TAC (qd()) (TRY_CONV WORD_REDUCE_CONV)
      else ALL_TAC, ALL_TAC in
    (pre THEN ARM_SINGLE_STEP_TAC execth sname THEN post) gl;;

let rec C448_SCAN_PENDING_TAC execth : tactic =
  fun (asl,w as gl) ->
    let scan = try match c448_inst_at execth (c448_pc_offset gl) with
                     Some i -> c448_is_scan_inst i | None -> false
               with Failure _ -> false in
    if scan then
      (C448_SCAN_STEP_TAC execth THEN C448_SCAN_PENDING_TAC execth) gl
    else ALL_TAC gl;;

(* scan-aware N28_STEPS_TAC and R56N_HINTS_TAC: the pending scan
   instructions are stepped before each counted step *)
let C448_SCAN_STEPS_TAC execth (ns : int list) : tactic =
  let compact : tactic = fun gl ->
    n28_stepcount := !n28_stepcount + 1;
    if !n28_stepcount mod !n28_compact_every = 0
    then N28_HIDE_TAC N28_COMPACT_MAYCHANGE_TAC gl else ALL_TAC gl in
  MAP_EVERY (fun n -> N28_HIDE_TAC (C448_SCAN_PENDING_TAC execth) THEN
                      N28_HIDE_TAC (ARM_STEPS_TAC execth [n]) THEN
                      compact) ns;;

let R56S_HINTS_TAC execth cur hints =
  let steps a b =
    if b >= a then C448_SCAN_STEPS_TAC execth (a--b) else ALL_TAC in
  let rec go cur hs = match hs with
      [] -> ALL_TAC
    | (kind, pos, regs, ints, tag as h)::rest ->
        steps (cur + 1) pos THEN R56_HINT_TAC h THEN go pos rest in
  go cur hints;;

(* ------------------------------------------------------------------------- *)
(* The selection as three 8-word numbers: entry e of the window t, with x    *)
(* and k replaced by 2p - x, 2p - k limbwise (64-bit words) if nb.           *)
(* ------------------------------------------------------------------------- *)

let c448_limb = new_definition
 `c448_limb (t:num) (e:num) (j:num) =
  (t DIV 2 EXP (64 * (24 * e + j))) MOD 2 EXP 64`;;

let c448_negw = new_definition
 `c448_negw nb (c:num) (x:num) : int64 =
    if nb then word_sub (word c) (word x) else word x`;;

let c448_selx = new_definition
 `c448_selx t e nb =
    bignum_of_wordlist
     [c448_negw nb 144115188075855870 (c448_limb t e 0);
      c448_negw nb 144115188075855870 (c448_limb t e 1);
      c448_negw nb 144115188075855870 (c448_limb t e 2);
      c448_negw nb 144115188075855870 (c448_limb t e 3);
      c448_negw nb 144115188075855868 (c448_limb t e 4);
      c448_negw nb 144115188075855870 (c448_limb t e 5);
      c448_negw nb 144115188075855870 (c448_limb t e 6);
      c448_negw nb 144115188075855870 (c448_limb t e 7)]`;;

let c448_sely = new_definition
 `c448_sely t e =
    bignum_of_wordlist
     [word(c448_limb t e 8); word(c448_limb t e 9); word(c448_limb t e 10);
      word(c448_limb t e 11); word(c448_limb t e 12); word(c448_limb t e 13);
      word(c448_limb t e 14); word(c448_limb t e 15)]`;;

let c448_selk = new_definition
 `c448_selk t e nb =
    bignum_of_wordlist
     [c448_negw nb 144115188075855870 (c448_limb t e 16);
      c448_negw nb 144115188075855870 (c448_limb t e 17);
      c448_negw nb 144115188075855870 (c448_limb t e 18);
      c448_negw nb 144115188075855870 (c448_limb t e 19);
      c448_negw nb 144115188075855868 (c448_limb t e 20);
      c448_negw nb 144115188075855870 (c448_limb t e 21);
      c448_negw nb 144115188075855870 (c448_limb t e 22);
      c448_negw nb 144115188075855870 (c448_limb t e 23)]`;;

(* the 64-bit halves of a chunk of an entry *)
let C448_SCAN_ENT_SUBWORD = prove
 (`!t e k. word_subword (c448_scan_ent t e k) (0,64):int64 =
           word(c448_limb t e (2 * k)) /\
           word_subword (c448_scan_ent t e k) (64,64):int64 =
           word(c448_limb t e (2 * k + 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c448_scan_ent; c448_limb] THEN
  REWRITE_TAC[ARITH_RULE `64 * (24 * e + 2 * k) = 128 * (12 * e + k)`;
              ARITH_RULE
               `64 * (24 * e + 2 * k + 1) = 128 * (12 * e + k) + 64`] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SPEC_TAC(`t DIV 2 EXP (128 * (12 * e + k))`,`n:num`) THEN GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_SUBWORD; VAL_WORD; DIMINDEX_64;
              DIMINDEX_128] THEN
  REWRITE_TAC[ARITH_RULE `MIN 64 64 = 64`; EXP; DIV_1; MOD_MOD_REFL] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; DIV_MOD; GSYM EXP_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL]);;

(* ------------------------------------------------------------------------- *)
(* The end of the scan: the stored selection (12 bytes128 facts at st + 256  *)
(* ... st + 432) as c448_selx/sely/selk of entry val bf - 1.                 *)
(* ------------------------------------------------------------------------- *)

let c448_is_read128 tm =
  is_eq tm &&
  (match lhs tm with
     Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
          Comb(Const("bytes128",_),_))),_) -> true
   | _ -> false);;

let C448_SEL_FINISH_TAC : tactic = fun (asl,w as gl) ->
  let th1 = snd(find (fun (_,th) ->
              can (term_match [] `1 <= val(b:int64)`) (concl th)) asl)
  and th2 = snd(find (fun (_,th) ->
              can (term_match [] `val(b:int64) <= 32`) (concl th)) asl) in
  let bf = rand(rand(concl th1)) in
  let tv = `t:num` and kv = `k:num` in
  let selth = GENL [tv; kv]
    (MP (SPECL [tv; bf; kv] C448_SCAN_SEL_32) (CONJ th1 th2)) in
  let simp = REWRITE_CONV[COND_RAND; COND_RATOR; C448_SCAN_JOIN_SUBWORD;
                          selth; C448_SCAN_ENT_SUBWORD] THENC
             NUM_REDUCE_CONV in
  let split th =
    let th1 = CONV_RULE (READ_MEMORY_SPLIT_CONV 1) th in
    map (CONV_RULE
          (RAND_CONV simp THENC
           LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)))
        (CONJUNCTS th1) in
  let olds = filter (fun (_,th) -> c448_is_read128 (concl th)) asl in
  let news = flat (map (fun (_,th) -> split th) olds) in
  (MAP_EVERY ASSUME_TAC news THEN
   CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
   ASM_REWRITE_TAC[c448_selx; c448_sely; c448_selk; c448_negw]) gl;;

(* ------------------------------------------------------------------------- *)
(* Representations of the accumulator and the selected entry, the            *)
(* selection of a (possibly negated) table entry and the comb steps on       *)
(* them.                                                                     *)
(* ------------------------------------------------------------------------- *)

let c448_entry = new_definition
 `c448_entry P t e <=>
    (!j. j < 24 ==> c448_limb t e j < 2 EXP 56) /\
    c448_niels P (r56_value(c448_selx t e F),r56_value(c448_sely t e),
                  r56_value(c448_selk t e F))`;;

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
(* The selection: an entry, negated (x and k replaced by 2p - x, 2p - k      *)
(* limbwise) under nb, represents the entry or its inverse.                  *)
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

let C448_NEGW_VAL56 = prove
 (`(!nb x. x < 72057594037927936
           ==> val(c448_negw nb 144115188075855870 x) =
               if nb then 144115188075855870 - x else x) /\
   (!nb x. x < 72057594037927936
           ==> val(c448_negw nb 144115188075855868 x) =
               if nb then 144115188075855868 - x else x) /\
   (!x. x < 72057594037927936 ==> val(word x:int64) = x)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THENL
   [MATCH_MP_TAC C448_NEGW_VAL THEN ASM_ARITH_TAC;
    MATCH_MP_TAC C448_NEGW_VAL THEN ASM_ARITH_TAC;
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC]);;

let C448_INT_SUB56 = prove
 (`(!x. x < 72057594037927936
        ==> &(144115188075855870 - x):int = &144115188075855870 - &x) /\
   (!x. x < 72057594037927936
        ==> &(144115188075855868 - x):int = &144115188075855868 - &x)`,
  CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC INT_OF_NUM_SUB THEN ASM_ARITH_TAC);;

let C448_NIELS_NEG_IMP = prove
 (`!P x y k. c448_niels P (x,y,k)
             ==> !x' k'. (&x' + &x:int == &0) (mod &p_448) /\
                         (&k' + &k:int == &0) (mod &p_448)
                         ==> c448_niels (group_inv edwards448_group P)
                                        (x',y,k')`,
  MESON_TAC[C448_NIELS_NEG]);;

let C448_SEL_LEMMA = prove
 (`!P t e nb.
     c448_entry P t e
     ==> c448_selrep (if nb then group_inv edwards448_group P else P)
                     (c448_selx t e nb,c448_sely t e,c448_selk t e nb)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[c448_entry; c448_selrep] THEN
  CONV_TAC(LAND_CONV(LAND_CONV EXPAND_CASES_CONV)) THEN
  CONV_TAC(LAND_CONV(LAND_CONV NUM_REDUCE_CONV)) THEN
  REWRITE_TAC[c448_selx; c448_sely; c448_selk] THEN
  MAP_EVERY (fun j ->
     ABBREV_TAC (mk_eq(mk_var("l"^string_of_int j,`:num`),
       list_mk_comb(`c448_limb`,[`t:num`; `e:num`; mk_small_numeral j]))))
   (0--23) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `c448_niels P q`) (concl th))) THEN
  REWRITE_TAC[r56_bounded; r56_value] THEN
  CONV_TAC(DEPTH_CONV BIGDIGIT_WORDLIST_CONV) THEN
  ASM_SIMP_TAC[C448_NEGW_VAL56] THEN
  BOOL_CASES_TAC `nb:bool` THEN REWRITE_TAC[] THEN DISCH_TAC THENL
   [REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP C448_NIELS_NEG_IMP) THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(INTEGER_RULE `x:int = &2 * n ==> (x == &0) (mod n)`) THEN
    ASM_SIMP_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL; C448_INT_SUB56] THEN
    REWRITE_TAC[p_448] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The point steps on the representations.                                   *)
(* ------------------------------------------------------------------------- *)

let C448_ZPOW_IN = prove
 (`!a. group_zpow edwards448_group F_448 a IN group_carrier edwards448_group`,
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_F448]);;

let C448_ACCREP_MADD = prove
 (`!P Q x y z t sx sy sk x3 y3 z3 t3.
     P IN group_carrier edwards448_group /\
     Q IN group_carrier edwards448_group /\
     c448_accrep P (x,y,z,t) /\ c448_selrep Q (sx,sy,sk) /\
     c448_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3)
     ==> c448_accrep (group_mul edwards448_group P Q) (x3,y3,z3,t3)`,
  REWRITE_TAC[c448_accrep; c448_selrep; c448_maddpost] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC C448_MADD_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value x`; `r56_value y`; `r56_value z`; `r56_value t`;
    `r56_value sx`; `r56_value sy`; `r56_value sk`] THEN
  ASM_REWRITE_TAC[]);;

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

let C448_ACCREP_FIRST = prove
 (`!Q sx sy sk x y z t.
     c448_selrep Q (sx,sy,sk) /\ c448_firstpost (sx,sy) (x,y,z,t)
     ==> c448_accrep Q (x,y,z,t)`,
  REWRITE_TAC[c448_accrep; c448_selrep; c448_firstpost] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[C448_R56_ONE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_MP_TAC C448_FIRST_LEMMA THEN
  MAP_EVERY EXISTS_TAC
   [`r56_value sx`; `r56_value sy`; `r56_value sk`] THEN
  ASM_REWRITE_TAC[]);;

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

(* The comb steps in terms of the scalar word 2^jj * u. *)

let C448_FIRST_STEP_W = prove
 (`!u sx sy sk x y z t.
     c448_selrep
      (group_zpow edwards448_group F_448
        (edwards448_comb_comb (2 EXP 0 * u) 4 14)) (sx,sy,sk) /\
     c448_firstpost (sx,sy) (x,y,z,t)
     ==> c448_accrep
          (group_zpow edwards448_group F_448
            (edwards448_comb_acc u (14 - 0) 4))
          (x,y,z,t)`,
  REWRITE_TAC[EXP; MULT_CLAUSES; SUB_0; EDWARDS448_COMB_ACC_FIRST_GROUP] THEN
  MESON_TAC[C448_ACCREP_FIRST]);;

let C448_ADD_STEP_W = prove
 (`!u jj m x y z t sx sy sk x3 y3 z3 t3.
     jj <= 14 /\ m < 4 /\
     c448_accrep
      (group_zpow edwards448_group F_448
        (edwards448_comb_acc u (14 - jj) (m + 1))) (x,y,z,t) /\
     c448_selrep
      (group_zpow edwards448_group F_448
        (edwards448_comb_comb (2 EXP jj * u) m 14)) (sx,sy,sk) /\
     c448_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3)
     ==> c448_accrep
          (group_zpow edwards448_group F_448
            (edwards448_comb_acc u (14 - jj) m))
          (x3,y3,z3,t3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `m:num`; `14 - jj`] C448_COMB_SHIFT) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `14 - (14 - jj) = jj` SUBST1_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
  MP_TAC(SPECL [`u:num`; `14 - jj`;
                `m:num`] EDWARDS448_COMB_ACC_STEP_GROUP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC C448_ACCREP_MADD THEN
  MAP_EVERY EXISTS_TAC
   [`x:num`; `y:num`; `z:num`; `t:num`; `sx:num`; `sy:num`; `sk:num`] THEN
  ASM_REWRITE_TAC[C448_ZPOW_IN]);;

let C448_ADD_TOP_W = prove
 (`!u j x y z t sx sy sk x3 y3 z3 t3.
     j < 14 /\
     c448_accrep
      (group_mul edwards448_group
        (group_zpow edwards448_group F_448 (edwards448_comb_acc u (14 - j) 0))
        (group_zpow edwards448_group F_448 (edwards448_comb_acc u (14 - j) 0)))
      (x,y,z,t) /\
     c448_selrep
      (group_zpow edwards448_group F_448
        (edwards448_comb_comb (2 EXP (j + 1) * u) 4 14)) (sx,sy,sk) /\
     c448_maddpost (x,y,z,t) (sx,sy,sk) (x3,y3,z3,t3)
     ==> c448_accrep
          (group_zpow edwards448_group F_448
            (edwards448_comb_acc u (14 - (j + 1)) 4)) (x3,y3,z3,t3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `4`; `14 - (j + 1)`] C448_COMB_SHIFT) THEN
  ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `14 - (14 - (j + 1)) = j + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))] THEN
  SUBGOAL_THEN `14 - j = (14 - (j + 1)) + 1` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`u:num`; `14 - (j + 1)`] EDWARDS448_COMB_ACC_DOUBLE_GROUP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC C448_ACCREP_MADD THEN
  MAP_EVERY EXISTS_TAC
   [`x:num`; `y:num`; `z:num`; `t:num`; `sx:num`; `sy:num`; `sk:num`] THEN
  ASM_REWRITE_TAC[C448_ZPOW_IN] THEN
  MATCH_MP_TAC GROUP_MUL THEN REWRITE_TAC[C448_ZPOW_IN]);;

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
(* The table windows and the selected entries.                               *)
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

(* From the table lemma tableth (|- read (memory :> bytes(wpc,30720)) s =   *)
(* t ==> !m. m < 5 ==> !idx. idx < 32 ==> c448_entry (zpow entry) (window   *)
(* read) idx), the selected entry of block m of a scalar word W.            *)

let C448_WIN_SEL tableth =
  let t = rand(lhand(concl tableth)) in
  let tm = subst [t,`t:num`]
   `!s tab m W.
      read (memory :> bytes(tab,30720)) s = t /\ m < 5
      ==> c448_selrep
           (group_zpow edwards448_group F_448 (edwards448_comb_comb W m 14))
           (c448_selx (c448_win t m) (edwards448_comb_idx W m 14)
                      (edwards448_comb_neg W m 14),
            c448_sely (c448_win t m) (edwards448_comb_idx W m 14),
            c448_selk (c448_win t m) (edwards448_comb_idx W m 14)
                      (edwards448_comb_neg W m 14))` in
  prove(tm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:armstate`; `tab:int64`; t; `m:num`] C448_WIN_READ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (INST [`tab:int64`,`wpc:int64`] tableth)) THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `edwards448_comb_idx W m 14`) THEN
  REWRITE_TAC[EDWARDS448_COMB_IDX_BOUND] THEN
  DISCH_THEN(MP_TAC o SPEC `edwards448_comb_neg W m 14` o
             MATCH_MP C448_SEL_LEMMA) THEN
  REWRITE_TAC[EDWARDS448_COMB_COMB_GROUP] THEN
  COND_CASES_TAC THEN REWRITE_TAC[]);;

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
(* The table lemma: every entry of every window is a radix-2^56 table        *)
(* form of the right multiple of the basepoint (as the x86                   *)
(* EDWARDS448_CB_TABLE_TAC, from the memory reads of the limbs).             *)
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

let c448_table_goal datadef =
  subst [lhs(concl datadef),`data:byte list`]
  `read (memory :> bytes(wpc,30720)) s = num_of_bytelist data
   ==> !m. m < 5
           ==> !idx. idx < 32
               ==> c448_entry
                    (group_zpow edwards448_group F_448
                       (edwards448_comb_entry m idx))
                    (read (memory :> bytes(word_add wpc
                             (word(6144 * (4 - m))),6144)) s)
                    idx`;;

let C448_TABLE_TAC bldth datadef =
  let tbl = Hashtbl.create 5000 in
  let is_read64 tm =
    match tm with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                     Comb(Const("bytes64",_),_))),_) -> true
    | _ -> false in
  let READ_CONV tm =
    if is_read64 tm then
      try Hashtbl.find tbl (string_of_term tm)
      with Not_found -> failwith ("C448_TABLE_TAC: read not found: " ^
                                  string_of_term tm)
    else failwith "C448_TABLE_TAC" in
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
  REWRITE_TAC[c448_entry] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[c448_selx; c448_sely; c448_selk; c448_negw] THEN
  CONV_TAC(DEPTH_CONV C448_LIMB_READ_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[r56_value; bigdigit; bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC(c448_table_entries ());;

(* ------------------------------------------------------------------------- *)
(* The proof hints emitted by the code generator for the subroutines         *)
(* madd_scan and dbl and the first accumulator (the same code in both        *)
(* functions).                                                               *)
(* ------------------------------------------------------------------------- *)

let c448_madd_scan_hints = [
  ("LEND", 20, [], [1; 320], "T3");
  ("LEND", 40, [], [1; 384], "T4");
  ("MBEG", 41, [], [0; 0; 0; 0; 256; 1; 128], "T0=X*SX");
  ("MCOL", 110, ["X8"; "X5"], [0], "");
  ("MCOL", 112, ["X6"; "X4"], [4], "");
  ("MCOL", 177, ["X9"; "X3"], [1], "");
  ("MCOL", 181, ["X5"; "X2"], [5], "");
  ("MCOL", 245, ["X11"; "X3"], [2], "");
  ("MCOL", 249, ["X7"; "X2"], [6], "");
  ("MCOL", 311, ["X10"; "X3"], [3], "");
  ("MCOL", 316, ["X10"; "X2"], [7], "");
  ("MFIN", 326, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 328, [], [1; 128], "T0");
  ("MBEG", 329, [], [0; 0; 64; 0; 320; 1; 192], "T1=Y*SY");
  ("MCOL", 398, ["X6"; "X3"], [0], "");
  ("MCOL", 400, ["X4"; "X2"], [4], "");
  ("MCOL", 464, ["X9"; "X3"], [1], "");
  ("MCOL", 468, ["X7"; "X2"], [5], "");
  ("MCOL", 532, ["X11"; "X3"], [2], "");
  ("MCOL", 536, ["X8"; "X2"], [6], "");
  ("MCOL", 598, ["X10"; "X3"], [3], "");
  ("MCOL", 603, ["X10"; "X2"], [7], "");
  ("MFIN", 613, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 615, [], [1; 192], "T1");
  ("MBEG", 616, [], [0; 0; 192; 0; 384; 1; 256], "T2=T*SK");
  ("MCOL", 685, ["X6"; "X3"], [0], "");
  ("MCOL", 687, ["X4"; "X2"], [4], "");
  ("MCOL", 751, ["X9"; "X3"], [1], "");
  ("MCOL", 755, ["X7"; "X2"], [5], "");
  ("MCOL", 819, ["X11"; "X3"], [2], "");
  ("MCOL", 823, ["X8"; "X2"], [6], "");
  ("MCOL", 885, ["X10"; "X3"], [3], "");
  ("MCOL", 890, ["X10"; "X2"], [7], "");
  ("MFIN", 900, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 902, [], [1; 256], "T2");
  ("MBEG", 903, [], [0; 1; 320; 1; 384; 1; 448], "T5=T3*T4");
  ("MCOL", 972, ["X6"; "X3"], [0], "");
  ("MCOL", 974, ["X4"; "X2"], [4], "");
  ("MCOL", 1038, ["X9"; "X3"], [1], "");
  ("MCOL", 1042, ["X7"; "X2"], [5], "");
  ("MCOL", 1106, ["X11"; "X3"], [2], "");
  ("MCOL", 1110, ["X8"; "X2"], [6], "");
  ("MCOL", 1172, ["X10"; "X3"], [3], "");
  ("MCOL", 1177, ["X10"; "X2"], [7], "");
  ("MFIN", 1187, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 1189, [], [1; 448], "T5");
  ("LEND", 1231, [], [1; 320], "T3");
  ("LEND", 1231, [], [1; 384], "T4");
  ("LEND", 1259, [], [0; 448], "T6");
  ("LC", 1275, ["X6"; "X4"], [], "");
  ("LC", 1281, ["X5"; "X4"], [], "");
  ("LC", 1290, ["X7"; "X4"], [], "");
  ("LC", 1296, ["X8"; "X4"], [], "");
  ("LC", 1306, ["X4"; "X3"], [], "");
  ("LC", 1312, ["X7"; "X3"], [], "");
  ("LC", 1321, ["X8"; "X3"], [], "");
  ("LC", 1327, ["X3"; "X2"], [], "");
  ("LEND", 1332, [], [1; 256], "E");
  ("MBEG", 1333, [], [0; 1; 256; 1; 320; 0; 0], "X=T2*T3");
  ("MCOL", 1402, ["X6"; "X3"], [0], "");
  ("MCOL", 1404, ["X4"; "X2"], [4], "");
  ("MCOL", 1468, ["X9"; "X3"], [1], "");
  ("MCOL", 1472, ["X7"; "X2"], [5], "");
  ("MCOL", 1536, ["X11"; "X3"], [2], "");
  ("MCOL", 1540, ["X8"; "X2"], [6], "");
  ("MCOL", 1602, ["X10"; "X3"], [3], "");
  ("MCOL", 1607, ["X10"; "X2"], [7], "");
  ("MFIN", 1617, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 1619, [], [0; 0], "X");
  ("MBEG", 1620, [], [0; 1; 384; 0; 448; 0; 64], "Y=T4*T6");
  ("MCOL", 1689, ["X6"; "X3"], [0], "");
  ("MCOL", 1691, ["X4"; "X2"], [4], "");
  ("MCOL", 1755, ["X9"; "X3"], [1], "");
  ("MCOL", 1759, ["X7"; "X2"], [5], "");
  ("MCOL", 1825, ["X11"; "X3"], [2], "");
  ("MCOL", 1829, ["X8"; "X2"], [6], "");
  ("MCOL", 1891, ["X10"; "X3"], [3], "");
  ("MCOL", 1896, ["X10"; "X2"], [7], "");
  ("MFIN", 1906, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 1908, [], [0; 64], "Y");
  ("MBEG", 1909, [], [0; 1; 320; 1; 384; 0; 128], "Z=T3*T4");
  ("MCOL", 1978, ["X6"; "X3"], [0], "");
  ("MCOL", 1980, ["X4"; "X2"], [4], "");
  ("MCOL", 2044, ["X9"; "X3"], [1], "");
  ("MCOL", 2048, ["X7"; "X2"], [5], "");
  ("MCOL", 2112, ["X11"; "X3"], [2], "");
  ("MCOL", 2116, ["X8"; "X2"], [6], "");
  ("MCOL", 2178, ["X10"; "X3"], [3], "");
  ("MCOL", 2183, ["X10"; "X2"], [7], "");
  ("MFIN", 2193, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 2195, [], [0; 128], "Z");
  ("MBEG", 2196, [], [0; 1; 256; 0; 448; 0; 192], "T=T2*T6");
  ("MCOL", 2265, ["X6"; "X3"], [0], "");
  ("MCOL", 2267, ["X4"; "X2"], [4], "");
  ("MCOL", 2331, ["X9"; "X3"], [1], "");
  ("MCOL", 2335, ["X7"; "X2"], [5], "");
  ("MCOL", 2399, ["X11"; "X3"], [2], "");
  ("MCOL", 2403, ["X8"; "X2"], [6], "");
  ("MCOL", 2465, ["X10"; "X3"], [3], "");
  ("MCOL", 2470, ["X10"; "X2"], [7], "");
  ("MFIN", 2480, ["X5"; "X2"; "X4"; "X3"], [], "");
  ("MEND", 2482, [], [0; 192], "T")
];;

let c448_dbl_hints = [
  ("LEND", 20, [], [1; 320], "T3");
  ("MBEG", 21, [], [1; 0; 0; 0; 0; 1; 128], "T0=X^2");
  ("MCOL", 86, ["X5"; "X2"], [0], "");
  ("MCOL", 88, ["X4"; "X1"], [4], "");
  ("MCOL", 128, ["X8"; "X2"], [1], "");
  ("MCOL", 132, ["X6"; "X1"], [5], "");
  ("MCOL", 181, ["X10"; "X2"], [2], "");
  ("MCOL", 185, ["X7"; "X1"], [6], "");
  ("MCOL", 217, ["X11"; "X2"], [3], "");
  ("MCOL", 222, ["X9"; "X1"], [7], "");
  ("MFIN", 232, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 234, [], [1; 128], "T0");
  ("MBEG", 235, [], [1; 0; 64; 0; 64; 1; 192], "T1=Y^2");
  ("MCOL", 300, ["X5"; "X2"], [0], "");
  ("MCOL", 302, ["X4"; "X1"], [4], "");
  ("MCOL", 342, ["X8"; "X2"], [1], "");
  ("MCOL", 346, ["X6"; "X1"], [5], "");
  ("MCOL", 395, ["X10"; "X2"], [2], "");
  ("MCOL", 399, ["X7"; "X1"], [6], "");
  ("MCOL", 431, ["X11"; "X2"], [3], "");
  ("MCOL", 436, ["X9"; "X1"], [7], "");
  ("MFIN", 446, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 448, [], [1; 192], "T1");
  ("MBEG", 449, [], [1; 0; 128; 0; 128; 1; 256], "T2=Z^2");
  ("MCOL", 514, ["X5"; "X2"], [0], "");
  ("MCOL", 516, ["X4"; "X1"], [4], "");
  ("MCOL", 556, ["X8"; "X2"], [1], "");
  ("MCOL", 560, ["X6"; "X1"], [5], "");
  ("MCOL", 609, ["X10"; "X2"], [2], "");
  ("MCOL", 613, ["X7"; "X1"], [6], "");
  ("MCOL", 645, ["X11"; "X2"], [3], "");
  ("MCOL", 650, ["X9"; "X1"], [7], "");
  ("MFIN", 660, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 662, [], [1; 256], "T2");
  ("MBEG", 663, [], [1; 1; 320; 1; 320; 1; 384], "T4=T3^2");
  ("MCOL", 728, ["X5"; "X2"], [0], "");
  ("MCOL", 730, ["X4"; "X1"], [4], "");
  ("MCOL", 770, ["X8"; "X2"], [1], "");
  ("MCOL", 774, ["X6"; "X1"], [5], "");
  ("MCOL", 823, ["X10"; "X2"], [2], "");
  ("MCOL", 827, ["X7"; "X1"], [6], "");
  ("MCOL", 859, ["X11"; "X2"], [3], "");
  ("MCOL", 864, ["X9"; "X1"], [7], "");
  ("MFIN", 874, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 876, [], [1; 384], "T4");
  ("LEND", 918, [], [1; 320], "T3");
  ("LEND", 918, [], [1; 448], "T5");
  ("LC", 934, ["X5"; "X3"], [], "");
  ("LC", 940, ["X4"; "X3"], [], "");
  ("LC", 949, ["X6"; "X3"], [], "");
  ("LC", 955, ["X7"; "X3"], [], "");
  ("LC", 965, ["X6"; "X3"], [], "");
  ("LC", 971, ["X7"; "X3"], [], "");
  ("LC", 980, ["X8"; "X3"], [], "");
  ("LC", 986, ["X9"; "X3"], [], "");
  ("LEND", 991, [], [0; 448], "E");
  ("LC", 1000, ["X5"; "X3"], [], "");
  ("LC", 1007, ["X4"; "X3"], [], "");
  ("LC", 1017, ["X6"; "X3"], [], "");
  ("LC", 1024, ["X7"; "X3"], [], "");
  ("LC", 1035, ["X3"; "X2"], [], "");
  ("LC", 1042, ["X6"; "X2"], [], "");
  ("LC", 1052, ["X7"; "X2"], [], "");
  ("LC", 1059, ["X2"; "X1"], [], "");
  ("LEND", 1064, [], [1; 384], "F");
  ("MBEG", 1065, [], [0; 0; 448; 1; 384; 0; 0], "X=T6*T4");
  ("MCOL", 1134, ["X5"; "X2"], [0], "");
  ("MCOL", 1136, ["X3"; "X1"], [4], "");
  ("MCOL", 1200, ["X8"; "X2"], [1], "");
  ("MCOL", 1204, ["X6"; "X1"], [5], "");
  ("MCOL", 1268, ["X10"; "X2"], [2], "");
  ("MCOL", 1272, ["X7"; "X1"], [6], "");
  ("MCOL", 1334, ["X9"; "X2"], [3], "");
  ("MCOL", 1339, ["X9"; "X1"], [7], "");
  ("MFIN", 1349, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 1351, [], [0; 0], "X");
  ("MBEG", 1352, [], [0; 1; 320; 1; 448; 0; 64], "Y=T3*T5");
  ("MCOL", 1421, ["X5"; "X2"], [0], "");
  ("MCOL", 1423, ["X3"; "X1"], [4], "");
  ("MCOL", 1487, ["X8"; "X2"], [1], "");
  ("MCOL", 1491, ["X6"; "X1"], [5], "");
  ("MCOL", 1555, ["X10"; "X2"], [2], "");
  ("MCOL", 1559, ["X7"; "X1"], [6], "");
  ("MCOL", 1621, ["X9"; "X2"], [3], "");
  ("MCOL", 1626, ["X9"; "X1"], [7], "");
  ("MFIN", 1636, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 1638, [], [0; 64], "Y");
  ("MBEG", 1639, [], [0; 1; 320; 1; 384; 0; 128], "Z=T3*T4");
  ("MCOL", 1708, ["X5"; "X2"], [0], "");
  ("MCOL", 1710, ["X3"; "X1"], [4], "");
  ("MCOL", 1774, ["X8"; "X2"], [1], "");
  ("MCOL", 1778, ["X6"; "X1"], [5], "");
  ("MCOL", 1842, ["X10"; "X2"], [2], "");
  ("MCOL", 1846, ["X7"; "X1"], [6], "");
  ("MCOL", 1908, ["X9"; "X2"], [3], "");
  ("MCOL", 1913, ["X9"; "X1"], [7], "");
  ("MFIN", 1923, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 1925, [], [0; 128], "Z");
  ("MBEG", 1926, [], [0; 0; 448; 1; 448; 0; 192], "T=T6*T5");
  ("MCOL", 1995, ["X5"; "X2"], [0], "");
  ("MCOL", 1997, ["X3"; "X1"], [4], "");
  ("MCOL", 2061, ["X8"; "X2"], [1], "");
  ("MCOL", 2065, ["X6"; "X1"], [5], "");
  ("MCOL", 2129, ["X10"; "X2"], [2], "");
  ("MCOL", 2133, ["X7"; "X1"], [6], "");
  ("MCOL", 2195, ["X9"; "X2"], [3], "");
  ("MCOL", 2200, ["X9"; "X1"], [7], "");
  ("MFIN", 2210, ["X4"; "X1"; "X3"; "X2"], [], "");
  ("MEND", 2212, [], [0; 192], "T")
];;

let c448_initacc_hints = [
  ("LC", 3, ["X6"; "X4"], [], "");
  ("LC", 6, ["X5"; "X4"], [], "");
  ("LC", 10, ["X7"; "X4"], [], "");
  ("LC", 13, ["X8"; "X4"], [], "");
  ("LC", 18, ["X7"; "X4"], [], "");
  ("LC", 21, ["X8"; "X4"], [], "");
  ("LC", 25, ["X9"; "X4"], [], "");
  ("LC", 28, ["X10"; "X4"], [], "");
  ("LEND", 33, [], [0; 0], "X");
  ("MBEG", 47, [], [0; 0; 256; 0; 320; 0; 192], "T=SX*SY");
  ("MCOL", 116, ["X8"; "X5"], [0], "");
  ("MCOL", 118, ["X6"; "X4"], [4], "");
  ("MCOL", 182, ["X11"; "X5"], [1], "");
  ("MCOL", 186, ["X9"; "X4"], [5], "");
  ("MCOL", 250, ["X13"; "X5"], [2], "");
  ("MCOL", 254, ["X10"; "X4"], [6], "");
  ("MCOL", 316, ["X12"; "X5"], [3], "");
  ("MCOL", 321, ["X12"; "X4"], [7], "");
  ("MFIN", 331, ["X7"; "X4"; "X6"; "X5"], [], "");
  ("MEND", 333, [], [0; 192], "T")
];;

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

(* The first accumulator from the first selection: X = SX carry-normalized, *)
(* Y = SY, Z = 1, T = SX * SY.                                              *)

let c448_initacc_goal mc = vsubst [mc,`mc:byte list`]
 `!st stackpointer sx sy pc.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,1332) (stackpointer,512) /\
     nonoverlapping (word pc,1332) (st,512) /\
     nonoverlapping (st,512) (stackpointer,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               bignum_from_memory (word_add st (word 256),8) s = sx /\
               bignum_from_memory (word_add st (word 320),8) s = sy /\
               r56_bounded 144115188075855870 sx /\
               r56_bounded 72057594037927935 sy)
          (\s. read PC s = word(pc + 1332) /\
               r56_bounded 72058693549555711 (bignum_from_memory (st,8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 64),8) s) /\
               bignum_from_memory (word_add st (word 128),8) s = 1 /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 192),8) s) /\
               (&(r56_value(bignum_from_memory (st,8) s)):int ==
                &(r56_value sx)) (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 64),8) s)):int ==
                &(r56_value sy)) (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 192),8) s)):int ==
                &(r56_value sx) * &(r56_value sy)) (mod &p_448))
          (MAYCHANGE [PC; X4; X5; X6; X7; X8; X9; X10; X11; X12; X13; X14;
                      X15; X16; X17; X19; X20; X21; X22; X23; X24; X25; X26;
                      X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(st,256)])`;;

let C448_INITACC_FINISH_TAC : tactic = fun (asl,w as gl) ->
  let is_one c = is_eq c && rhs c = `1` in
  let ones = filter is_one (conjuncts w) in
  (SUBGOAL_THEN (list_mk_conj ones) ASSUME_TAC THENL
    [CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
     ASM_REWRITE_TAC[bignum_of_wordlist] THEN
     CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
     ASM_REWRITE_TAC[] THEN R56_FINISH_TAC]) gl;;

let C448_INITACC_TAC execth =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "sx_"
   `bignum_from_memory (word_add st (word 256),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "sy_"
   `bignum_from_memory (word_add st (word 320),8) s0` THEN
  MAP_EVERY (fun v ->
             FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
                 is_eq(concl th) && rand(concl th) = v)))
    [`sx:num`; `sy:num`] THEN
  R56_EXPAND_BOUNDS_TAC THEN
  (fun g -> r56_fe := [("SX", c448_r56_atoms "sx_");
                       ("SY", c448_r56_atoms "sy_")];
            r56_m := 0; lc_count := 0; lin_count := 0; lc_atoms := [];
            n28_reset(); ALL_TAC g) THEN
  R56N_HINTS_TAC execth 0 c448_initacc_hints THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  C448_INITACC_FINISH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The madd_scan subroutine: ACC := ACC + SEL (mixed addition, ACC at        *)
(* X0 = st, SEL at st + 256) while the scan of the window at X1 = row        *)
(* selects the next SEL (entry bf - 1, negated if nb).                       *)
(* ------------------------------------------------------------------------- *)

let c448_madd_goal mc = vsubst [mc,`mc:byte list`]
 `!st stackpointer row tt bf nb x y z t sx sy sk
                       pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,13312) (stackpointer,512) /\
     nonoverlapping (word pc,13312) (st,512) /\
     nonoverlapping (st,512) (stackpointer,512) /\
     nonoverlapping (row,6144) (st,512) /\
     nonoverlapping (row,6144) (stackpointer,512) /\
     1 <= val bf /\ val bf <= 32
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X1 s = row /\ read X2 s = bf /\
               read X3 s = word_neg(word(bitval nb)) /\
               read X30 s = returnaddress /\
               read (memory :> bytes(row,6144)) s = tt /\
               bignum_from_memory (st,8) s = x /\
               bignum_from_memory (word_add st (word 64),8) s = y /\
               bignum_from_memory (word_add st (word 128),8) s = z /\
               bignum_from_memory (word_add st (word 192),8) s = t /\
               bignum_from_memory (word_add st (word 256),8) s = sx /\
               bignum_from_memory (word_add st (word 320),8) s = sy /\
               bignum_from_memory (word_add st (word 384),8) s = sk /\
               r56_bounded 72058693549555711 x /\
               r56_bounded 72058693549555711 y /\
               r56_bounded 72058693549555711 z /\
               r56_bounded 72058693549555711 t /\
               r56_bounded 144115188075855870 sx /\
               r56_bounded 72057594037927935 sy /\
               r56_bounded 144115188075855870 sk)
          (\s. read PC s = returnaddress /\
               r56_bounded 72058693549555711 (bignum_from_memory (st,8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 64),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 128),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 192),8) s) /\
               (&(r56_value(bignum_from_memory (st,8) s)):int ==
                ((&(r56_value x) + &(r56_value y)) *
                 (&(r56_value sx) + &(r56_value sy)) -
                 (&(r56_value x) * &(r56_value sx) +
                  &(r56_value y) * &(r56_value sy))) *
                (&(r56_value z) - &(r56_value t) * &(r56_value sk)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 64),8) s)):int ==
                (&(r56_value z) + &(r56_value t) * &(r56_value sk)) *
                (&(r56_value y) * &(r56_value sy) -
                 &(r56_value x) * &(r56_value sx)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 128),8) s)):int ==
                (&(r56_value z) - &(r56_value t) * &(r56_value sk)) *
                (&(r56_value z) + &(r56_value t) * &(r56_value sk)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 192),8) s)):int ==
                ((&(r56_value x) + &(r56_value y)) *
                 (&(r56_value sx) + &(r56_value sy)) -
                 (&(r56_value x) * &(r56_value sx) +
                  &(r56_value y) * &(r56_value sy))) *
                (&(r56_value y) * &(r56_value sy) -
                 &(r56_value x) * &(r56_value sx)))
               (mod &p_448) /\
               bignum_from_memory (word_add st (word 256),8) s =
               c448_selx tt (val bf - 1) nb /\
               bignum_from_memory (word_add st (word 320),8) s =
               c448_sely tt (val bf - 1) /\
               bignum_from_memory (word_add st (word 384),8) s =
               c448_selk tt (val bf - 1) nb)
          (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                      X25; X26; X27; X28; X29] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                      Q20; Q21; Q22; Q23; Q24; Q25] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(st,512)])`;;

(* Up to the start of the stepping. *)
let C448_MADD_INTRO_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  (fun g -> c448_bf_th := snd(find (fun (_,th) ->
      can (term_match [] `1 <= val(b:int64)`) (concl th)) (fst g));
            ALL_TAC g) THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (st,8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `bignum_from_memory (word_add st (word 64),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `bignum_from_memory (word_add st (word 128),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "t_"
   `bignum_from_memory (word_add st (word 192),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "sx_"
   `bignum_from_memory (word_add st (word 256),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "sy_"
   `bignum_from_memory (word_add st (word 320),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "sk_"
   `bignum_from_memory (word_add st (word 384),8) s0` THEN
  MAP_EVERY (fun v ->
             FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
                 is_eq(concl th) && rand(concl th) = v)))
    [`x:num`; `y:num`; `z:num`; `t:num`; `sx:num`; `sy:num`; `sk:num`] THEN
  R56_EXPAND_BOUNDS_TAC THEN
  (fun g -> r56_fe := [("X", c448_r56_atoms "x_"); ("Y", c448_r56_atoms "y_");
                       ("Z", c448_r56_atoms "z_"); ("T", c448_r56_atoms "t_");
                       ("SX", c448_r56_atoms "sx_");
                       ("SY", c448_r56_atoms "sy_");
                       ("SK", c448_r56_atoms "sk_")];
            r56_m := 0; lc_count := 0; lin_count := 0; lc_atoms := [];
            n28_reset(); ALL_TAC g);;

let C448_MADD_FINISH_TAC : tactic = fun (asl,w as gl) ->
  let is_sel c =
    is_eq c &&
    (match rhs c with
       Comb(Comb(Comb(Const(("c448_selx"|"c448_selk"),_),_),_),_) -> true
     | Comb(Comb(Const("c448_sely",_),_),_) -> true
     | _ -> false) in
  let sels = filter is_sel (conjuncts w) in
  (SUBGOAL_THEN (list_mk_conj sels) ASSUME_TAC THENL
    [C448_SEL_FINISH_TAC; ASM_REWRITE_TAC[] THEN R56_FINISH_TAC]) gl;;

let C448_MADD_TAC execth =
  C448_MADD_INTRO_TAC THEN
  R56S_HINTS_TAC execth 0 c448_madd_scan_hints THEN
  C448_SCAN_STEPS_TAC execth [2483] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  C448_MADD_FINISH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The select subroutine: the scan only (entry bf - 1 of the window at       *)
(* X1 = row, negated if nb, stored at st + 256).                             *)
(* ------------------------------------------------------------------------- *)

let c448_select_goal mc = vsubst [mc,`mc:byte list`]
 `!st row tt bf nb pc returnaddress.
     nonoverlapping (word pc,3396) (st,512) /\
     nonoverlapping (row,6144) (st,512) /\
     1 <= val bf /\ val bf <= 32
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read X1 s = row /\ read X2 s = bf /\
               read X3 s = word_neg(word(bitval nb)) /\
               read X30 s = returnaddress /\
               read (memory :> bytes(row,6144)) s = tt)
          (\s. read PC s = returnaddress /\
               bignum_from_memory (word_add st (word 256),8) s =
               c448_selx tt (val bf - 1) nb /\
               bignum_from_memory (word_add st (word 320),8) s =
               c448_sely tt (val bf - 1) /\
               bignum_from_memory (word_add st (word 384),8) s =
               c448_selk tt (val bf - 1) nb)
          (MAYCHANGE [PC; X2; X3] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                      Q20; Q21; Q22; Q23; Q24; Q25] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add st (word 256),192)])`;;

let C448_SCAN_INTRO_TAC =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  (fun g -> c448_bf_th := snd(find (fun (_,th) ->
      can (term_match [] `1 <= val(b:int64)`) (concl th)) (fst g));
            ALL_TAC g) THEN
  ENSURES_INIT_TAC "s0";;

let C448_SELECT_TAC execth =
  C448_SCAN_INTRO_TAC THEN
  C448_SCAN_STEPS_TAC execth (1--4) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  C448_SEL_FINISH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The dbl subroutine: the doubling of the accumulator (X, Y, Z at           *)
(* X0 = st, projective) to extended coordinates (X, Y, Z, T).                *)
(* ------------------------------------------------------------------------- *)

let c448_dbl_goal mc = vsubst [mc,`mc:byte list`]
 `!st stackpointer x y z pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,8852) (stackpointer,512) /\
     nonoverlapping (word pc,8852) (st,512) /\
     nonoverlapping (st,512) (stackpointer,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X30 s = returnaddress /\
               bignum_from_memory (st,8) s = x /\
               bignum_from_memory (word_add st (word 64),8) s = y /\
               bignum_from_memory (word_add st (word 128),8) s = z /\
               r56_bounded 72058693549555711 x /\
               r56_bounded 72058693549555711 y /\
               r56_bounded 72058693549555711 z)
          (\s. read PC s = returnaddress /\
               r56_bounded 72058693549555711 (bignum_from_memory (st,8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 64),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 128),8) s) /\
               r56_bounded 72058693549555711
                 (bignum_from_memory (word_add st (word 192),8) s) /\
               (&(r56_value(bignum_from_memory (st,8) s)):int ==
                ((&(r56_value x) + &(r56_value y)) pow 2 -
                 (&(r56_value x) pow 2 + &(r56_value y) pow 2)) *
                (&2 * &(r56_value z) pow 2 -
                 (&(r56_value x) pow 2 + &(r56_value y) pow 2)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 64),8) s)):int ==
                (&(r56_value x) pow 2 + &(r56_value y) pow 2) *
                (&(r56_value y) pow 2 - &(r56_value x) pow 2))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 128),8) s)):int ==
                (&(r56_value x) pow 2 + &(r56_value y) pow 2) *
                (&2 * &(r56_value z) pow 2 -
                 (&(r56_value x) pow 2 + &(r56_value y) pow 2)))
               (mod &p_448) /\
               (&(r56_value(bignum_from_memory
                  (word_add st (word 192),8) s)):int ==
                ((&(r56_value x) + &(r56_value y)) pow 2 -
                 (&(r56_value x) pow 2 + &(r56_value y) pow 2)) *
                (&(r56_value y) pow 2 - &(r56_value x) pow 2))
               (mod &p_448))
          (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                      X25; X26; X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(st,256);
                      memory :> bytes(word_add st (word 448),64)])`;;

let C448_DBL_TAC execth =
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; SOME_FLAGS] THEN REPEAT STRIP_TAC THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `bignum_from_memory (st,8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `bignum_from_memory (word_add st (word 64),8) s0` THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `bignum_from_memory (word_add st (word 128),8) s0` THEN
  MAP_EVERY (fun v ->
             FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
                 is_eq(concl th) && rand(concl th) = v)))
    [`x:num`; `y:num`; `z:num`] THEN
  R56_EXPAND_BOUNDS_TAC THEN
  (fun g -> r56_fe := [("X", c448_r56_atoms "x_"); ("Y", c448_r56_atoms "y_");
                       ("Z", c448_r56_atoms "z_")];
            r56_m := 0; lc_count := 0; lin_count := 0; lc_atoms := [];
            n28_reset(); ALL_TAC g) THEN
  R56N_HINTS_TAC execth 0 c448_dbl_hints THEN
  N28_STEPS_TAC execth [2213] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  R56_FINISH_TAC;;

(* The clamping of the x448 scalar (copied from the x86 proofs). *)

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
(* The main code of the comb (edwards448_scalarmulbase_alt and, with the     *)
(* clamping recode and the u-coordinate end, curve448_x448base_alt), from    *)
(* pc + 0x1c to the epilogue, with SP = stackpointer + 304 (the inverse      *)
(* uses the 304 bytes below it). Frame, relative to stackpointer: SP area    *)
(* 304..816 (scratch of the subroutines), x0 = 816: ACC X, Y, Z, T at 816,   *)
(* 880, 944, 1008, SEL X, Y, K at 1072, 1136, 1200, T6 at 1264, the scalar   *)
(* word w at 1328, res at 1400, the table pointer at 1408, the round counter *)
(* at 1416 and the 7-word Z (X for x448), then its inverse, at 1424.         *)
(*                                                                           *)
(* The offsets in the code are those of edwards448_scalarmulbase_alt; for    *)
(* curve448_x448base_alt the main code from the end of the recode on is 8    *)
(* bytes later (c448_sh) and the subroutines are at other offsets.           *)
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

let c448_selfact jt m =
  list_mk_comb(`c448_selrep`,
   [c448_zpow (list_mk_comb(`edwards448_comb_comb`,
                            [c448_wt jt; mk_small_numeral m; `14`]));
    c448_tuple (map c448_rd [1072;1136;1200])]);;

let c448_table_t cfg = rand(lhand(fst(dest_imp(snd(strip_forall
                         (concl cfg.c448_winsel))))));;

let c448_mid cfg loop jj acc sel =
  mk_abs(`s:armstate`,
    list_mk_conj(c448_common loop (c448_table_t cfg) @
                 [mk_eq(c448_rd 1328,c448_wt jj)] @
                 (match acc with Some a -> [c448_accfact a] | None -> []) @
                 (match sel with Some(jt,m) -> [c448_selfact jt m]
                               | None -> [])));;

(* The loop invariant at the loop head and at the branch of iteration j,     *)
(* which does round 14 - (j + 1).                                            *)

let c448_pq cfg =
  list_mk_abs([`j:num`; `s:armstate`],
   mk_conj(list_mk_conj(c448_common true (c448_table_t cfg) @
                        [mk_eq(c448_rd 1328,c448_wt `j + 1`);
                         c448_accfact (c448_zpow (c448_accv `j:num` 0));
                         c448_selfact `j + 1` 4]),
           `read CF s <=> ~(j = 14)`));;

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

let c448_window_th cfg m =
  GEN `s:armstate`
   (REWRITE_RULE[WORD_ADD_0]
     (CONV_RULE NUM_REDUCE_CONV
       (SPECL [`s:armstate`; `word tables:int64`; c448_table_t cfg;
               mk_small_numeral m] C448_WIN_READ)));;

let C448_WINDOW_TAC cfg m =
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (c448_window_th cfg m));;

let C448_DIGIT_SIM_TAC cfg m off wt n =
  let mc,th = cfg.c448_digits.(m) in
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448_cmc,cfg.c448_cexec,c448_o cfg off,mc,th)
   [`read SP s`; wt; `word tables:int64`; c448_pco cfg off] n;;

let c448_neg wt m =
  list_mk_comb(`edwards448_comb_neg`,[wt; mk_small_numeral m; `14`]);;

let C448_SELECT_SIM_TAC cfg wt m n =
  let off,_,_,_ = cfg.c448_subs and mc,th = cfg.c448_select in
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448_cmc,cfg.c448_cexec,off,mc,th)
   [`word_add stackpointer (word 816):int64`; `read X1 s`;
    `read (memory :> bytes(read X1 s,6144)) s`; `read X2 s`;
    c448_neg wt m; c448_pcp off; `read X30 s`] n;;

let C448_MADD_SIM_TAC cfg wt m n =
  let _,off,_,_ = cfg.c448_subs and mc,th = cfg.c448_madd in
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448_cmc,cfg.c448_cexec,off,mc,th)
   ([`word_add stackpointer (word 816):int64`; `read SP s`; `read X1 s`;
     `read (memory :> bytes(read X1 s,6144)) s`; `read X2 s`;
     c448_neg wt m] @
    map c448_rd [816;880;944;1008;1072;1136;1200] @
    [c448_pcp off; `read X30 s`]) n;;

let C448_DBL_SIM_TAC cfg n =
  let _,_,off,_ = cfg.c448_subs and mc,th = cfg.c448_dbl in
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448_cmc,cfg.c448_cexec,off,mc,th)
   ([`word_add stackpointer (word 816):int64`; `read SP s`] @
    map c448_rd [816;880;944] @
    [c448_pcp off; `read X30 s`]) n;;

(* After a selection into SEL (state sv) of block m of the scalar word wt:   *)
(* abbreviate the SEL reads as xu, yu, ku and add their representation       *)
(* (then drop the selection facts, which would rewrite xu, yu, ku back).     *)

let C448_SEL_REP_TAC cfg sv wt m =
  let mt = mk_small_numeral m in
  RULE_ASSUM_TAC(REWRITE_RULE[ADD_SUB]) THEN
  C448_ABBREV_READS_TAC sv (c448_sel_names "u") THEN
  SUBGOAL_THEN
   (list_mk_comb(`c448_selrep`,
     [c448_zpow(list_mk_comb(`edwards448_comb_comb`,[wt; mt; `14`]));
      `(xu,yu,ku):num#num#num`]))
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [sv; `word tables:int64`; mt; wt] cfg.c448_winsel) THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) &&
    mem (lhs(concl th)) [`xu:num`; `yu:num`; `ku:num`])));;

(* A selection segment: the digit code at off, the call, the selection. *)

let C448_SEL_SEG_TAC cfg off jsel msel =
  let wt = c448_wt jsel in
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate` (c448_acc_names "a") THEN
  C448_DIGIT_SIM_TAC cfg msel off wt 1 THEN
  C448_IDX_TAC wt msel THEN
  ARM_STEPS_TAC cfg.c448_cexec [2] THEN
  C448_WINDOW_TAC cfg msel THEN
  C448_SELECT_SIM_TAC cfg wt msel 3 THEN
  C448_SEL_REP_TAC cfg `s3:armstate` wt msel THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* A mixed addition segment: the digit code at off (block msel of the word   *)
(* 2^jsel * u), the call, the addition of SEL (the lemma instance addth)     *)
(* with the scan of the next entry.                                          *)

let C448_ANTS_TAC =
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC));
    DISCH_TAC];;

let C448_MADD_SEG_TAC cfg off jsel msel addth =
  let wt = c448_wt jsel in
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate`
   (c448_acc_names "a" @ c448_sel_names "t") THEN
  C448_REP_BOUNDS_TAC THEN
  C448_DIGIT_SIM_TAC cfg msel off wt 1 THEN
  C448_IDX_TAC wt msel THEN
  ARM_STEPS_TAC cfg.c448_cexec [2] THEN
  C448_WINDOW_TAC cfg msel THEN
  C448_MADD_SIM_TAC cfg wt msel 3 THEN
  C448_SEL_REP_TAC cfg `s3:armstate` wt msel THEN
  C448_ABBREV_READS_TAC `s3:armstate` (c448_acc_names "b") THEN
  SUBGOAL_THEN `c448_maddpost (xa,ya,za,wa) (xt,yt,kt) (xb,yb,zb,wb)`
  ASSUME_TAC THENL
   [REWRITE_TAC[c448_maddpost] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC addth THEN C448_ANTS_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let c448_vars4 p = map (fun v -> mk_var(v^p,`:num`)) ["x";"y";"z";"w"];;
let c448_vars3 p = map (fun v -> mk_var(v^p,`:num`)) ["x";"y";"k"];;

let c448_addth jj m =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (SPECL ([`u:num`; jj; mk_small_numeral m] @ c448_vars4 "a" @
           c448_vars3 "t" @ c448_vars4 "b") C448_ADD_STEP_W);;

let c448_topth =
  SPECL ([`u:num`; `j:num`] @ c448_vars4 "a" @ c448_vars3 "t" @
         c448_vars4 "b") C448_ADD_TOP_W;;

(* The first accumulator from the first selection (Z = 1). *)

let C448_INITACC_SEG_TAC cfg =
  let mc,th = cfg.c448_initacc in
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate` (c448_sel_names "t") THEN
  C448_REP_BOUNDS_TAC THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448_cmc,cfg.c448_cexec,c448_o cfg 0x1b0,mc,th)
   [`word_add stackpointer (word 816):int64`; `read SP s`; `xt:num`; `yt:num`;
    c448_pco cfg 0x1b0] 1 THEN
  C448_ABBREV_READS_TAC `s1:armstate` ["xb",816; "yb",880; "wb",1008] THEN
  SUBGOAL_THEN `c448_firstpost (xt,yt) (xb,yb,1,wb)` ASSUME_TAC THENL
   [REWRITE_TAC[c448_firstpost] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL ([`u:num`] @ c448_vars3 "t" @
                [`xb:num`; `yb:num`; `1`; `wb:num`])
                C448_FIRST_STEP_W) THEN
  C448_ANTS_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* The doubling at the head of the loop body. *)

let C448_DBL_SEG_TAC cfg =
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate`
   (c448_acc_names "a" @ c448_sel_names "t") THEN
  C448_REP_BOUNDS_TAC THEN
  ARM_STEPS_TAC cfg.c448_cexec [1] THEN
  C448_DBL_SIM_TAC cfg 2 THEN
  C448_ABBREV_READS_TAC `s2:armstate` (c448_acc_names "b") THEN
  SUBGOAL_THEN `c448_dblpost (xa,ya,za) (xb,yb,zb,wb)` ASSUME_TAC THENL
   [REWRITE_TAC[c448_dblpost] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL ([c448_accv `j:num` 0] @ c448_vars4 "a" @ c448_vars4 "b")
                C448_DOUBLE_STEP_W) THEN
  C448_ANTS_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* The doubling of the scalar word. *)

let C448_SHIFT_SEG_TAC cfg off jj =
  let mc,th = cfg.c448_shiftw in
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate`
   (c448_acc_names "a" @ c448_sel_names "t") THEN
  MP_TAC(SPECL [jj; `u:num`] C448_SHIFT_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448_cmc,cfg.c448_cexec,c448_o cfg off,mc,th)
   [`read SP s`; c448_wt jj; c448_pco cfg off] 1 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[EXP_ADD; EXP_1] THEN CONV_TAC NUM_RING;;

(* The scalar preparation and the table pointer. *)

let C448_INIT_TAC cfg =
  let mc,th = cfg.c448_recode in
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC cfg.c448_cexec [1] THEN
  ARM_SUBROUTINE_SIM_TAC
   (cfg.c448_cmc,cfg.c448_cexec,0x20,mc,th)
   [`read SP s`; `scalar:int64`; `n:num`; c448_pcp 0x20] 2 THEN
  ARM_STEPS_TAC cfg.c448_cexec (3--4) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC cfg.c448_cexec (5--6) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[EXP; MULT_CLAUSES];;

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

let C448_COUNTER_TAC cfg =
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate`
   (c448_acc_names "a" @ c448_sel_names "t") THEN
  MP_TAC(SPEC `j:num` C448_COUNTER_LEMMA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ARM_STEPS_TAC cfg.c448_cexec (1--3) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[VAL_WORD_1] THEN
  ASM_ARITH_TAC;;

let C448_LOOPINIT_TAC cfg =
  ENSURES_INIT_TAC "s0" THEN
  C448_ABBREV_READS_TAC `s0:armstate`
   (c448_acc_names "a" @ c448_sel_names "t") THEN
  ARM_STEPS_TAC cfg.c448_cexec (1--2) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WORD_SUB_0];;

(* Round 14 (before the loop). *)

let C448_ROUND14_TAC cfg =
  let z = `0` and z1 = `0 + 1` in
  let zp jj m = c448_zpow (c448_accv jj m) in
  ENSURES_SEQUENCE_TAC (c448_pco cfg 0x1b0)
   (c448_mid cfg false z None (Some(z,4))) THEN
  CONJ_TAC THENL [C448_SEL_SEG_TAC cfg 0x15c z 4; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (c448_pco cfg 0x6e4)
   (c448_mid cfg false z (Some(zp z 4)) None) THEN
  CONJ_TAC THENL [C448_INITACC_SEG_TAC cfg; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (c448_pco cfg 0x738)
   (c448_mid cfg false z (Some(zp z 4)) (Some(z,3))) THEN
  CONJ_TAC THENL [C448_SEL_SEG_TAC cfg 0x6e4 z 3; ALL_TAC] THEN
  MAP_EVERY (fun (m,off) ->
    ENSURES_SEQUENCE_TAC (c448_pco cfg (off + 84))
     (c448_mid cfg false z (Some(zp z m)) (Some(z,m - 1))) THEN
    CONJ_TAC THENL
     [C448_MADD_SEG_TAC cfg off z (m - 1) (c448_addth z m); ALL_TAC])
   [3,0x738; 2,0x78c; 1,0x7e0] THEN
  ENSURES_SEQUENCE_TAC (c448_pco cfg 0x878)
   (c448_mid cfg false z1 (Some(zp z 1)) (Some(z,0))) THEN
  CONJ_TAC THENL [C448_SHIFT_SEG_TAC cfg 0x834 z; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (c448_pco cfg 0x8cc)
   (c448_mid cfg false z1 (Some(zp z 0)) (Some(z1,4))) THEN
  CONJ_TAC THENL
   [C448_MADD_SEG_TAC cfg 0x878 z1 4 (c448_addth z 0); ALL_TAC] THEN
  C448_LOOPINIT_TAC cfg;;

(* The loop body: iteration j does round 14 - (j + 1). *)

let C448_BODY_TAC cfg =
  let jj = `j + 1` and jj1 = `(j + 1) + 1` in
  let zp jj m = c448_zpow (c448_accv jj m) in
  let a = zp `j:num` 0 in
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC (c448_pco cfg 0x8d8)
   (c448_mid cfg true jj
     (Some(list_mk_comb(`group_mul edwards448_group`,[a;a])))
       (Some(jj,4))) THEN
  CONJ_TAC THENL [C448_DBL_SEG_TAC cfg; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (c448_pco cfg 0x92c)
   (c448_mid cfg true jj (Some(zp jj 4)) (Some(jj,3))) THEN
  CONJ_TAC THENL [C448_MADD_SEG_TAC cfg 0x8d8 jj 3 c448_topth; ALL_TAC] THEN
  MAP_EVERY (fun (m,off) ->
    ENSURES_SEQUENCE_TAC (c448_pco cfg (off + 84))
     (c448_mid cfg true jj (Some(zp jj m)) (Some(jj,m - 1))) THEN
    CONJ_TAC THENL
     [C448_MADD_SEG_TAC cfg off jj (m - 1) (c448_addth jj m); ALL_TAC])
   [3,0x92c; 2,0x980; 1,0x9d4] THEN
  ENSURES_SEQUENCE_TAC (c448_pco cfg 0xa6c)
   (c448_mid cfg true jj1 (Some(zp jj 1)) (Some(jj,0))) THEN
  CONJ_TAC THENL [C448_SHIFT_SEG_TAC cfg 0xa28 jj; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC (c448_pco cfg 0xac0)
   (c448_mid cfg true jj1 (Some(zp jj 0)) (Some(jj1,4))) THEN
  CONJ_TAC THENL
   [C448_MADD_SEG_TAC cfg 0xa6c jj1 4 (c448_addth jj 0); ALL_TAC] THEN
  C448_COUNTER_TAC cfg;;

let C448_BACKEDGE_TAC cfg =
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC cfg.c448_cexec [1] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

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
(* The main theorem.                                                         *)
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

let C448_PRE_TAC cfg =
  ENSURES_SEQUENCE_TAC (c448_pco cfg 0x15c)
   (c448_mid cfg false `0` None None) THEN
  CONJ_TAC THENL [C448_INIT_TAC cfg; C448_ROUND14_TAC cfg];;

let C448_DRIVER_TAC cfg bldth =
  C448_OPEN_TAC cfg THEN
  REWRITE_TAC[bldth] THEN
  ENSURES_WHILE_PUP_TAC `14` (c448_pco cfg 0x8d4) (c448_pco cfg 0xacc)
   (c448_pq cfg) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; C448_PRE_TAC cfg; C448_BODY_TAC cfg; C448_BACKEDGE_TAC cfg;
    if cfg.c448_xv then C448_XEXIT_TAC cfg else C448_EXIT_TAC cfg];;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety: the statements for the local             *)
(* subroutines select, madd_scan and dbl (proved by                          *)
(* PROVE_SAFETY_SPEC_TAC), and the main safety proof, with the callee        *)
(* safety theorems assumed by ASSUME_CALLEE_SAFETY_TAILED_TAC and the        *)
(* events of the 14 rounds of the main loop.                                 *)
(* ------------------------------------------------------------------------- *)

let c448_select_safe_goal mc = vsubst [mc,`mc:byte list`]
 `exists f_events.
   forall e st row pc returnaddress.
     nonoverlapping (word pc,3396) (st,512) /\
     nonoverlapping (row,6144) (st,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read X1 s = row /\
               read X30 s = returnaddress /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events st row pc returnaddress /\
                  memaccess_inbounds e2 [st,512; row,6144] [st,512]))
          (MAYCHANGE [PC; X2; X3] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                      Q20; Q21; Q22; Q23; Q24; Q25] ,,
           MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(word_add st (word 256),192)])`;;

let c448_madd_safe_goal mc = vsubst [mc,`mc:byte list`]
 `exists f_events.
   forall e st stackpointer row pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,13312) (stackpointer,512) /\
     nonoverlapping (word pc,13312) (st,512) /\
     nonoverlapping (st,512) (stackpointer,512) /\
     nonoverlapping (row,6144) (st,512) /\
     nonoverlapping (row,6144) (stackpointer,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X1 s = row /\
               read X30 s = returnaddress /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events st stackpointer row pc returnaddress /\
                  memaccess_inbounds e2
                    [st,512; stackpointer,512; row,6144]
                    [st,512; stackpointer,512]))
          (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                      X25; X26; X27; X28; X29] ,,
           MAYCHANGE [Q0; Q1; Q2; Q3; Q4; Q5; Q6; Q7; Q16; Q17; Q18; Q19;
                      Q20; Q21; Q22; Q23; Q24; Q25] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(st,512)])`;;

let c448_dbl_safe_goal mc = vsubst [mc,`mc:byte list`]
 `exists f_events.
   forall e st stackpointer pc returnaddress.
     aligned 16 stackpointer /\
     nonoverlapping (word pc,8852) (stackpointer,512) /\
     nonoverlapping (word pc,8852) (st,512) /\
     nonoverlapping (st,512) (stackpointer,512)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) mc /\
               read PC s = word pc /\
               read X0 s = st /\ read SP s = stackpointer /\
               read X30 s = returnaddress /\
               read events s = e)
          (\s. read PC s = returnaddress /\
               (exists e2.
                  read events s = APPEND e2 e /\
                  e2 = f_events st stackpointer pc returnaddress /\
                  memaccess_inbounds e2
                    [st,512; stackpointer,512]
                    [st,512; stackpointer,512]))
          (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24;
                      X25; X26; X27; X28; X29] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(stackpointer,512);
                      memory :> bytes(st,256);
                      memory :> bytes(word_add st (word 448),64)])`;;

(* ------------------------------------------------------------------------- *)
(* The main safety proof: rl and fl are the numbers of instructions of       *)
(* the recoding and of the final conversion, safeths the safety              *)
(* theorems of select, madd_scan and dbl.                                    *)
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

let C448_SAFE_SETUP_TAC cfg (selsafe,maddsafe,dblsafe) bldth =
  ASSUME_CALLEE_SAFETY_TAILED_TAC selsafe "H_SELECT" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC maddsafe "H_MADD" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC dblsafe "H_DBL" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC BIGNUM_INV_P448_SUBROUTINE_SAFE "H_INV" THEN
  CONCRETIZE_F_EVENTS_TAC
    `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
      APPEND
        (f_ev_post scalar res tables pc stackpointer)
        (APPEND
          (ENUMERATEL 14 (f_ev_body scalar res tables pc stackpointer))
            (f_ev_pre scalar res tables pc stackpointer))
      :(uarch_event) list` THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              ALL; SOME_FLAGS] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; bldth] THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `14` (c448_pco cfg 0x8d4) (c448_pco cfg 0xad0)
    c448_safe_inv THEN
  REPEAT CONJ_TAC;;

(* The code before the loop: rl = number of instructions of the recode. *)

let C448_SAFE_PRE_TAC cfg rl =
  let ex = cfg.c448_cexec in
  let k = rl - 75 in
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC ex (1--(76+k)) THEN
  ARM_STEPS_TAC ex ((77+k)--(78+k)) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC ex ((79+k)--(101+k)) THEN
  C448_SELECT_SAFETY_TAC cfg (102+k) THEN
  ARM_STEPS_TAC ex ((103+k)--(456+k)) THEN
  C448_SELECT_SAFETY_TAC cfg (457+k) THEN
  ARM_STEPS_TAC ex ((458+k)--(478+k)) THEN
  C448_MADD_SAFETY_TAC cfg (479+k) THEN
  ARM_STEPS_TAC ex ((480+k)--(500+k)) THEN
  C448_MADD_SAFETY_TAC cfg (501+k) THEN
  ARM_STEPS_TAC ex ((502+k)--(522+k)) THEN
  C448_MADD_SAFETY_TAC cfg (523+k) THEN
  ARM_STEPS_TAC ex ((524+k)--(561+k)) THEN
  C448_MADD_SAFETY_TAC cfg (562+k) THEN
  ARM_STEPS_TAC ex ((563+k)--(564+k)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_SUB_0] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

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

(* After the loop: fl = number of instructions of the final conversion. *)

let C448_SAFE_POST_TAC cfg fl =
  let ex = cfg.c448_cexec in
  ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
  ARM_STEPS_TAC ex (1--47) THEN C448_INV_SAFETY_TAC cfg 48 THEN
  ARM_STEPS_TAC ex (49--(49+fl)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

let C448_SAFE_TAC cfg safeths bldth rl fl =
  C448_SAFE_SETUP_TAC cfg safeths bldth THENL
   [ARITH_TAC; C448_SAFE_PRE_TAC cfg rl; C448_SAFE_BODY_TAC cfg;
    C448_SAFE_POST_TAC cfg fl];;
