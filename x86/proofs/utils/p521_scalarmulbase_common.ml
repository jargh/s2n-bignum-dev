(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Shared part of the proofs of the two x86 P-521 fixed-base scalar          *)
(* multiplications p521_jscalarmulbase{_alt,}, which compute n * G by the    *)
(* folded signed comb of common/p521_signed_comb.ml. The two codes have the  *)
(* same main code (up to call targets) and three local routines: a doubling  *)
(* and a mixed addition that also scan a window of the precomputed table for *)
(* the next entry, and a plain selection. The _alt version uses SSE2 and     *)
(* calls of local copies of bignum_{mul,sqr}_p521_alt, the other AVX2 and    *)
(* the non-alt field operations.                                             *)
(*                                                                           *)
(* This file has what the two proofs share:                                  *)
(*  - the definitions and lemmas of the point-operation proofs that are      *)
(*    used, copied (the point operations themselves are not used);           *)
(*  - the point representations, with the table entries from                 *)
(*    P521_HMB_ENTRY_THM;                                                    *)
(*  - the digit computation of the main code, as a function of its EXEC;     *)
(*  - for the local routines: the field-operation macro tactics, the local   *)
(*    call tactics, the SSE2 and AVX2 table scans and the selection, as      *)
(*    functions of the routines blob and its EXEC, and the point algebra;    *)
(*  - the mathematics of the main code and its correctness and safety        *)
(*    proofs, as tactics taking a value of type p521_cb_config.              *)
(* Each proof keeps its code, its statements and its routine proofs. All     *)
(* names defined here start with P521_CB_ or p521_cb_ (and the copied        *)
(* library names), so that the file loads with the P-521 double scalar       *)
(* multiplication proofs and common/p521_signed_comb.ml.                     *)
(* ========================================================================= *)

needs "x86/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp521.ml";;
needs "common/p521_signed_comb.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "x86/proofs/consttime.ml";;
needs "x86/proofs/subroutine_signatures.ml";;

(* ------------------------------------------------------------------------- *)
(* Definitions and lemmas of the point-operation proofs p521_jdouble.ml and  *)
(* p521_jmixadd.ml (identical in their _alt versions), copied: the           *)
(* representations and the lemmas of the point algebra.                      *)
(* ------------------------------------------------------------------------- *)

let DESUM_RULE' = cache DESUM_RULE and DECARRY_RULE' = cache DECARRY_RULE;;

let unilemma0 = prove
 (`x = a MOD p_521 ==> x < p_521 /\ &x = &a rem &p_521`,
  REWRITE_TAC[INT_OF_NUM_REM; p_521] THEN ARITH_TAC);;

let unilemma1 = prove
 (`&x = a rem &p_521 ==> x < p_521 /\ &x = a rem &p_521`,
  SIMP_TAC[GSYM INT_OF_NUM_LT; INT_LT_REM_EQ; p_521] THEN INT_ARITH_TAC);;

let weierstrass_of_jacobian_p521_double = prove
 (`!P1 P2 x1 y1 z1 x3 y3 z3.
        jacobian_double_unexceptional nistp521
         (x1 rem &p_521,y1 rem &p_521,z1 rem &p_521) =
        (x3 rem &p_521,y3 rem &p_521,z3 rem &p_521)
       ==> weierstrass_of_jacobian (integer_mod_ring p_521)
                (x1 rem &p_521,y1 rem &p_521,z1 rem &p_521) = P1
            ==> weierstrass_of_jacobian (integer_mod_ring p_521)
                  (x3 rem &p_521,y3 rem &p_521,z3 rem &p_521) =
                group_mul p521_group P1 P1`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[nistp521; P521_GROUP] THEN
  MATCH_MP_TAC WEIERSTRASS_OF_JACOBIAN_DOUBLE_UNEXCEPTIONAL THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P521] THEN
  ASM_REWRITE_TAC[jacobian_point; INTEGER_MOD_RING_CHAR;
                  INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p_521; b_521] THEN CONV_TAC INT_REDUCE_CONV);;

let weierstrass_of_affine_p521 = prove
 (`weierstrass_of_jacobian (integer_mod_ring p_521)
                           (x rem &p_521,y rem &p_521,&1 rem &p_521) =
   SOME(x rem &p_521,y rem &p_521)`,
  MP_TAC(ISPEC `integer_mod_ring p_521` RING_INV_1) THEN
  REWRITE_TAC[weierstrass_of_jacobian; ring_div; INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_521] THEN CONV_TAC INT_REDUCE_CONV THEN
  SIMP_TAC[GSYM p_521; option_INJ; PAIR_EQ; INT_MUL_RID; INT_REM_REM]);;

let weierstrass_of_jacobian_p521_add = prove
 (`!P1 P2 x1 y1 z1 x2 y2 z2 x3 y3 z3.
        ~(weierstrass_of_jacobian (integer_mod_ring p_521)
           (x1 rem &p_521,y1 rem &p_521,z1 rem &p_521) =
          weierstrass_of_jacobian (integer_mod_ring p_521)
           (x2 rem &p_521,y2 rem &p_521,z2 rem &p_521)) /\
        jacobian_add_unexceptional nistp521
         (x1 rem &p_521,y1 rem &p_521,z1 rem &p_521)
         (x2 rem &p_521,y2 rem &p_521,z2 rem &p_521) =
        (x3 rem &p_521,y3 rem &p_521,z3 rem &p_521)
        ==> weierstrass_of_jacobian (integer_mod_ring p_521)
                (x1 rem &p_521,y1 rem &p_521,z1 rem &p_521) = P1 /\
            weierstrass_of_jacobian (integer_mod_ring p_521)
                (x2 rem &p_521,y2 rem &p_521,z2 rem &p_521) = P2
            ==> weierstrass_of_jacobian (integer_mod_ring p_521)
                  (x3 rem &p_521,y3 rem &p_521,z3 rem &p_521) =
                group_mul p521_group P1 P2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
  DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[nistp521; P521_GROUP] THEN
  MATCH_MP_TAC WEIERSTRASS_OF_JACOBIAN_ADD_UNEXCEPTIONAL THEN
  REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
   [ALL_TAC;
    W(MP_TAC o PART_MATCH (rand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o
      rand o snd) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P521] THEN
  ASM_REWRITE_TAC[jacobian_point; INTEGER_MOD_RING_CHAR;
                  INTEGER_MOD_RING_CLAUSES; IN_INTEGER_MOD_RING_CARRIER] THEN
  REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ; GSYM INT_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[p_521; b_521] THEN CONV_TAC INT_REDUCE_CONV);;

let represents_p521 = new_definition
 `represents_p521 P (x,y,z) <=>
        x < p_521 /\ y < p_521 /\ z < p_521 /\
        weierstrass_of_jacobian (integer_mod_ring p_521)
         (tripled (modular_decode (576,p_521)) (x,y,z)) = P`;;

let represents2_p521 = new_definition
 `represents2_p521 P (x,y) <=>
        x < p_521 /\ y < p_521 /\
        SOME(paired (modular_decode (576,p_521)) (x,y)) = P`;;

(* ------------------------------------------------------------------------- *)
(* Facts about the representations: negation of an affine and of a          *)
(* Jacobian point, an affine point as a Jacobian one (z = 1), and the        *)
(* affine form of SOME(&x,&y).                                               *)
(* ------------------------------------------------------------------------- *)

let P521_CB_REPRESENTS2_NEG = prove
 (`!P x y. represents2_p521 P (x,y) /\ ~(y = 0)
           ==> represents2_p521 (group_inv p521_group P) (x,p_521 - y)`,
  REWRITE_TAC[represents2_p521; paired] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[P521_GROUP; weierstrass_neg; option_INJ; PAIR_EQ] THEN
  REWRITE_TAC[INTEGER_MOD_RING_CLAUSES; modular_decode] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; LT_IMP_LE] THEN
  CONV_TAC INTEGER_RULE);;

let P521_CB_REPRESENTS_NEG = prove
 (`!P x y z.
        represents_p521 P (x,y,z)
        ==> P IN group_carrier p521_group
            ==> represents_p521 (group_inv p521_group P)
                   (x,(if y = 0 then 0 else p_521 - y),z)`,
  REWRITE_TAC[represents_p521] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`integer_mod_ring p_521`; `ring_neg (integer_mod_ring p_521) (&3)`;
    `&b_521:int`;
    `tripled (modular_decode (576,p_521)) (x,y,z)`]
   WEIERSTRASS_OF_JACOBIAN_NEG) THEN
  ASM_REWRITE_TAC[jacobian_point; GSYM nistp521; P521_GROUP; tripled] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P521] THEN
    REWRITE_TAC[b_521; IN_INTEGER_MOD_RING_CARRIER; p_521;
                INTEGER_MOD_RING_CLAUSES] THEN
    CONV_TAC INT_REDUCE_CONV THEN REWRITE_TAC[GSYM p_521] THEN
    CONJ_TAC THENL [ALL_TAC; CONJ_TAC] THEN
    MATCH_MP_TAC MODULAR_DECODE THEN
    REWRITE_TAC[p_521] THEN CONV_TAC NUM_REDUCE_CONV;
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[jacobian_neg; INTEGER_MOD_RING_CLAUSES; nistp521] THEN
    REWRITE_TAC[PAIR_EQ] THEN REWRITE_TAC[modular_decode] THEN
    CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_LNEG] THEN
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_REM; MOD_LT] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[INT_ABS_NUM; MOD_0] THEN
    ASM_SIMP_TAC[INT_OF_NUM_SUB; LT_IMP_LE; INT_OF_NUM_EQ] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

let P521_CB_REPRESENTS_AFFINE = prove
 (`!P x y. represents2_p521 P (x,y) ==> represents_p521 P (x,y,1)`,
  REWRITE_TAC[represents2_p521; represents_p521; paired; tripled] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[modular_decode; weierstrass_of_affine_p521] THEN
  CONV_TAC(ONCE_DEPTH_CONV INT_REM_CONV) THEN
  REWRITE_TAC[weierstrass_of_affine_p521]);;

let P521_CB_REPRESENTS2 = prove
 (`!P x y. x < p_521 /\ y < p_521 /\ P = SOME(&x,&y)
           ==> represents2_p521 P (x,y)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[represents2_p521; paired; modular_decode] THEN
  ASM_SIMP_TAC[INT_REM_LT; INT_POS; INT_OF_NUM_LT]);;

(* From |- P = SOME(&x,&y) with numerals x, y < p_521,                       *)
(* P521_CB_REPRESENTS2_RULE gives |- represents2_p521 P (x,y).               *)

let P521_CB_REPRESENTS2_RULE =
  let red = REWRITE_CONV[p_521] THENC NUM_REDUCE_CONV in
  fun th ->
    let p,r = dest_eq(concl th) in
    let x,y = dest_pair(rand r) in
    let th1 = SPECL [p; rand x; rand y] P521_CB_REPRESENTS2 in
    let ant = lhand(concl th1) in
    MP th1 (CONJ (EQT_ELIM(red(lhand ant)))
                 (CONJ (EQT_ELIM(red(lhand(rand ant)))) th));;

(* ------------------------------------------------------------------------- *)
(* The precomputed table (46224 bytes) has entries of 144 bytes (x then y, 9 *)
(* little-endian words each): 64 for each block m = 4, 3, 2, 1, 0, then -G.  *)
(* Entry idx of block m is the affine form of p521_hmb_entry m idx * G       *)
(* (P521_HMB_ENTRY_THM). The table lemma of each proof states this, with     *)
(* y <> 0 for each entry, and is proved by P521_CB_TABLE_TAC.                *)
(* ------------------------------------------------------------------------- *)

let P521_CB_BYTES_LOADED_TAC datadef =
  REWRITE_TAC[bytes_loaded; READ_BYTELIST_EQ_BYTES;
    CONV_RULE (RAND_CONV LENGTH_CONV)
     (AP_TERM `LENGTH:byte list->num` datadef)];;

(* The affine forms of all the entries and of -G. *)

let p521_cb_table_entries () =
  P521_CB_REPRESENTS2_RULE
   (SIMP_RULE[GROUP_ZPOW_NEG; GROUP_ZPOW_1; GENERATOR_IN_GROUP_CARRIER_521]
     P521_HMB_NEG_G_THM) ::
  flat(map (fun m -> map (fun idx ->
                            P521_CB_REPRESENTS2_RULE(P521_HMB_ENTRY_THM m idx))
                         (0--63))
           (0--4));;

(* The proof of the table lemma, for the table data definition datadef and   *)
(* its bytes-loaded lemma bldth. The 5778 word reads are resolved through a  *)
(* hash table keyed on the read term: rewriting with the read facts by       *)
(* REWRITE_TAC would be quadratic.                                           *)

let P521_CB_TABLE_TAC bldth datadef =
  let tbl = Hashtbl.create 10000 in
  let is_read64 tm =
    match tm with
      Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),Const("memory",_)),
                                     Comb(Const("bytes64",_),_))),_) -> true
    | _ -> false in
  let READ_CONV tm =
    if is_read64 tm then
      try Hashtbl.find tbl (string_of_term tm)
      with Not_found -> failwith "P521_CB_TABLE_TAC: read not found"
    else failwith "P521_CB_TABLE_TAC" in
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
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV READ_CONV) THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  REWRITE_TAC[bignum_of_wordlist] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC(p521_cb_table_entries ()) THEN CONV_TAC NUM_REDUCE_CONV;;

(* ------------------------------------------------------------------------- *)
(* The comb digits as computed by the main code. Each digit reads two pairs  *)
(* of words a, b and c, d of the scalar word w and gathers 7 teeth at stride *)
(* 15: teeth 0..4 from the 64-bit chunk c1 = word_subword (word_join b a)    *)
(* (r1,64) at bits 0, 15, ..., 60, teeth 5 and 6 from the chunk c2 =         *)
(* word_subword (word_join d c) (r2,64) at bits 0 and 15; the result is r9   *)
(* = the negation flag and r8 = index + 1. The values of r8 and r9 in terms  *)
(* of c1 and c2 are taken from a simulation of one occurrence of the code;   *)
(* every occurrence computes the same terms from its own chunks.             *)
(* ------------------------------------------------------------------------- *)

let p521_cb_dwin = new_definition
 `p521_cb_dwin x1 x2 =
    (x1 DIV 2 EXP 0) MOD 2 + (x1 DIV 2 EXP 15) MOD 2 * 2 +
    (x1 DIV 2 EXP 30) MOD 2 * 4 + (x1 DIV 2 EXP 45) MOD 2 * 8 +
    (x1 DIV 2 EXP 60) MOD 2 * 16 +
    (x2 DIV 2 EXP 0) MOD 2 * 32 + (x2 DIV 2 EXP 15) MOD 2 * 64`;;

let p521_cb_dneg = new_definition
 `p521_cb_dneg v = if v < 64 then 1 else 0`;;

let p521_cb_didx = new_definition
 `p521_cb_didx v = if v < 64 then 63 - v else v - 64`;;

let P521_CB_VAL_BIT = prove
 (`!(x:N word) k. (val x DIV 2 EXP k) MOD 2 = bitval(bit k x)`,
  REWRITE_TAC[BIT_VAL; BITVAL_ODD]);;

let P521_CB_DIGIT_TAC =
  REWRITE_TAC[p521_cb_dwin; p521_cb_dneg; p521_cb_didx; P521_CB_VAL_BIT] THEN
  REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; BIT_WORD_USHR;
              DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MAP_EVERY (fun k ->
    BOOL_CASES_TAC (subst [mk_small_numeral k,`k:num`] `bit k (c1:int64)`))
   [0; 15; 30; 45; 60] THEN
  MAP_EVERY (fun k ->
    BOOL_CASES_TAC (subst [mk_small_numeral k,`k:num`] `bit k (c2:int64)`))
   [0; 15] THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV);;

(* The r8 and r9 terms of the digit code at pc + off (len bytes, n           *)
(* instructions) reading the scalar words at [rsp + qoff1], [rsp + qoff1 +   *)
(* 8] (chunk c1, shift r1) and [rsp + qoff2], [rsp + qoff2 + 8] (chunk c2,   *)
(* shift r2), the four words being distinct, as functions of c1 and c2, for  *)
(* the trimmed code tmc with its EXEC.                                       *)

let p521_cb_digit_terms (tmc,execth) (off,len,qoff1,r1,qoff2,r2,n) =
  let tm = subst [tmc,`tmc:num->num->byte list`;
                  mk_small_numeral off,`off:num`;
                  mk_small_numeral (off + len),`offe:num`;
                  mk_small_numeral qoff1,`qoff1:num`;
                  mk_small_numeral (qoff1 + 8),`qoff18:num`;
                  mk_small_numeral qoff2,`qoff2:num`;
                  mk_small_numeral (qoff2 + 8),`qoff28:num`]
   `!pc tables sp a b c d.
     ensures x86
      (\s. bytes_loaded s (word pc) (tmc pc (tables:num)) /\
           read RIP s = word(pc + off) /\
           read RSP s = sp /\
           read (memory :> bytes64 (word_add sp (word qoff1))) s = a /\
           read (memory :> bytes64 (word_add sp (word qoff18))) s = b /\
           read (memory :> bytes64 (word_add sp (word qoff2))) s = c /\
           read (memory :> bytes64 (word_add sp (word qoff28))) s = d)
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
  let ctm1 = subst [mk_small_numeral r1,`r:num`]
    `word_subword (word_join (b:int64) (a:int64):int128) (r,64):int64`
  and ctm2 = subst [mk_small_numeral r2,`r:num`]
    `word_subword (word_join (d:int64) (c:int64):int128) (r,64):int64` in
  let abs t = subst [`c1:int64`,ctm1; `c2:int64`,ctm2] t in
  abs(get `R8`), abs(get `R9`);;

(* From the digit chunks to the comb mathematics: with w = 2^(14-i) * u as   *)
(* the 9 words of the scalar word, the chunks of block m give               *)
(* p521_hmb_window u m i, hence p521_hmb_idx and p521_hmb_neg.               *)

let P521_CB_MOD2_TRUNC = prove
 (`!x k n. k < n
           ==> ((x MOD 2 EXP n) DIV 2 EXP k) MOD 2 = (x DIV 2 EXP k) MOD 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DIV_MOD] THEN
  SUBGOAL_THEN `2 EXP k * 2 = 2 EXP (k + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN] THEN
  SUBGOAL_THEN `MIN n (k + 1) = k + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

let P521_CB_VAL_JOIN_64 = prove
 (`!(a:int64) (b:int64).
     val(word_join b a:int128) = val a + 2 EXP 64 * val b`,
  SIMP_TAC[VAL_WORD_JOIN_SIMPLE; DIMINDEX_64; DIMINDEX_128; ARITH; ADD_SYM]);;

let P521_CB_JOIN_BIT = prove
 (`!(a:int64) (b:int64) k. k < 128
     ==> ((val a + 2 EXP 64 * val b) DIV 2 EXP k) MOD 2 =
         bitval(if k < 64 then bit k a else bit (k - 64) b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM P521_CB_VAL_JOIN_64; P521_CB_VAL_BIT] THEN
  ASM_REWRITE_TAC[BIT_WORD_JOIN; DIMINDEX_64; DIMINDEX_128]);;

let P521_CB_CHUNK_BIT = prove
 (`!W q r t (a:int64) (b:int64).
     (W DIV 2 EXP (64 * q)) MOD 2 EXP 128 = val a + 2 EXP 64 * val b /\
     r < 64 /\ t < 64 /\ r + t < 128
     ==> (val(word_subword (word_join b a:int128) (r,64):int64) DIV
          2 EXP t) MOD 2 =
         (W DIV 2 EXP (64 * q + r + t)) MOD 2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[P521_CB_VAL_BIT] THEN
  REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; DIMINDEX_64; DIMINDEX_128] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:int64`; `b:int64`; `r + t:num`] P521_CB_JOIN_BIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  MP_TAC(SPECL [`W DIV 2 EXP (64 * q)`; `r + t:num`; `128`]
    P521_CB_MOD2_TRUNC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD; ADD_ASSOC]);;

let P521_CB_DIV_SHIFT = prove
 (`!u a k. (2 EXP a * u) DIV 2 EXP (a + k) = u DIV 2 EXP k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ]);;

let P521_CB_DWIN_WINDOW = prove
 (`!W u i m (a:int64) (b:int64) (c:int64) (d:int64) q1 r1 q2 r2.
     i <= 14 /\ W = 2 EXP (14 - i) * u /\
     (W DIV 2 EXP (64 * q1)) MOD 2 EXP 128 = val a + 2 EXP 64 * val b /\
     (W DIV 2 EXP (64 * q2)) MOD 2 EXP 128 = val c + 2 EXP 64 * val d /\
     64 * q1 + r1 = 14 + 105 * m /\ r1 < 64 /\ r1 + 60 < 128 /\
     64 * q2 + r2 = 89 + 105 * m /\ r2 < 64 /\ r2 + 15 < 128
     ==> p521_cb_dwin
           (val(word_subword (word_join b a:int128) (r1,64):int64))
           (val(word_subword (word_join d c:int128) (r2,64):int64)) =
         p521_hmb_window u m i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY (fun (k,ch) ->
    let x,q,r,a,b,e =
      if ch = 1 then
        `val(word_subword (word_join (b:int64) (a:int64):int128)
                          (r1,64):int64)`,
                     `q1:num`,`r1:num`,`a:int64`,`b:int64`,k
      else
        `val(word_subword (word_join (d:int64) (c:int64):int128)
                          (r2,64):int64)`,
           `q2:num`,`r2:num`,`c:int64`,`d:int64`,k + 75 in
    let lhs = subst [x,`x:num`; mk_small_numeral k,`k:num`]
                `(x DIV 2 EXP k) MOD 2`
    and rhs = if e = 0 then `(u DIV 2 EXP (105 * m + i)) MOD 2`
              else subst [mk_small_numeral e,`e:num`]
                    `(u DIV 2 EXP (105 * m + e + i)) MOD 2` in
    SUBGOAL_THEN (mk_eq(lhs,rhs)) ASSUME_TAC THENL
     [MP_TAC(SPECL [`W:num`; q; r; mk_small_numeral k; a; b]
        P521_CB_CHUNK_BIT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       (mk_eq(list_mk_binop `(+):num->num->num`
               [mk_binop `( * ):num->num->num` `64` q; r;
                mk_small_numeral k],
              mk_binop `(+):num->num->num` `14 - i`
               (rand(rand(lhand rhs)))))
       SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[P521_CB_DIV_SHIFT];
      ALL_TAC])
   [0,1; 15,1; 30,1; 45,1; 60,1; 0,2; 15,2] THEN
  ASM_REWRITE_TAC[p521_cb_dwin] THEN
  REWRITE_TAC[p521_hmb_window] THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV THENC DEPTH_CONV BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES] THEN
  ARITH_TAC);;

let P521_CB_DIGIT_IDX_NEG = prove
 (`!u m i. p521_cb_didx (p521_hmb_window u m i) = p521_hmb_idx u m i /\
           p521_cb_dneg (p521_hmb_window u m i) =
           (if p521_hmb_neg u m i then 1 else 0)`,
  REWRITE_TAC[p521_cb_didx; p521_cb_dneg; p521_hmb_idx; p521_hmb_neg] THEN
  MESON_TAC[]);;

let P521_CB_WL_CHUNK = prove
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

let P521_CB_VAL_IMP_WORD = prove
 (`!(t:int64) n. val t = n ==> t = word n`,
  MESON_TAC[WORD_VAL]);;

(* The digit theorems of the main code (trimmed code tmcth with EXEC         *)
(* execth, the digit code of block 1 at (off,len,n)), one for each block m:  *)
(* with the window of block m from bits r1 of h_q1 (64 * q1 + r1 = 14 +      *)
(* 105 * m) and r2 of h_q2 (64 * q2 + r2 = 89 + 105 * m),                    *)
(*   bignum_of_wordlist [h0; ...; h8] = 2 EXP j * u /\ j <= 14               *)
(*   ==> r8 = word(p521_hmb_idx u m (14 - j) + 1) /\                         *)
(*       r9 = word(if p521_hmb_neg u m (14 - j) then 1 else 0).              *)

let P521_CB_DIGIT_THMS tmcth execth scalarw (off,len,n) =
  let tmc = repeat rator (lhs(snd(strip_forall(concl tmcth)))) in
  let qr m = let p1 = 14 + 105 * m and p2 = 89 + 105 * m in
             (p1 / 64,p1 mod 64,p2 / 64,p2 mod 64) in
  let q1b,r1b,q2b,r2b = qr 1 in
  let r8t,r9t = p521_cb_digit_terms (tmc,execth)
    (off,len,scalarw + 8 * q1b,r1b,scalarw + 8 * q2b,r2b,n) in
  let digth =
    prove(mk_conj(mk_eq(mk_comb(`val:int64->num`,r8t),
                    `p521_cb_didx (p521_cb_dwin (val(c1:int64))
                                                (val(c2:int64))) + 1`),
                  mk_eq(mk_comb(`val:int64->num`,r9t),
                    `p521_cb_dneg (p521_cb_dwin (val(c1:int64))
                                                (val(c2:int64)))`)),
          P521_CB_DIGIT_TAC) in
  let lemma m =
    let q1,r1,q2,r2 = qr m in
    let hs = map (fun k -> mk_var("h"^string_of_int k,`:int64`)) (0--8) in
    let chunk q r = list_mk_comb(`word_subword:int128->num#num->int64`,
                [list_mk_comb(`word_join:int64->int64->int128`,
                              [el (q+1) hs; el q hs]);
                 mk_pair(mk_small_numeral r,`64`)]) in
    let ct1 = chunk q1 r1 and ct2 = chunk q2 r2 in
    let mt = mk_small_numeral m in
    let wl = mk_list(hs,`:int64`) in
    let inst t = subst [ct1,`c1:int64`; ct2,`c2:int64`] t in
    let tm = subst [wl,`wl:int64 list`; mt,`m:num`;
                    inst r8t,`r8t:int64`; inst r9t,`r9t:int64`]
     `!u j. bignum_of_wordlist wl = 2 EXP j * u /\ j <= 14
            ==> (r8t:int64) = word(p521_hmb_idx u m (14 - j) + 1) /\
                (r9t:int64) =
                word(if p521_hmb_neg u m (14 - j) then 1 else 0)` in
    let chunkth q =
      let l = mk_list(fst(chop_list q hs),`:int64`)
      and rest = mk_list(snd(chop_list (q+2) hs),`:int64`) in
      CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV)
       (REWRITE_RULE[APPEND]
         (ISPECL [l; el q hs; el (q+1) hs; rest] P521_CB_WL_CHUNK)) in
    prove(tm,
     REPEAT GEN_TAC THEN STRIP_TAC THEN
     CONJ_TAC THEN MATCH_MP_TAC P521_CB_VAL_IMP_WORD THEN
     REWRITE_TAC[INST [ct1,`c1:int64`; ct2,`c2:int64`] digth] THEN
     (MP_TAC(SPECL [mk_comb(`bignum_of_wordlist`,wl); `u:num`; `14 - j`; mt;
                    el q1 hs; el (q1+1) hs; el q2 hs; el (q2+1) hs;
                    mk_small_numeral q1; mk_small_numeral r1;
                    mk_small_numeral q2; mk_small_numeral r2]
              P521_CB_DWIN_WINDOW) THEN
      REWRITE_TAC[chunkth q1; chunkth q2] THEN CONV_TAC NUM_REDUCE_CONV THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `14 - (14 - j) = j` (fun th -> REWRITE_TAC[th]) THEN
        ASM_ARITH_TAC;
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(SPECL [`u:num`; mt; `14 - j`] P521_CB_DIGIT_IDX_NEG) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[])) in
  map lemma (0--4);;

(* ------------------------------------------------------------------------- *)
(* The local routines are verified on their own byte list, the routines      *)
(* blob (the code after the main code, which has no relocations), with its   *)
(* own EXEC. In the routines the stack pointer is word_add stackpointer      *)
(* (word k), and ACCUMULATE_ARITH_TAC would take that sum for the result     *)
(* of a step that computes nothing (it picks the first arithmetic register   *)
(* fact), so the accumulating steps here exclude RSP.                        *)
(* ------------------------------------------------------------------------- *)

let P521_CB_ACCSTEP_TAC th aflag s =
  X86_SINGLE_STEP_TAC th s THEN
  (if aflag then TRY(ACCUMULATEX_ARITH_TAC [`RSP`] s THEN CLARIFY_TAC)
   else ALL_TAC);;

let P521_CB_ACCSTEPS_TAC th anums snums =
  MAP_EVERY (fun n -> P521_CB_ACCSTEP_TAC th (mem n anums)
                                          ("s"^string_of_int n))
            snums;;

(* The same for X86_GEN_ACCSTEPS_TAC (with a preprocessing tactic before     *)
(* each accumulation).                                                       *)

let P521_CB_GEN_ACCSTEP_TAC acc_preproc th aflag s =
  X86_SINGLE_STEP_TAC th s THEN
  (if aflag then
     acc_preproc THEN TRY(ACCUMULATEX_ARITH_TAC [`RSP`] s THEN CLARIFY_TAC)
   else ALL_TAC);;

let P521_CB_GEN_ACCSTEPS_TAC acc_preproc th anums snums =
  MAP_EVERY (fun n ->
    let sn = "s"^string_of_int n in
    P521_CB_GEN_ACCSTEP_TAC (acc_preproc sn) th (mem n anums) sn) snums;;

(* ------------------------------------------------------------------------- *)
(* The inline field-operation macros of the point operations, as the macro   *)
(* tactics of p521_jdouble{_alt,}.ml and p521_jmixadd{_alt,}.ml on the       *)
(* routines blob. Each takes the partial application                         *)
(* X86_MACRO_SIM_ABBREV_TAC mc of the blob mc, its EXEC and the local        *)
(* variables of the routine; p521_cb_blob_inst puts the blob and its length  *)
(* into the template. The doubling ones keep the frame of p521_jdouble (RDI, *)
(* RSI preserved), the mixed-addition ones that of p521_jmixadd (also RCX).  *)
(* ------------------------------------------------------------------------- *)

let p521_cb_blob_inst execth tm =
  let lth = fst execth in
  subst [rand(lhs(concl lth)),`mc:byte list`; rhs(concl lth),`len:num`] tm;;

let P521_CB_ADD_P521_TAC msim execth lvs =
  msim 40 lvs (p521_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) s =
              n)
         (\s. read RIP s = pcout /\
              (m < p_521 /\ n < p_521
               ==> read(memory :> bytes(word_add (read p3 t) (word n3),
                          8 * 9)) s = (m + n) MOD p_521))
         (MAYCHANGE [RIP; RAX; RDX; R8; R9; R10; R11; RBX; R12; R13; R14] ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the m < p_521 /\ n < p_521 assumption ***)

  ASM_CASES_TAC `m < p_521 /\ n < p_521` THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
    X86_SIM_TAC execth (1--40)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  (*** Initial non-overflowing addition s = x + y + 1 ***)

  P521_CB_ACCSTEPS_TAC execth [3;5;7;9;11;13;15;17;19] (1--19) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s3;sum_s5;sum_s7;sum_s9;sum_s11;sum_s13;sum_s15;sum_s17;sum_s19] =
    m + n + 1`
  ASSUME_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`m < p_521`; `n < p_521`] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_ADD] THEN
      REWRITE_TAC[p_521] THEN REAL_ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The net comparison s >= 2^521 <=> x + y >= p_521 ***)

  X86_STEPS_TAC execth (20--21) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [SYM(NUM_REDUCE_CONV `2 EXP 9`); GSYM WORD_OF_BITS_SING_AS_WORD;
    WORD_OF_BITS_SING_AND_WORD]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [WORD_OF_BITS_SING_AS_WORD; NUM_REDUCE_CONV `2 EXP 9`]) THEN
  SUBGOAL_THEN `bit 9 (sum_s19:int64) <=> p_521 <= m + n` SUBST_ALL_TAC THENL
   [REWRITE_TAC[BIT_VAL_MOD] THEN
    SUBGOAL_THEN `val(sum_s19:int64) = (m + n + 1) DIV 2 EXP 512`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [SYM th]) THEN
      CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
      REWRITE_TAC[];
      MATCH_MP_TAC(MESON[MOD_LT]
       `y < n /\ (x <= y <=> q) ==> (x <= y MOD n <=> q)`) THEN
      MAP_EVERY UNDISCH_TAC [`m < p_521`; `n < p_521`] THEN
      REWRITE_TAC[p_521] THEN ARITH_TAC];
    ALL_TAC] THEN
  X86_STEPS_TAC execth [22] THEN
  SUBGOAL_THEN
   `val(if p_521 <= m + n then word 512 else word 0:int64) < 512 <=>
    ~(p_521 <= m + n)`
  SUBST_ALL_TAC THENL
   [COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN

  (*** The final optional subtraction of either 1 or 2^521 ***)

  P521_CB_ACCSTEPS_TAC execth
   [23;25;27;29;31;33;35;37;39] (23--40) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN CONV_TAC(RAND_CONV BIGNUM_LEXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`64 * 9`;
    `if p_521 <= m + n then &(m + n + 1) - &2 pow 521
     else &(m + n + 1) - &1:real`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC;
    ASM_SIMP_TAC[MOD_ADD_CASES; GSYM NOT_LE; COND_SWAP] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_521] THEN REAL_ARITH_TAC] THEN
  ABBREV_TAC `s = m + n + 1` THEN POP_ASSUM(K ALL_TAC) THEN EXPAND_TAC "s" THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[WORD_AND_MASK; GSYM NOT_LE] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P521_CB_SUB_P521_TAC msim execth lvs =
  msim 37 lvs (p521_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) s =
              n)
         (\s. read RIP s = pcout /\
              (m < p_521 /\ n < p_521
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                          8 * 9)) s) = (&m - &n) rem &p_521))
         (MAYCHANGE [RIP; RAX; RDX; R8; R9; R10; R11; RBX; R12; R13; R14] ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  (*** Initial subtraction x - y, comparison result ***)

  P521_CB_ACCSTEPS_TAC execth [2;4;6;8;10;12;14;16;18] (1--18) THEN

  SUBGOAL_THEN `carry_s18 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `576` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** Further optional subtraction mod 2^521 ***)

  P521_CB_ACCSTEPS_TAC execth
   [19;21;23;25;27;29;31;33;35] (19--37) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN

  (*** Map things into the reals, doing case analysis over comparison ***)

  TRANS_TAC EQ_TRANS `if m < n then &m - &n + &p_521:int else &m - &n` THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[int_eq] THEN ONCE_REWRITE_TAC[COND_RAND] THEN
   REWRITE_TAC[int_of_num_th; int_sub_th; int_add_th];
   CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN
   EXISTS_TAC `if m:num < n then --(&1):int else &0` THEN
   MAP_EVERY UNDISCH_TAC [`m < p_521`; `n < p_521`] THEN
   REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; p_521] THEN INT_ARITH_TAC] THEN

  (*** Hence show that we get the right result in 521 bits ***)

  CONV_TAC SYM_CONV THEN
  CONV_TAC(RAND_CONV(RAND_CONV BIGNUM_LEXPAND_CONV)) THEN
  ASM_REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`521`; `&0:real`] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_521`; `n < p_521`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_521] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING; VAL_WORD_AND_MASK_WORD] THEN
    MATCH_MP_TAC(ARITH_RULE
     `x < 2 EXP (64 * 8) ==> x + 2 EXP 512 * n MOD 2 EXP 9 < 2 EXP 521`) THEN
    MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  ABBREV_TAC `bb <=> m:num < n` THEN MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD; p_521] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P521_CB_CMSUBC9_P521_TAC msim execth lvs =
  msim 99 lvs (p521_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) t = n
    ==> nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) s =
              n)
         (\s. read RIP s = pcout /\
              (m < 2 * p_521 /\ n <= p_521
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                     8 * 9)) s) = (&12 * &m - &9 * &n) rem &p_521))
            (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9;
                        R10; R11; R12; R13; R14; R15] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the bound assumption for simplicity ***)

  ASM_CASES_TAC `m < 2 * p_521 /\ n <= p_521` THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
    X86_SIM_TAC execth (1--99)] THEN

  (*** Digitize and introduce the sign-flipped version of n ***)

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m_" o lhand o concl) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist
    [word_not n_0; word_not n_1; word_not n_2; word_not n_3; word_not n_4;
     word_not n_5; word_not n_6; word_not n_7; word_xor n_8 (word 0x1FF)]` THEN

  SUBGOAL_THEN `p_521 - n = n'` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `n + m:num = p ==> p - n = m`) THEN
    MAP_EVERY EXPAND_TAC ["n"; "n'"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    SUBGOAL_THEN
     `&(val(word_xor (n_8:int64) (word 511))):real = &2 pow 9 - &1 - &(val n_8)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_VAL_WORD_XOR];
      REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64; p_521] THEN
      REAL_ARITH_TAC] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MATCH_MP_TAC(REAL_ARITH
     `n':real = n ==> (n + c) - &2 * n' = c - n`) THEN
    REWRITE_TAC[VAL_WORD_AND_MASK_WORD; ARITH_RULE `511 = 2 EXP 9 - 1`] THEN
    REWRITE_TAC[REAL_OF_NUM_EQ] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `n <= p_521` THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
     `n <= p ==> n DIV 2 EXP 512 <= p DIV 2 EXP 512`)) THEN
    EXPAND_TAC "n" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `(&12 * &m - &9 * &n) rem &p_521 =
    (&12 * &m + &9 * (&p_521 - &n)) rem &p_521`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** The basic multiply-add block = ca, then forget the components ***)

  ABBREV_TAC `ca = 12 * m + 9 * n'` THEN
  SUBGOAL_THEN `ca < 2 EXP 527` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ca"; "n'"] THEN UNDISCH_TAC `m < 2 * p_521` THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN

  P521_CB_ACCSTEPS_TAC execth (1--64) (1--64) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s40; sum_s43; sum_s46; sum_s49;
      sum_s52; sum_s55; sum_s58; sum_s61; sum_s64] = ca`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "ca" THEN CONJ_TAC THENL
     [UNDISCH_TAC `m < 2 * p_521` THEN EXPAND_TAC "n'" THEN
      REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0; p_521] THEN ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    UNDISCH_THEN `p_521 - n = n'` (K ALL_TAC) THEN
    MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `m:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `n:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `n':num` o concl)))] THEN

  (*** Breaking the problem down to (h + l) MOD p_521 ***)

  SUBGOAL_THEN `ca MOD p_521 = (ca DIV 2 EXP 521 + ca MOD 2 EXP 521) MOD p_521`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
     [ARITH_RULE `ca = 2 EXP 521 * ca DIV 2 EXP 521 + ca MOD 2 EXP 521`] THEN
    REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
     `(e == 1) (mod p) ==> (e * h + l == h + l) (mod p)`) THEN
    REWRITE_TAC[p_521; CONG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ca DIV 2 EXP 521 < 2 EXP 64 /\ ca MOD 2 EXP 521 < 2 EXP 521`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN UNDISCH_TAC `ca < 2 EXP 527` THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Splitting up and stuffing 1 bits into the low part ***)

  X86_STEPS_TAC execth (65--74) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_AND_ASSOC; DIMINDEX_64]) THEN
  MAP_EVERY ABBREV_TAC
   [`h:int64 = word_ushr sum_s64 9`;
    `d:int64 = word_or sum_s64 (word 18446744073709551104)`;
    `dd:int64 = word_and sum_s43 (word_and sum_s46 (word_and sum_s49
      (word_and sum_s52 (word_and sum_s55 (word_and sum_s58 sum_s61)))))`] THEN

  (*** The comparison in its direct condensed form ***)

  P521_CB_ACCSTEPS_TAC execth [76;78;80] (75--80) THEN

  SUBGOAL_THEN
   `&(val (word_add h (word 1):int64)):real = &(val h) + &1`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; VAL_WORD_ADD_CASES] THEN
    REWRITE_TAC[DIMINDEX_64; VAL_WORD_1] THEN
    MATCH_MP_TAC(MESON[] `p ==> (if p then x else y) = x`) THEN
    SUBST1_TAC(SYM(ASSUME `word_ushr sum_s64 9 = (h:int64)`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `carry_s80 <=>
    2 EXP 192 <=
      2 EXP 128 * val(d:int64) + 2 EXP 64 * val(dd:int64) +
      val(h:int64) + val(sum_s40:int64) + 1`
  (ASSUME_TAC o SYM) THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `192` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Finish the simulation before completing the mathematics ***)

  P521_CB_ACCSTEPS_TAC execth
   [81;83;85;87;89;91;93;95;97] (81--99) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s99" THEN

  (*** Evaluate d and un-condense the inequality ***)

  SUBGOAL_THEN
   `val(d:int64) = 2 EXP 9 * (2 EXP 55 - 1) + val(sum_s64:int64) MOD 2 EXP 9`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "d" THEN ONCE_REWRITE_TAC[WORD_BITWISE_RULE
     `word_or a b = word_or b (word_and a (word_not b))`] THEN
    SIMP_TAC[VAL_WORD_OR_DISJOINT; WORD_BITWISE_RULE
     `word_and x (word_and y (word_not x)) = word 0`] THEN
    REWRITE_TAC[GSYM VAL_WORD_AND_MASK_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `2 EXP 512 * val(sum_s64:int64) MOD 2 EXP 9 +
    bignum_of_wordlist
     [sum_s40; sum_s43; sum_s46; sum_s49; sum_s52; sum_s55; sum_s58; sum_s61] =
    ca MOD 2 EXP 521`
  (LABEL_TAC "*") THENL
   [CONV_TAC SYM_CONV THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 521 = 2 EXP 512 * 2 EXP 9`] THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `64 * 8`)] THEN
    SIMP_TAC[LENGTH; ARITH_LT; ARITH_LE; MOD_MULT_MOD; ADD_CLAUSES;
             ARITH_SUC; BIGNUM_OF_WORDLIST_BOUND; MOD_LT; DIV_LT;
             MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN ARITH_TAC;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `2 EXP 521 <= ca MOD 2 EXP 521 + val(h:int64) + 1 <=> carry_s80`
  MP_TAC THENL
   [REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN EXPAND_TAC "carry_s80" THEN
    ONCE_REWRITE_TAC[bignum_of_wordlist] THEN
    MATCH_MP_TAC(TAUT
     `!p q. ((p ==> ~r) /\ (q ==> ~s)) /\ (p <=> q) /\ (~p /\ ~q ==> (r <=> s))
            ==> (r <=> s)`) THEN
    MAP_EVERY EXISTS_TAC
     [`bignum_of_wordlist
        [sum_s43; sum_s46; sum_s49; sum_s52; sum_s55; sum_s58; sum_s61] <
       2 EXP (64 * 7) - 1`;
      `val(dd:int64) < 2 EXP 64 - 1`] THEN
    CONJ_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(ARITH_RULE
      `2 EXP 64 * b + d < 2 EXP 64 * (a + 1) + c ==> a < b ==> ~(c <= d)`) THEN
      MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
      MP_TAC(SPEC `sum_s40:int64` VAL_BOUND_64) THEN ARITH_TAC;
      SIMP_TAC[BIGNUM_OF_WORDLIST_LT_MAX; LENGTH; ARITH_EQ; ARITH_SUC]] THEN
    REWRITE_TAC[GSYM NOT_ALL] THEN MP_TAC(ISPEC `dd:int64` VAL_EQ_MAX) THEN
    SIMP_TAC[VAL_BOUND_64; DIMINDEX_64; ARITH_RULE
      `a < n ==> (a < n - 1 <=> ~(a = n - 1))`] THEN
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "dd" THEN
    REWRITE_TAC[WORD_NOT_AND; ALL; WORD_OR_EQ_0] THEN
    REWRITE_TAC[WORD_RULE `word_not d = e <=> d = word_not e`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_REDUCE_CONV THEN
    MP_TAC(ARITH_RULE `val(sum_s64:int64) MOD 2 EXP 9 = 511 \/
                       val(sum_s64:int64) MOD 2 EXP 9 < 511`) THEN
    MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
    MP_TAC(SPEC `sum_s40:int64` VAL_BOUND_64) THEN ARITH_TAC;
    FIRST_X_ASSUM(K ALL_TAC o check (is_iff o concl))] THEN

  (*** Also evaluate h ***)

  SUBGOAL_THEN `val(h:int64) = ca DIV 2 EXP 521` SUBST_ALL_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[VAL_WORD_USHR] THEN
    EXPAND_TAC "ca" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN

  (*** Now complete the mathematics ***)

  SUBGOAL_THEN
   `2 EXP 521 <= ca MOD 2 EXP 521 + ca DIV 2 EXP 521 + 1 <=>
    p_521 <= ca DIV 2 EXP 521 + ca MOD 2 EXP 521`
  SUBST1_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; DISCH_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`521`;
    `if ca DIV 2 EXP 521 + ca MOD 2 EXP 521 < p_521
     then &(ca DIV 2 EXP 521 + ca MOD 2 EXP 521)
     else &(ca DIV 2 EXP 521 + ca MOD 2 EXP 521) - &p_521`] THEN
  REPEAT CONJ_TAC THENL
   [BOUNDER_TAC[];
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC;
    W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o rand o lhand o snd) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `ca < 2 EXP 527` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ONCE_REWRITE_TAC[COND_RAND] THEN
    SIMP_TAC[GSYM NOT_LE; COND_SWAP; GSYM REAL_OF_NUM_SUB; COND_ID]] THEN
  ASM_REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
  REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD; p_521] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P521_CB_CMSUB41_P521_TAC msim execth lvs =
  msim 80 lvs (p521_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) t = n
    ==> nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) s =
              n)
         (\s. read RIP s = pcout /\
              (m < 2 * p_521 /\ n <= p_521
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                     8 * 9)) s) = (&4 * &m - &n) rem &p_521))
            (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9;
                        R10; R11; R12; R13; R14; R15] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the bound assumption for simplicity ***)

  ASM_CASES_TAC `m < 2 * p_521 /\ n <= p_521` THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
    X86_SIM_TAC execth (1--80)] THEN

  (*** Digitize and introduce the sign-flipped version of n ***)

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m_" o lhand o concl) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist
    [word_not n_0; word_not n_1; word_not n_2; word_not n_3; word_not n_4;
     word_not n_5; word_not n_6; word_not n_7; word_xor n_8 (word 0x1FF)]` THEN

  SUBGOAL_THEN `p_521 - n = n'` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `n + m:num = p ==> p - n = m`) THEN
    MAP_EVERY EXPAND_TAC ["n"; "n'"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    SUBGOAL_THEN
     `&(val(word_xor (n_8:int64) (word 511))):real = &2 pow 9 - &1 - &(val n_8)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_VAL_WORD_XOR];
      REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64; p_521] THEN
      REAL_ARITH_TAC] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MATCH_MP_TAC(REAL_ARITH
     `n':real = n ==> (n + c) - &2 * n' = c - n`) THEN
    REWRITE_TAC[VAL_WORD_AND_MASK_WORD; ARITH_RULE `511 = 2 EXP 9 - 1`] THEN
    REWRITE_TAC[REAL_OF_NUM_EQ] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `n <= p_521` THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
     `n <= p ==> n DIV 2 EXP 512 <= p DIV 2 EXP 512`)) THEN
    EXPAND_TAC "n" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Now introduce the shifted version of m ***)

  ABBREV_TAC
   `m' = bignum_of_wordlist
     [word_shl m_0 2;
      word_subword ((word_join:int64->int64->int128) m_1 m_0) (62,64);
      word_subword ((word_join:int64->int64->int128) m_2 m_1) (62,64);
      word_subword ((word_join:int64->int64->int128) m_3 m_2) (62,64);
      word_subword ((word_join:int64->int64->int128) m_4 m_3) (62,64);
      word_subword ((word_join:int64->int64->int128) m_5 m_4) (62,64);
      word_subword ((word_join:int64->int64->int128) m_6 m_5) (62,64);
      word_subword ((word_join:int64->int64->int128) m_7 m_6) (62,64);
      word_subword ((word_join:int64->int64->int128) m_8 m_7) (62,64)]` THEN
  SUBGOAL_THEN `4 * m = m'` ASSUME_TAC THENL
   [SUBGOAL_THEN `m DIV 2 EXP 512 < 2 EXP 62` MP_TAC THENL
     [UNDISCH_TAC `m < 2 * p_521` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
      EXPAND_TAC "m" THEN
      CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
      REWRITE_TAC[GSYM UPPER_BITS_ZERO]] THEN
    EXPAND_TAC "m'" THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `62` th) THEN MP_TAC(SPEC `63` th)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN DISCH_TAC THEN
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
    CONV_TAC NUM_RING;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `(&4 * &m - &n) rem &p_521 =
    (&4 * &m + (&p_521 - &n)) rem &p_521`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** The basic multiply-add block = ca, then forget the components ***)

  ABBREV_TAC `ca:num = m' + n'` THEN
  SUBGOAL_THEN `ca < 2 EXP 527` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ca"; "m'"; "n'"] THEN
    UNDISCH_TAC `m < 2 * p_521` THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN

  P521_CB_ACCSTEPS_TAC execth
   [23;26;29;32;35;38;41;44;45] (1--45) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s23; sum_s26; sum_s29; sum_s32;
      sum_s35; sum_s38; sum_s41; sum_s44; sum_s45] = ca`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ca < 2 EXP 527` THEN REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
      ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED] THEN EXPAND_TAC "ca"] THEN
    UNDISCH_THEN `p_521 - n = n'` (K ALL_TAC) THEN
    UNDISCH_THEN `4 * m = m'` (K ALL_TAC) THEN
    MAP_EVERY EXPAND_TAC ["m'"; "n'"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `m:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `n:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `n':num` o concl)))] THEN

  (*** Breaking the problem down to (h + l) MOD p_521 ***)

  SUBGOAL_THEN `ca MOD p_521 = (ca DIV 2 EXP 521 + ca MOD 2 EXP 521) MOD p_521`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
     [ARITH_RULE `ca = 2 EXP 521 * ca DIV 2 EXP 521 + ca MOD 2 EXP 521`] THEN
    REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
     `(e == 1) (mod p) ==> (e * h + l == h + l) (mod p)`) THEN
    REWRITE_TAC[p_521; CONG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ca DIV 2 EXP 521 < 2 EXP 64 /\ ca MOD 2 EXP 521 < 2 EXP 521`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN UNDISCH_TAC `ca < 2 EXP 527` THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Splitting up and stuffing 1 bits into the low part ***)

  X86_STEPS_TAC execth (46--55) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_AND_ASSOC; DIMINDEX_64]) THEN
  MAP_EVERY ABBREV_TAC
   [`h:int64 = word_ushr sum_s45 9`;
    `d:int64 = word_or sum_s45 (word 18446744073709551104)`;
    `dd:int64 = word_and sum_s26 (word_and sum_s29 (word_and sum_s32
      (word_and sum_s35 (word_and sum_s38 (word_and sum_s41 sum_s44)))))`] THEN

  (*** The comparison in its direct condensed form ***)

  P521_CB_ACCSTEPS_TAC execth [57;59;61] (56--61) THEN

  SUBGOAL_THEN
   `&(val (word_add h (word 1):int64)):real = &(val h) + &1`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; VAL_WORD_ADD_CASES] THEN
    REWRITE_TAC[DIMINDEX_64; VAL_WORD_1] THEN
    MATCH_MP_TAC(MESON[] `p ==> (if p then x else y) = x`) THEN
    SUBST1_TAC(SYM(ASSUME `word_ushr sum_s45 9 = (h:int64)`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `carry_s61 <=>
    2 EXP 192 <=
      2 EXP 128 * val(d:int64) + 2 EXP 64 * val(dd:int64) +
      val(h:int64) + val(sum_s23:int64) + 1`
  (ASSUME_TAC o SYM) THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `192` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Finish the simulation before completing the mathematics ***)

  P521_CB_ACCSTEPS_TAC execth
   [62;64;66;68;70;72;74;76;78] (62--80) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s80" THEN

  (*** Evaluate d and un-condense the inequality ***)

  SUBGOAL_THEN
   `val(d:int64) = 2 EXP 9 * (2 EXP 55 - 1) + val(sum_s45:int64) MOD 2 EXP 9`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "d" THEN ONCE_REWRITE_TAC[WORD_BITWISE_RULE
     `word_or a b = word_or b (word_and a (word_not b))`] THEN
    SIMP_TAC[VAL_WORD_OR_DISJOINT; WORD_BITWISE_RULE
     `word_and x (word_and y (word_not x)) = word 0`] THEN
    REWRITE_TAC[GSYM VAL_WORD_AND_MASK_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `2 EXP 512 * val(sum_s45:int64) MOD 2 EXP 9 +
    bignum_of_wordlist
     [sum_s23; sum_s26; sum_s29; sum_s32; sum_s35; sum_s38; sum_s41; sum_s44] =
    ca MOD 2 EXP 521`
  (LABEL_TAC "*") THENL
   [CONV_TAC SYM_CONV THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 521 = 2 EXP 512 * 2 EXP 9`] THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `64 * 8`)] THEN
    SIMP_TAC[LENGTH; ARITH_LT; ARITH_LE; MOD_MULT_MOD; ADD_CLAUSES;
             ARITH_SUC; BIGNUM_OF_WORDLIST_BOUND; MOD_LT; DIV_LT;
             MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN ARITH_TAC;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `2 EXP 521 <= ca MOD 2 EXP 521 + val(h:int64) + 1 <=> carry_s61`
  MP_TAC THENL
   [REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN EXPAND_TAC "carry_s61" THEN
    ONCE_REWRITE_TAC[bignum_of_wordlist] THEN
    MATCH_MP_TAC(TAUT
     `!p q. ((p ==> ~r) /\ (q ==> ~s)) /\ (p <=> q) /\ (~p /\ ~q ==> (r <=> s))
            ==> (r <=> s)`) THEN
    MAP_EVERY EXISTS_TAC
     [`bignum_of_wordlist
        [sum_s26; sum_s29; sum_s32; sum_s35; sum_s38; sum_s41; sum_s44] <
       2 EXP (64 * 7) - 1`;
      `val(dd:int64) < 2 EXP 64 - 1`] THEN
    CONJ_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(ARITH_RULE
      `2 EXP 64 * b + d < 2 EXP 64 * (a + 1) + c ==> a < b ==> ~(c <= d)`) THEN
      MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
      MP_TAC(SPEC `sum_s23:int64` VAL_BOUND_64) THEN ARITH_TAC;
      SIMP_TAC[BIGNUM_OF_WORDLIST_LT_MAX; LENGTH; ARITH_EQ; ARITH_SUC]] THEN
    REWRITE_TAC[GSYM NOT_ALL] THEN MP_TAC(ISPEC `dd:int64` VAL_EQ_MAX) THEN
    SIMP_TAC[VAL_BOUND_64; DIMINDEX_64; ARITH_RULE
      `a < n ==> (a < n - 1 <=> ~(a = n - 1))`] THEN
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "dd" THEN
    REWRITE_TAC[WORD_NOT_AND; ALL; WORD_OR_EQ_0] THEN
    REWRITE_TAC[WORD_RULE `word_not d = e <=> d = word_not e`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_REDUCE_CONV THEN
    MP_TAC(ARITH_RULE `val(sum_s45:int64) MOD 2 EXP 9 = 511 \/
                       val(sum_s45:int64) MOD 2 EXP 9 < 511`) THEN
    MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
    MP_TAC(SPEC `sum_s23:int64` VAL_BOUND_64) THEN ARITH_TAC;
    FIRST_X_ASSUM(K ALL_TAC o check (is_iff o concl))] THEN

  (*** Also evaluate h ***)

  SUBGOAL_THEN `val(h:int64) = ca DIV 2 EXP 521` SUBST_ALL_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[VAL_WORD_USHR] THEN
    EXPAND_TAC "ca" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN

  (*** Now complete the mathematics ***)

  SUBGOAL_THEN
   `2 EXP 521 <= ca MOD 2 EXP 521 + ca DIV 2 EXP 521 + 1 <=>
    p_521 <= ca DIV 2 EXP 521 + ca MOD 2 EXP 521`
  SUBST1_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; DISCH_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`521`;
    `if ca DIV 2 EXP 521 + ca MOD 2 EXP 521 < p_521
     then &(ca DIV 2 EXP 521 + ca MOD 2 EXP 521)
     else &(ca DIV 2 EXP 521 + ca MOD 2 EXP 521) - &p_521`] THEN
  REPEAT CONJ_TAC THENL
   [BOUNDER_TAC[];
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC;
    W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o rand o lhand o snd) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `ca < 2 EXP 527` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ONCE_REWRITE_TAC[COND_RAND] THEN
    SIMP_TAC[GSYM NOT_LE; COND_SWAP; GSYM REAL_OF_NUM_SUB; COND_ID]] THEN
  ASM_REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
  REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD; p_521] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P521_CB_CMSUB38_P521_TAC msim execth lvs =
  msim 90 lvs (p521_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) t = n
    ==> nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) s =
              n)
         (\s. read RIP s = pcout /\
              (m < 2 * p_521 /\ n <= p_521
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                     8 * 9)) s) = (&3 * &m - &8 * &n) rem &p_521))
            (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9;
                        R10; R11; R12; R13; R14; R15] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the bound assumption for simplicity ***)

  ASM_CASES_TAC `m < 2 * p_521 /\ n <= p_521` THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
    X86_SIM_TAC execth (1--90)] THEN

  (*** Digitize and introduce the shifted and flipped version of n ***)

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m_" o lhand o concl) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist
     [word_shl (word_not n_0) 3;
      word_subword ((word_join:int64->int64->int128)
                    (word_not n_1) (word_not n_0)) (61,64);
      word_subword ((word_join:int64->int64->int128)
                    (word_not n_2) (word_not n_1)) (61,64);
      word_subword ((word_join:int64->int64->int128)
                    (word_not n_3) (word_not n_2)) (61,64);
      word_subword ((word_join:int64->int64->int128)
                    (word_not n_4) (word_not n_3)) (61,64);
      word_subword ((word_join:int64->int64->int128)
                    (word_not n_5) (word_not n_4)) (61,64);
      word_subword ((word_join:int64->int64->int128)
                    (word_not n_6) (word_not n_5)) (61,64);
      word_subword ((word_join:int64->int64->int128)
                    (word_not n_7) (word_not n_6)) (61,64);
      word_subword ((word_join:int64->int64->int128)
                    (word_xor n_8 (word 0x1FF)) (word_not n_7)) (61,64)]` THEN
  SUBGOAL_THEN `8 * (p_521 - n) = n'` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `8 * n + m = 8 * p ==> 8 * (p - n) = m`) THEN
    SUBGOAL_THEN `n DIV 2 EXP 512 < 2 EXP 9` MP_TAC THENL
     [UNDISCH_TAC `n <= p_521` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
      EXPAND_TAC "n" THEN
      CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
      REWRITE_TAC[GSYM UPPER_BITS_ZERO]] THEN
    EXPAND_TAC "n'" THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
     `(!i. P i) ==> (!i. i < 64 ==> P i)`)) THEN
    CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    REWRITE_TAC[bignum_of_wordlist; REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
    REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
    REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
    REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_SHL;
                BIT_WORD_NOT; BIT_WORD_XOR; DIMINDEX_64; DIMINDEX_128] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_BITVAL_NOT] THEN
    REWRITE_TAC[p_521] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `(&3 * &m - &8 * &n) rem &p_521 =
    (&3 * &m + &8 * (&p_521 - &n)) rem &p_521`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** The basic multiply-add block = ca, then forget the components ***)

  ABBREV_TAC `ca = 3 * m + n'` THEN
  SUBGOAL_THEN `ca < 2 EXP 527` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ca"; "n'"] THEN UNDISCH_TAC `m < 2 * p_521` THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN

  P521_CB_ACCSTEPS_TAC execth (30--55) (1--55) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s31; sum_s34; sum_s37; sum_s40;
      sum_s43; sum_s46; sum_s49; sum_s52; sum_s55] = ca`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ca < 2 EXP 527` THEN REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
      ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED] THEN EXPAND_TAC "ca"] THEN
    UNDISCH_THEN `8 * (p_521 - n) = n'` (K ALL_TAC) THEN
    MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `m:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `n:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `n':num` o concl)))] THEN

  (*** Breaking the problem down to (h + l) MOD p_521 ***)

  SUBGOAL_THEN `ca MOD p_521 = (ca DIV 2 EXP 521 + ca MOD 2 EXP 521) MOD p_521`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
     [ARITH_RULE `ca = 2 EXP 521 * ca DIV 2 EXP 521 + ca MOD 2 EXP 521`] THEN
    REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
     `(e == 1) (mod p) ==> (e * h + l == h + l) (mod p)`) THEN
    REWRITE_TAC[p_521; CONG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ca DIV 2 EXP 521 < 2 EXP 64 /\ ca MOD 2 EXP 521 < 2 EXP 521`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN UNDISCH_TAC `ca < 2 EXP 527` THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Splitting up and stuffing 1 bits into the low part ***)

  X86_STEPS_TAC execth (56--65) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_AND_ASSOC; DIMINDEX_64]) THEN
  MAP_EVERY ABBREV_TAC
   [`h:int64 = word_ushr sum_s55 9`;
    `d:int64 = word_or sum_s55 (word 18446744073709551104)`;
    `dd:int64 = word_and sum_s34 (word_and sum_s37 (word_and sum_s40
      (word_and sum_s43 (word_and sum_s46 (word_and sum_s49 sum_s52)))))`] THEN

  (*** The comparison in its direct condensed form ***)

  P521_CB_ACCSTEPS_TAC execth [67;69;71] (66--71) THEN

  SUBGOAL_THEN
   `&(val (word_add h (word 1):int64)):real = &(val h) + &1`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; VAL_WORD_ADD_CASES] THEN
    REWRITE_TAC[DIMINDEX_64; VAL_WORD_1] THEN
    MATCH_MP_TAC(MESON[] `p ==> (if p then x else y) = x`) THEN
    SUBST1_TAC(SYM(ASSUME `word_ushr sum_s55 9 = (h:int64)`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `carry_s71 <=>
    2 EXP 192 <=
      2 EXP 128 * val(d:int64) + 2 EXP 64 * val(dd:int64) +
      val(h:int64) + val(sum_s31:int64) + 1`
  (ASSUME_TAC o SYM) THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `192` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Finish the simulation before completing the mathematics ***)

  P521_CB_ACCSTEPS_TAC execth
   [72;74;76;78;80;82;84;86;88] (72--90) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s90" THEN

  (*** Evaluate d and un-condense the inequality ***)

  SUBGOAL_THEN
   `val(d:int64) = 2 EXP 9 * (2 EXP 55 - 1) + val(sum_s55:int64) MOD 2 EXP 9`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "d" THEN ONCE_REWRITE_TAC[WORD_BITWISE_RULE
     `word_or a b = word_or b (word_and a (word_not b))`] THEN
    SIMP_TAC[VAL_WORD_OR_DISJOINT; WORD_BITWISE_RULE
     `word_and x (word_and y (word_not x)) = word 0`] THEN
    REWRITE_TAC[GSYM VAL_WORD_AND_MASK_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `2 EXP 512 * val(sum_s55:int64) MOD 2 EXP 9 +
    bignum_of_wordlist
     [sum_s31; sum_s34; sum_s37; sum_s40; sum_s43; sum_s46; sum_s49; sum_s52] =
    ca MOD 2 EXP 521`
  (LABEL_TAC "*") THENL
   [CONV_TAC SYM_CONV THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 521 = 2 EXP 512 * 2 EXP 9`] THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `64 * 8`)] THEN
    SIMP_TAC[LENGTH; ARITH_LT; ARITH_LE; MOD_MULT_MOD; ADD_CLAUSES;
             ARITH_SUC; BIGNUM_OF_WORDLIST_BOUND; MOD_LT; DIV_LT;
             MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN ARITH_TAC;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `2 EXP 521 <= ca MOD 2 EXP 521 + val(h:int64) + 1 <=> carry_s71`
  MP_TAC THENL
   [REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN EXPAND_TAC "carry_s71" THEN
    ONCE_REWRITE_TAC[bignum_of_wordlist] THEN
    MATCH_MP_TAC(TAUT
     `!p q. ((p ==> ~r) /\ (q ==> ~s)) /\ (p <=> q) /\ (~p /\ ~q ==> (r <=> s))
            ==> (r <=> s)`) THEN
    MAP_EVERY EXISTS_TAC
     [`bignum_of_wordlist
        [sum_s34; sum_s37; sum_s40; sum_s43; sum_s46; sum_s49; sum_s52] <
       2 EXP (64 * 7) - 1`;
      `val(dd:int64) < 2 EXP 64 - 1`] THEN
    CONJ_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(ARITH_RULE
      `2 EXP 64 * b + d < 2 EXP 64 * (a + 1) + c ==> a < b ==> ~(c <= d)`) THEN
      MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
      MP_TAC(SPEC `sum_s31:int64` VAL_BOUND_64) THEN ARITH_TAC;
      SIMP_TAC[BIGNUM_OF_WORDLIST_LT_MAX; LENGTH; ARITH_EQ; ARITH_SUC]] THEN
    REWRITE_TAC[GSYM NOT_ALL] THEN MP_TAC(ISPEC `dd:int64` VAL_EQ_MAX) THEN
    SIMP_TAC[VAL_BOUND_64; DIMINDEX_64; ARITH_RULE
      `a < n ==> (a < n - 1 <=> ~(a = n - 1))`] THEN
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "dd" THEN
    REWRITE_TAC[WORD_NOT_AND; ALL; WORD_OR_EQ_0] THEN
    REWRITE_TAC[WORD_RULE `word_not d = e <=> d = word_not e`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_REDUCE_CONV THEN
    MP_TAC(ARITH_RULE `val(sum_s55:int64) MOD 2 EXP 9 = 511 \/
                       val(sum_s55:int64) MOD 2 EXP 9 < 511`) THEN
    MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
    MP_TAC(SPEC `sum_s31:int64` VAL_BOUND_64) THEN ARITH_TAC;
    FIRST_X_ASSUM(K ALL_TAC o check (is_iff o concl))] THEN

  (*** Also evaluate h ***)

  SUBGOAL_THEN `val(h:int64) = ca DIV 2 EXP 521` SUBST_ALL_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[VAL_WORD_USHR] THEN
    EXPAND_TAC "ca" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN

  (*** Now complete the mathematics ***)

  SUBGOAL_THEN
   `2 EXP 521 <= ca MOD 2 EXP 521 + ca DIV 2 EXP 521 + 1 <=>
    p_521 <= ca DIV 2 EXP 521 + ca MOD 2 EXP 521`
  SUBST1_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; DISCH_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`521`;
    `if ca DIV 2 EXP 521 + ca MOD 2 EXP 521 < p_521
     then &(ca DIV 2 EXP 521 + ca MOD 2 EXP 521)
     else &(ca DIV 2 EXP 521 + ca MOD 2 EXP 521) - &p_521`] THEN
  REPEAT CONJ_TAC THENL
   [BOUNDER_TAC[];
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC;
    W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o rand o lhand o snd) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `ca < 2 EXP 527` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ONCE_REWRITE_TAC[COND_RAND] THEN
    SIMP_TAC[GSYM NOT_LE; COND_SWAP; GSYM REAL_OF_NUM_SUB; COND_ID]] THEN
  ASM_REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
  REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD; p_521] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P521_CB_SUB3W_P521_TAC msim execth lvs =
  msim 100 lvs (p521_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2 p4 n4.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) t = n
    ==>
    !k. read(memory :> bytes(word_add (read p4 t) (word n4),8 * 9)) t = k
    ==> nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) s =
              n /\
              read(memory :> bytes(word_add (read p4 t) (word n4),8 * 9)) s =
              k)
         (\s. read RIP s = pcout /\
              (m < 2 * p_521 /\ n <= p_521 /\ k <= p_521
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                     8 * 9)) s) = (&m - (&n + &k)) rem &p_521))
            (MAYCHANGE [RIP; RAX; RBX; RCX; RDX; R8; R9;
                        R10; R11; R12; R13; R14; R15] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the bound assumption for simplicity ***)

  ASM_CASES_TAC `m < 2 * p_521 /\ n <= p_521 /\ k <= p_521` THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC);
    X86_SIM_TAC execth (1--100)] THEN

  (*** Digitize and switch to the sum m + (p_521 - n) + (p_521 - k) ***)

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "k_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m_" o lhand o concl) THEN

  SUBGOAL_THEN
   `(&m - (&n + &k)) rem &p_521 =
    (&m + (&p_521 - &n) + (&p_521 - &k)) rem &p_521`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** The basic three-way addition block = ca, then forget the components ***)

  ABBREV_TAC `ca:num = m + (p_521 - n) + (p_521 - k)` THEN
  SUBGOAL_THEN `ca < 2 EXP 523` ASSUME_TAC THENL
   [EXPAND_TAC "ca" THEN
    MAP_EVERY UNDISCH_TAC [`m < 2 * p_521`; `n <= p_521`; `k <= p_521`] THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN

  P521_CB_ACCSTEPS_TAC execth
   [7;8;14;15;21;22;28;29;35;36;42;43;49;50;56;57;63;64] (1--65) THEN
  ABBREV_TAC `topw:int64 = word_add sum_s64 (word 1024)` THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s8; sum_s15; sum_s22; sum_s29;
      sum_s36; sum_s43; sum_s50; sum_s57; topw] = ca`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ca < 2 EXP 523` THEN REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
      ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED] THEN EXPAND_TAC "ca"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB] THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"; "k"; "topw"] THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_OF_NUM_MOD] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES; p_521] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `m:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `n:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `k:num` o concl)))] THEN

  (*** Breaking the problem down to (h + l) MOD p_521 ***)

  SUBGOAL_THEN `ca MOD p_521 = (ca DIV 2 EXP 521 + ca MOD 2 EXP 521) MOD p_521`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
     [ARITH_RULE `ca = 2 EXP 521 * ca DIV 2 EXP 521 + ca MOD 2 EXP 521`] THEN
    REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
     `(e == 1) (mod p) ==> (e * h + l == h + l) (mod p)`) THEN
    REWRITE_TAC[p_521; CONG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ca DIV 2 EXP 521 < 2 EXP 64 /\ ca MOD 2 EXP 521 < 2 EXP 521`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN UNDISCH_TAC `ca < 2 EXP 523` THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Splitting up and stuffing 1 bits into the low part ***)

  X86_STEPS_TAC execth (66--75) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_AND_ASSOC; DIMINDEX_64]) THEN
  MAP_EVERY ABBREV_TAC
   [`h:int64 = word_ushr topw 9`;
    `d:int64 = word_or topw (word 18446744073709551104)`;
    `dd:int64 = word_and sum_s15 (word_and sum_s22 (word_and sum_s29
      (word_and sum_s36 (word_and sum_s43 (word_and sum_s50 sum_s57)))))`] THEN

  (*** The comparison in its direct condensed form ***)

  P521_CB_ACCSTEPS_TAC execth [77;79;81] (76--81) THEN

  SUBGOAL_THEN
   `&(val (word_add h (word 1):int64)):real = &(val h) + &1`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; VAL_WORD_ADD_CASES] THEN
    REWRITE_TAC[DIMINDEX_64; VAL_WORD_1] THEN
    MATCH_MP_TAC(MESON[] `p ==> (if p then x else y) = x`) THEN
    SUBST1_TAC(SYM(ASSUME `word_ushr topw 9 = (h:int64)`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `carry_s81 <=>
    2 EXP 192 <=
      2 EXP 128 * val(d:int64) + 2 EXP 64 * val(dd:int64) +
      val(h:int64) + val(sum_s8:int64) + 1`
  (ASSUME_TAC o SYM) THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `192` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Finish the simulation before completing the mathematics ***)

  P521_CB_ACCSTEPS_TAC execth
   [82;84;86;88;90;92;94;96;98] (82--100) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s100" THEN

  (*** Evaluate d and un-condense the inequality ***)

  SUBGOAL_THEN
   `val(d:int64) = 2 EXP 9 * (2 EXP 55 - 1) + val(topw:int64) MOD 2 EXP 9`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "d" THEN ONCE_REWRITE_TAC[WORD_BITWISE_RULE
     `word_or a b = word_or b (word_and a (word_not b))`] THEN
    SIMP_TAC[VAL_WORD_OR_DISJOINT; WORD_BITWISE_RULE
     `word_and x (word_and y (word_not x)) = word 0`] THEN
    REWRITE_TAC[GSYM VAL_WORD_AND_MASK_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `2 EXP 512 * val(topw:int64) MOD 2 EXP 9 +
    bignum_of_wordlist
     [sum_s8; sum_s15; sum_s22; sum_s29; sum_s36; sum_s43; sum_s50; sum_s57] =
    ca MOD 2 EXP 521`
  (LABEL_TAC "*") THENL
   [CONV_TAC SYM_CONV THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 521 = 2 EXP 512 * 2 EXP 9`] THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `64 * 8`)] THEN
    SIMP_TAC[LENGTH; ARITH_LT; ARITH_LE; MOD_MULT_MOD; ADD_CLAUSES;
             ARITH_SUC; BIGNUM_OF_WORDLIST_BOUND; MOD_LT; DIV_LT;
             MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN ARITH_TAC;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `2 EXP 521 <= ca MOD 2 EXP 521 + val(h:int64) + 1 <=> carry_s81`
  MP_TAC THENL
   [REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN EXPAND_TAC "carry_s81" THEN
    ONCE_REWRITE_TAC[bignum_of_wordlist] THEN
    MATCH_MP_TAC(TAUT
     `!p q. ((p ==> ~r) /\ (q ==> ~s)) /\ (p <=> q) /\ (~p /\ ~q ==> (r <=> s))
            ==> (r <=> s)`) THEN
    MAP_EVERY EXISTS_TAC
     [`bignum_of_wordlist
        [sum_s15; sum_s22; sum_s29; sum_s36; sum_s43; sum_s50; sum_s57] <
       2 EXP (64 * 7) - 1`;
      `val(dd:int64) < 2 EXP 64 - 1`] THEN
    CONJ_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(ARITH_RULE
      `2 EXP 64 * b + d < 2 EXP 64 * (a + 1) + c ==> a < b ==> ~(c <= d)`) THEN
      MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
      MP_TAC(SPEC `sum_s8:int64` VAL_BOUND_64) THEN ARITH_TAC;
      SIMP_TAC[BIGNUM_OF_WORDLIST_LT_MAX; LENGTH; ARITH_EQ; ARITH_SUC]] THEN
    REWRITE_TAC[GSYM NOT_ALL] THEN MP_TAC(ISPEC `dd:int64` VAL_EQ_MAX) THEN
    SIMP_TAC[VAL_BOUND_64; DIMINDEX_64; ARITH_RULE
      `a < n ==> (a < n - 1 <=> ~(a = n - 1))`] THEN
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "dd" THEN
    REWRITE_TAC[WORD_NOT_AND; ALL; WORD_OR_EQ_0] THEN
    REWRITE_TAC[WORD_RULE `word_not d = e <=> d = word_not e`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_REDUCE_CONV THEN
    MP_TAC(ARITH_RULE `val(topw:int64) MOD 2 EXP 9 = 511 \/
                       val(topw:int64) MOD 2 EXP 9 < 511`) THEN
    MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
    MP_TAC(SPEC `sum_s8:int64` VAL_BOUND_64) THEN ARITH_TAC;
    FIRST_X_ASSUM(K ALL_TAC o check (is_iff o concl))] THEN

  (*** Also evaluate h ***)

  SUBGOAL_THEN `val(h:int64) = ca DIV 2 EXP 521` SUBST_ALL_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[VAL_WORD_USHR] THEN
    EXPAND_TAC "ca" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN

  (*** Now complete the mathematics ***)

  SUBGOAL_THEN
   `2 EXP 521 <= ca MOD 2 EXP 521 + ca DIV 2 EXP 521 + 1 <=>
    p_521 <= ca DIV 2 EXP 521 + ca MOD 2 EXP 521`
  SUBST1_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; DISCH_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`521`;
    `if ca DIV 2 EXP 521 + ca MOD 2 EXP 521 < p_521
     then &(ca DIV 2 EXP 521 + ca MOD 2 EXP 521)
     else &(ca DIV 2 EXP 521 + ca MOD 2 EXP 521) - &p_521`] THEN
  REPEAT CONJ_TAC THENL
   [BOUNDER_TAC[];
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC;
    W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o rand o lhand o snd) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `ca < 2 EXP 523` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ONCE_REWRITE_TAC[COND_RAND] THEN
    SIMP_TAC[GSYM NOT_LE; COND_SWAP; GSYM REAL_OF_NUM_SUB; COND_ID]] THEN
  ASM_REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
  REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD; p_521] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P521_CB_CMSUBC9_P521_ALT_TAC msim execth lvs =
  msim 138 lvs (p521_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) t = n
    ==> nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) s =
              n)
         (\s. read RIP s = pcout /\
              (m < 2 * p_521 /\ n <= p_521
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                     8 * 9)) s) = (&12 * &m - &9 * &n) rem &p_521))
            (MAYCHANGE [RIP; RAX; RBX; RBP; RCX; RDX; R8; R9;
                        R10; R11; R12; R13; R14; R15] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the bound assumption for simplicity ***)

  ASM_CASES_TAC `m < 2 * p_521 /\ n <= p_521` THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
    X86_SIM_TAC execth (1--138)] THEN

  (*** Digitize and introduce the sign-flipped version of n ***)

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m_" o lhand o concl) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist
    [word_not n_0; word_not n_1; word_not n_2; word_not n_3; word_not n_4;
     word_not n_5; word_not n_6; word_not n_7; word_xor n_8 (word 0x1FF)]` THEN

  SUBGOAL_THEN `p_521 - n = n'` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `n + m:num = p ==> p - n = m`) THEN
    MAP_EVERY EXPAND_TAC ["n"; "n'"] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    SUBGOAL_THEN
     `&(val(word_xor (n_8:int64) (word 511))):real = &2 pow 9 - &1 - &(val n_8)`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_VAL_WORD_XOR];
      REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64; p_521] THEN
      REAL_ARITH_TAC] THEN
    CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MATCH_MP_TAC(REAL_ARITH
     `n':real = n ==> (n + c) - &2 * n' = c - n`) THEN
    REWRITE_TAC[VAL_WORD_AND_MASK_WORD; ARITH_RULE `511 = 2 EXP 9 - 1`] THEN
    REWRITE_TAC[REAL_OF_NUM_EQ] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `n <= p_521` THEN
    DISCH_THEN(MP_TAC o MATCH_MP (ARITH_RULE
     `n <= p ==> n DIV 2 EXP 512 <= p DIV 2 EXP 512`)) THEN
    EXPAND_TAC "n" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `(&12 * &m - &9 * &n) rem &p_521 =
    (&12 * &m + &9 * (&p_521 - &n)) rem &p_521`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** The basic multiply-add block = ca, then forget the components ***)

  ABBREV_TAC `ca = 12 * m + 9 * n'` THEN
  SUBGOAL_THEN `ca < 2 EXP 527` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ca"; "n'"] THEN UNDISCH_TAC `m < 2 * p_521` THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN

  P521_CB_GEN_ACCSTEPS_TAC
   (fun _ -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
                `word_sub x (word_neg y):int64 = word_add x y`]) THEN
              RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
               `word_mul x (word n) = word(0 + val x * n)`]))
    execth (1--103) (1--103) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s57; sum_s63; sum_s69; sum_s75;
      sum_s81; sum_s87; sum_s93; sum_s99; sum_s103] = ca`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "ca" THEN CONJ_TAC THENL
     [UNDISCH_TAC `m < 2 * p_521` THEN EXPAND_TAC "n'" THEN
      REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0; p_521] THEN ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    UNDISCH_THEN `p_521 - n = n'` (K ALL_TAC) THEN
    MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `m:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `n:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `n':num` o concl)))] THEN

  (*** Breaking the problem down to (h + l) MOD p_521 ***)

  SUBGOAL_THEN `ca MOD p_521 = (ca DIV 2 EXP 521 + ca MOD 2 EXP 521) MOD p_521`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
     [ARITH_RULE `ca = 2 EXP 521 * ca DIV 2 EXP 521 + ca MOD 2 EXP 521`] THEN
    REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
     `(e == 1) (mod p) ==> (e * h + l == h + l) (mod p)`) THEN
    REWRITE_TAC[p_521; CONG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ca DIV 2 EXP 521 < 2 EXP 64 /\ ca MOD 2 EXP 521 < 2 EXP 521`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN UNDISCH_TAC `ca < 2 EXP 527` THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Splitting up and stuffing 1 bits into the low part ***)

  X86_STEPS_TAC execth (104--113) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_AND_ASSOC; DIMINDEX_64]) THEN
  MAP_EVERY ABBREV_TAC
   [`h:int64 = word_ushr sum_s103 9`;
    `d:int64 = word_or sum_s103 (word 18446744073709551104)`;
    `dd:int64 = word_and sum_s63 (word_and sum_s69 (word_and sum_s75
      (word_and sum_s81 (word_and sum_s87 (word_and sum_s93 sum_s99)))))`] THEN

  (*** The comparison in its direct condensed form ***)

  P521_CB_ACCSTEPS_TAC execth [115;117;119] (114--119) THEN

  SUBGOAL_THEN
   `&(val (word_add h (word 1):int64)):real = &(val h) + &1`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; VAL_WORD_ADD_CASES] THEN
    REWRITE_TAC[DIMINDEX_64; VAL_WORD_1] THEN
    MATCH_MP_TAC(MESON[] `p ==> (if p then x else y) = x`) THEN
    SUBST1_TAC(SYM(ASSUME `word_ushr sum_s103 9 = (h:int64)`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `carry_s119 <=>
    2 EXP 192 <=
      2 EXP 128 * val(d:int64) + 2 EXP 64 * val(dd:int64) +
      val(h:int64) + val(sum_s57:int64) + 1`
  (ASSUME_TAC o SYM) THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `192` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Finish the simulation before completing the mathematics ***)

  P521_CB_ACCSTEPS_TAC execth
   [120;122;124;126;128;130;132;134;136] (120--138) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s138" THEN

  (*** Evaluate d and un-condense the inequality ***)

  SUBGOAL_THEN
   `val(d:int64) = 2 EXP 9 * (2 EXP 55 - 1) + val(sum_s103:int64) MOD 2 EXP 9`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "d" THEN ONCE_REWRITE_TAC[WORD_BITWISE_RULE
     `word_or a b = word_or b (word_and a (word_not b))`] THEN
    SIMP_TAC[VAL_WORD_OR_DISJOINT; WORD_BITWISE_RULE
     `word_and x (word_and y (word_not x)) = word 0`] THEN
    REWRITE_TAC[GSYM VAL_WORD_AND_MASK_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `2 EXP 512 * val(sum_s103:int64) MOD 2 EXP 9 +
    bignum_of_wordlist
     [sum_s57; sum_s63; sum_s69; sum_s75; sum_s81; sum_s87; sum_s93; sum_s99] =
    ca MOD 2 EXP 521`
  (LABEL_TAC "*") THENL
   [CONV_TAC SYM_CONV THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 521 = 2 EXP 512 * 2 EXP 9`] THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `64 * 8`)] THEN
    SIMP_TAC[LENGTH; ARITH_LT; ARITH_LE; MOD_MULT_MOD; ADD_CLAUSES;
             ARITH_SUC; BIGNUM_OF_WORDLIST_BOUND; MOD_LT; DIV_LT;
             MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN ARITH_TAC;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `2 EXP 521 <= ca MOD 2 EXP 521 + val(h:int64) + 1 <=> carry_s119`
   MP_TAC THENL
   [REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN EXPAND_TAC "carry_s119" THEN
    ONCE_REWRITE_TAC[bignum_of_wordlist] THEN
    MATCH_MP_TAC(TAUT
     `!p q. ((p ==> ~r) /\ (q ==> ~s)) /\ (p <=> q) /\ (~p /\ ~q ==> (r <=> s))
            ==> (r <=> s)`) THEN
    MAP_EVERY EXISTS_TAC
     [`bignum_of_wordlist
        [sum_s63; sum_s69; sum_s75; sum_s81; sum_s87; sum_s93; sum_s99] <
       2 EXP (64 * 7) - 1`;
      `val(dd:int64) < 2 EXP 64 - 1`] THEN
    CONJ_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(ARITH_RULE
      `2 EXP 64 * b + d < 2 EXP 64 * (a + 1) + c ==> a < b ==> ~(c <= d)`) THEN
      MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
      MP_TAC(SPEC `sum_s57:int64` VAL_BOUND_64) THEN ARITH_TAC;
      SIMP_TAC[BIGNUM_OF_WORDLIST_LT_MAX; LENGTH; ARITH_EQ; ARITH_SUC]] THEN
    REWRITE_TAC[GSYM NOT_ALL] THEN MP_TAC(ISPEC `dd:int64` VAL_EQ_MAX) THEN
    SIMP_TAC[VAL_BOUND_64; DIMINDEX_64; ARITH_RULE
      `a < n ==> (a < n - 1 <=> ~(a = n - 1))`] THEN
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "dd" THEN
    REWRITE_TAC[WORD_NOT_AND; ALL; WORD_OR_EQ_0] THEN
    REWRITE_TAC[WORD_RULE `word_not d = e <=> d = word_not e`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_REDUCE_CONV THEN
    MP_TAC(ARITH_RULE `val(sum_s103:int64) MOD 2 EXP 9 = 511 \/
                       val(sum_s103:int64) MOD 2 EXP 9 < 511`) THEN
    MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
    MP_TAC(SPEC `sum_s57:int64` VAL_BOUND_64) THEN ARITH_TAC;
    FIRST_X_ASSUM(K ALL_TAC o check (is_iff o concl))] THEN

  (*** Also evaluate h ***)

  SUBGOAL_THEN `val(h:int64) = ca DIV 2 EXP 521` SUBST_ALL_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[VAL_WORD_USHR] THEN
    EXPAND_TAC "ca" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN

  (*** Now complete the mathematics ***)

  SUBGOAL_THEN
   `2 EXP 521 <= ca MOD 2 EXP 521 + ca DIV 2 EXP 521 + 1 <=>
    p_521 <= ca DIV 2 EXP 521 + ca MOD 2 EXP 521`
  SUBST1_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; DISCH_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`521`;
    `if ca DIV 2 EXP 521 + ca MOD 2 EXP 521 < p_521
     then &(ca DIV 2 EXP 521 + ca MOD 2 EXP 521)
     else &(ca DIV 2 EXP 521 + ca MOD 2 EXP 521) - &p_521`] THEN
  REPEAT CONJ_TAC THENL
   [BOUNDER_TAC[];
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC;
    W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o rand o lhand o snd) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `ca < 2 EXP 527` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ONCE_REWRITE_TAC[COND_RAND] THEN
    SIMP_TAC[GSYM NOT_LE; COND_SWAP; GSYM REAL_OF_NUM_SUB; COND_ID]] THEN
  ASM_REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
  REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD; p_521] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P521_CB_CMSUB38_P521_ALT_TAC msim execth lvs =
  msim 112 lvs (p521_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) t = n
    ==> nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) s =
              n)
         (\s. read RIP s = pcout /\
              (m < 2 * p_521 /\ n <= p_521
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                     8 * 9)) s) = (&3 * &m - &8 * &n) rem &p_521))
            (MAYCHANGE [RIP; RAX; RBX; RBP; RCX; RDX; R8; R9;
                        R10; R11; R12; R13; R14; R15] ,,
             MAYCHANGE
               [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the bound assumption for simplicity ***)

  ASM_CASES_TAC `m < 2 * p_521 /\ n <= p_521` THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
    X86_SIM_TAC execth (1--112)] THEN

  (*** Digitize and introduce the shifted and flipped version of n ***)

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "m_" o lhand o concl) THEN
  ABBREV_TAC
   `n' = bignum_of_wordlist
     [word_shl (word_not n_0) 3;
      word_subword ((word_join:int64->int64->int128)
                    (word_not n_1) (word_not n_0)) (61,64);
      word_subword ((word_join:int64->int64->int128)
                    (word_not n_2) (word_not n_1)) (61,64);
      word_subword ((word_join:int64->int64->int128)
                    (word_not n_3) (word_not n_2)) (61,64);
      word_subword ((word_join:int64->int64->int128)
                    (word_not n_4) (word_not n_3)) (61,64);
      word_subword ((word_join:int64->int64->int128)
                    (word_not n_5) (word_not n_4)) (61,64);
      word_subword ((word_join:int64->int64->int128)
                    (word_not n_6) (word_not n_5)) (61,64);
      word_subword ((word_join:int64->int64->int128)
                    (word_not n_7) (word_not n_6)) (61,64);
      word_subword ((word_join:int64->int64->int128)
                    (word_xor n_8 (word 0x1FF)) (word_not n_7)) (61,64)]` THEN
  SUBGOAL_THEN `8 * (p_521 - n) = n'` ASSUME_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `8 * n + m = 8 * p ==> 8 * (p - n) = m`) THEN
    SUBGOAL_THEN `n DIV 2 EXP 512 < 2 EXP 9` MP_TAC THENL
     [UNDISCH_TAC `n <= p_521` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
      EXPAND_TAC "n" THEN
      CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
      REWRITE_TAC[GSYM UPPER_BITS_ZERO]] THEN
    EXPAND_TAC "n'" THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    DISCH_THEN(MP_TAC o MATCH_MP (MESON[]
     `(!i. P i) ==> (!i. i < 64 ==> P i)`)) THEN
    CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    REWRITE_TAC[bignum_of_wordlist; REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[val_def; DIMINDEX_64; bignum_of_wordlist] THEN
    REWRITE_TAC[ARITH_RULE `i < 64 <=> 0 <= i /\ i <= 63`] THEN
    REWRITE_TAC[GSYM IN_NUMSEG; IN_GSPEC] THEN
    REWRITE_TAC[BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_SHL;
                BIT_WORD_NOT; BIT_WORD_XOR; DIMINDEX_64; DIMINDEX_128] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_NSUM_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_BITVAL_NOT] THEN
    REWRITE_TAC[p_521] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `(&3 * &m - &8 * &n) rem &p_521 =
    (&3 * &m + &8 * (&p_521 - &n)) rem &p_521`
  SUBST1_TAC THENL
   [REWRITE_TAC[INT_REM_EQ] THEN CONV_TAC INTEGER_RULE;
    ASM_SIMP_TAC[INT_OF_NUM_CLAUSES; INT_OF_NUM_SUB; INT_OF_NUM_REM]] THEN

  (*** The basic multiply-add block = ca, then forget the components ***)

  ABBREV_TAC `ca = 3 * m + n'` THEN
  SUBGOAL_THEN `ca < 2 EXP 527` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["ca"; "n'"] THEN UNDISCH_TAC `m < 2 * p_521` THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN

  P521_CB_GEN_ACCSTEPS_TAC
    (fun _ -> RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
                `word_sub x (word_neg y):int64 = word_add x y`]) THEN
              RULE_ASSUM_TAC(REWRITE_RULE[WORD_RULE
               `word_mul x (word n) = word(0 + val x * n)`]))
    execth
    [30;31;32; 35;36;37;38; 41;42;43;44; 47;48;49;50; 53;54;55;56;
     59;60;61;62; 65;66;67;68; 71;72;73;74; 76;77] (1--77) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [sum_s31; sum_s37; sum_s43; sum_s49;
      sum_s55; sum_s61; sum_s67; sum_s73; sum_s77] = ca`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN
    CONJ_TAC THENL [BOUNDER_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ca < 2 EXP 527` THEN REWRITE_TAC[REAL_OF_NUM_CLAUSES] THEN
      ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED] THEN EXPAND_TAC "ca"] THEN
    UNDISCH_THEN `8 * (p_521 - n) = n'` (K ALL_TAC) THEN
    MAP_EVERY EXPAND_TAC ["m"; "n'"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC(RAND_CONV REAL_POLY_CONV) THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o
      filter (is_ratconst o rand o concl) o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `m:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `n:num` o concl))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (vfree_in `n':num` o concl)))] THEN

  (*** Breaking the problem down to (h + l) MOD p_521 ***)

  SUBGOAL_THEN `ca MOD p_521 = (ca DIV 2 EXP 521 + ca MOD 2 EXP 521) MOD p_521`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
     [ARITH_RULE `ca = 2 EXP 521 * ca DIV 2 EXP 521 + ca MOD 2 EXP 521`] THEN
    REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
     `(e == 1) (mod p) ==> (e * h + l == h + l) (mod p)`) THEN
    REWRITE_TAC[p_521; CONG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ca DIV 2 EXP 521 < 2 EXP 64 /\ ca MOD 2 EXP 521 < 2 EXP 521`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN UNDISCH_TAC `ca < 2 EXP 527` THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** Splitting up and stuffing 1 bits into the low part ***)

  X86_STEPS_TAC execth (78--87) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_AND_ASSOC; DIMINDEX_64]) THEN
  MAP_EVERY ABBREV_TAC
   [`h:int64 = word_ushr sum_s77 9`;
    `d:int64 = word_or sum_s77 (word 18446744073709551104)`;
    `dd:int64 = word_and sum_s37 (word_and sum_s43 (word_and sum_s49
      (word_and sum_s55 (word_and sum_s61 (word_and sum_s67 sum_s73)))))`] THEN

  (*** The comparison in its direct condensed form ***)

  P521_CB_ACCSTEPS_TAC execth [89;91;93] (88--93) THEN

  SUBGOAL_THEN
   `&(val (word_add h (word 1):int64)):real = &(val h) + &1`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; VAL_WORD_ADD_CASES] THEN
    REWRITE_TAC[DIMINDEX_64; VAL_WORD_1] THEN
    MATCH_MP_TAC(MESON[] `p ==> (if p then x else y) = x`) THEN
    SUBST1_TAC(SYM(ASSUME `word_ushr sum_s77 9 = (h:int64)`)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `carry_s93 <=>
    2 EXP 192 <=
      2 EXP 128 * val(d:int64) + 2 EXP 64 * val(dd:int64) +
      val(h:int64) + val(sum_s31:int64) + 1`
  (ASSUME_TAC o SYM) THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `192` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Finish the simulation before completing the mathematics ***)

  P521_CB_ACCSTEPS_TAC execth
   [94;96;98;100;102;104;106;108;110] (94--112) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s112" THEN

  (*** Evaluate d and un-condense the inequality ***)

  SUBGOAL_THEN
   `val(d:int64) = 2 EXP 9 * (2 EXP 55 - 1) + val(sum_s77:int64) MOD 2 EXP 9`
  SUBST_ALL_TAC THENL
   [EXPAND_TAC "d" THEN ONCE_REWRITE_TAC[WORD_BITWISE_RULE
     `word_or a b = word_or b (word_and a (word_not b))`] THEN
    SIMP_TAC[VAL_WORD_OR_DISJOINT; WORD_BITWISE_RULE
     `word_and x (word_and y (word_not x)) = word 0`] THEN
    REWRITE_TAC[GSYM VAL_WORD_AND_MASK_WORD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `2 EXP 512 * val(sum_s77:int64) MOD 2 EXP 9 +
    bignum_of_wordlist
     [sum_s31; sum_s37; sum_s43; sum_s49; sum_s55; sum_s61; sum_s67; sum_s73] =
    ca MOD 2 EXP 521`
  (LABEL_TAC "*") THENL
   [CONV_TAC SYM_CONV THEN EXPAND_TAC "ca" THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 521 = 2 EXP 512 * 2 EXP 9`] THEN
    REWRITE_TAC[SYM(NUM_REDUCE_CONV `64 * 8`)] THEN
    SIMP_TAC[LENGTH; ARITH_LT; ARITH_LE; MOD_MULT_MOD; ADD_CLAUSES;
             ARITH_SUC; BIGNUM_OF_WORDLIST_BOUND; MOD_LT; DIV_LT;
             MOD_MULT_ADD; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING] THEN ARITH_TAC;
    ALL_TAC] THEN

  SUBGOAL_THEN
   `2 EXP 521 <= ca MOD 2 EXP 521 + val(h:int64) + 1 <=> carry_s93`
  MP_TAC THENL
   [REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN EXPAND_TAC "carry_s93" THEN
    ONCE_REWRITE_TAC[bignum_of_wordlist] THEN
    MATCH_MP_TAC(TAUT
     `!p q. ((p ==> ~r) /\ (q ==> ~s)) /\ (p <=> q) /\ (~p /\ ~q ==> (r <=> s))
            ==> (r <=> s)`) THEN
    MAP_EVERY EXISTS_TAC
     [`bignum_of_wordlist
        [sum_s37; sum_s43; sum_s49; sum_s55; sum_s61; sum_s67; sum_s73] <
       2 EXP (64 * 7) - 1`;
      `val(dd:int64) < 2 EXP 64 - 1`] THEN
    CONJ_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC(ARITH_RULE
      `2 EXP 64 * b + d < 2 EXP 64 * (a + 1) + c ==> a < b ==> ~(c <= d)`) THEN
      MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
      MP_TAC(SPEC `sum_s31:int64` VAL_BOUND_64) THEN ARITH_TAC;
      SIMP_TAC[BIGNUM_OF_WORDLIST_LT_MAX; LENGTH; ARITH_EQ; ARITH_SUC]] THEN
    REWRITE_TAC[GSYM NOT_ALL] THEN MP_TAC(ISPEC `dd:int64` VAL_EQ_MAX) THEN
    SIMP_TAC[VAL_BOUND_64; DIMINDEX_64; ARITH_RULE
      `a < n ==> (a < n - 1 <=> ~(a = n - 1))`] THEN
    DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "dd" THEN
    REWRITE_TAC[WORD_NOT_AND; ALL; WORD_OR_EQ_0] THEN
    REWRITE_TAC[WORD_RULE `word_not d = e <=> d = word_not e`] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN SUBST1_TAC) THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_REDUCE_CONV THEN
    MP_TAC(ARITH_RULE `val(sum_s77:int64) MOD 2 EXP 9 = 511 \/
                       val(sum_s77:int64) MOD 2 EXP 9 < 511`) THEN
    MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN
    MP_TAC(SPEC `sum_s31:int64` VAL_BOUND_64) THEN ARITH_TAC;
    FIRST_X_ASSUM(K ALL_TAC o check (is_iff o concl))] THEN

  (*** Also evaluate h ***)

  SUBGOAL_THEN `val(h:int64) = ca DIV 2 EXP 521` SUBST_ALL_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[VAL_WORD_USHR] THEN
    EXPAND_TAC "ca" THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN

  (*** Now complete the mathematics ***)

  SUBGOAL_THEN
   `2 EXP 521 <= ca MOD 2 EXP 521 + ca DIV 2 EXP 521 + 1 <=>
    p_521 <= ca DIV 2 EXP 521 + ca MOD 2 EXP 521`
  SUBST1_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; DISCH_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`521`;
    `if ca DIV 2 EXP 521 + ca MOD 2 EXP 521 < p_521
     then &(ca DIV 2 EXP 521 + ca MOD 2 EXP 521)
     else &(ca DIV 2 EXP 521 + ca MOD 2 EXP 521) - &p_521`] THEN
  REPEAT CONJ_TAC THENL
   [BOUNDER_TAC[];
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC;
    W(MP_TAC o PART_MATCH (lhand o rand) MOD_CASES o rand o lhand o snd) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `ca < 2 EXP 527` THEN REWRITE_TAC[p_521] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    ONCE_REWRITE_TAC[COND_RAND] THEN
    SIMP_TAC[GSYM NOT_LE; COND_SWAP; GSYM REAL_OF_NUM_SUB; COND_ID]] THEN
  ASM_REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
  REMOVE_THEN "*" (SUBST1_TAC o SYM) THEN
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
  REWRITE_TAC[VAL_WORD_AND_MASK_WORD; bignum_of_wordlist] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD; p_521] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

let P521_CB_MSUB_P521_TAC msim execth lvs =
  msim 37 lvs (p521_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1 p2 n2.
    !m. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = m
    ==>
    !n. read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) t = n
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read RCX s = read RCX t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              m /\
              read(memory :> bytes(word_add (read p2 t) (word n2),8 * 9)) s =
              n)
         (\s. read RIP s = pcout /\
              (m < p_521 /\ n < p_521
               ==> &(read(memory :> bytes(word_add (read p3 t) (word n3),
                          8 * 9)) s) = (&m - &n) rem &p_521))
         (MAYCHANGE [RIP; RAX; RDX; R8; R9; R10; R11; RBX; R12; R13; R14] ,,
          MAYCHANGE
           [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
          MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "n_" o lhand o concl) THEN
  FIRST_ASSUM(BIGNUM_DIGITIZE_TAC "m_" o lhand o concl) THEN

  (*** Initial subtraction x - y, comparison result ***)

  P521_CB_ACCSTEPS_TAC execth [2;4;6;8;10;12;14;16;18] (1--18) THEN

  SUBGOAL_THEN `carry_s18 <=> m < n` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `576` THEN
    MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE') THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** Further optional subtraction mod 2^521 ***)

  P521_CB_ACCSTEPS_TAC execth
   [19;21;23;25;27;29;31;33;35] (19--37) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN

  (*** Map things into the reals, doing case analysis over comparison ***)

  TRANS_TAC EQ_TRANS `if m < n then &m - &n + &p_521:int else &m - &n` THEN
  CONJ_TAC THENL
   [ONCE_REWRITE_TAC[int_eq] THEN ONCE_REWRITE_TAC[COND_RAND] THEN
   REWRITE_TAC[int_of_num_th; int_sub_th; int_add_th];
   CONV_TAC SYM_CONV THEN MATCH_MP_TAC INT_REM_UNIQ THEN
   EXISTS_TAC `if m:num < n then --(&1):int else &0` THEN
   MAP_EVERY UNDISCH_TAC [`m < p_521`; `n < p_521`] THEN
   REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES; p_521] THEN INT_ARITH_TAC] THEN

  (*** Hence show that we get the right result in 521 bits ***)

  CONV_TAC SYM_CONV THEN
  CONV_TAC(RAND_CONV(RAND_CONV BIGNUM_LEXPAND_CONV)) THEN
  ASM_REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 9 - 1`)] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`521`; `&0:real`] THEN CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`m < p_521`; `n < p_521`] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_521] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SPLIT_RULE(8,1)] THEN
    REWRITE_TAC[BIGNUM_OF_WORDLIST_SING; VAL_WORD_AND_MASK_WORD] THEN
    MATCH_MP_TAC(ARITH_RULE
     `x < 2 EXP (64 * 8) ==> x + 2 EXP 512 * n MOD 2 EXP 9 < 2 EXP 521`) THEN
    MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN
  ABBREV_TAC `bb <=> m:num < n` THEN MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; REAL_OF_NUM_MOD; p_521] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE') THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC);;

(* The copy of a staged result to the output at the end of the mixed         *)
(* addition (with the frame of p521_jmixadd).                                *)

let P521_CB_COPY9_TAC msim execth lvs =
  msim 18 lvs (p521_cb_blob_inst execth
  `!(t:x86state) pcin pcout p3 n3 p1 n1.
    !a. read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) t = a
    ==>
    nonoverlapping (word pc,len) (word_add (read p3 t) (word n3),72) /\
    nonoverlapping (word_add (read p1 t) (word n1),72)
                   (word_add (read p3 t) (word n3),72)
    ==> ensures x86
         (\s. bytes_loaded s (word pc) mc /\
              read RIP s = pcin /\
              read RSP s = read RSP t /\
              read RDI s = read RDI t /\
              read RSI s = read RSI t /\
              read RCX s = read RCX t /\
              read(memory :> bytes(word_add (read p1 t) (word n1),8 * 9)) s =
              a)
         (\s. read RIP s = pcout /\
              read(memory :> bytes(word_add (read p3 t) (word n3),8 * 9)) s =
              a)
         (MAYCHANGE [RIP; RAX] ,,
          MAYCHANGE [memory :> bytes(word_add (read p3 t) (word n3),8 * 9)] ,,
          MAYCHANGE [events])`)
 (REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(BIGNUM_LDIGITIZE_TAC "a_" o lhand o concl) THEN
  X86_STEPS_TAC execth (1--18) THEN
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

let P521_CB_LOCAL_CALL_TAC (mc,execth) off (tmc,noibtth,coreth,regs,stk) args =
  let th =
    X86_SIMD_SHARPEN_RULE noibtth
     (X86_PROMOTE_RETURN_STACK_TAC tmc coreth regs stk) in
  X86_SUBROUTINE_SIM_TAC (mc,execth,off,tmc,th)
   (args @ [mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off);
            `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]);;

let P521_CB_LOCAL_MUL_TAC blob off callee =
  P521_CB_LOCAL_CALL_TAC blob off callee
   [`read RDI s`; `read RSI s`; `read RDX s`;
    `read(memory :> bytes(read RSI s,8 * 9)) s`;
    `read(memory :> bytes(read RDX s,8 * 9)) s`];;

let P521_CB_LOCAL_SQR_TAC blob off callee =
  P521_CB_LOCAL_CALL_TAC blob off callee
   [`read RDI s`; `read RSI s`;
    `read(memory :> bytes(read RSI s,8 * 9)) s`];;

(* ------------------------------------------------------------------------- *)
(* The SSE2 table scan of the _alt routines. The routine interleaves the     *)
(* scan of its table window with its field arithmetic, in groups of 120      *)
(* instructions (one less in the selection routine, which has no window      *)
(* pointer load): mov rax,[rsp+winoff], then for entries 4g..4g+3 the masks  *)
(* from xmm15 = bf against the index vectors xmm13 = [4g..4g+3] and          *)
(* xmm14 = [4g+1..4g+4], which advance by xmm12 = [4;4;4;4], and nine        *)
(* movdqu/pand/pxor per entry into xmm0..xmm8, at displacements 576 * g      *)
(* from rax. After the last group xmm0..xmm8 hold entry bf - 1 (or zero).    *)
(* ------------------------------------------------------------------------- *)

(* The four dword lanes [n; n+1; n+2; n+3] (n lowest) of a 128-bit word.     *)

let p521_cb128_cvec = new_definition
 `p521_cb128_cvec n =
    word_join (word_join (word(n + 3):int32) (word(n + 2):int32):int64)
              (word_join (word(n + 1):int32) (word n:int32):int64):int128`;;

let p521_cb128_chunk = new_definition
 `p521_cb128_chunk (w:num) k =
    (word((w DIV 2 EXP (8 * k)) MOD 2 EXP 128):int128)`;;

let p521_cb128_scan = new_definition
 `p521_cb128_scan (w:num) (bf:int64) n c =
    if 0 < val bf /\ val bf <= n
    then p521_cb128_chunk w (144 * (val bf - 1) + 16 * c) else word 0`;;

let P521_CB128_READ_BYTES128 = prove
 (`!win n w s k.
     read (memory :> bytes(win,n)) s = w /\ k + 16 <= n
     ==> read (memory :> bytes128 (word_add win (word k))) s =
         p521_cb128_chunk w k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p521_cb128_chunk] THEN
  REWRITE_TAC[bytes128; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `128 = 8 * 16`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let P521_CB128_SCAN_STEP = prove
 (`!w bf n c.
     word_xor
      (word_xor
        (word_xor
          (word_xor (p521_cb128_scan w bf n c)
           (if val bf = n + 1 then p521_cb128_chunk w (144 * n + 16 * c)
            else word 0))
          (if val bf = n + 2 then p521_cb128_chunk w (144 * (n + 1) + 16 * c)
           else word 0))
        (if val bf = n + 3 then p521_cb128_chunk w (144 * (n + 2) + 16 * c)
         else word 0))
      (if val bf = n + 4 then p521_cb128_chunk w (144 * (n + 3) + 16 * c)
       else word 0) =
     p521_cb128_scan w bf (n + 4) c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_cb128_scan] THEN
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

let P521_CB128_IGT_ZX = prove
 (`!bf:int64 x. val bf <= 64 /\ x < 2 EXP 31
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

let P521_CB128_XOR_COND = prove
 (`!c d. word_xor (if c then word 4294967295 else word 0:int32)
                  (if d then word 4294967295 else word 0) =
         if (c <=> ~d) then word 4294967295 else word 0`,
  REPEAT GEN_TAC THEN
  MAP_EVERY BOOL_CASES_TAC [`c:bool`; `d:bool`] THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let P521_CB128_BCAST = prove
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

let P521_CB128_AND_MASK = prove
 (`!b x:int128.
     word_and x (if b then word 340282366920938463463374607431768211455
                 else word 0) =
     if b then x else word 0`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[WORD_AND_0] THEN CONV_TAC WORD_BLAST);;

let P521_CB128_ZX_JOIN = prove
 (`!(h:N word) (l:int128). word_zx (word_join h l:int256):int128 = l`,
  CONV_TAC WORD_BLAST);;

let P521_CB128_SUBWORD_XOR_CONV =
  GEN_REWRITE_CONV I [WORD_SUBWORD_XOR] THENC
  BINOP_CONV (TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THENC
  TRY_CONV (GEN_REWRITE_CONV I [P521_CB128_XOR_COND]);;

let P521_CB128_SEL_CONVS =
  [P521_CB128_SUBWORD_XOR_CONV;
   GEN_REWRITE_CONV I [P521_CB128_BCAST; P521_CB128_AND_MASK];
   WORD_SIMPLE_SUBWORD_CONV];;

(* (n < b <=> ~(n + 1 < b)) as b = n + 1, for numerals n. *)

let P521_CB128_EQ_CONV tm =
  match tm with
    Comb(Comb(Const("=",_),l),Comb(Const("~",_),r))
      when is_binary "<" l && is_binary "<" r &&
           is_numeral(lhand l) && is_numeral(lhand r) &&
           rand l = rand r ->
      let n = dest_small_numeral(lhand l) in
      if dest_small_numeral(lhand r) <> n + 1
      then failwith "P521_CB128_EQ_CONV" else
      let tm' = mk_eq(tm, mk_eq(rand l, mk_small_numeral(n + 1))) in
      ARITH_RULE tm'
  | _ -> failwith "P521_CB128_EQ_CONV";;

(* Mapping XMM assumptions into YMM ones, as XMM_EXISTSTOP in                *)
(* mlkem_rej_uniform_VARIABLE_TIME.ml.                                       *)

let P521_CB128_XMM_EXISTSTOP = prove
 (`forall c s:S. read (c :> zerotop_128) s = l
           ==> exists h. read c s = (word_join:int128->int128->int256) h l`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `word_subword (read c (s:S):int256) (128,128):int128` THEN
  REWRITE_TAC[READ_ZEROTOP_128] THEN CONV_TAC WORD_BLAST);;

let p521_cb128_xmm_defs =
  [XMM0; XMM1; XMM2; XMM3; XMM4; XMM5; XMM6; XMM7;
   XMM8; XMM9; XMM10; XMM11; XMM12; XMM13; XMM14; XMM15];;

let P521_CB128_XMM_EXISTSTOP_TAC n =
  let y = mk_const("YMM"^string_of_int n,[])
  and top = mk_var("top"^string_of_int n,`:int128`) in
  let th = REWRITE_RULE (map GSYM p521_cb128_xmm_defs)
   (ISPEC y P521_CB128_XMM_EXISTSTOP) in
  FIRST_X_ASSUM(MP_TAC o MATCH_MP th) THEN
  DISCH_THEN(X_CHOOSE_TAC top);;

let P521_CB128_GHOST_YMM_TAC n =
  GHOST_INTRO_TAC (mk_var("ymm"^string_of_int n^"_init",`:int256`))
   (mk_comb(`read:(x86state,int256)component->x86state->int256`,
            mk_const("YMM"^string_of_int n,[])));;

let P521_CB128_XMM_READ_TAC =
  REWRITE_TAC(p521_cb128_xmm_defs @ [READ_ZEROTOP_128]) THEN
  ASM_REWRITE_TAC[P521_CB128_ZX_JOIN];;

let p521_cb128_bfvec =
  `word_join (word_join (word_zx (bf:int64):int32)
                        (word_zx bf:int32):int64)
             (word_join (word_zx bf:int32)
                        (word_zx bf:int32):int64):int128`;;

(* The statement for group g at offset off (len bytes) of the routines blob  *)
(* mc, window of nb entries, its pointer loaded first from [rsp + winoff] if *)
(* winoff >= 0, or already in rax.                                           *)

let p521_cb128_group_goal mc (off,len) g winoff nb =
  let num n = mk_small_numeral n in
  let winpre =
    if winoff >= 0 then
      subst [num winoff,`winoff:num`]
       `\(spv:int64) (win:int64) (s:x86state).
          read (memory :> bytes64 (word_add spv (word winoff))) s = win`
    else `\(spv:int64) (win:int64) (s:x86state). read RAX s = win` in
  let tm = subst [mc,`mc:byte list`; num off,`off:num`;
         num (off+len),`offe:num`;
         num (4*g),`n0:num`; num (4*g+1),`n1:num`;
         num (4*g+4),`n4:num`; num (4*g+5),`n5:num`;
         num (144*nb),`nw:num`; num nb,`nb:num`;
         winpre,`winpre:int64->int64->x86state->bool`]
  `!pc spv win w bf.
     val (bf:int64) <= nb
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = spv /\
           winpre spv win s /\
           read (memory :> bytes(win,nw)) s = w /\
           read XMM15 s = word_join (word_join (word_zx bf:int32)
                                               (word_zx bf:int32):int64)
                                    (word_join (word_zx bf:int32)
                                               (word_zx bf:int32):int64) /\
           read XMM13 s = p521_cb128_cvec n0 /\
           read XMM14 s = p521_cb128_cvec n1 /\
           read XMM12 s = word 316912650130844326686193876996 /\
           read XMM0 s = p521_cb128_scan w bf n0 0 /\
           read XMM1 s = p521_cb128_scan w bf n0 1 /\
           read XMM2 s = p521_cb128_scan w bf n0 2 /\
           read XMM3 s = p521_cb128_scan w bf n0 3 /\
           read XMM4 s = p521_cb128_scan w bf n0 4 /\
           read XMM5 s = p521_cb128_scan w bf n0 5 /\
           read XMM6 s = p521_cb128_scan w bf n0 6 /\
           read XMM7 s = p521_cb128_scan w bf n0 7 /\
           read XMM8 s = p521_cb128_scan w bf n0 8)
      (\s. read RIP s = word(pc + offe) /\
           read RAX s = win /\
           read XMM13 s = p521_cb128_cvec n4 /\
           read XMM14 s = p521_cb128_cvec n5 /\
           read XMM0 s = p521_cb128_scan w bf n4 0 /\
           read XMM1 s = p521_cb128_scan w bf n4 1 /\
           read XMM2 s = p521_cb128_scan w bf n4 2 /\
           read XMM3 s = p521_cb128_scan w bf n4 3 /\
           read XMM4 s = p521_cb128_scan w bf n4 4 /\
           read XMM5 s = p521_cb128_scan w bf n4 5 /\
           read XMM6 s = p521_cb128_scan w bf n4 6 /\
           read XMM7 s = p521_cb128_scan w bf n4 7 /\
           read XMM8 s = p521_cb128_scan w bf n4 8)
      (MAYCHANGE [RIP; RAX] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8;
                  ZMM9; ZMM10; ZMM11; ZMM13; ZMM14] ,,
       MAYCHANGE [events])` in
  rhs(concl(TOP_DEPTH_CONV BETA_CONV tm));;

let P521_CB128_GROUP_READS_TAC g nw =
  let mk (j,c) =
    let k = 144 * (4 * g + j) + 16 * c in
    let th0 = SPECL [`win:int64`; mk_small_numeral nw; `w:num`;
                     `s0:x86state`; mk_small_numeral k]
                    P521_CB128_READ_BYTES128 in
    let th1 = CONV_RULE(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) th0 in
    let th2 = REWRITE_RULE[] th1 in
    k,CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV) th2 in
  let pairs = allpairs (fun j c -> (j,c)) (0--3) (0--8) in
  MAP_EVERY (fun p ->
    FIRST_ASSUM(fun wth ->
      if can (term_match [] `read (memory :> bytes(win,n)) s0 = w`) (concl wth)
      then let k,ith = mk p in
           let th = MP ith wth in
           ASSUME_TAC th THEN
           (if k = 0 then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] th) else ALL_TAC)
      else NO_TAC)) pairs;;

let P521_CB128_SCAN_STEP_INST g c =
  let th = SPECL [`w:num`; `bf:int64`; mk_small_numeral (4 * g);
                  mk_small_numeral c] P521_CB128_SCAN_STEP in
  CONV_RULE(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV)) th;;

let P521_CB128_GROUP_TAC execth g nw ni =
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[p521_cb128_cvec] THEN
  MAP_EVERY P521_CB128_GHOST_YMM_TAC [9;10;11] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY P521_CB128_XMM_EXISTSTOP_TAC
   [0;1;2;3;4;5;6;7;8;12;13;14;15] THEN
  P521_CB128_GROUP_READS_TAC g nw THEN
  X86_STEPS_TAC execth (1--ni) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  P521_CB128_XMM_READ_TAC THEN
  CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
  MAP_EVERY (fun t -> MP_TAC(SPECL [`bf:int64`; t] P521_CB128_IGT_ZX) THEN
                      ANTS_TAC THENL [ASM_ARITH_TAC;
                                      DISCH_THEN(fun th -> REWRITE_TAC[th])])
   (map (fun k -> mk_small_numeral(4 * g + k)) (0--4)) THEN
  CONV_TAC(DEPTH_CONV P521_CB128_EQ_CONV) THEN
  REWRITE_TAC(map (P521_CB128_SCAN_STEP_INST g) (0--8));;

(* The group theorems of a routine, for the EXEC execth of the routines      *)
(* blob: groups is the list of (offset,length) of its groups, winoff the     *)
(* offset of the window pointer from the routine's RSP (or -1 if it is       *)
(* already in rax), nb the number of table entries. The simulation needs     *)
(* the selection conversions in extra_word_CONV; they are there only during  *)
(* these proofs.                                                             *)

let P521_CB128_GROUPS execth groups winoff nb =
  let mc = rand(lhs(concl(fst execth))) in
  let saved = !extra_word_CONV in
  extra_word_CONV := P521_CB128_SEL_CONVS @ saved;
  let ni = if winoff >= 0 then 120 else 119 in
  let prove_group (g,offlen) =
    prove(p521_cb128_group_goal mc offlen g winoff nb,
          P521_CB128_GROUP_TAC execth g (144 * nb) ni) in
  try let ths = map prove_group (zip (0--(length groups - 1)) groups) in
      extra_word_CONV := saved; Array.of_list ths
  with e -> extra_word_CONV := saved; raise e;;

(* ------------------------------------------------------------------------- *)
(* The AVX2 table scan of the non-alt routines, in groups of 48              *)
(* instructions (49 with the window pointer load) for entries 4g..4g+3. An   *)
(* entry e is the 144 bytes at 144 * e of the window, so it is 32-byte       *)
(* aligned for even e and 16 mod 32 for odd e. So that no access splits a    *)
(* 32-byte unit, the even entries are accumulated as 32-byte chunks at 0,    *)
(* 32, 64, 96 into ymm0..ymm3 and a 16-byte one at 128 into xmm4, the odd    *)
(* ones as a 16-byte chunk at 0 into xmm5 and 32-byte ones at 16, 48, 80,    *)
(* 112 into ymm6..ymm9; the two are combined at the store. The scan state:   *)
(* the lane counter p521_cb256_cvec (n + 1) in YMM14 for the next entry n,   *)
(* the step p521_cb256_cvec 1 in YMM13, the broadcast index bf in YMM15, and *)
(* in the accumulators p521_cb256_pscan w bf n odd k, the chunk at k of the  *)
(* selected entry if it is one of the first n and is odd iff odd.            *)
(* ------------------------------------------------------------------------- *)

let p521_cb256_cvec = new_definition
 `p521_cb256_cvec n = (word_duplicate (word n:int16)):int256`;;

let p521_cb256_wchunk = new_definition
 `p521_cb256_wchunk (w:num) k:N word = word(w DIV 2 EXP (8 * k))`;;

let p521_cb256_pscan = new_definition
 `p521_cb256_pscan (w:num) (bf:int64) n odd k:N word =
    if 0 < val bf /\ val bf <= n /\ (ODD(val bf - 1) <=> odd)
    then p521_cb256_wchunk w (144 * (val bf - 1) + k) else word 0`;;

(* The selected chunk at k, whatever the parity, after the combination.      *)

let p521_cb256_sel = new_definition
 `p521_cb256_sel (w:num) (bf:int64) n k:N word =
    if 0 < val bf /\ val bf <= n
    then p521_cb256_wchunk w (144 * (val bf - 1) + k) else word 0`;;

let P521_CB256_READ_BYTES = prove
 (`(!win n w s k.
      read (memory :> bytes(win,n)) s = w /\ k + 32 <= n
      ==> read (memory :> bytes256 (word_add win (word k))) s =
          p521_cb256_wchunk w k) /\
   (!win n w s k.
      read (memory :> bytes(win,n)) s = w /\ k + 16 <= n
      ==> read (memory :> bytes128 (word_add win (word k))) s =
          p521_cb256_wchunk w k)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p521_cb256_wchunk] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_256; DIMINDEX_128] THEN
  REWRITE_TAC[bytes256; bytes128; READ_COMPONENT_COMPOSE; asword;
              through; read] THEN
  AP_TERM_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `256 = 8 * 32`; ARITH_RULE `128 = 8 * 16`;
              READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  AP_TERM_TAC THEN ASM_ARITH_TAC);;

let P521_CB256_WORD16_EQ = prove
 (`!bf:int64 n.
        val bf < 65536 /\ n < 65536
        ==> ((word n:int16) = word_zx bf <=> val bf = n)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_SIMP_TAC[MOD_LT] THEN
  REWRITE_TAC[EQ_SYM_EQ]);;

(* A group of four entries n..n+3 (n even) for the even and for the odd      *)
(* accumulators. Each VPXOR adds a masked entry to an accumulator, with the  *)
(* masked entry (YMM11) as the first source operand: in that order both GNU  *)
(* as and clang use the two-byte VEX prefix.                                 *)

let P521_CB256_GROUP_CASES_TAC =
  let facts = map ARITH_RULE
   [`~(n + 1 <= n) /\ ~(n + 2 <= n) /\ ~(n + 3 <= n) /\ ~(n + 4 <= n)`;
    `0 < n + 1 /\ 0 < n + 2 /\ 0 < n + 3 /\ 0 < n + 4`;
    `(n + 1) - 1 = n /\ (n + 2) - 1 = n + 1 /\ (n + 3) - 1 = n + 2 /\
     (n + 4) - 1 = n + 3`] in
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_ODD] THEN DISCH_TAC THEN
  REWRITE_TAC[p521_cb256_pscan] THEN
  SPEC_TAC(`val(bf:int64)`,`b:num`) THEN GEN_TAC THEN
  MAP_EVERY (fun j ->
    ASM_CASES_TAC (subst [mk_small_numeral j,`j:num`] `b = n + j`) THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC facts THEN
      REWRITE_TAC[EQ_ADD_LCANCEL; LE_ADD_LCANCEL] THEN
      CONV_TAC NUM_REDUCE_CONV THEN
      ASM_REWRITE_TAC[ODD_ADD; ARITH; WORD_XOR_0];
      ALL_TAC]) [1;2;3;4] THEN
  ASM_REWRITE_TAC[WORD_XOR_0] THEN
  SUBGOAL_THEN `b <= n + 4 <=> b <= n` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC];;

let P521_CB256_GROUP_EVEN = prove
 (`!w bf n k.
     EVEN n
     ==> word_xor
          (if val bf = n + 3 then p521_cb256_wchunk w (144 * (n + 2) + k)
           else word 0)
          (word_xor
            (if val bf = n + 1 then p521_cb256_wchunk w (144 * n + k)
             else word 0)
            (p521_cb256_pscan w bf n F k)):N word =
         p521_cb256_pscan w bf (n + 4) F k`,
  P521_CB256_GROUP_CASES_TAC);;

let P521_CB256_GROUP_ODD = prove
 (`!w bf n k.
     EVEN n
     ==> word_xor
          (if val bf = n + 4 then p521_cb256_wchunk w (144 * (n + 3) + k)
           else word 0)
          (word_xor
            (if val bf = n + 2 then p521_cb256_wchunk w (144 * (n + 1) + k)
             else word 0)
            (p521_cb256_pscan w bf n T k)):N word =
         p521_cb256_pscan w bf (n + 4) T k`,
  P521_CB256_GROUP_CASES_TAC);;

(* The 16 lanes of a compare result with a common condition, its low half,   *)
(* and the mask applied to a table chunk.                                    *)

let P521_CB256_BCAST16 = prove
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

let P521_CB256_BCAST8 = prove
 (`!b. (word_join:int64->int64->int128)
        (word_join
         (word_join (if b then word 65535 else word 0:int16)
                    (if b then word 65535 else word 0:int16):int32)
         (word_join (if b then word 65535 else word 0:int16)
                    (if b then word 65535 else word 0:int16):int32):int64)
        (word_join
         (word_join (if b then word 65535 else word 0:int16)
                    (if b then word 65535 else word 0:int16):int32)
         (word_join (if b then word 65535 else word 0:int16)
                    (if b then word 65535 else word 0:int16):int32):int64) =
       if b then word_not(word 0) else word 0`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let P521_CB256_ZX_MASK = prove
 (`!b. word_zx (if b then word_not(word 0) else word 0:int256):int128 =
       if b then word_not(word 0) else word 0`,
  GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;

let P521_CB256_AND_MASK = prove
 (`(!b x:int256.
      word_and (if b then word_not(word 0) else word 0) x =
      if b then x else word 0) /\
   (!b x:int128.
      word_and (if b then word_not(word 0) else word 0) x =
      if b then x else word 0)`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN BOOL_CASES_TAC `b:bool` THEN
  REWRITE_TAC[WORD_AND_0] THEN CONV_TAC WORD_BLAST);;

(* ------------------------------------------------------------------------- *)
(* One AVX2 scan group: entries 4g..4g+3 of the window, 49 instructions      *)
(* with the load of the window pointer from [rsp + winoff], or 48 if         *)
(* winoff < 0 and the pointer is already in rax (the selection routine).     *)
(* ------------------------------------------------------------------------- *)

let p521_cb256_group_goal mc (off,len) g winoff nb =
  let num n = mk_small_numeral n in
  let winpre =
    if winoff >= 0 then
      subst [num winoff,`winoff:num`]
       `\(spv:int64) (win:int64) (s:x86state).
          read (memory :> bytes64 (word_add spv (word winoff))) s = win`
    else `\(spv:int64) (win:int64) (s:x86state). read RAX s = win` in
  let tm = subst [mc,`mc:byte list`; num off,`off:num`;
         num (off+len),`offe:num`;
         num (4*g),`n0:num`; num (4*g+1),`n1:num`;
         num (4*g+4),`n4:num`; num (4*g+5),`n5:num`;
         num (144*nb),`nw:num`; num nb,`nb:num`;
         winpre,`winpre:int64->int64->x86state->bool`]
  `!pc spv win w bf.
     val (bf:int64) <= nb
     ==> ensures x86
      (\s. bytes_loaded s (word pc) mc /\
           read RIP s = word(pc + off) /\
           read RSP s = spv /\
           winpre spv win s /\
           read (memory :> bytes(win,nw)) s = w /\
           read YMM13 s = p521_cb256_cvec 1 /\
           read YMM14 s = p521_cb256_cvec n1 /\
           read YMM15 s = word_duplicate (word_zx bf:int16) /\
           read YMM0 s = p521_cb256_pscan w bf n0 F 0 /\
           read YMM1 s = p521_cb256_pscan w bf n0 F 32 /\
           read YMM2 s = p521_cb256_pscan w bf n0 F 64 /\
           read YMM3 s = p521_cb256_pscan w bf n0 F 96 /\
           read XMM4 s = p521_cb256_pscan w bf n0 F 128 /\
           read XMM5 s = p521_cb256_pscan w bf n0 T 0 /\
           read YMM6 s = p521_cb256_pscan w bf n0 T 16 /\
           read YMM7 s = p521_cb256_pscan w bf n0 T 48 /\
           read YMM8 s = p521_cb256_pscan w bf n0 T 80 /\
           read YMM9 s = p521_cb256_pscan w bf n0 T 112)
      (\s. read RIP s = word(pc + offe) /\
           read RAX s = win /\
           read YMM14 s = p521_cb256_cvec n5 /\
           read YMM0 s = p521_cb256_pscan w bf n4 F 0 /\
           read YMM1 s = p521_cb256_pscan w bf n4 F 32 /\
           read YMM2 s = p521_cb256_pscan w bf n4 F 64 /\
           read YMM3 s = p521_cb256_pscan w bf n4 F 96 /\
           read XMM4 s = p521_cb256_pscan w bf n4 F 128 /\
           read XMM5 s = p521_cb256_pscan w bf n4 T 0 /\
           read YMM6 s = p521_cb256_pscan w bf n4 T 16 /\
           read YMM7 s = p521_cb256_pscan w bf n4 T 48 /\
           read YMM8 s = p521_cb256_pscan w bf n4 T 80 /\
           read YMM9 s = p521_cb256_pscan w bf n4 T 112)
      (MAYCHANGE [RIP; RAX] ,,
       MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7; ZMM8;
                  ZMM9; ZMM11; ZMM12; ZMM14] ,,
       MAYCHANGE [events])` in
  rhs(concl(TOP_DEPTH_CONV BETA_CONV tm));;

(* The chunk reads of group g: 32-byte reads at 144e + 32j (e even) and      *)
(* 144e + 16 + 32j (e odd), 16-byte reads at 144e + 128 (e even) and 144e    *)
(* (e odd), for the entries e of the group.                                  *)

let P521_CB256_GROUP_READS_TAC g nw =
  let rd256,rd128 = CONJ_PAIR P521_CB256_READ_BYTES in
  let mk (big,k) =
    let th0 = SPECL [`win:int64`; mk_small_numeral nw; `w:num`;
                     `s0:x86state`; mk_small_numeral k]
                    (if big then rd256 else rd128) in
    let th1 = CONV_RULE(LAND_CONV(RAND_CONV NUM_REDUCE_CONV)) th0 in
    k,REWRITE_RULE[] th1 in
  let reads e =
    if e mod 2 = 0
    then map (fun j -> true,144 * e + 32 * j) (0--3) @ [false,144 * e + 128]
    else (false,144 * e) :: map (fun j -> true,144 * e + 16 + 32 * j) (0--3) in
  let all = flat(map reads (map (fun k -> 4 * g + k) (0--3))) in
  MAP_EVERY (fun p ->
    FIRST_ASSUM(fun wth ->
      if can (term_match [] `read (memory :> bytes(win,n)) s0 = w`) (concl wth)
      then let k,ith = mk p in
           let th = MP ith wth in
           ASSUME_TAC th THEN
           (if k = 0 then ASSUME_TAC(REWRITE_RULE[WORD_ADD_0] th) else ALL_TAC)
      else NO_TAC)) all;;

let P521_CB256_GROUP_INSTS g =
  let n = mk_small_numeral(4 * g) in
  let evth = EQT_ELIM(NUM_REDUCE_CONV(mk_comb(`EVEN`,n))) in
  let inst th k =
    CONV_RULE(DEPTH_CONV(NUM_MULT_CONV ORELSEC NUM_ADD_CONV))
     (MP (ISPECL [`w:num`; `bf:int64`; n; mk_small_numeral k] th) evth) in
  let inst256 th k = INST_TYPE [`:256`,`:N`] (inst th k)
  and inst128 th k = INST_TYPE [`:128`,`:N`] (inst th k) in
  map (inst256 P521_CB256_GROUP_EVEN) [0;32;64;96] @
  [inst128 P521_CB256_GROUP_EVEN 128; inst128 P521_CB256_GROUP_ODD 0] @
  map (inst256 P521_CB256_GROUP_ODD) [16;48;80;112];;

(* The 16-byte accumulators XMM4 and XMM5 are written by VEX.128            *)
(* instructions, which zero the top halves of YMM4 and YMM5; their facts     *)
(* are mapped to YMM facts with ghost tops for the simulation.               *)

let P521_CB256_ZX_ZX = prove
 (`!x:int128. word_zx (word_zx x:int256):int128 = x`,
  CONV_TAC WORD_BLAST);;

let P521_CB256_GROUP_TAC execth g nw ni =
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[p521_cb256_cvec] THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY P521_CB128_XMM_EXISTSTOP_TAC [4;5] THEN
  P521_CB256_GROUP_READS_TAC g nw THEN
  X86_STEPS_TAC execth (1--ni) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[XMM4; XMM5; READ_ZEROTOP_128] THEN
  ASM_REWRITE_TAC[P521_CB256_ZX_ZX] THEN
  CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
  REWRITE_TAC[P521_CB256_BCAST16; P521_CB256_BCAST8; P521_CB256_ZX_MASK;
              P521_CB256_AND_MASK; P521_CB128_ZX_JOIN] THEN
  SUBGOAL_THEN `val(bf:int64) < 65536` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[P521_CB256_WORD16_EQ; ARITH] THEN
  REWRITE_TAC(P521_CB256_GROUP_INSTS g);;

(* The group theorems of a routine, as P521_CB128_GROUPS. *)

let P521_CB256_GROUPS execth groups winoff nb =
  let mc = rand(lhs(concl(fst execth))) in
  let ni = if winoff >= 0 then 49 else 48 in
  let prove_group (g,offlen) =
    prove(p521_cb256_group_goal mc offlen g winoff nb,
          P521_CB256_GROUP_TAC execth g (144 * nb) ni) in
  Array.of_list(map prove_group (zip (0--(length groups - 1)) groups));;

(* ------------------------------------------------------------------------- *)
(* The selection computed by the routines.                                   *)
(* ------------------------------------------------------------------------- *)

(* The negation of the y coordinate as the code computes it: the XOR with    *)
(* 2^521 - 1 (all-ones words, then 0x1ff in the top word), which is          *)
(* p_521 - y for y < 2^521.                                                  *)

let p521_cb_negy = new_definition
 `p521_cb_negy y =
    (2 EXP 521 - 1 - y MOD 2 EXP 521) + 2 EXP 521 * (y DIV 2 EXP 521)`;;

let P521_CB_NEGY_LT = prove
 (`!y. y < 2 EXP 521 ==> p521_cb_negy y = p_521 - y`,
  SIMP_TAC[p521_cb_negy; MOD_LT; DIV_LT; p_521] THEN ARITH_TAC);;

let P521_CB_VAL_XOR_511 = prove
 (`!x:int64. val(word_xor x (word 511)) =
             512 * (val x DIV 512) + (511 - val x MOD 512)`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`x:int64`; `word 511:int64`] VAL_WORD_ADD_AND_XOR) THEN
  MP_TAC(ISPECL [`x:int64`; `9`] VAL_WORD_AND_MASK_WORD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MP_TAC(SPECL [`val(x:int64)`; `512`] DIVISION) THEN
  REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC);;

let P521_CB_NEGY_WORDS = prove
 (`!y0 y1 y2 y3 y4 y5 y6 y7 y8:int64.
     bignum_of_wordlist
      [word_not y0; word_not y1; word_not y2; word_not y3;
       word_not y4; word_not y5; word_not y6; word_not y7;
       word_xor y8 (word 511)] =
     p521_cb_negy (bignum_of_wordlist [y0; y1; y2; y3; y4; y5; y6; y7; y8])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p521_cb_negy] THEN
  SUBGOAL_THEN
   `!w0 w1 w2 w3 w4 w5 w6 w7 w8:int64.
      bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7;w8] =
      bignum_of_wordlist [w0;w1;w2;w3;w4;w5;w6;w7] + 2 EXP 512 * val w8`
   (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[bignum_of_wordlist] THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `a = bignum_of_wordlist [y0; y1; y2; y3; y4; y5; y6; y7]` THEN
  SUBGOAL_THEN `a < 2 EXP 512` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    MP_TAC(ISPEC `[y0; y1; y2; y3; y4; y5; y6; y7]:int64 list`
      BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [word_not y0; word_not y1; word_not y2; word_not y3;
      word_not y4; word_not y5; word_not y6; word_not y7] + a =
    2 EXP 512 - 1`
  MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    SIMP_TAC[GSYM REAL_OF_NUM_SUB; ARITH_RULE `1 <= 2 EXP 512`] THEN
    EXPAND_TAC "a" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SPEC_TAC(`bignum_of_wordlist
             [word_not y0; word_not y1; word_not y2; word_not y3;
              word_not y4; word_not y5; word_not y6; word_not y7]`,
           `b:num`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[P521_CB_VAL_XOR_511] THEN
  MP_TAC(SPECL [`val(y8:int64)`; `512`] DIVISION) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  MAP_EVERY ABBREV_TAC
   [`q = val(y8:int64) DIV 512`; `r = val(y8:int64) MOD 512`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(a + 2 EXP 512 * val(y8:int64)) MOD 2 EXP 521 = a + 2 EXP 512 * r`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `q:num` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `a < 2 EXP 512` THEN UNDISCH_TAC `r < 512` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(a + 2 EXP 512 * val(y8:int64)) DIV 2 EXP 521 = q`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `a + 2 EXP 512 * r` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `a < 2 EXP 512` THEN UNDISCH_TAC `r < 512` THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `a < 2 EXP 512` THEN UNDISCH_TAC `r < 512` THEN
  UNDISCH_TAC `b + a = 2 EXP 512 - 1` THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* The selection result for a window w (a number, entry j at bits 1152 * j), *)
(* index bf (entry bf - 1, nothing if bf = 0) and negation flag neg, exactly *)
(* as the code computes it.                                                  *)

let p521_cb_comb_sel = new_definition
 `p521_cb_comb_sel (w:num) bf neg =
    let X = if bf = 0 then 0
            else (w DIV 2 EXP (1152 * (bf - 1))) MOD 2 EXP 576
    and Y = if bf = 0 then 0
            else (w DIV 2 EXP (1152 * (bf - 1) + 576)) MOD 2 EXP 576 in
    (X, if neg = 0 then Y else p521_cb_negy Y)`;;

(* The selected entry E (1152 bits) of a window w for the index bf. *)

let p521_cb_entry = new_definition
 `p521_cb_entry (w:num) (bf:int64) =
    if val bf = 0 then 0
    else (w DIV 2 EXP (1152 * (val bf - 1))) MOD 2 EXP 1152`;;

let P521_CB_MOD_DIV = prove
 (`!x a b. b <= a
           ==> (x MOD 2 EXP a) DIV 2 EXP b =
               (x DIV 2 EXP b) MOD 2 EXP (a - b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP a = 2 EXP b * 2 EXP (a - b)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[GSYM DIV_MOD]]);;

let P521_CB_JOIN9_0 = prove
 (`!x. bignum_of_wordlist
         [word(x MOD 2 EXP 64):int64;
          word((x DIV 2 EXP 64) MOD 2 EXP 64);
          word((x DIV 2 EXP 128) MOD 2 EXP 64);
          word((x DIV 2 EXP 192) MOD 2 EXP 64);
          word((x DIV 2 EXP 256) MOD 2 EXP 64);
          word((x DIV 2 EXP 320) MOD 2 EXP 64);
          word((x DIV 2 EXP 384) MOD 2 EXP 64);
          word((x DIV 2 EXP 448) MOD 2 EXP 64);
          word((x DIV 2 EXP 512) MOD 2 EXP 64)] =
       x MOD 2 EXP 576`,
  GEN_TAC THEN
  REWRITE_TAC[bignum_of_wordlist; VAL_WORD; DIMINDEX_64; MOD_MOD_REFL] THEN
  MAP_EVERY (fun k ->
    let tm = if k = 0 then `x:num`
             else subst [mk_small_numeral k,`k:num`] `x DIV 2 EXP k` in
    MP_TAC(SPECL [tm; `2 EXP 64`] (CONJUNCT1 DIVISION_SIMP)))
   [0;64;128;192;256;320;384;448;512] THEN
  MP_TAC(SPECL [`x:num`; `2 EXP 576`] (CONJUNCT1 DIVISION_SIMP)) THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let P521_CB_JOIN9 = prove
 (`!x k. bignum_of_wordlist
          [word((x DIV 2 EXP k) MOD 2 EXP 64):int64;
           word((x DIV 2 EXP (k + 64)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 128)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 192)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 256)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 320)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 384)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 448)) MOD 2 EXP 64);
           word((x DIV 2 EXP (k + 512)) MOD 2 EXP 64)] =
         (x DIV 2 EXP k) MOD 2 EXP 576`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; GSYM DIV_DIV; P521_CB_JOIN9_0]);;

(* The halves of the selected entry, against p521_cb_comb_sel. *)

let P521_CB_SEL_XY = prove
 (`!w b. (if b = 0 then 0 else (w DIV 2 EXP (1152 * (b - 1))) MOD 2 EXP 1152)
         MOD 2 EXP 576 =
         (if b = 0 then 0
          else (w DIV 2 EXP (1152 * (b - 1))) MOD 2 EXP 576) /\
         ((if b = 0 then 0
           else (w DIV 2 EXP (1152 * (b - 1))) MOD 2 EXP 1152)
          DIV 2 EXP 576) MOD 2 EXP 576 =
         (if b = 0 then 0
          else (w DIV 2 EXP (1152 * (b - 1) + 576)) MOD 2 EXP 576)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  REWRITE_TAC[MOD_0; DIV_0; MOD_MOD_EXP_MIN;
              ARITH_RULE `MIN 1152 576 = 576`] THEN
  SIMP_TAC[P521_CB_MOD_DIV; ARITH_RULE `576 <= 1152`] THEN
  REWRITE_TAC[ARITH_RULE `1152 - 576 = 576`; MOD_MOD_REFL] THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD]);;

(* Replace e0..e17 by their defining terms (the memory facts about the same  *)
(* variables must not be used for this).                                     *)

let P521_CB_EXPAND_E_TAC (asl,w) =
  let ths = filter (fun th ->
     let c = concl th in
     is_eq c && is_var(rhs c) &&
     can (term_match [] `word((E DIV 2 EXP k) MOD 2 EXP 64):int64`) (lhs c))
    (map snd asl) in
  REWRITE_TAC(map SYM ths) (asl,w);;

let p521_cb_e_list lo =
  mk_list(map (fun i -> mk_var("e"^string_of_int i,`:int64`)) (lo--(lo+8)),
          `:int64`);;

let P521_CB_XOR_ONES = prove
 (`!x:int64. word_xor x (word 18446744073709551615) = word_not x`,
  CONV_TAC WORD_BLAST);;

(* The x and y halves of the stored entry against p521_cb_comb_sel, after    *)
(* the conditional negation of y by the XOR with the mask -(neg <> 0). The   *)
(* goal: (read (memory :> bytes(out,8 * 9)) s,                               *)
(*        read (memory :> bytes(word_add out (word 72),8 * 9)) s) =          *)
(*       p521_cb_comb_sel w (val bf) (val neg)                               *)
(* with the stored words e0..e17 abbreviated as by P521_CB_SEL_WORDS_TAC.    *)

let P521_CB_SEL_TAC =
  let ylist = p521_cb_e_list 9 in
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (mk_conj(mk_eq(mk_comb(`bignum_of_wordlist`,p521_cb_e_list 0),
                  `E MOD 2 EXP 576`),
            mk_eq(mk_comb(`bignum_of_wordlist`,ylist),
                  `(E DIV 2 EXP 576) MOD 2 EXP 576`)))
  STRIP_ASSUME_TAC THENL
   [P521_CB_EXPAND_E_TAC THEN
    REWRITE_TAC[CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                  (SPECL [`E:num`; `0`] P521_CB_JOIN9);
                CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                  (SPECL [`E:num`; `576`] P521_CB_JOIN9)] THEN
    REWRITE_TAC[EXP; DIV_1];
    ALL_TAC] THEN
  REWRITE_TAC[p521_cb_comb_sel] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[PAIR_EQ] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "E" THEN
    REWRITE_TAC[p521_cb_entry; P521_CB_SEL_XY];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (mk_eq(`if val(bf:int64) = 0 then 0
           else (w DIV 2 EXP (1152 * (val bf - 1) + 576)) MOD 2 EXP 576`,
          mk_comb(`bignum_of_wordlist`,ylist)))
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "E" THEN
    REWRITE_TAC[p521_cb_entry; P521_CB_SEL_XY];
    ALL_TAC] THEN
  ASM_CASES_TAC `val(neg:int64) = 0` THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[VAL_EQ_0]) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[WORD_XOR_0; P521_CB_XOR_ONES; P521_CB_NEGY_WORDS] THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The routine proofs follow the code as a list of actions: plain steps,     *)
(* scan groups (by their group theorems), local mul/sqr calls with the       *)
(* output named, and field-operation macros.                                 *)
(* ------------------------------------------------------------------------- *)

type p521_cb_action =
    P521cb_steps of int
  | P521cb_group of thm
  | P521cb_mul of string * int
  | P521cb_sqr of string * int
  | P521cb_macro of (int -> string list -> tactic) * string list;;

let p521_cb_state_num (asl,w) =
  let fils = can (term_match [] `read RIP s = a`) o concl o snd in
  let rips = concl(snd(find fils asl)) in
  let sv = rand(lhand rips) in
  int_of_string(implode(tl(explode(fst(dest_var sv)))));;

(* Apply a scan-group lemma as one big step from the current state, with the *)
(* pc of the blob, the current RSP, the window ghost and bf.                 *)

let P521_CB_GEN_GROUP_STEP_TAC exec th (asl,w) =
  let n = p521_cb_state_num (asl,w) in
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

let P521_CB_ABBREV_OUT_TAC base v off n (asl,w) =
  let addr = subst [mk_small_numeral(base + off),`k:num`]
               `word_add stackpointer (word k):int64` in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let rd = subst [addr,`a:int64`; sv,`s:x86state`]
             `read (memory :> bytes(a,8 * 9)) s` in
  let avoids = itlist (union o thm_frees o snd) asl (frees w) in
  let abv = mk_primed_var avoids (mk_var(v,`:num`)) in
  ABBREV_TAC(mk_eq(abv,rd)) (asl,w);;

(* The actions, for the routines EXEC, the local mul and sqr call tactics    *)
(* and the base of the routine frame (see P521_CB_ABBREV_OUT_TAC).           *)

let P521_CB_ACTIONS_TAC exec (multac,sqrtac,base) =
  let act a (asl,w) =
    let n = p521_cb_state_num (asl,w) in
    let out v off = P521_CB_ABBREV_OUT_TAC base v off (n+1) in
    match a with
      P521cb_steps k -> X86_STEPS_TAC exec ((n+1)--(n+k)) (asl,w)
    | P521cb_macro(tac,args) -> tac 0 args (asl,w)
    | P521cb_mul(v,off) -> (multac (n+1) THEN out v off) (asl,w)
    | P521cb_sqr(v,off) -> (sqrtac (n+1) THEN out v off) (asl,w)
    | P521cb_group th -> P521_CB_GEN_GROUP_STEP_TAC exec th (asl,w) in
  MAP_EVERY act;;

(* ------------------------------------------------------------------------- *)
(* The selected entry E (1152 bits): its 16-byte chunks (the SSE2            *)
(* accumulators), its 32-byte and 16-byte chunks (the combined AVX2          *)
(* accumulators) and its words.                                              *)
(* ------------------------------------------------------------------------- *)

let P521_CB128_SCAN_ENTRY = prove
 (`!w bf n c. val(bf:int64) <= n /\ c < 9
     ==> p521_cb128_scan w bf n c =
         word((p521_cb_entry w bf DIV 2 EXP (128 * c)) MOD 2 EXP 128)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[p521_cb128_scan; p521_cb128_chunk; p521_cb_entry] THEN
  ASM_CASES_TAC `val(bf:int64) = 0` THEN
  ASM_REWRITE_TAC[LT_REFL; DIV_0; MOD_0] THEN
  SUBGOAL_THEN `0 < val(bf:int64)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[ARITH_RULE `8 * (144 * b + 16 * c) = 1152 * b + 128 * c`] THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  SUBGOAL_THEN `2 EXP 1152 = 2 EXP (128 * c) * 2 EXP (1152 - 128 * c)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD; MOD_MOD_EXP_MIN] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let P521_CB128_WORD_OF_ENTRY = prove
 (`!E c q. c < 9 /\ q + 64 <= 128
           ==> word_subword (word((E DIV 2 EXP (128 * c)) MOD 2 EXP 128)
                             :int128) (q,64):int64 =
               word((E DIV 2 EXP (128 * c + q)) MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_subword; VAL_WORD; DIMINDEX_128] THEN
  AP_TERM_TAC THEN REWRITE_TAC[MOD_MOD_REFL] THEN
  ASM_SIMP_TAC[P521_CB_MOD_DIV; ARITH_RULE `q + 64 <= 128 ==> q <= 128`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; DIV_DIV; GSYM EXP_ADD] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The canonical scan states for group 0 after the scan setup.               *)
(* ------------------------------------------------------------------------- *)

let P521_CB_FIX_REG_TAC ty (reg,target,tac) (asl,w) =
  let n = p521_cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let lt = list_mk_icomb "read" [reg; sv] in
  match List.filter (fun th -> let c = concl th in is_eq c && lhs c = lt)
                    (map snd asl) with
    th::_ ->
      let eqth = prove(mk_eq(rhs(concl th),target),tac) in
      (FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
       ASSUME_TAC(TRANS th eqth)) (asl,w)
  | [] ->
      (SUBGOAL_THEN (mk_eq(lt,target)) ASSUME_TAC THENL [tac; ALL_TAC])
      (asl,w);;

let P521_CB256_PSCAN_0 = prove
 (`!w bf odd k. p521_cb256_pscan w bf 0 odd k:N word = word 0`,
  REWRITE_TAC[p521_cb256_pscan] THEN ARITH_TAC);;

let P521_CB256_SCAN_INIT_TAC =
  let cvtac = REWRITE_TAC[p521_cb256_cvec] THEN CONV_TAC WORD_REDUCE_CONV
  and bftac = AP_TERM_TAC THEN CONV_TAC WORD_BLAST
  and seltac = REWRITE_TAC[P521_CB256_PSCAN_0]
  and xtac = REWRITE_TAC[XMM4; XMM5; READ_ZEROTOP_128] THEN
             ASM_REWRITE_TAC[P521_CB256_PSCAN_0] THEN
             CONV_TAC WORD_REDUCE_CONV in
  MAP_EVERY (P521_CB_FIX_REG_TAC `:int256`)
   [`YMM13`,`p521_cb256_cvec 1`,cvtac;
    `YMM14`,`p521_cb256_cvec 1`,cvtac;
    `YMM15`,`word_duplicate (word_zx (bf:int64):int16):int256`,bftac;
    `YMM0`,`p521_cb256_pscan w bf 0 F 0:int256`,seltac;
    `YMM1`,`p521_cb256_pscan w bf 0 F 32:int256`,seltac;
    `YMM2`,`p521_cb256_pscan w bf 0 F 64:int256`,seltac;
    `YMM3`,`p521_cb256_pscan w bf 0 F 96:int256`,seltac;
    `YMM6`,`p521_cb256_pscan w bf 0 T 16:int256`,seltac;
    `YMM7`,`p521_cb256_pscan w bf 0 T 48:int256`,seltac;
    `YMM8`,`p521_cb256_pscan w bf 0 T 80:int256`,seltac;
    `YMM9`,`p521_cb256_pscan w bf 0 T 112:int256`,seltac] THEN
  MAP_EVERY (P521_CB_FIX_REG_TAC `:int128`)
   [`XMM4`,`p521_cb256_pscan w bf 0 F 128:int128`,xtac;
    `XMM5`,`p521_cb256_pscan w bf 0 T 0:int128`,xtac];;

(* ------------------------------------------------------------------------- *)
(* The AVX2 combination of the even and odd accumulators before the store:   *)
(* ymm10 = [xmm5, low(ymm6)] by VINSERTI128, [high(ymm6), low(ymm7)] etc.    *)
(* by VPERM2I128 0x21 and high(ymm9) by VEXTRACTI128, each XORed into the    *)
(* even accumulator. The results are the chunks of the selected entry.       *)
(* ------------------------------------------------------------------------- *)

(* A bitwise proof of word identities between chunks of a number.          *)

let P521_CB_BITS_TAC =
  REWRITE_TAC[p521_cb256_wchunk; WORD_EQ_BITS_ALT; BIT_WORD_JOIN;
              BIT_WORD_ZX; BIT_WORD_SUBWORD; BIT_WORD;
              DIMINDEX_64; DIMINDEX_128; DIMINDEX_256] THEN
  REPEAT STRIP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  W(fun (asl,w) ->
    let ods = setify(find_terms (fun t -> is_comb t && rator t = `ODD`) w) in
    match ods with
      [a;b] ->
        let ea = rand(rand(rand a)) and eb = rand(rand(rand b)) in
        SUBGOAL_THEN (mk_eq(ea,eb)) SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC]
    | _ -> ALL_TAC) THEN
  W(fun (asl,w) ->
    match setify(find_terms (fun t -> is_comb t && rator t = `ODD`) w) with
      [a] -> ASM_CASES_TAC a THEN ASM_REWRITE_TAC[]
    | _ -> ALL_TAC) THEN
  ASM_ARITH_TAC;;

let P521_CB256_WCHUNK_JOIN = prove
 (`(!w b. word_join (word_zx (p521_cb256_wchunk w (b + 16):int256):int128)
                    (p521_cb256_wchunk w b:int128):int256 =
          p521_cb256_wchunk w b) /\
   (!w b. word_join
           (word_subword (p521_cb256_wchunk w (b + 32):int256) (0,128):int128)
           (p521_cb256_wchunk w (b + 16):int128):int256 =
          p521_cb256_wchunk w (b + 16)) /\
   (!w b. word_subword (p521_cb256_wchunk w b:int256) (128,128):int128 =
          p521_cb256_wchunk w (b + 16))`,
  REPEAT CONJ_TAC THEN P521_CB_BITS_TAC);;

let P521_CB256_INSERT_JOIN = prove
 (`!(h:int128) (l:int128) (x:int128).
     word_insert (word_join h l:int256) (128,128) x:int256 =
     word_join x l`,
  CONV_TAC WORD_BLAST);;

let P521_CB256_COMBINE = prove
 (`(!w bf n (h:int128).
      word_xor
       (word_insert (word_join h (p521_cb256_pscan w bf n T 0:int128):int256)
                    (128,128)
                    (word_zx (p521_cb256_pscan w bf n T 16:int256):int128)
        :int256)
       (p521_cb256_pscan w bf n F 0:int256) =
      p521_cb256_sel w bf n 0) /\
   (!w bf n k.
      word_xor
       (word_join
         (word_subword (p521_cb256_pscan w bf n T (k + 32):int256)
                       (0,128):int128)
         (word_subword (p521_cb256_pscan w bf n T k:int256)
                       (128,128):int128))
       (p521_cb256_pscan w bf n F (k + 16):int256) =
      p521_cb256_sel w bf n (k + 16)) /\
   (!w bf n.
      word_xor
       (word_subword (p521_cb256_pscan w bf n T 112:int256) (128,128))
       (p521_cb256_pscan w bf n F 128:int128) =
      p521_cb256_sel w bf n 128)`,
  REWRITE_TAC[p521_cb256_pscan; p521_cb256_sel; P521_CB256_INSERT_JOIN] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `0 < val(bf:int64) /\ val bf <= n` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  ASM_CASES_TAC `ODD(val(bf:int64) - 1)` THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[WORD_XOR_0] THEN
  SPEC_TAC(`144 * (val(bf:int64) - 1)`,`b:num`) THEN
  REWRITE_TAC[ADD_CLAUSES; ADD_ASSOC; P521_CB256_WCHUNK_JOIN] THEN
  REWRITE_TAC[ARITH_RULE `(b + 112) + 16 = b + 128`]);;

(* ------------------------------------------------------------------------- *)
(* The words of the stored entry: the 18 bytes64 facts at out + 8 * i after  *)
(* the stores and MEMORY_SPLIT_TAC, rewritten as e_i abbreviating            *)
(* word((E DIV 2 EXP (64 * i)) MOD 2 EXP 64) with E = p521_cb_entry w bf.    *)
(* ------------------------------------------------------------------------- *)

let P521_CB256_SEL_ENTRY = prove
 (`(!w bf n k. val(bf:int64) <= n /\ 8 * k + 256 <= 1152
               ==> p521_cb256_sel w bf n k:int256 =
                   word(p521_cb_entry w bf DIV 2 EXP (8 * k))) /\
   (!w bf n k. val(bf:int64) <= n /\ 8 * k + 128 <= 1152
               ==> p521_cb256_sel w bf n k:int128 =
                   word(p521_cb_entry w bf DIV 2 EXP (8 * k)))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p521_cb256_sel; p521_cb256_wchunk; p521_cb_entry] THEN
  ASM_CASES_TAC `val(bf:int64) = 0` THEN
  ASM_REWRITE_TAC[LT_REFL; DIV_0] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(b = 0) ==> 0 < b`] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_256; DIMINDEX_128] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[P521_CB_MOD_DIV; ARITH_RULE
   `8 * k + 256 <= 1152 ==> 8 * k <= 1152`;
   ARITH_RULE `8 * k + 128 <= 1152 ==> 8 * k <= 1152`] THEN
  REWRITE_TAC[MOD_MOD_EXP_MIN; DIV_DIV; GSYM EXP_ADD] THEN
  REWRITE_TAC[ARITH_RULE `8 * (144 * b + k) = 1152 * b + 8 * k`] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MIN] THEN ASM_ARITH_TAC);;

let P521_CB_SUBWORD_WORD = prove
 (`(!x p. p + 128 <= 256
          ==> word_subword (word x:int256) (p,128):int128 =
              word(x DIV 2 EXP p)) /\
   (!x q. q + 64 <= 128
          ==> word_subword (word x:int128) (q,64):int64 =
              word(x DIV 2 EXP q))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD;
              DIMINDEX_64; DIMINDEX_128; DIMINDEX_256] THEN
  REPEAT STRIP_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ADD_SYM] THEN
  MATCH_MP_TAC(TAUT `p ==> (p /\ q <=> q)`) THEN ASM_ARITH_TAC);;

let P521_CB_WORD_MOD_64 = prove
 (`!n. word(n MOD 2 EXP 64):int64 = word n`,
  REWRITE_TAC[GSYM DIMINDEX_64; WORD_MOD_SIZE]);;

(* The words of the stored entry, from the 16-byte SSE2 accumulators and     *)
(* from the 32-byte and 16-byte combined AVX2 accumulators.                  *)

let P521_CB128_WORD_OF_SCAN = prove
 (`!w bf n c q.
     val(bf:int64) <= n /\ c < 9 /\ q + 64 <= 128
     ==> word_subword (p521_cb128_scan w bf n c) (q,64):int64 =
         word((p521_cb_entry w bf DIV 2 EXP (128 * c + q)) MOD 2 EXP 64)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[P521_CB128_SCAN_ENTRY; P521_CB128_WORD_OF_ENTRY]);;

let P521_CB256_WORD_OF_SEL = prove
 (`(!w bf n k p q.
      val(bf:int64) <= n /\ 8 * k + 256 <= 1152 /\
      p + 128 <= 256 /\ q + 64 <= 128
      ==> word_subword
           (word_subword (p521_cb256_sel w bf n k:int256) (p,128):int128)
           (q,64):int64 =
          word((p521_cb_entry w bf DIV 2 EXP (8 * k + p + q)) MOD 2 EXP 64)) /\
   (!w bf n k q.
      val(bf:int64) <= n /\ 8 * k + 128 <= 1152 /\ q + 64 <= 128
      ==> word_subword (p521_cb256_sel w bf n k:int128) (q,64):int64 =
          word((p521_cb_entry w bf DIV 2 EXP (8 * k + q)) MOD 2 EXP 64))`,
  CONJ_TAC THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[P521_CB256_SEL_ENTRY; P521_CB_SUBWORD_WORD] THEN
  REWRITE_TAC[DIV_DIV; GSYM EXP_ADD; P521_CB_WORD_MOD_64; ADD_ASSOC]);;

(* Prove val bf <= nb ==> tm = word((E DIV 2 EXP k) MOD 2 EXP 64) for a     *)
(* stored word tm.                                                           *)

let P521_CB_WORD_OF_ENTRY_CONV nb =
  let bound = subst [mk_small_numeral nb,`nb:num`] `val(bf:int64) <= nb` in
  let ths = [P521_CB128_WORD_OF_SCAN; CONJUNCT1 P521_CB256_WORD_OF_SEL;
             CONJUNCT2 P521_CB256_WORD_OF_SEL] in
  fun tm target ->
    let zth = REWRITE_CONV[P521_CB256_ZX_ZX] tm in
    let tm' = rhs(concl zth) in
    let th = tryfind (fun th -> PART_MATCH (lhand o rand) th tm') ths in
    let ant = lhand(concl th) in
    let antth =
      EQT_ELIM((REWRITE_CONV[ASSUME bound] THENC NUM_REDUCE_CONV) ant) in
    let eqth = CONV_RULE(RAND_CONV(DEPTH_CONV(NUM_MULT_CONV ORELSEC
                                              NUM_ADD_CONV)))
                (MP th antth) in
    let eqth' = TRANS zth eqth in
    if rhs(concl eqth') <> target then failwith "P521_CB_WORD_OF_ENTRY_CONV"
    else DISCH bound eqth';;

let P521_CB_SEL_WORDS_TAC nb outv (asl,w) =
  let n = p521_cb_state_num (asl,w) in
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  let bound = subst [mk_small_numeral nb,`nb:num`] `val(bf:int64) <= nb` in
  let bth = find (fun th -> concl th = bound) (map snd asl) in
  let addr i = if i = 0 then outv
               else mk_comb(mk_comb(`word_add:int64->int64->int64`,outv),
                            mk_comb(`word:num->int64`,
                                    mk_small_numeral(8*i))) in
  let fix i (asl,w) =
    let lt = list_mk_icomb "read"
              [list_mk_icomb ":>" [`memory`; mk_comb(`bytes64`,addr i)]; sv] in
    let th = find (fun th -> let c = concl th in is_eq c && lhs c = lt)
                  (map snd asl) in
    let tm = rhs(concl th) in
    let ev = mk_var("e"^string_of_int i,`:int64`) in
    let target =
      subst [mk_small_numeral(64*i),`k:num`]
       `word((p521_cb_entry w bf DIV 2 EXP k) MOD 2 EXP 64):int64` in
    let eth = MP (P521_CB_WORD_OF_ENTRY_CONV nb tm target) bth in
    (FIRST_X_ASSUM(K ALL_TAC o check (fun t -> concl t = concl th)) THEN
     ASSUME_TAC(TRANS th eth)) (asl,w) in
  (MAP_EVERY fix (0--17) THEN
   ABBREV_TAC `E = p521_cb_entry w bf` THEN
   MAP_EVERY (fun i ->
     ABBREV_TAC(mk_eq(mk_var("e"^string_of_int i,`:int64`),
                      subst [mk_small_numeral(64*i),`k:num`]
                       `word((E DIV 2 EXP k) MOD 2 EXP 64):int64`))) (0--17))
  (asl,w);;

let P521_CB128_SCAN_INIT_TAC =
  let xtac = P521_CB128_XMM_READ_TAC THEN
             CONV_TAC(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV) THEN
             REWRITE_TAC[p521_cb128_cvec; p521_cb128_scan;
                         ARITH_RULE `~(0 < n /\ n <= 0)`] THEN
             CONV_TAC(NUM_REDUCE_CONV THENC WORD_REDUCE_CONV) THEN
             TRY(CONV_TAC WORD_BLAST) in
  MAP_EVERY (P521_CB_FIX_REG_TAC `:int128`)
   [`XMM15`,p521_cb128_bfvec,xtac;
    `XMM13`,`p521_cb128_cvec 0`,xtac;
    `XMM14`,`p521_cb128_cvec 1`,xtac;
    `XMM12`,`word 316912650130844326686193876996:int128`,xtac;
    `XMM0`,`p521_cb128_scan w bf 0 0`,xtac;
    `XMM1`,`p521_cb128_scan w bf 0 1`,xtac;
    `XMM2`,`p521_cb128_scan w bf 0 2`,xtac;
    `XMM3`,`p521_cb128_scan w bf 0 3`,xtac;
    `XMM4`,`p521_cb128_scan w bf 0 4`,xtac;
    `XMM5`,`p521_cb128_scan w bf 0 5`,xtac;
    `XMM6`,`p521_cb128_scan w bf 0 6`,xtac;
    `XMM7`,`p521_cb128_scan w bf 0 7`,xtac;
    `XMM8`,`p521_cb128_scan w bf 0 8`,xtac];;

(* ------------------------------------------------------------------------- *)
(* The point algebra at the end of the routine proofs, as in the proofs of   *)
(* P521_JDOUBLE_CORRECT and P521_JMIXADD_CORRECT (identical in the _alt      *)
(* proofs), from DISCARD_STATE_TAC on, for the final state named sname. The  *)
(* mixed addition has no z_1 = 0 multiplex: its first point is not the       *)
(* point at infinity, so z_1 is not 0.                                       *)
(* ------------------------------------------------------------------------- *)

let P521_CB_JD_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN

  X_GEN_TAC `P:(int#int)option` THEN
  REWRITE_TAC[represents_p521; tripled] THEN
  REWRITE_TAC[modular_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_521] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_521]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_SUB_REM; GSYM INT_ADD_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_MUL_REM]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM; INT_REM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p521_double THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_double_unexceptional; nistp521;
                  INTEGER_MOD_RING_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

(* A Jacobian point with z = 0 is the point at infinity. *)

let P521_CB_JACOBIAN_Z0 = prove
 (`!x y. weierstrass_of_jacobian (integer_mod_ring p_521)
          (x rem &p_521,y rem &p_521,&0 rem &p_521) = group_id p521_group`,
  REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES; P521_GROUP;
              INT_REM_ZERO]);;

let P521_CB_JM_POINT_TAC sname =
  DISCARD_STATE_TAC sname THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN

  MAP_EVERY X_GEN_TAC [`P1:(int#int)option`; `P2:(int#int)option`] THEN
  REWRITE_TAC[represents_p521; represents2_p521; tripled; paired] THEN
  REWRITE_TAC[modular_decode; INT_OF_NUM_CLAUSES; INT_OF_NUM_REM] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_521] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_521]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  SUBGOAL_THEN `~(z1 = 0)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `~(P1 = group_id p521_group)`)) THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `P1:(int#int)option`)) THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[P521_CB_JACOBIAN_Z0];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&z1 rem &p_521 = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT; INT_OF_NUM_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(CONJ_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; ALL_TAC]) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o GEN_REWRITE_RULE I [GSYM NOT_LE])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [num_congruent; GSYM INT_OF_NUM_CLAUSES; GSYM INT_OF_NUM_REM]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM INT_REM_EQ]) THEN
  RULE_ASSUM_TAC(CONV_RULE INT_REM_DOWN_CONV) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_POW_2]) THEN
  RULE_ASSUM_TAC(ONCE_REWRITE_RULE[GSYM INT_ADD_REM; GSYM INT_SUB_REM]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE LAND_CONV [GSYM
    weierstrass_of_affine_p521]) THEN
  FIRST_X_ASSUM(MP_TAC o
    check(can (term_match [] `weierstrass_of_jacobian f j = p`) o concl)) THEN
  REWRITE_TAC[IMP_IMP] THEN
  ASM_REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN MP_TAC th) THEN
  MATCH_MP_TAC weierstrass_of_jacobian_p521_add THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[jacobian_add_unexceptional; nistp521;
                  INTEGER_MOD_RING_CLAUSES] THEN
  REWRITE_TAC[p_521] THEN CONV_TAC INT_REDUCE_CONV THEN
  REWRITE_TAC[GSYM p_521] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[PAIR_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN
  REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN INT_ARITH_TAC;;

(* ------------------------------------------------------------------------- *)
(* The statements of the three local routines on the routines blob mc, at    *)
(* offset off, with a stack frame of the given size below the return        *)
(* address (the deepest point being in a call of the field multiplication   *)
(* or squaring). The doubling and the mixed addition also scan the window    *)
(* win of 64 entries (9216 bytes) for the selected entry, which they store   *)
(* at out (the doubling) or over the affine point p2 (the mixed addition,    *)
(* after its use).                                                           *)
(* ------------------------------------------------------------------------- *)

let p521_cb_pc0 tm =
  rhs(concl(TRY_CONV(ONCE_DEPTH_CONV
    (GEN_REWRITE_CONV I [ARITH_RULE `x + 0 = x`])) tm));;

let p521_cb_jdouble_goal mc off frame =
  let num n = mk_small_numeral n in
  p521_cb_pc0 (subst [mc,`mc:byte list`; num off,`off:num`;
                      num frame,`frame:num`; num (frame + 8),`frame8:num`]
 `!p3 p1 t1 out win w bf neg pc stackpointer returnaddress.
     val bf <= 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word frame),frame8))
         [(word pc,LENGTH (mc:byte list)); (p1,216); (out,144); (p3,216);
          (win,9216)] /\
     ALL (nonoverlapping (p3,216))
         [(word pc,LENGTH (mc:byte list)); (out,144); (win,9216)] /\
     ALL (nonoverlapping (out,144))
         [(word pc,LENGTH (mc:byte list)); (p1,216); (win,9216)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [p3; p1; out; win; bf; neg] s /\
               bignum_triple_from_memory (p1,9) s = t1 /\
               read (memory :> bytes(win,9216)) s = w)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P. represents_p521 P t1
                    ==> represents_p521 (group_mul p521_group P P)
                          (bignum_triple_from_memory(p3,9) s)) /\
               bignum_pair_from_memory (out,9) s =
               p521_cb_comb_sel w (val bf) (val neg))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(p3,216); memory :> bytes(out,144);
             memory :> bytes(word_sub stackpointer (word frame),frame)])`);;

let p521_cb_jmixadd_goal mc off frame =
  let num n = mk_small_numeral n in
  p521_cb_pc0 (subst [mc,`mc:byte list`; num off,`off:num`;
                      num frame,`frame:num`; num (frame + 8),`frame8:num`]
 `!p3 p1 t1 p2 t2 win w bf neg pc stackpointer returnaddress.
     val bf <= 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word frame),frame8))
         [(word pc,LENGTH (mc:byte list)); (p1,216); (p2,144); (p3,216);
          (win,9216)] /\
     ALL (nonoverlapping (p3,216))
         [(word pc,LENGTH (mc:byte list)); (p2,144); (win,9216)] /\
     ALL (nonoverlapping (p2,144))
         [(word pc,LENGTH (mc:byte list)); (win,9216)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               C_ARGUMENTS [p3; p1; p2; win; bf; neg] s /\
               bignum_triple_from_memory (p1,9) s = t1 /\
               bignum_pair_from_memory (p2,9) s = t2 /\
               read (memory :> bytes(win,9216)) s = w)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               (!P1 P2. represents_p521 P1 t1 /\
                        represents2_p521 P2 t2 /\
                        ~(P1 = P2) /\ ~(P1 = group_id p521_group)
                        ==> represents_p521 (group_mul p521_group P1 P2)
                              (bignum_triple_from_memory(p3,9) s)) /\
               bignum_pair_from_memory (p2,9) s =
               p521_cb_comb_sel w (val bf) (val neg))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(p3,216); memory :> bytes(p2,144);
             memory :> bytes(word_sub stackpointer (word frame),frame)])`);;

let p521_cb_select_goal mc off =
  p521_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
 `!out win w bf neg pc stackpointer returnaddress.
     val bf <= 64 /\
     ALL (nonoverlapping (out,144))
         [(word pc,LENGTH (mc:byte list)); (win,9216); (stackpointer,8)]
     ==> ensures x86
          (\s. bytes_loaded s (word pc) mc /\
               read RIP s = word(pc + off) /\
               read RSP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = returnaddress /\
               read RDX s = out /\ read RCX s = win /\
               read R8 s = bf /\ read R9 s = neg /\
               read (memory :> bytes(win,9216)) s = w)
          (\s. read RIP s = returnaddress /\
               read RSP s = word_add stackpointer (word 8) /\
               bignum_pair_from_memory (out,9) s =
               p521_cb_comb_sel w (val bf) (val neg))
          (MAYCHANGE [RSP; RIP; RAX; RSI; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(out,144)])`);;

(* ------------------------------------------------------------------------- *)
(* The opening of a routine proof: the variables vars of the statement       *)
(* (with the input point split), the frame of the given size below the       *)
(* return address, the callee-saved registers, then the tactic pretac (the   *)
(* ghost YMM registers of the SSE2 routines) and the initial state.          *)
(* ------------------------------------------------------------------------- *)

let p521_cb_jd_vars =
  [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `out:int64`;
   `win:int64`; `w:num`; `bf:int64`; `neg:int64`; `pc:num`];;

let p521_cb_jm_vars =
  [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `p2:int64`;
   `x2:num`; `y2:num`; `win:int64`; `w:num`; `bf:int64`; `neg:int64`;
   `pc:num`];;

let P521_CB_ROUTINE_INTRO_TAC execth vars frame pretac =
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

let P521_CB_SELECT_INTRO_TAC execth pretac =
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; SOME_FLAGS; fst execth] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[bignum_pair_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  pretac THEN
  ENSURES_INIT_TAC "s0";;

(* ------------------------------------------------------------------------- *)
(* The end of a routine, from the state k after the restore of the stack    *)
(* and registers of the point operation (or after the last scan group of    *)
(* the selection routine): the load of the output pointer, the stores of    *)
(* the selected entry (after the AVX2 combination), the conditional          *)
(* negation of its y, the release of the routine frame and the return. nr   *)
(* is the number of steps after the stores (15, or 14 in the selection      *)
(* routine, which has no frame), outv the output pointer.                    *)
(* ------------------------------------------------------------------------- *)

let P521_CB256_COMBINE_INSTS =
  let c1,c23 = CONJ_PAIR P521_CB256_COMBINE in
  let c2,c3 = CONJ_PAIR c23 in
  [c1; c3] @
  map (fun k -> GEN_ALL(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                 (SPECL [`w:num`; `bf:int64`; `n:num`; mk_small_numeral k] c2)))
      [16;48;80];;

let P521_CB128_TAIL_TAC execth outv nr (asl,w) =
  let k = p521_cb_state_num (asl,w) in
  (X86_STEPS_TAC execth ((k+1)--(k+1)) THEN
   MAP_EVERY P521_CB128_XMM_EXISTSTOP_TAC (0--8) THEN
   X86_STEPS_TAC execth ((k+2)--(k+10)) THEN
   RULE_ASSUM_TAC(CONV_RULE(TOP_DEPTH_CONV WORD_SIMPLE_SUBWORD_CONV)) THEN
   MEMORY_SPLIT_TAC 1 THEN
   P521_CB_SEL_WORDS_TAC 64 outv THEN
   X86_STEPS_TAC execth ((k+11)--(k+10+nr))) (asl,w);;

let P521_CB256_TAIL_TAC execth outv nr (asl,w) =
  let k = p521_cb_state_num (asl,w) in
  (X86_STEPS_TAC execth ((k+1)--(k+1)) THEN
   MAP_EVERY P521_CB128_XMM_EXISTSTOP_TAC [4;5] THEN
   X86_STEPS_TAC execth ((k+2)--(k+11)) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[P521_CB256_ZX_ZX; P521_CB128_ZX_JOIN]) THEN
   RULE_ASSUM_TAC(REWRITE_RULE P521_CB256_COMBINE_INSTS) THEN
   X86_STEPS_TAC execth ((k+12)--(k+17)) THEN
   RULE_ASSUM_TAC(REWRITE_RULE[P521_CB256_ZX_ZX]) THEN
   MEMORY_SPLIT_TAC 0 THEN MEMORY_SPLIT_TAC 1 THEN
   P521_CB_SEL_WORDS_TAC 64 outv THEN
   X86_STEPS_TAC execth ((k+18)--(k+17+nr))) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The mathematics of the main code of the comb.                             *)
(* ------------------------------------------------------------------------- *)

(* The accumulators are never the point at infinity, nor are their doubles   *)
(* (n_521 is an odd prime above 2^520).                                      *)

let P521_CB_ZPOW_NOT_ID = prove
 (`!a. &0 < a /\ a < &2 pow 520
       ==> ~(group_zpow p521_group G_521 a = group_id p521_group) /\
           ~(group_zpow p521_group G_521 (&2 * a) = group_id p521_group)`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM(ISPECL [`p521_group`; `G_521`] GROUP_ZPOW_0)] THEN
  REWRITE_TAC[P521_HMB_ZPOW_EQ; INT_CONG_0_DIVIDES; int_divides] THEN
  MP_TAC P521_HMB_N521_HALF THEN STRIP_TAC THEN
  SUBGOAL_THEN `&2 pow 520 < &n_521:int /\ &n_521:int < &2 pow 521`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[INT_OF_NUM_POW; INT_OF_NUM_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < &n_521` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!d:int. (&0 < &n_521 * d <=> &0 < d) /\
            (&n_521 * d < &n_521 <=> d < &1) /\
            (&n_521 * d < &2 * &n_521 <=> d < &2)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THENL
     [GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
       [GSYM(SPEC `&n_521:int` INT_MUL_RZERO)];
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
       [GSYM(SPEC `&n_521:int` INT_MUL_RID)];
      GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [INT_MUL_SYM]] THEN
    ASM_SIMP_TAC[INT_LT_LMUL_EQ];
    ALL_TAC] THEN
  CONJ_TAC THEN DISCH_THEN(X_CHOOSE_TAC `d:int`) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `d:int`) THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = `&n_521 * d:int`)) THEN
    ASM_INT_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `d:int = &1` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC(INT_ARITH `&0 < d /\ d < &2 ==> d:int = &1`) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `&n_521 * d:int`
      then REWRITE_TAC[] THEN
           RULE_ASSUM_TAC(REWRITE_RULE[SYM th]) THEN ASM_INT_ARITH_TAC
      else NO_TAC);
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_MUL_RID]) THEN
  SUBGOAL_THEN `?k. a:int = &k` (X_CHOOSE_THEN `k:num` SUBST_ALL_TAC) THENL
   [REWRITE_TAC[INT_OF_NUM_EXISTS] THEN ASM_INT_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[INT_OF_NUM_CLAUSES]) THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `EVEN` o check (fun th ->
    concl th = `2 * k = n_521`)) THEN
  REWRITE_TAC[EVEN_MULT; ARITH; n_521] THEN CONV_TAC NUM_REDUCE_CONV);;

(* One routine call of the comb: the first entry (copied with z = 1), the    *)
(* addition of block m < 4, the doubling and the addition of the top block   *)
(* after it, and the fix-up addition of -G.                                  *)

let P521_CB_FIRST_STEP = prove
 (`!u x y.
     represents2_p521 (group_zpow p521_group G_521 (p521_hmb_comb u 4 14)) (x,y)
     ==> represents_p521 (group_zpow p521_group G_521 (p521_hmb_acc u 14 4))
          (x,y,1)`,
  REWRITE_TAC[P521_HMB_ACC_FIRST_GROUP; P521_CB_REPRESENTS_AFFINE]);;

let P521_CB_ADD_STEP = prove
 (`!u i m t1 t2 t3.
     2 EXP 524 <= u /\ u < 2 EXP 524 + 2 EXP 519 /\ i < 15 /\ m < 4 /\
     represents_p521 (group_zpow p521_group G_521 (p521_hmb_acc u i (m + 1)))
                     t1 /\
     represents2_p521 (group_zpow p521_group G_521 (p521_hmb_comb u m i)) t2 /\
     (!P1 P2. represents_p521 P1 t1 /\ represents2_p521 P2 t2 /\
              ~(P1 = P2) /\ ~(P1 = group_id p521_group)
              ==> represents_p521 (group_mul p521_group P1 P2) t3)
     ==> represents_p521 (group_zpow p521_group G_521 (p521_hmb_acc u i m)) t3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`; `m:num`] P521_HMB_ACC_STEP_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC P521_HMB_NO_DOUBLING_STEP_GROUP THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`u:num`; `i:num`; `m + 1`] P521_HMB_ACC_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP P521_CB_ZPOW_NOT_ID) THEN SIMP_TAC[]]);;

let P521_CB_DOUBLE_STEP = prove
 (`!a t1 t3.
     represents_p521 (group_zpow p521_group G_521 a) t1 /\
     (!P. represents_p521 P t1
          ==> represents_p521 (group_mul p521_group P P) t3)
     ==> represents_p521 (group_zpow p521_group G_521 (&2 * a)) t3`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM P521_HMB_ZPOW_DOUBLE] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let P521_CB_ADD_TOP = prove
 (`!u i t1 t2 t3.
     2 EXP 524 <= u /\ u < 2 EXP 524 + 2 EXP 519 /\ i < 14 /\
     represents_p521
      (group_zpow p521_group G_521 (&2 * p521_hmb_acc u (i + 1) 0)) t1 /\
     represents2_p521 (group_zpow p521_group G_521 (p521_hmb_comb u 4 i)) t2 /\
     (!P1 P2. represents_p521 P1 t1 /\ represents2_p521 P2 t2 /\
              ~(P1 = P2) /\ ~(P1 = group_id p521_group)
              ==> represents_p521 (group_mul p521_group P1 P2) t3)
     ==> represents_p521 (group_zpow p521_group G_521 (p521_hmb_acc u i 4)) t3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`u:num`; `i:num`] P521_HMB_ACC_DOUBLE_GROUP) THEN
  ASM_REWRITE_TAC[P521_HMB_ZPOW_DOUBLE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC P521_HMB_NO_DOUBLING_DOUBLE_GROUP THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`u:num`; `i + 1`; `0`] P521_HMB_ACC_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP P521_CB_ZPOW_NOT_ID) THEN SIMP_TAC[]]);;

let P521_CB_GROUP_INV_G = prove
 (`group_inv p521_group G_521 = group_zpow p521_group G_521 (-- &1)`,
  SIMP_TAC[GROUP_ZPOW_NEG; GROUP_ZPOW_1; GENERATOR_IN_GROUP_CARRIER_521]);;

let P521_CB_FIXUP_STEP = prove
 (`!u t1 t2 t3.
     2 EXP 524 <= u /\ u < 2 EXP 524 + 2 EXP 519 /\
     represents_p521 (group_zpow p521_group G_521 (p521_hmb_acc u 0 0)) t1 /\
     represents2_p521 (group_inv p521_group G_521) t2 /\
     (!P1 P2. represents_p521 P1 t1 /\ represents2_p521 P2 t2 /\
              ~(P1 = P2) /\ ~(P1 = group_id p521_group)
              ==> represents_p521 (group_mul p521_group P1 P2) t3)
     ==> represents_p521
          (group_zpow p521_group G_521 (p521_hmb_acc u 0 0 + -- &1)) t3`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM P521_HMB_ZPOW_ADD; GSYM P521_CB_GROUP_INV_G] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[P521_CB_GROUP_INV_G] THEN
    MATCH_MP_TAC P521_HMB_NO_DOUBLING_FIXUP_GROUP THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`u:num`; `0`; `0`] P521_HMB_ACC_RANGE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP P521_CB_ZPOW_NOT_ID) THEN SIMP_TAC[]]);;

(* The select by the parity and the final negation by the fold.              *)

let P521_CB_SELECT_KF = prove
 (`!n u t a.
     p521_hmb_u n = u /\
     represents_p521 (group_zpow p521_group G_521 (p521_hmb_acc u 0 0)) a /\
     represents_p521
      (group_zpow p521_group G_521 (p521_hmb_acc u 0 0 + -- &1)) t
     ==> represents_p521 (group_zpow p521_group G_521 (&(p521_hmb_kf n)))
          (if p521_hmb_even n then t else a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (is_eq o concl)) THEN
  ONCE_REWRITE_TAC[GSYM P521_HMB_FIXUP_SCALAR] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let P521_CB_FINAL = prove
 (`!n x y z.
     represents_p521 (group_zpow p521_group G_521 (&(p521_hmb_kf n))) (x,y,z)
     ==> represents_p521 (group_pow p521_group G_521 n)
          (x,(if p521_hmb_fold n then (if y = 0 then 0 else p_521 - y)
              else y),z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `group_pow p521_group G_521 n =
    group_zpow p521_group G_521
     (if p521_hmb_fold n then --(&(p521_hmb_kf n)) else &(p521_hmb_kf n))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM GROUP_NPOW; P521_HMB_ZPOW_EQ] THEN
    ONCE_REWRITE_TAC[INT_CONG_SYM] THEN REWRITE_TAC[P521_HMB_FOLD_CONG];
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[P521_HMB_ZPOW_NEG] THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP P521_CB_REPRESENTS_NEG) THEN
  SIMP_TAC[GROUP_ZPOW; GENERATOR_IN_GROUP_CARRIER_521]);;

(* ------------------------------------------------------------------------- *)
(* The table windows of the routine calls and the selected entries.          *)
(* ------------------------------------------------------------------------- *)

(* The window of block m in the table t (as a number).                       *)

let p521_cb_win = new_definition
 `p521_cb_win t m = (t DIV 2 EXP (8 * (9216 * (4 - m)))) MOD 2 EXP (8 * 9216)`;;

let P521_CB_WIN_READ = prove
 (`!s tab t m.
     read (memory :> bytes(tab,46224)) s = t /\ m <= 4
     ==> read (memory :> bytes(word_add tab (word(9216 * (4 - m))),9216)) s =
         p521_cb_win t m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p521_cb_win] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let P521_CB_WIN_XY = prove
 (`!s tab t m idx.
     read (memory :> bytes(tab,46224)) s = t /\ m <= 4 /\ idx < 64
     ==> (p521_cb_win t m DIV 2 EXP (1152 * idx)) MOD 2 EXP 576 =
         bignum_from_memory
          (word_add tab (word(9216 * (4 - m) + 144 * idx)),9) s /\
         (p521_cb_win t m DIV 2 EXP (1152 * idx + 576)) MOD 2 EXP 576 =
         bignum_from_memory
          (word_add tab (word(9216 * (4 - m) + 144 * idx + 72)),9) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:x86state`; `tab:int64`; `t:num`; `m:num`]
    P521_CB_WIN_READ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES; READ_COMPONENT_COMPOSE] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1152 * idx = 8 * (144 * idx)`;
                ARITH_RULE `576 = 8 * 72`];
    REWRITE_TAC[ARITH_RULE `1152 * idx + 576 = 8 * (144 * idx + 72)`;
                ARITH_RULE `576 = 8 * 72`]] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN
  (CONJ_TAC THENL [CONV_TAC WORD_RULE; ASM_ARITH_TAC]));;

(* The entry selected by a routine call represents the signed multiple of    *)
(* G, for the table lemma tableth of the proof (see P521_CB_TABLE_TAC): the  *)
(* table number t is taken from its antecedent.                              *)

let P521_CB_WIN_SEL tableth =
  let t = rand(lhand(concl tableth)) in
  let tm = subst [t,`t:num`]
   `!s tab m idx neg.
     read (memory :> bytes(tab,46224)) s = t /\ m <= 4 /\ idx < 64
     ==> represents2_p521
          (group_zpow p521_group G_521
            (if neg then --(p521_hmb_entry m idx) else p521_hmb_entry m idx))
          (p521_cb_comb_sel (p521_cb_win t m) (idx + 1)
                            (if neg then 1 else 0))` in
  prove(tm,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:x86state`; `tab:int64`; t; `m:num`; `idx:num`]
    P521_CB_WIN_XY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[p521_cb_comb_sel; ADD_EQ_0; ARITH_EQ; ADD_SUB] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `represents2_p521 (group_zpow p521_group G_521 (p521_hmb_entry m idx))
     (bignum_from_memory
       (word_add tab (word(9216 * (4 - m) + 144 * idx)),9) s,
      bignum_from_memory
       (word_add tab (word(9216 * (4 - m) + 144 * idx + 72)),9) s) /\
    ~(bignum_from_memory
       (word_add tab (word(9216 * (4 - m) + 144 * idx + 72)),9) s = 0)`
  MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP tableth) THEN
    DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `idx:num`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SPEC_TAC
   (`bignum_from_memory
      (word_add tab (word(9216 * (4 - m) + 144 * idx + 72)),9) s`,
    `y:num`) THEN
  SPEC_TAC
   (`bignum_from_memory
      (word_add tab (word(9216 * (4 - m) + 144 * idx)),9) s`,
    `x:num`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `neg:bool` THEN ASM_REWRITE_TAC[ARITH_EQ] THEN
  REWRITE_TAC[P521_HMB_ZPOW_NEG] THEN
  SUBGOAL_THEN `p521_cb_negy y = p_521 - y` SUBST1_TAC THENL
   [MATCH_MP_TAC P521_CB_NEGY_LT THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o
      GEN_REWRITE_RULE I [represents2_p521]) THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    MATCH_MP_TAC P521_CB_REPRESENTS2_NEG THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The scalar preparation: u = kf DIV 2 + 2^524 from the words of kf, the    *)
(* even mask from the low word.                                              *)
(* ------------------------------------------------------------------------- *)

let P521_CB_SHIFT1 = prove
 (`!s0 s1 s2 s3 s4 s5 s6 s7 s8:int64.
     bignum_of_wordlist [s0; s1; s2; s3; s4; s5; s6; s7; s8] < 2 EXP 520
     ==> bignum_of_wordlist
          [word_subword (word_join s1 s0:int128) (1,64);
           word_subword (word_join s2 s1:int128) (1,64);
           word_subword (word_join s3 s2:int128) (1,64);
           word_subword (word_join s4 s3:int128) (1,64);
           word_subword (word_join s5 s4:int128) (1,64);
           word_subword (word_join s6 s5:int128) (1,64);
           word_subword (word_join s7 s6:int128) (1,64);
           word_subword (word_join s8 s7:int128) (1,64);
           word_or (word_ushr s8 1) (word 4096)] =
         bignum_of_wordlist [s0; s1; s2; s3; s4; s5; s6; s7; s8] DIV 2 +
         2 EXP 524`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `val(s8:int64) < 2 EXP 8` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `x < 2 EXP 520 ==> x DIV 2 EXP 512 < 2 EXP 8`)) THEN
    CONV_TAC(LAND_CONV(LAND_CONV BIGNUM_OF_WORDLIST_DIV_CONV)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `val(word_or (word_ushr s8 1) (word 4096):int64) =
    val(word_ushr s8 1:int64) + 4096`
  ASSUME_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) VAL_WORD_OR_DISJOINT o
      lhand o snd) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ARITH_RULE `4096 = 2 EXP 12`] THEN
      REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_USHR; BIT_WORD_POW2;
                  BIT_WORD_0; DIMINDEX_64] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `i = 12` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[BIT_VAL] THEN
      ASM_SIMP_TAC[DIV_LT; ARITH_RULE `x < 2 EXP 8 ==> x < 2 EXP 13`] THEN
      CONV_TAC NUM_REDUCE_CONV;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bignum_of_wordlist
     [word_subword (word_join s1 s0:int128) (1,64);
      word_subword (word_join s2 s1:int128) (1,64);
      word_subword (word_join s3 s2:int128) (1,64);
      word_subword (word_join s4 s3:int128) (1,64);
      word_subword (word_join s5 s4:int128) (1,64);
      word_subword (word_join s6 s5:int128) (1,64);
      word_subword (word_join s7 s6:int128) (1,64);
      word_subword (word_join s8 s7:int128) (1,64);
      word_ushr s8 1] =
    bignum_of_wordlist [s0; s1; s2; s3; s4; s5; s6; s7; s8] DIV 2`
  (SUBST1_TAC o SYM) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `val(s0:int64) MOD 2` THEN
    REWRITE_TAC[MOD_LT_EQ; ARITH_EQ] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN
  REWRITE_TAC[bignum_of_wordlist] THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let P521_CB_EVEN_WORD = prove
 (`!(f0:int64) l.
     EVEN(bignum_of_wordlist (CONS f0 l)) <=> ~bit 0 f0`,
  REWRITE_TAC[bignum_of_wordlist; EVEN_ADD; EVEN_MULT; EVEN_EXP; ARITH] THEN
  REWRITE_TAC[BIT_LSB; NOT_ODD]);;

(* ------------------------------------------------------------------------- *)
(* The correctness proof of the main code, for a value of type               *)
(* p521_cb_config: the trimmed main code (|- !pc tables. tmc pc tables =     *)
(* ...) and its EXEC; the routines blob (|- mc = ...), at offset 0x110a of   *)
(* the trimmed code, with the theorems of its three routines and their       *)
(* offsets; the offset of the local bignum_mod_n521_9 copy in the trimmed    *)
(* code and its NOIBT subroutine theorem with its code; the frame base fb    *)
(* (the main code runs with RSP = stackpointer + fb, the routines use the    *)
(* fb bytes below); the bytes-loaded and table lemmas of the table. The     *)
(* main code itself is the same in the two versions, with the same offsets. *)
(* ------------------------------------------------------------------------- *)

type p521_cb_config =
  {p521_cb_tmc : thm;
   p521_cb_exec : thm * thm option array;
   p521_cb_routines : thm;
   p521_cb_jd : thm;
   p521_cb_jm : thm;
   p521_cb_sel : thm;
   p521_cb_jmoff : int;
   p521_cb_seloff : int;
   p521_cb_modn : int * thm * thm;
   p521_cb_fb : int;
   p521_cb_bytes_loaded : thm;
   p521_cb_table : thm};;

let p521_cb_roff = 0x110a;;

(* The local bignum_mod_n521_9 does not touch the vector registers; its     *)
(* subroutine theorems are sharpened to say so, as the main code keeps the  *)
(* frame ZMM0, ..., ZMM15.                                                   *)

let P521_CB_SHARPEN_NOSTACK (tmc,noibtth,coreth) =
  X86_SIMD_SHARPEN_RULE noibtth (X86_PROMOTE_RETURN_NOSTACK_TAC tmc coreth);;

let P521_CB_SHARPEN_NOSTACK_SAFE (tmc,noibtth,safeth) =
  X86_SIMD_SHARPEN_RULE noibtth
   (X86_PROMOTE_RETURN_NOSTACK_TAC tmc safeth THEN
    DISCHARGE_SAFETY_PROPERTY_TAC);;

(* The table as a number, num_of_bytelist of the table data, from the        *)
(* antecedent of the table lemma.                                            *)

let p521_cb_table_num cfg = rand(lhand(concl cfg.p521_cb_table));;

(* The stack frame, relative to stackpointer = the RSP of the main code      *)
(* minus fb: fb the accumulator (x,y,z); fb + 216 the selected entry (x,y);  *)
(* fb + 360 the fix-up sum; fb + 576 the scalar word (9 words); fb + 648     *)
(* res; fb + 656 the even mask; fb + 664 the fold mask. Terms are written    *)
(* with fb + k and instantiated by p521_cb_frame.                            *)

let p521_cb_frame fb =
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

let p521_cb_call_tacs cfg =
  let tmc' = SPECL [`pc:num`; `tables:num`] cfg.p521_cb_tmc
  and execth = cfg.p521_cb_exec and mc = cfg.p521_cb_routines in
  let prep th = CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
    (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory] th) in
  let pcr = mk_binop `(+):num->num->num` `pc:num`
                     (mk_small_numeral p521_cb_roff) in
  let modoff,modtmc,modth = cfg.p521_cb_modn in
  X86_SUBROUTINE_SIM_TAC (tmc',execth,p521_cb_roff,mc,prep cfg.p521_cb_jd)
   [`read RDI s`; `read RSI s`;
    `read(memory :> bytes(read RSI s,8 * 9)) s,
     read(memory :> bytes(word_add (read RSI s) (word 72),8 * 9)) s,
     read(memory :> bytes(word_add (read RSI s) (word 144),8 * 9)) s`;
    `read RDX s`; `read RCX s`; `read(memory :> bytes(read RCX s,9216)) s`;
    `read R8 s`; `read R9 s`;
    pcr; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`],
  X86_SUBROUTINE_SIM_TAC (tmc',execth,p521_cb_roff,mc,prep cfg.p521_cb_jm)
   [`read RDI s`; `read RSI s`;
    `read(memory :> bytes(read RSI s,8 * 9)) s,
     read(memory :> bytes(word_add (read RSI s) (word 72),8 * 9)) s,
     read(memory :> bytes(word_add (read RSI s) (word 144),8 * 9)) s`;
    `read RDX s`;
    `read(memory :> bytes(read RDX s,8 * 9)) s,
     read(memory :> bytes(word_add (read RDX s) (word 72),8 * 9)) s`;
    `read RCX s`; `read(memory :> bytes(read RCX s,9216)) s`;
    `read R8 s`; `read R9 s`;
    pcr; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`],
  X86_SUBROUTINE_SIM_TAC (tmc',execth,p521_cb_roff,mc,prep cfg.p521_cb_sel)
   [`read RDX s`; `read RCX s`; `read(memory :> bytes(read RCX s,9216)) s`;
    `read R8 s`; `read R9 s`;
    pcr; `read RSP s`; `read (memory :> bytes64(read RSP s)) s`],
  X86_SUBROUTINE_SIM_TAC (tmc',execth,modoff,modtmc,modth)
   [`read RDI s`; `read RSI s`; `read(memory :> bytes(read RSI s,8 * 9)) s`;
    mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral modoff);
    `read RSP s`; `read (memory :> bytes64(read RSP s)) s`];;

(* The table window of block m in memory, as a closed term.                  *)

let p521_cb_window_th t m =
  GEN `s:x86state`
   (REWRITE_RULE[WORD_ADD_0]
     (CONV_RULE NUM_REDUCE_CONV
       (SPECL [`s:x86state`; `word tables:int64`; t; mk_small_numeral m]
              P521_CB_WIN_READ)));;

(* The reads of the frame. *)

let p521_cb_acc_rd fb = p521_cb_frame fb
 `read (memory :> bytes(word_add stackpointer (word fb),8 * 9)) s,
  read (memory :> bytes(word_add stackpointer (word(fb + 72)),8 * 9)) s,
  read (memory :> bytes(word_add stackpointer (word(fb + 144)),8 * 9)) s`;;

let p521_cb_tab_rd fb = p521_cb_frame fb
 `read (memory :> bytes(word_add stackpointer (word(fb + 216)),8 * 9)) s,
  read (memory :> bytes(word_add stackpointer (word(fb + 288)),8 * 9)) s`;;

let p521_cb_scalar_rd fb = p521_cb_frame fb
 `read (memory :> bytes(word_add stackpointer (word(fb + 576)),8 * 9)) s`;;

(* The common part of the states after the scalar preparation; the loop      *)
(* states also have the counter and the scalar word 2^jj * u.                *)

let p521_cb_common cfg =
  p521_cb_frame cfg.p521_cb_fb (subst [p521_cb_table_num cfg,`t:num`]
 `read (memory :> bytes(word tables,46224)) s = t /\
  read RSP s = word_add stackpointer (word fb) /\
  read R12 s = word tables /\
  read (memory :> bytes64 (word_add stackpointer (word(fb + 648)))) s = res /\
  read (memory :> bytes64 (word_add stackpointer (word(fb + 656)))) s =
  (if p521_hmb_even n then word 18446744073709551615 else word 0) /\
  read (memory :> bytes64 (word_add stackpointer (word(fb + 664)))) s =
  (if p521_hmb_fold n then word 18446744073709551615 else word 0)`);;

let p521_cb_scalar cfg jj =
  mk_eq(p521_cb_scalar_rd cfg.p521_cb_fb,
        mk_binop `( * ):num->num->num` (mk_binop `EXP` `2` jj) `u:num`);;

let p521_cb_rep cfg a =
  list_mk_comb(`represents_p521`,
   [mk_comb(`group_zpow p521_group G_521`,a); p521_cb_acc_rd cfg.p521_cb_fb]);;

let p521_cb_rep2 cfg a =
  list_mk_comb(`represents2_p521`,
   [mk_comb(`group_zpow p521_group G_521`,a); p521_cb_tab_rd cfg.p521_cb_fb]);;

(* The loop invariant at the loop head (pc + 0x776) and at the backedge      *)
(* (pc + 0xbe0) of iteration j, which does round i = 13 - j.                 *)

let p521_cb_main_pq cfg =
  list_mk_abs([`j:num`; `s:x86state`],
   mk_conj(list_mk_conj(conjuncts(p521_cb_common cfg) @
                        [`read R13 s = word(14 - j)`;
                         p521_cb_scalar cfg `j + 1`;
                         p521_cb_rep cfg `p521_hmb_acc u (14 - j) 0`]),
           `read ZF s <=> j = 14`));;

(* ------------------------------------------------------------------------- *)
(* Tactics for one routine call. They take a context with the configuration  *)
(* and what P521_CB_DRIVER_TAC derives from it once: the digit theorems, the *)
(* selection theorem P521_CB_WIN_SEL and the call tactics.                   *)
(* ------------------------------------------------------------------------- *)

type p521_cb_context =
  {p521_cb_cfg : p521_cb_config;
   p521_cb_digits : thm list;
   p521_cb_winsel : thm;
   p521_cb_jdcall : int -> tactic;
   p521_cb_jmcall : int -> tactic;
   p521_cb_selcall : int -> tactic;
   p521_cb_modcall : int -> tactic};;

let P521_CB_ABBREV_READS_TAC sv l =
  MAP_EVERY (fun (v,a) ->
    ABBREV_TAC(mk_eq(mk_var(v,`:num`),
      subst [mk_small_numeral a,`a:num`; sv,`s:x86state`]
       `read (memory :> bytes(word_add stackpointer (word a),8 * 9)) s`))) l;;

let p521_cb_acc_names fb p =
  map (fun (v,k) -> v^p,fb + k) ["x",0; "y",72; "z",144];;

let p521_cb_tab_names fb p = map (fun (v,k) -> v^p,fb + k) ["x",216; "y",288];;

(* The digit of block m: r8 and r9 become word(idx + 1) and the negation     *)
(* flag, for the scalar word 2 EXP jj * u (jj <= 14), digitized as h_k.      *)

let P521_CB_DIGIT_FIX_TAC ctx m jj =
  let th = INST (map (fun k -> mk_var("h_"^string_of_int k,`:int64`),
                               mk_var("h"^string_of_int k,`:int64`)) (0--8))
                (el m ctx.p521_cb_digits) in
  MP_TAC(SPECL [`u:num`; jj] th) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 th]) THEN
                       RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT2 th])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUB_0]);;

let P521_CB_VAL_WORD_COND = prove
 (`!b. val(word(if b then 1 else 0):int64) = if b then 1 else 0`,
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[VAL_WORD_0; VAL_WORD_1]);;

let P521_CB_VAL_WORD_IDX = prove
 (`!u m i. val(word(p521_hmb_idx u m i + 1):int64) = p521_hmb_idx u m i + 1 /\
           p521_hmb_idx u m i + 1 <= 64`,
  REPEAT GEN_TAC THEN
  ASSUME_TAC(SPECL [`u:num`; `m:num`; `i:num`] P521_HMB_IDX_BOUND) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC);;

(* The bound val bf <= 64 needed by the routine call.                        *)

let P521_CB_IDX_BOUND_TAC m it =
  let th = SPECL [`u:num`; mk_small_numeral m; it] P521_CB_VAL_WORD_IDX in
  let th1,th2 = CONJ_PAIR th in
  ASSUME_TAC(CONV_RULE(LAND_CONV(REWR_CONV(SYM th1))) th2);;

(* The selected entry represents the comb value of block m in round it.      *)

let P521_CB_SEL_REP_TAC ctx m it sv (xv,yv) =
  let mt = mk_small_numeral m in
  let decth = CONJ (SPECL [`u:num`; mt; it] P521_HMB_IDX_BOUND)
                   (SPECL [`u:num`; mt; it] P521_HMB_COMB_ENTRY) in
  let valth = CONJUNCT1(SPECL [`u:num`; mt; it] P521_CB_VAL_WORD_IDX) in
  let gl = subst [mt,`m:num`; it,`i:num`; xv,`xv:num`; yv,`yv:num`]
   `represents2_p521
     (group_zpow p521_group G_521 (p521_hmb_comb u m i)) (xv,yv)` in
  SUBGOAL_THEN gl ASSUME_TAC THENL
   [STRIP_ASSUME_TAC decth THEN
    ASM_REWRITE_TAC[valth; P521_CB_VAL_WORD_COND] THEN
    MATCH_MP_TAC(SPECL [sv; `word tables:int64`] ctx.p521_cb_winsel) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = mk_pair(xv,yv)))];;

(* The accumulator after a mixed addition, from the routine's implication:   *)
(* an addition of block m < 4 in round it, or the addition of the top block  *)
(* after the doubling in round it.                                           *)

let P521_CB_ADD_REP_TAC it m tl =
  let xa,ya,za,xt,yt,xb,yb,zb = tl in
  let t1 = mk_pair(xa,mk_pair(ya,za)) and t2 = mk_pair(xt,yt)
  and t3 = mk_pair(xb,mk_pair(yb,zb)) in
  let gl = list_mk_comb(`represents_p521`,
             [mk_comb(`group_zpow p521_group G_521`,
                list_mk_comb(`p521_hmb_acc`,[`u:num`; it; mk_small_numeral m]));
              t3]) in
  let th =
    if m = 4 then
      SPECL [`u:num`; it; t1; t2; t3] P521_CB_ADD_TOP
    else
      CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
       (SPECL [`u:num`; it; mk_small_numeral m; t1; t2; t3] P521_CB_ADD_STEP) in
  (if m = 4 then
     SUBGOAL_THEN (mk_eq(mk_binop `(+):num->num->num` it `1`,`14 - j`))
       ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC]
   else ALL_TAC) THEN
  SUBGOAL_THEN gl ASSUME_TAC THENL
   [MATCH_MP_TAC th THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_ARITH_TAC ORELSE
     (ASM_REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC));
    ALL_TAC];;

(* Accumulating steps that never accumulate RSP, R12 or R13.                 *)

let P521_CB_MAIN_ACCSTEPS_TAC execth anums snums =
  MAP_EVERY (fun n ->
    let s = "s"^string_of_int n in
    X86_SINGLE_STEP_TAC execth s THEN
    (if mem n anums then
       TRY(ACCUMULATEX_ARITH_TAC [`RSP`; `R12`; `R13`] s THEN CLARIFY_TAC)
     else ALL_TAC)) snums;;

(* ------------------------------------------------------------------------- *)
(* Before the comb: k = n MOD n_521 by the local bignum_mod_n521_9 into the  *)
(* scalar word, then the fold (kf and the fold mask), then the even mask,    *)
(* the scalar word u and the table pointer.                                  *)
(* ------------------------------------------------------------------------- *)

let p521_cb_init_a cfg = mk_abs(`s:x86state`, list_mk_conj
 (map (p521_cb_frame cfg.p521_cb_fb o subst [p521_cb_table_num cfg,`t:num`])
   [`read (memory :> bytes(word tables,46224)) s = t`;
    `read RSP s = word_add stackpointer (word fb)`;
    `read (memory :> bytes64 (word_add stackpointer (word(fb + 648)))) s =
     res`;
    `read (memory :> bytes(word_add stackpointer (word(fb + 576)),8 * 9)) s =
     n MOD n_521`]));;

let p521_cb_regs_wl =
 `[read R8 s; read R9 s; read R10 s; read R11 s; read RBX s; read RBP s;
   read R13 s; read R14 s; read R15 s]`;;

let p521_cb_init_b cfg = mk_abs(`s:x86state`, list_mk_conj
 (map (p521_cb_frame cfg.p521_cb_fb o subst [p521_cb_table_num cfg,`t:num`])
   [`read (memory :> bytes(word tables,46224)) s = t`;
    `read RSP s = word_add stackpointer (word fb)`;
    `read (memory :> bytes64 (word_add stackpointer (word(fb + 648)))) s =
     res`;
    `read (memory :> bytes64 (word_add stackpointer (word(fb + 664)))) s =
     (if p521_hmb_fold n then word 18446744073709551615 else word 0)`] @
  [mk_eq(mk_comb(`bignum_of_wordlist`,p521_cb_regs_wl),`p521_hmb_kf n`)]));;

let P521_CB_ABBREV_REGS_TAC p =
  MAP_EVERY (fun (k,r) ->
    ABBREV_TAC(mk_eq(mk_var(p^string_of_int k,`:int64`),
      list_mk_comb(`read:(x86state,int64)component->x86state->int64`,
                   [r;`s0:x86state`]))))
   [0,`R8`; 1,`R9`; 2,`R10`; 3,`R11`; 4,`RBX`; 5,`RBP`; 6,`R13`; 7,`R14`;
    8,`R15`];;

(* The reduction: the call of the local bignum_mod_n521_9. *)

let P521_CB_INIT_A_TAC ctx =
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  X86_STEPS_TAC ctx.p521_cb_cfg.p521_cb_exec (1--3) THEN
  ctx.p521_cb_modcall 4 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* The fold: kf = if k > (n_521 - 1) / 2 then n_521 - k else k into the      *)
(* registers, and the fold mask.                                             *)

let P521_CB_INIT_B_TAC ctx =
  let cfg = ctx.p521_cb_cfg in
  let execth = cfg.p521_cb_exec and fb = cfg.p521_cb_fb in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "k_" (p521_cb_frame fb
   `read (memory :> bytes(word_add stackpointer (word(fb + 576)),8 * 9))
         s0`) THEN
  P521_CB_MAIN_ACCSTEPS_TAC execth
   ([2;4;6;8;10;12;14;16;18;19] @ (map (fun k -> 19 + 3 * k) (1--9)))
   (1--66) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_EQ_0; WORD_NEG_EQ_0; WORD_BITVAL_EQ_0] THEN
  SUBGOAL_THEN `carry_s18 <=> p521_hmb_fold n` SUBST_ALL_TAC THENL
   [REWRITE_TAC[p521_hmb_fold] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `n MOD n_521`)) THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `576` THEN
    REWRITE_TAC[CONJUNCT1 P521_HMB_N521_HALF] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [BOOL_CASES_TAC `p521_hmb_fold n` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[p521_hmb_kf] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rhs(concl th) = `n MOD n_521`)) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5; k_6; k_7; k_8] < n_521`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[MOD_LT_EQ; n_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~carry_s46` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `carry_s46 <=>
      n_521 < bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5; k_6; k_7; k_8]`
     SUBST1_TAC THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LT THEN EXISTS_TAC `576` THEN
      REWRITE_TAC[n_521; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE; ASSUME
   `bignum_of_wordlist [k_0; k_1; k_2; k_3; k_4; k_5; k_6; k_7; k_8] <
    n_521`] THEN
  REWRITE_TAC[n_521; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;;

(* The even mask, the scalar word u = kf DIV 2 + 2^524 and the table        *)
(* pointer.                                                                  *)

let P521_CB_INIT_C_TAC ctx =
  let cfg = ctx.p521_cb_cfg in
  let execth = cfg.p521_cb_exec in
  ENSURES_INIT_TAC "s0" THEN P521_CB_ABBREV_REGS_TAC "f_" THEN
  X86_STEPS_TAC execth (1--25) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
     lhand(concl th) = `read R12 s25`)) THEN
  IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[p521_hmb_even] THEN
    FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `p521_hmb_kf n`)) THEN
    REWRITE_TAC[P521_CB_EVEN_WORD] THEN
    REWRITE_TAC[WORD_AND_1_BITVAL; BIT_WORD_ZX; BIT_WORD_NOT; DIMINDEX_32;
                DIMINDEX_64; ARITH] THEN
    BOOL_CASES_TAC `bit 0 (f_0:int64)` THEN REWRITE_TAC[BITVAL_CLAUSES] THEN
    CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[EXP; MULT_CLAUSES] THEN
  MP_TAC(SPECL [`f_0:int64`; `f_1:int64`; `f_2:int64`; `f_3:int64`;
                `f_4:int64`; `f_5:int64`; `f_6:int64`; `f_7:int64`;
                `f_8:int64`] P521_CB_SHIFT1) THEN
  ASM_REWRITE_TAC[P521_HMB_KF_LT] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `p521_hmb_u n`)) THEN
  REWRITE_TAC[p521_hmb_u];;

let P521_CB_INIT_TAC ctx =
  let cfg = ctx.p521_cb_cfg in
  ENSURES_SEQUENCE_TAC `pc + 0x26` (p521_cb_init_a cfg) THEN CONJ_TAC THENL
   [P521_CB_INIT_A_TAC ctx; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x23b` (p521_cb_init_b cfg) THEN CONJ_TAC THENL
   [P521_CB_INIT_B_TAC ctx; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x2cf`
   (mk_abs(`s:x86state`,
     list_mk_conj(conjuncts(p521_cb_common cfg) @
                  [p521_cb_scalar cfg `0`]))) THEN
  CONJ_TAC THENL [P521_CB_INIT_C_TAC ctx; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The routine calls of the comb, each from the return of the previous call  *)
(* (or the end of the scalar preparation) to its own return: the digit of    *)
(* the block whose entry the routine selects, the arguments, the call.       *)
(* ------------------------------------------------------------------------- *)

(* The states at the returns. rnd is the round (14, or 14 - (j + 1) in loop  *)
(* iteration j), jj the exponent of the scalar word (0 in round 14, j + 1 in *)
(* iteration j); acc the accumulator scalar, sel the block of the selected   *)
(* entry (if any).                                                           *)

let p521_cb_mid cfg loop jj acc sel rnd =
  let tabrep =
    match sel with
      Some m -> [p521_cb_rep2 cfg (list_mk_comb(`p521_hmb_comb`,
                     [`u:num`; mk_small_numeral m; rnd]))]
    | None -> [] in
  mk_abs(`s:x86state`,
    list_mk_conj(conjuncts(p521_cb_common cfg) @
                 (if loop then [`read R13 s = word(14 - j)`] else []) @
                 [p521_cb_scalar cfg jj; p521_cb_rep cfg acc] @ tabrep));;

(* The first selection: the entry of block 4 in round 14 into the            *)
(* accumulator, which represents it as an affine point.                      *)

let p521_cb_sel1_state cfg =
  let fb = cfg.p521_cb_fb in
  mk_abs(`s:x86state`,
    list_mk_conj(conjuncts(p521_cb_common cfg) @
                 [p521_cb_scalar cfg `0`;
                  list_mk_comb(`represents2_p521`,
                   [`group_zpow p521_group G_521 (p521_hmb_comb u 4 14)`;
                    p521_cb_frame fb
                     `read (memory :> bytes(word_add stackpointer (word fb),
                                            8 * 9)) s,
                      read (memory :> bytes(word_add stackpointer
                                             (word(fb + 72)),8 * 9)) s`])]));;

let P521_CB_FINISH_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

let P521_CB_SEL1_TAC ctx =
  let cfg = ctx.p521_cb_cfg in
  let fb = cfg.p521_cb_fb in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (subst [`s0:x86state`,`s:x86state`]
    (p521_cb_scalar_rd fb)) THEN
  X86_STEPS_TAC cfg.p521_cb_exec (1--48) THEN
  P521_CB_DIGIT_FIX_TAC ctx 4 `0` THEN
  REWRITE_TAC[SUB_0] THEN RULE_ASSUM_TAC(REWRITE_RULE[SUB_0]) THEN
  P521_CB_IDX_BOUND_TAC 4 `14` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (p521_cb_window_th (p521_cb_table_num cfg) 4)) THEN
  ctx.p521_cb_selcall 49 THEN
  P521_CB_ABBREV_READS_TAC `s49:x86state` ["xu",fb; "yu",fb + 72] THEN
  P521_CB_SEL_REP_TAC ctx 4 `14` `s49:x86state` (`xu:num`,`yu:num`) THEN
  P521_CB_FINISH_TAC;;

(* The second selection: z = 1 makes the accumulator the Jacobian form of    *)
(* the first entry, then the entry of block 3 in round 14 is selected.      *)

let P521_CB_SEL2_TAC ctx =
  let cfg = ctx.p521_cb_cfg in
  let fb = cfg.p521_cb_fb in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (subst [`s0:x86state`,`s:x86state`]
    (p521_cb_scalar_rd fb)) THEN
  P521_CB_ABBREV_READS_TAC `s0:x86state` ["xa",fb; "ya",fb + 72] THEN
  X86_STEPS_TAC cfg.p521_cb_exec (1--58) THEN
  P521_CB_DIGIT_FIX_TAC ctx 3 `0` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUB_0]) THEN
  P521_CB_IDX_BOUND_TAC 3 `14` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (p521_cb_window_th (p521_cb_table_num cfg) 3)) THEN
  ctx.p521_cb_selcall 59 THEN
  P521_CB_ABBREV_READS_TAC `s59:x86state`
   (p521_cb_tab_names fb "u") THEN
  P521_CB_SEL_REP_TAC ctx 3 `14` `s59:x86state` (`xu:num`,`yu:num`) THEN
  SUBGOAL_THEN
   (p521_cb_frame fb
     `read (memory :> bytes(word_add stackpointer (word(fb + 144)),8 * 9))
           s59 = 1`)
  ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_REDUCE_CONV THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP P521_CB_FIRST_STEP o check (fun th ->
    can (term_match [] `represents2_p521 (group_zpow p521_group G_521
                         (p521_hmb_comb u 4 14)) (x,y)`) (concl th))) THEN
  DISCH_TAC THEN
  P521_CB_FINISH_TAC;;

(* A mixed addition of the entry of block madd in round rnd, selecting the   *)
(* entry of block msel (or nothing, then with k = 6 steps before the call),  *)
(* with k steps before the call; jj the exponent of the scalar word.         *)

let P521_CB_JM_TAC ctx msel madd rnd jj k =
  let cfg = ctx.p521_cb_cfg in
  let fb = cfg.p521_cb_fb in
  let tl = (`xa:num`,`ya:num`,`za:num`,`xt:num`,`yt:num`,
            `xb:num`,`yb:num`,`zb:num`) in
  let sk = mk_var("s"^string_of_int(k+2),`:x86state`) in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (subst [`s0:x86state`,`s:x86state`]
    (p521_cb_scalar_rd fb)) THEN
  P521_CB_ABBREV_READS_TAC `s0:x86state`
   (p521_cb_acc_names fb "a" @ p521_cb_tab_names fb "t") THEN
  X86_STEPS_TAC cfg.p521_cb_exec (1--(k+1)) THEN
  (match msel with
     Some m ->
       P521_CB_DIGIT_FIX_TAC ctx m jj THEN
       P521_CB_IDX_BOUND_TAC m rnd THEN
       FIRST_ASSUM(ASSUME_TAC o MATCH_MP
         (p521_cb_window_th (p521_cb_table_num cfg) m))
   | None ->
       FIRST_ASSUM(ASSUME_TAC o MATCH_MP
         (p521_cb_window_th (p521_cb_table_num cfg) 4))) THEN
  ctx.p521_cb_jmcall (k+2) THEN
  P521_CB_ABBREV_READS_TAC sk
   (p521_cb_acc_names fb "b" @
    (match msel with Some _ -> p521_cb_tab_names fb "u" | None -> [])) THEN
  (match msel with
     Some m -> P521_CB_SEL_REP_TAC ctx m rnd sk (`xu:num`,`yu:num`)
   | None -> ALL_TAC) THEN
  P521_CB_ADD_REP_TAC rnd madd tl THEN
  P521_CB_FINISH_TAC;;

(* The doubling, selecting the entry of block 4 in round rnd. *)

let P521_CB_JD_TAC ctx rnd jj =
  let cfg = ctx.p521_cb_cfg in
  let fb = cfg.p521_cb_fb in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (subst [`s0:x86state`,`s:x86state`]
    (p521_cb_scalar_rd fb)) THEN
  P521_CB_ABBREV_READS_TAC `s0:x86state` (p521_cb_acc_names fb "a") THEN
  X86_STEPS_TAC cfg.p521_cb_exec (1--50) THEN
  P521_CB_DIGIT_FIX_TAC ctx 4 jj THEN P521_CB_IDX_BOUND_TAC 4 rnd THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (p521_cb_window_th (p521_cb_table_num cfg) 4)) THEN
  ctx.p521_cb_jdcall 51 THEN
  P521_CB_ABBREV_READS_TAC `s51:x86state`
   (p521_cb_acc_names fb "b" @ p521_cb_tab_names fb "u") THEN
  P521_CB_SEL_REP_TAC ctx 4 rnd `s51:x86state` (`xu:num`,`yu:num`) THEN
  SUBGOAL_THEN
   `represents_p521
     (group_zpow p521_group G_521 (&2 * p521_hmb_acc u (14 - j) 0))
     (xb,yb,zb)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P521_CB_DOUBLE_STEP THEN
    EXISTS_TAC `(xa,ya,za):num#num#num` THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  P521_CB_FINISH_TAC;;

(* The doubling of the scalar word (27 steps, the add/adc at 2, 5, ..., 26). *)

let P521_CB_SHIFT_BOUND = prove
 (`!j u. j <= 14 /\ u < 2 EXP 524 + 2 EXP 519
         ==> 2 * (2 EXP j * u) < 2 EXP 576`,
  REPEAT STRIP_TAC THEN TRANS_TAC LET_TRANS `2 * (2 EXP 14 * u)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL; LE_MULT_RCANCEL; LE_EXP] THEN ASM_ARITH_TAC;
    UNDISCH_TAC `u < 2 EXP 524 + 2 EXP 519` THEN ARITH_TAC]);;

let P521_CB_SHIFT_MATH_TAC jj =
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   (mk_eq(mk_binop `( * ):num->num->num`
            (mk_binop `EXP` `2` (mk_binop `(+):num->num->num` jj `1`)) `u:num`,
          `2 * bignum_of_wordlist
                [h_0; h_1; h_2; h_3; h_4; h_5; h_6; h_7; h_8]`))
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`576`; `&0:real`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_POS];
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN
    MP_TAC(ISPEC `[sum_s2; sum_s5; sum_s8; sum_s11; sum_s14; sum_s17;
                   sum_s20; sum_s23; sum_s26]:int64 list`
      BIGNUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[REAL_POS];
    REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LT] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC P521_CB_SHIFT_BOUND THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    REAL_INTEGER_TAC;
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC];;

(* The end of round 14: the scalar word doubled, the counter set. *)

let P521_CB_SHIFT0_TAC ctx =
  let cfg = ctx.p521_cb_cfg in
  let fb = cfg.p521_cb_fb in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (subst [`s0:x86state`,`s:x86state`]
    (p521_cb_scalar_rd fb)) THEN
  P521_CB_ABBREV_READS_TAC `s0:x86state` (p521_cb_acc_names fb "a") THEN
  P521_CB_MAIN_ACCSTEPS_TAC cfg.p521_cb_exec [2;5;8;11;14;17;20;23;26]
   (1--28) THEN
  ENSURES_FINAL_STATE_TAC THEN REWRITE_TAC[SUB_0] THEN ASM_REWRITE_TAC[] THEN
  P521_CB_SHIFT_MATH_TAC `0`;;

(* The end of a loop iteration: the scalar word doubled, the counter and    *)
(* its zero flag.                                                            *)

let P521_CB_SHIFT_TAC ctx =
  let cfg = ctx.p521_cb_cfg in
  let fb = cfg.p521_cb_fb in
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "h_" (subst [`s0:x86state`,`s:x86state`]
    (p521_cb_scalar_rd fb)) THEN
  P521_CB_ABBREV_READS_TAC `s0:x86state` (p521_cb_acc_names fb "a") THEN
  P521_CB_MAIN_ACCSTEPS_TAC cfg.p521_cb_exec [2;5;8;11;14;17;20;23;26]
   (1--28) THEN
  SUBGOAL_THEN `word_sub (word (14 - j)) (word 1):int64 = word (14 - (j + 1))`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[ARITH_RULE `14 - (j + 1) = (14 - j) - 1`] THEN
    MATCH_MP_TAC WORD_SUB2 THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [P521_CB_SHIFT_MATH_TAC `j + 1`;
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `14 - (j + 1) < 2 EXP 64`
     (fun th -> SIMP_TAC[MOD_LT; th]) THENL
     [CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC; ASM_ARITH_TAC]];;

(* ------------------------------------------------------------------------- *)
(* After the loop: -G, the fix-up call, the select by the parity, the        *)
(* negation by the fold and the output.                                      *)
(* ------------------------------------------------------------------------- *)

let P521_CB_WORD_AND_ONES = prove
 (`!x:int64. word_and x (word 18446744073709551615) = x`,
  CONV_TAC WORD_BLAST);;

(* The final mathematics, the selected point having prefix sp (c or a): the  *)
(* y words of the output are those of the selected point XORed with the     *)
(* mask (y <> 0 and folded).                                                 *)

let P521_CB_TAIL_MATH_TAC sp =
  let yv = mk_var("y"^sp,`:num`) in
  let ywl = mk_list(map (fun k -> mk_var("y"^sp^"_"^string_of_int k,`:int64`))
                        (0--8),`:int64`) in
  REWRITE_TAC[bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `u:num`; `(xc,yc,zc):num#num#num`;
                `(xa,ya,za):num#num#num`] P521_CB_SELECT_KF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP P521_CB_FINAL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[PAIR_EQ] THEN
  REWRITE_TAC[WORD_AND_0; P521_CB_WORD_AND_ONES] THEN
  REWRITE_TAC[WORD_OR_EQ_0; GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC ywl BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL] THEN DISCH_THEN(fun th -> REWRITE_TAC[SYM th]) THEN
  ASM_CASES_TAC (mk_eq(yv,`0`)) THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC WORD_REDUCE_CONV THEN
  REWRITE_TAC[WORD_XOR_0; P521_CB_XOR_ONES; P521_CB_NEGY_WORDS] THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC P521_CB_NEGY_LT THEN
  FIRST_ASSUM(MP_TAC o check (fun th ->
    can (term_match [] `represents_p521 P (x,y,z)`) (concl th) &&
    free_in yv (concl th))) THEN
  SIMP_TAC[represents_p521; p_521] THEN ARITH_TAC;;

let P521_CB_EXIT_TAC ctx =
  let cfg = ctx.p521_cb_cfg in
  let fb = cfg.p521_cb_fb in
  let execth = cfg.p521_cb_exec in
  REWRITE_TAC[ARITH_RULE `14 - 14 = 0`] THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP cfg.p521_cb_table) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN DISCH_TAC THEN
  BIGNUM_LDIGITIZE_TAC "gx_"
   `read (memory :> bytes(word_add (word tables) (word 46080),8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gy_"
   `read (memory :> bytes(word_add (word tables) (word 46152),8 * 9)) s0` THEN
  P521_CB_ABBREV_READS_TAC `s0:x86state` (p521_cb_acc_names fb "a") THEN

  (*** Copy -G to the entry, then add it into the fix-up sum ***)

  X86_STEPS_TAC execth (1--44) THEN
  SUBGOAL_THEN (p521_cb_frame fb
   `read (memory :> bytes(word_add stackpointer (word(fb + 216)),8 * 9)) s44 =
    bignum_of_wordlist [gx_0; gx_1; gx_2; gx_3; gx_4; gx_5; gx_6; gx_7; gx_8] /\
    read (memory :> bytes(word_add stackpointer (word(fb + 288)),8 * 9)) s44 =
    bignum_of_wordlist [gy_0; gy_1; gy_2; gy_3; gy_4; gy_5; gy_6; gy_7; gy_8]`)
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP
    (p521_cb_window_th (p521_cb_table_num cfg) 4)) THEN
  ctx.p521_cb_jmcall 45 THEN
  P521_CB_ABBREV_READS_TAC `s45:x86state`
   (p521_cb_acc_names (fb + 360) "c") THEN
  SUBGOAL_THEN
   `represents_p521 (group_zpow p521_group G_521 (p521_hmb_acc u 0 0))
     (xa,ya,za)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (free_in `p521_hmb_acc u 0 0` o concl)) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `represents_p521
     (group_zpow p521_group G_521 (p521_hmb_acc u 0 0 + -- &1)) (xc,yc,zc)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC P521_CB_FIXUP_STEP THEN
    MAP_EVERY EXISTS_TAC
     [`(xa,ya,za):num#num#num`;
      `(bignum_of_wordlist
         [gx_0; gx_1; gx_2; gx_3; gx_4; gx_5; gx_6; gx_7; gx_8],
        bignum_of_wordlist
         [gy_0; gy_1; gy_2; gy_3; gy_4; gy_5; gy_6; gy_7; gy_8]):num#num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MAP_EVERY (fun (p,a) ->
    BIGNUM_LDIGITIZE_TAC p
     (subst [mk_small_numeral a,`a:num`]
       `read (memory :> bytes(word_add stackpointer (word a),8 * 9)) s45`))
   (p521_cb_acc_names fb "a_" @ p521_cb_acc_names (fb + 360) "c_") THEN

  (*** The select by the parity, the negation by the fold, the output ***)

  FIRST_X_ASSUM(MP_TAC o check (free_in `p521_hmb_even n` o concl)) THEN
  COND_CASES_TAC THEN DISCH_TAC THEN
  X86_STEPS_TAC execth (46--128) THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `p521_hmb_fold n` o concl)) THEN
  COND_CASES_TAC THEN DISCH_TAC THEN
  X86_STEPS_TAC execth (129--205) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    P521_CB_TAIL_MATH_TAC
     (if exists (fun (_,th) -> concl th = `p521_hmb_even n`) asl then "c"
      else "a"));;

(* ------------------------------------------------------------------------- *)
(* The correctness of the main code from pc + 0x11 to pc + 0x10f8.           *)
(* ------------------------------------------------------------------------- *)

(* The loop body: the doubling and the five mixed additions of round         *)
(* 14 - (j + 1), then the doubling of the scalar word and the counter.       *)

let p521_cb_body_ret = [0x82b; 0x8e5; 0x99f; 0xa59; 0xb13; 0xb31];;

let P521_CB_BODY_TAC ctx =
  let cfg = ctx.p521_cb_cfg in
  let rnd = `14 - (j + 1)` and jj = `j + 1` in
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ENSURES_SEQUENCE_TAC `pc + 0x82b`
   (p521_cb_mid cfg true jj `&2 * p521_hmb_acc u (14 - j) 0` (Some 4) rnd) THEN
  CONJ_TAC THENL [P521_CB_JD_TAC ctx rnd jj; ALL_TAC] THEN
  MAP_EVERY (fun c ->
    let m = 4 - c in
    let acc = list_mk_comb(`p521_hmb_acc`,[`u:num`; rnd; mk_small_numeral m]) in
    ENSURES_SEQUENCE_TAC
     (mk_binop `(+):num->num->num` `pc:num`
        (mk_small_numeral(el (c+1) p521_cb_body_ret)))
     (p521_cb_mid cfg true jj acc (if m > 0 then Some (m-1) else None) rnd) THEN
    CONJ_TAC THENL
     [P521_CB_JM_TAC ctx (if m > 0 then Some (m-1) else None) m rnd jj
        (if m > 0 then 49 else 6);
      ALL_TAC])
   (0--4) THEN
  P521_CB_SHIFT_TAC ctx;;

(* The back edge of the loop. *)

let P521_CB_BACKEDGE_TAC ctx =
  let cfg = ctx.p521_cb_cfg in
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN
  P521_CB_ABBREV_READS_TAC `s0:x86state`
   (p521_cb_acc_names cfg.p521_cb_fb "a") THEN
  X86_STEPS_TAC cfg.p521_cb_exec (1--1) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* Round 14, before the loop: the two selections and four mixed additions,   *)
(* then the doubling of the scalar word and the counter.                     *)

let P521_CB_ROUND14_TAC ctx =
  let cfg = ctx.p521_cb_cfg in
  ENSURES_SEQUENCE_TAC `pc + 0x378` (p521_cb_sel1_state cfg) THEN
  CONJ_TAC THENL [P521_CB_SEL1_TAC ctx; ALL_TAC] THEN
  ENSURES_SEQUENCE_TAC `pc + 0x478`
   (p521_cb_mid cfg false `0` `p521_hmb_acc u 14 4` (Some 3) `14`) THEN
  CONJ_TAC THENL [P521_CB_SEL2_TAC ctx; ALL_TAC] THEN
  MAP_EVERY (fun (m,r) ->
    ENSURES_SEQUENCE_TAC
     (mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral r))
     (p521_cb_mid cfg false `0`
       (list_mk_comb(`p521_hmb_acc`,[`u:num`; `14`; mk_small_numeral m]))
       (if m > 0 then Some (m-1) else None) `14`) THEN
    CONJ_TAC THENL
     [P521_CB_JM_TAC ctx (if m > 0 then Some (m-1) else None) m `14` `0`
        (if m > 0 then 49 else 6);
      ALL_TAC])
   [3,0x532; 2,0x5ec; 1,0x6a6; 0,0x6c4] THEN
  P521_CB_SHIFT0_TAC ctx;;

let P521_CB_OPEN_TAC cfg =
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `n:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; cfg.p521_cb_bytes_loaded] THEN
  BIGNUM_TERMRANGE_TAC `9` `n:num` THEN
  ABBREV_TAC `u = p521_hmb_u n` THEN
  SUBGOAL_THEN `2 EXP 524 <= u /\ u < 2 EXP 524 + 2 EXP 519`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[P521_HMB_U_BOUNDS]; ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP`;;

let P521_CB_DRIVER_TAC cfg =
  let jd,jm,sel,md = p521_cb_call_tacs cfg in
  let ctx = {p521_cb_cfg = cfg;
             p521_cb_digits = P521_CB_DIGIT_THMS cfg.p521_cb_tmc
                                cfg.p521_cb_exec 576 (0x532,157,45);
             p521_cb_winsel = P521_CB_WIN_SEL cfg.p521_cb_table;
             p521_cb_jdcall = jd; p521_cb_jmcall = jm;
             p521_cb_selcall = sel; p521_cb_modcall = md} in
  P521_CB_OPEN_TAC cfg THEN
  P521_CB_INIT_TAC ctx THEN
  ENSURES_SEQUENCE_TAC `pc + 0x776`
   (mk_abs(`s:x86state`,
      list_mk_conj(conjuncts(p521_cb_common cfg) @
                   [`read R13 s = word(14 - 0)`;
                    p521_cb_scalar cfg `0 + 1`;
                    p521_cb_rep cfg `p521_hmb_acc u (14 - 0) 0`]))) THEN
  CONJ_TAC THENL [P521_CB_ROUND14_TAC ctx; ALL_TAC] THEN
  ENSURES_WHILE_PUP_TAC `14` `pc + 0x776` `pc + 0xbe0`
   (p521_cb_main_pq cfg) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;
    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    P521_CB_BODY_TAC ctx; P521_CB_BACKEDGE_TAC ctx; P521_CB_EXIT_TAC ctx];;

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

let P521_CB_LOCAL_SAFE (tmc,noibtth,safeth,regs,stk) =
  X86_SIMD_SHARPEN_RULE noibtth
   (X86_PROMOTE_RETURN_STACK_TAC tmc safeth regs stk THEN
    DISCHARGE_SAFETY_PROPERTY_TAC);;

(* The variables allowed in the event traces passed to the callees.          *)

let p521_cb_safe_allowed =
  [`p3:int64`; `p1:int64`; `p2:int64`; `out:int64`; `win:int64`;
   `pc:num`; `stackpointer:int64`; `returnaddress:int64`];;

(* Simulate a call of the local routine at blob offset off at step n, with   *)
(* the callee safety theorem in the assumption assump_name.                  *)

let P521_CB_SAFE_CALL_TAC mc exec off subtmc args assump_name n =
  REMOVE_THEN assump_name (fun safety_th ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (mc,exec,off,subtmc,safety_th)
      ([`e:(uarch_event)list`] @ args @
       [mk_comb(mk_comb(`(+):num->num->num`,`pc:num`),mk_small_numeral off);
        `read RSP s`; `read (memory :> bytes64(read RSP s)) s`]) n
    THENL [EXISTS_E2_TAC(ref p521_cb_safe_allowed);
           LABEL_TAC assump_name safety_th]);;

(* Step from the current state until RIP = stop, simulating a call with the  *)
(* tactic paired with the callee entry address whenever RIP reaches it.      *)

let P521_CB_SAFE_RUN_TAC exec calls stop =
  let ripof (asl,w) =
    let th = snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl) in
    rand(concl th) in
  let rec loop (asl,w) =
    let r = ripof (asl,w) in
    if r = stop then ALL_TAC (asl,w) else
    let n = p521_cb_state_num (asl,w) in
    let tac = match List.filter (fun (r',_) -> r' = r) calls with
        (_,t)::_ -> t (n+1)
      | [] -> X86_STEPS_TAC exec [n+1] in
    (tac THEN loop) (asl,w) in
  loop;;

(* The whole proof for a routine of the blob (mc,exec) with a frame of the   *)
(* given size below the return address, calling the local multiplication     *)
(* and squaring, each given as (offset, trimmed code, safety theorem from    *)
(* P521_CB_LOCAL_SAFE). The f_events of the statement takes the entry stack  *)
(* pointer; it is expressed through f_ev_body of the frame bottom, which is  *)
(* the stack pointer variable after WORD_FORALL_OFFSET_TAC.                  *)

let P521_CB_SAFE_ROUTINE_TAC (mc,exec) (muloff,multmc,multh)
                             (sqroff,sqrtmc,sqrth) frame =
  let entry off =
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)) in
  let calls =
   [entry muloff,
    P521_CB_SAFE_CALL_TAC mc exec muloff multmc
      [`read RDI s`; `read RSI s`; `read RDX s`] "H_MUL_SAFE";
    entry sqroff,
    P521_CB_SAFE_CALL_TAC mc exec sqroff sqrtmc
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
  ENSURES_INIT_TAC "s0" THEN
  P521_CB_SAFE_RUN_TAC exec calls `returnaddress:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* The selection routine: no frame, no calls. *)

let P521_CB_SAFE_SELECT_TAC (mc,exec) =
  CONCRETIZE_F_EVENTS_TAC
   `\(out:int64) (win:int64) (pc:num) (stackpointer:int64)
     (returnaddress:int64).
      f_ev_sel out win pc stackpointer returnaddress :(uarch_event)list` THEN
  META_EXISTS_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[fst exec] THEN STRIP_TAC THEN
  REWRITE_TAC[SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  P521_CB_SAFE_RUN_TAC exec [] `returnaddress:int64` THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;

(* The statements, with the same frames as the correctness theorems.         *)

let p521_cb_jdouble_safe_goal mc off frame =
  let num n = mk_small_numeral n in
  p521_cb_pc0 (subst [mc,`mc:byte list`; num off,`off:num`;
                      num frame,`frame:num`; num (frame + 8),`frame8:num`]
 `exists f_events.
    forall e p3 p1 out win bf neg pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word frame),frame8))
         [(word pc,LENGTH (mc:byte list)); (p1,216); (out,144); (p3,216);
          (win,9216)] /\
     ALL (nonoverlapping (p3,216))
         [(word pc,LENGTH (mc:byte list)); (out,144); (win,9216)] /\
     ALL (nonoverlapping (out,144))
         [(word pc,LENGTH (mc:byte list)); (p1,216); (win,9216)]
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
                   [(p1,216); (out,144); (p3,216); (win,9216);
                    (word_sub stackpointer (word frame),frame8)]
                   [(p3,216); (out,144);
                    (word_sub stackpointer (word frame),frame)]))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(p3,216); memory :> bytes(out,144);
             memory :> bytes(word_sub stackpointer (word frame),frame)])`);;

let p521_cb_jmixadd_safe_goal mc off frame =
  let num n = mk_small_numeral n in
  p521_cb_pc0 (subst [mc,`mc:byte list`; num off,`off:num`;
                      num frame,`frame:num`; num (frame + 8),`frame8:num`]
 `exists f_events.
    forall e p3 p1 p2 win bf neg pc stackpointer returnaddress.
     ALL (nonoverlapping (word_sub stackpointer (word frame),frame8))
         [(word pc,LENGTH (mc:byte list)); (p1,216); (p2,144); (p3,216);
          (win,9216)] /\
     ALL (nonoverlapping (p3,216))
         [(word pc,LENGTH (mc:byte list)); (p2,144); (win,9216)] /\
     ALL (nonoverlapping (p2,144))
         [(word pc,LENGTH (mc:byte list)); (win,9216)]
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
                   [(p1,216); (p2,144); (p3,216); (win,9216);
                    (word_sub stackpointer (word frame),frame8)]
                   [(p3,216); (p2,144);
                    (word_sub stackpointer (word frame),frame)]))
          (MAYCHANGE [RSP] ,,
           MAYCHANGE [RIP; RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE
            [memory :> bytes(p3,216); memory :> bytes(p2,144);
             memory :> bytes(word_sub stackpointer (word frame),frame)])`);;

let p521_cb_select_safe_goal mc off =
  p521_cb_pc0 (subst [mc,`mc:byte list`; mk_small_numeral off,`off:num`]
 `exists f_events.
    forall e out win bf neg pc stackpointer returnaddress.
     ALL (nonoverlapping (out,144))
         [(word pc,LENGTH (mc:byte list)); (win,9216); (stackpointer,8)]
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
                   [(out,144); (win,9216); (stackpointer,8)]
                   [(out,144)]))
          (MAYCHANGE [RSP; RIP; RAX; RSI; R11] ,,
           MAYCHANGE [ZMM0; ZMM1; ZMM2; ZMM3; ZMM4; ZMM5; ZMM6; ZMM7;
                      ZMM8; ZMM9; ZMM10; ZMM11; ZMM12; ZMM13; ZMM14; ZMM15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(out,144)])`);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety of the main code, for a p521_cb_config    *)
(* and the safety theorems of the three routines. The calls are simulated   *)
(* by the callee safety theorems whenever RIP reaches a callee entry.       *)
(* ------------------------------------------------------------------------- *)

let p521_cb_safe_main_allowed_body =
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `i:num`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`];;

let p521_cb_safe_main_allowed =
  [`scalar:int64`; `res:int64`; `tables:num`; `pc:num`; `stackpointer:int64`;
   `f_ev_body:int64->int64->num->num->int64->num->(uarch_event)list`];;

(* A call in the main code at step n, with the callee safety theorem in the  *)
(* assumption th_name, the callee at offset off of the trimmed code (code    *)
(* subtmc), the arguments args after e and before pc + off.                  *)

let P521_CB_MAIN_SAFE_CALL_TAC (tmc',execth) (off,subtmc) args th_name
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

let P521_CB_MAIN_SAFE_RUN_TAC exec calls stop =
  let ripof (asl,w) =
    let th = snd(find (fun (_,th) ->
      can (term_match [] `read RIP s = a`) (concl th)) asl) in
    rand(concl th) in
  let rec loop (asl,w) =
    let r = ripof (asl,w) in
    if r = stop then ALL_TAC (asl,w) else
    let n = p521_cb_state_num (asl,w) in
    let tac = match List.filter (fun (r',_) -> r' = r) calls with
        (_,t)::_ -> t (n+1)
      | [] -> X86_STEPS_TAC exec [n+1] in
    (tac THEN loop) (asl,w) in
  loop;;

(* The RIP after the jne closing the loop, counted down in r13 from 14:      *)
(* back to the loop head unless i + 1 = 14.                                  *)

let P521_CB_LOOP_PC_TAC k =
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

let P521_CB_COUNTER_TAC =
  IMP_REWRITE_TAC[WORD_SUB2] THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN SIMPLE_ARITH_TAC; SIMPLE_ARITH_TAC];;

let p521_cb_safe_inv fb = p521_cb_frame fb
 `\i s. read RSP s = word_add stackpointer (word fb) /\
        read R12 s = word tables /\
        read R13 s = word(14 - i) /\
        read (memory :> bytes64 (word_add stackpointer (word(fb + 648)))) s =
        res`;;

let p521_cb_f_events =
 `\(scalar:int64) (res:int64) (tables:num) (pc:num) (stackpointer:int64).
    APPEND (f_ev_post scalar res tables pc stackpointer)
     (APPEND
       (ENUMERATEL 14 (\i. f_ev_body scalar res tables pc stackpointer i))
       (f_ev_pre scalar res tables pc stackpointer))
    :(uarch_event)list`;;

let P521_CB_MAIN_SAFE_TAC cfg jdth jmth selth modsafeth =
  let execth = cfg.p521_cb_exec in
  let tmc' = SPECL [`pc:num`; `tables:num`] cfg.p521_cb_tmc in
  let modoff,modtmc,_ = cfg.p521_cb_modn in
  let r = p521_cb_roff in
  let entry off =
    mk_comb(`word:num->int64`,
            mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off)) in
  let rcall off nm args allowed =
    entry(r + off),
    P521_CB_MAIN_SAFE_CALL_TAC (tmc',execth) (r,cfg.p521_cb_routines)
      args nm allowed in
  let calls allowed =
   [rcall 0 "H_JD_SAFE"
      [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`;
       `read R8 s`; `read R9 s`] allowed;
    rcall cfg.p521_cb_jmoff "H_JM_SAFE"
      [`read RDI s`; `read RSI s`; `read RDX s`; `read RCX s`;
       `read R8 s`; `read R9 s`] allowed;
    rcall cfg.p521_cb_seloff "H_SEL_SAFE"
      [`read RDX s`; `read RCX s`; `read R8 s`; `read R9 s`] allowed;
    entry modoff,
    P521_CB_MAIN_SAFE_CALL_TAC (tmc',execth) (modoff,modtmc)
      [`read RDI s`; `read RSI s`] "H_MOD_SAFE" allowed] in
  ASSUME_CALLEE_SAFETY_TAILED_TAC jdth "H_JD_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC jmth "H_JM_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC selth "H_SEL_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC modsafeth "H_MOD_SAFE" THEN
  CONCRETIZE_F_EVENTS_TAC p521_cb_f_events THEN
  REPEAT META_EXISTS_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; ALL; fst execth] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; cfg.p521_cb_bytes_loaded] THEN
  ENSURES_EXISTING_PRESERVED_TAC `RSP` THEN
  ENSURES_EVENTS_WHILE_UP2_TAC `14` `pc + 0x776` `pc + 0xbe6`
    (p521_cb_safe_inv cfg.p521_cb_fb) THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Before the loop ***)

    ENSURES_INIT_TAC "s0" THEN
    P521_CB_MAIN_SAFE_RUN_TAC execth (calls p521_cb_safe_main_allowed)
     (entry 0x2c8) THEN
    W(fun (asl,w) ->
      X86_STEPS_TAC execth [p521_cb_state_num (asl,w) + 1]) THEN
    FIRST_X_ASSUM(fun th ->
      if can (term_match [] `read R12 s = a`) (concl th)
      then MP_TAC th else NO_TAC) THEN
    IMP_REWRITE_TAC[RIP_REL_ADDR_FOLD] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    P521_CB_MAIN_SAFE_RUN_TAC execth (calls p521_cb_safe_main_allowed)
     (entry 0x776) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** The loop body: the routine calls, the scalar word, the jne ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    P521_CB_MAIN_SAFE_RUN_TAC execth (calls p521_cb_safe_main_allowed_body)
     (entry 0xbe0) THEN
    W(fun (asl,w) ->
      X86_STEPS_TAC execth [p521_cb_state_num (asl,w) + 1]) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [P521_CB_LOOP_PC_TAC `14` `i:num`; ALL_TAC] THEN
    CONJ_TAC THENL [P521_CB_COUNTER_TAC; ALL_TAC] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC;

    (*** After the loop ***)

    ENSURES_INIT_TAC "s0" THEN STRIP_EXISTS_ASSUM_TAC THEN
    P521_CB_MAIN_SAFE_RUN_TAC execth (calls p521_cb_safe_main_allowed)
     (entry 0x10f8) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCHARGE_SAFETY_PROPERTY_TAC];;

(* ------------------------------------------------------------------------- *)
(* The subroutine wrappers. The standard ABI subroutine theorems are first   *)
(* proved with the precise SIMD frame ZMM0, ..., ZMMk (k = 15), which the    *)
(* Windows wrappers need since they save only xmm6, ..., xmm15, and the     *)
(* usual theorems with MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI follow by  *)
(* frame weakening.                                                          *)
(* ------------------------------------------------------------------------- *)

let p521_cb_simd_frame k =
  let zmms =
    String.concat "; " (map (fun i -> "ZMM"^string_of_int i) (0--k)) in
  let fr = parse_term
   ("MAYCHANGE [RIP] ,,
     MAYCHANGE [RAX; RCX; RDX; RSI; RDI; R8; R9; R10; R11] ,,
     MAYCHANGE [" ^ zmms ^ "] ,,
     MAYCHANGE [CF; PF; AF; ZF; SF; OF] ,, MAYCHANGE [events]") in
  subst [fr,`MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI`];;

let P521_CB_FRAME_WEAKEN_TAC th =
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC_ALL o MATCH_MP th) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_FRAME_SUBSUMED) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  SUBSUMED_MAYCHANGE_TAC;;

let P521_CB_FRAME_WEAKEN_SAFE_TAC th =
  MP_TAC th THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  MATCH_MP_TAC(TAUT `(q ==> r) ==> (p ==> q) ==> (p ==> r)`) THEN
  MATCH_MP_TAC(ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_FRAME_SUBSUMED) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  SUBSUMED_MAYCHANGE_TAC;;

(* The Windows entry saves rdi, rsi and xmm6, ..., xmmk, moves the two       *)
(* arguments, calls the standard entry at offset off (step n1) and restores  *)
(* them (up to step n2).                                                     *)

let P521_CB_WINDOWS_PRESERVE_TAC k =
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

let P521_CB_WINDOWS_EPILOG_TAC k n =
  let sv = mk_var("s"^string_of_int n,`:x86state`) in
  MAP_EVERY (fun i ->
    ABBREV_TAC(mk_eq(mk_var("ymm"^string_of_int i^"_epilog",`:int256`),
      list_mk_comb(`read:(x86state,int256)component->x86state->int256`,
                   [mk_const("YMM"^string_of_int i,[]); sv])))) (6--k);;

let P521_CB_WINDOWS_TAIL_TAC wexec k (n1,n2) =
  P521_CB_WINDOWS_EPILOG_TAC k n1 THEN
  X86_STEPS_TAC wexec ((n1+1)--n2) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_ZMM_QUARTER]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAYCHANGE_YMM_SSE_QUARTER]) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC;;

let P521_CB_WINDOWS_CORRECT_TAC (wtmc,wexec) (tmc,execth,th) bldth frame
                                (k,off,n1,n2) =
  let pcoff = mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral off) in
  REWRITE_TAC[bldth; fst wexec] THEN
  REPLICATE_TAC 5 GEN_TAC THEN WORD_FORALL_OFFSET_TAC frame THEN
  REWRITE_TAC[ALL; WINDOWS_C_ARGUMENTS; SOME_FLAGS;
              WINDOWS_MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  P521_CB_WINDOWS_PRESERVE_TAC k THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  X86_SUBROUTINE_SIM_TAC (wtmc,wexec,off,tmc,REWRITE_RULE[bldth] th)
    [`read RDI s`; `read RSI s`;
     `read (memory :> bytes (read RSI s,8 * 9)) s`; `tables:num`;
     pcoff; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] n1 THEN
  P521_CB_WINDOWS_TAIL_TAC wexec k (n1,n2) THEN CONV_TAC WORD_BLAST;;

let P521_CB_WINDOWS_SAFE_TAC (wtmc,wexec) (tmc,execth,th) bldth frame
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
  P521_CB_WINDOWS_PRESERVE_TAC k THEN
  X86_STEPS_TAC wexec (1--(n1-1)) THEN
  REMOVE_THEN "H_CALLEE" (fun subth ->
    X86_SUBROUTINE_SIM_TAC ~is_safety_thm:true
      (wtmc,wexec,off,tmc,subth)
      [`e:(uarch_event)list`; `read RDI s`; `read RSI s`; `tables:num`;
       pcoff; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
      n1) THENL
   [EXISTS_E2_TAC(ref [`tables:num`; `pc:num`; `stackpointer:int64`]);
    ALL_TAC] THEN
  P521_CB_WINDOWS_TAIL_TAC wexec k (n1,n2) THEN TRY(CONV_TAC WORD_BLAST) THEN
  DISCHARGE_SAFETY_PROPERTY_TAC;;
