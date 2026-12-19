(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Double scalar multiplication for NIST P-521 in plain Jacobian             *)
(* coordinates, not constant-time: given a point P and scalars n and m,      *)
(* compute n * P + m * G for the standard generator G, using width-5 wNAF    *)
(* for n with a table of odd multiples of P built at runtime and width-7     *)
(* wNAF for m with a static table of G, after reducing both scalars modulo   *)
(* n_521. The point operations are local copies of the library p521_jdouble, *)
(* p521_jadd and p521_jmixadd, and the runtime table is made affine by a     *)
(* batch inversion, so that all additions in the main loop are mixed         *)
(* additions. Most of the mathematics is shared with the other P-521 double  *)
(* scalar multiplications, in common/p521_scalarmuldouble.ml.                *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;
needs "common/ecencoding.ml";;
needs "EC/jacobian.ml";;
needs "EC/nistp521.ml";;
needs "Library/isum.ml";;

prioritize_int();;
prioritize_real();;
prioritize_num();;

needs "arm/proofs/p521_jdouble.ml";;
needs "arm/proofs/p521_jadd.ml";;
needs "arm/proofs/p521_jmixadd.ml";;
needs "arm/proofs/bignum_inv_p521.ml";;
needs "arm/proofs/bignum_mod_n521_9.ml";;
needs "common/p521_scalarmuldouble.ml";;

(* ------------------------------------------------------------------------- *)
(* The strong form of the mixed addition (the library p521_jmixadd): also    *)
(* when P1 = P2 the z coordinate of the output is 0. The simulation is that  *)
(* of P521_JMIXADD_CORRECT; the extra case is as in the x86 version.         *)
(* ------------------------------------------------------------------------- *)

(*** If a Jacobian triple and an affine pair represent the same point, ***)
(*** then z1 <> 0 and x1 == x2 * z1^2                                  ***)

let P521_DMUL_MIXSTRONG_SAMELEMMA = prove
 (`!P x1 y1 z1 x2 y2.
        represents_p521 P (x1,y1,z1) /\
        represents2_p521 P (x2,y2)
        ==> ~(z1 = 0) /\
            (&x1:int == &x2 * &z1 pow 2) (mod &p_521)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[represents_p521; represents2_p521; tripled; paired;
              modular_decode] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o last o CONJUNCTS) (SUBST1_TAC o SYM o last o CONJUNCTS)) THEN
  REWRITE_TAC[GSYM weierstrass_of_affine_p521] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) WEIERSTRASS_OF_JACOBIAN_EQ o
    lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FIELD_INTEGER_MOD_RING; PRIME_P521] THEN
    REWRITE_TAC[jacobian_point; IN_INTEGER_MOD_RING_CARRIER] THEN
    REWRITE_TAC[INT_REM_POS_EQ; INT_LT_REM_EQ] THEN
    REWRITE_TAC[p_521] THEN CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `&1 rem &p_521 = &1` ASSUME_TAC THENL
   [REWRITE_TAC[p_521] THEN CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[jacobian_eq; INTEGER_MOD_RING_CLAUSES; INT_POW_ONE;
                  INT_MUL_RID; INT_REM_REM; INT_OF_NUM_EQ; ARITH_EQ] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[INT_REM_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  REWRITE_TAC[MULT_CLAUSES; INT_REM_ZERO]);;

(*** The chain of field operations computing resz, as the equations    ***)
(*** that the simulation leaves for the results zp2 = sqr(z1),         ***)
(*** x2a = mul(zp2,x2), xd = x2a - x1 and resz = mul(xd,z1).           ***)

let P521_DMUL_MIXSTRONG_RESZLEMMA = prove
 (`!x1 x2 z1 zp2 x2a xd resz.
        (&x1:int == &x2 * &z1 pow 2) (mod &p_521) /\
        &zp2 = &(z1 EXP 2) rem &p_521 /\
        &x2a = &(zp2 * x2) rem &p_521 /\
        &xd = (&x2a - &x1) rem &p_521 /\
        &resz = &(xd * z1) rem &p_521
        ==> (&resz:int == &0) (mod &p_521)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
   (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REWRITE_TAC[INT_CONG_LREM] THEN INTEGER_TAC);;

(* At the final state: the case P1 = P2. The output z coordinate is the mux  *)
(* of the z1 = 0 test, which selects resz = mul(xd,z1) since z1 <> 0; when   *)
(* P1 = P2, xd == 0 and so resz == 0 (mod p_521), and resz < p_521.          *)

let P521_DMUL_MIXSTRONG_SAMEPOINT_TAC =
  REPEAT(FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP unilemma0)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  DISCH_THEN(fun th ->
    STRIP_ASSUME_TAC(MATCH_MP P521_DMUL_MIXSTRONG_SAMELEMMA th) THEN
    MP_TAC th) THEN
  REWRITE_TAC[represents_p521; represents2_p521; tripled; paired] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  REPEAT(ANTS_TAC THENL
   [REWRITE_TAC[p_521] THEN RULE_ASSUM_TAC(REWRITE_RULE[p_521]) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM BOUNDER_TAC[];
    (DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma0) ORELSE
     DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP unilemma1) ORELSE
     STRIP_TAC)]) THEN
  REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; WORD_OR_EQ_0] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC `[z1_0:int64;z1_1;z1_2;z1_3;z1_4;z1_5;z1_6;z1_7;z1_8]`
   BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&p_521:int` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[INT_SUB_RZERO; INT_ABS_NUM; INT_OF_NUM_LT] THEN
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC P521_DMUL_MIXSTRONG_RESZLEMMA THEN
    MAP_EVERY EXISTS_TAC [`x1:num`; `x2:num`; `z1:num`; `zp2:num`;
                          `x2a:num`; `xd:num`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

(* The case ~(P1 = P2) at the final state: the end of P521_JMIXADD_CORRECT. *)

let P521_DMUL_MIXSTRONG_ADD_TAC =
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
  REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; INT_OF_NUM_EQ; WORD_OR_EQ_0] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  MP_TAC(SPEC `[z1_0:int64;z1_1;z1_2;z1_3;z1_4;z1_5;z1_6;z1_7;z1_8]`
    BIGNUM_OF_WORDLIST_EQ_0) THEN
  ASM_REWRITE_TAC[ALL; GSYM INT_OF_NUM_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[COND_SWAP] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[bignum_of_wordlist] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    CONJ_TAC THENL [REWRITE_TAC[p_521] THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[weierstrass_of_affine_p521] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_REM; INT_OF_NUM_CLAUSES] THEN
    EXPAND_TAC "P1" THEN REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
    ASM_REWRITE_TAC[GSYM INT_OF_NUM_CLAUSES] THEN
    REWRITE_TAC[INT_MUL_RZERO; INT_REM_ZERO] THEN
    REWRITE_TAC[weierstrass_of_jacobian; INTEGER_MOD_RING_CLAUSES] THEN
    REWRITE_TAC[P521_GROUP; weierstrass_add];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(&z1 rem &p_521 = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[INT_OF_NUM_REM; MOD_LT]; ALL_TAC] THEN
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

let P521_JMIXADD_STRONG_CORRECT = time prove
 (`!p3 p1 t1 p2 t2 pc stackpointer.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (stackpointer,512))
            [(word pc,0x1368); (p1,216); (p2,144); (p3,216)] /\
        nonoverlapping (p3,216) (word pc,0x1368)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) p521_jmixadd_mc /\
                  read PC s = word(pc + 0x1c) /\
                  read SP s = stackpointer /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  bignum_triple_from_memory (p1,9) s = t1 /\
                  bignum_pair_from_memory (p2,9) s = t2)
             (\s. read PC s = word (pc + 0x284) /\
                  !P1 P2. represents_p521 P1 t1 /\
                          represents2_p521 P2 t2
                          ==> (~(P1 = P2)
                               ==> represents_p521
                                    (group_mul p521_group P1 P2)
                                    (bignum_triple_from_memory(p3,9) s)) /\
                              (P1 = P2
                               ==> bignum_from_memory
                                     (word_add p3 (word 144),9) s = 0))
          (MAYCHANGE [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10;
                      X11; X12; X13; X14; X15; X16; X17; X19; X20;
                      X21; X22; X23; X24; X25; X26; X27; X28; X30] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bytes(p3,216);
                      memory :> bytes(stackpointer,512)])`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`p3:int64`; `p1:int64`; `x1:num`; `y1:num`; `z1:num`; `p2:int64`;
    `x2:num`; `y2:num`; `pc:num`; `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; PAIR_EQ;
              bignum_pair_from_memory; bignum_triple_from_memory] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN

  LOCAL_SQR_P521_TAC 3 ["zp2";"z_1"] THEN
  LOCAL_MUL_P521_TAC 0 ["y2a";"z_1";"y_2"] THEN
  LOCAL_MUL_P521_TAC 0 ["x2a";"zp2";"x_2"] THEN
  LOCAL_MUL_P521_TAC 0 ["y2a";"zp2";"y2a"] THEN
  LOCAL_SUB_P521_TAC 0 ["xd";"x2a";"x_1"] THEN
  LOCAL_SUB_P521_TAC 0 ["yd";"y2a";"y_1"] THEN
  LOCAL_SQR_P521_TAC 0 ["zz";"xd"] THEN
  LOCAL_SQR_P521_TAC 0 ["ww";"yd"] THEN
  LOCAL_MUL_P521_TAC 0 ["zzx1";"zz";"x_1"] THEN
  LOCAL_MUL_P521_TAC 0 ["zzx2";"zz";"x2a"] THEN
  LOCAL_SUB_P521_TAC 0 ["resx";"ww";"zzx1"] THEN
  LOCAL_SUB_P521_TAC 0 ["t1";"zzx2";"zzx1"] THEN
  LOCAL_MUL_P521_TAC 0 ["resz";"xd";"z_1"] THEN
  LOCAL_SUB_P521_TAC 0 ["resx";"resx";"zzx2"] THEN
  LOCAL_SUB_P521_TAC 0 ["t2";"zzx1";"resx"] THEN
  LOCAL_MUL_P521_TAC 0 ["t1";"t1";"y_1"] THEN
  LOCAL_MUL_P521_TAC 0 ["t2";"yd";"t2"] THEN
  LOCAL_SUB_P521_TAC 0 ["resy";"t2";"t1"] THEN

  BIGNUM_LDIGITIZE_TAC "z1_"
   `read (memory :> bytes (word_add p1 (word 144),8 * 9)) s90` THEN
  BIGNUM_LDIGITIZE_TAC "x2_"
   `read (memory :> bytes (p2,8 * 9)) s90` THEN
  BIGNUM_LDIGITIZE_TAC "y2_"
   `read (memory :> bytes (word_add p2 (word 72),8 * 9)) s90` THEN
  BIGNUM_LDIGITIZE_TAC "resx_"
   `read (memory :> bytes (stackpointer,8 * 9)) s90` THEN
  BIGNUM_LDIGITIZE_TAC "resy_"
   `read (memory :> bytes (word_add stackpointer (word 288),8 * 9)) s90` THEN
  BIGNUM_LDIGITIZE_TAC "resz_"
   `read (memory :> bytes (word_add stackpointer (word 360),8 * 9)) s90` THEN

  ARM_STEPS_TAC P521_JMIXADD_EXEC (91--172) THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s172" THEN
  DISCARD_MATCHING_ASSUMPTIONS [`nonoverlapping_modulo a b c`] THEN

  MAP_EVERY X_GEN_TAC [`P1:(int#int)option`; `P2:(int#int)option`] THEN
  REWRITE_TAC[TAUT
    `(a /\ b ==> (~q ==> r) /\ (q ==> s)) <=>
     (a /\ b /\ ~q ==> r) /\ (q ==> a /\ b ==> s)`] THEN
  CONJ_TAC THENL
   [P521_DMUL_MIXSTRONG_ADD_TAC; P521_DMUL_MIXSTRONG_SAMEPOINT_TAC]);;

let P521_JMIXADD_STRONG_SUBROUTINE_LEMMA = time prove
 (`!p3 p1 t1 p2 t2 pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        ALL (nonoverlapping (word_sub stackpointer (word 608),608))
            [(word pc,0x1368); (p1,216); (p2,144); (p3,216)] /\
        nonoverlapping (p3,216) (word pc,0x1368)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) p521_jmixadd_mc /\
                  read PC s = word pc /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [p3; p1; p2] s /\
                  bignum_triple_from_memory (p1,9) s = t1 /\
                  bignum_pair_from_memory (p2,9) s = t2)
             (\s. read PC s = returnaddress /\
                  !P1 P2. represents_p521 P1 t1 /\
                          represents2_p521 P2 t2
                          ==> (~(P1 = P2)
                               ==> represents_p521
                                    (group_mul p521_group P1 P2)
                                    (bignum_triple_from_memory(p3,9) s)) /\
                              (P1 = P2
                               ==> bignum_from_memory
                                     (word_add p3 (word 144),9) s = 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(p3,216);
                      memory :> bytes(word_sub stackpointer (word 608),608)])`,
  ARM_ADD_RETURN_STACK_TAC P521_JMIXADD_EXEC
   P521_JMIXADD_STRONG_CORRECT
    `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]`
   608);;

(* ------------------------------------------------------------------------- *)
(* Code.                                                                     *)
(* ------------------------------------------------------------------------- *)

(**** print_literal_relocs_from_elf
        "arm/p521/p521_jscalarmuldouble_VARIABLE_TIME.o";;
 ****)

let p521_jscalarmuldouble_VARIABLE_TIME_mc,
    p521_jscalarmuldouble_VARIABLE_TIME_const_data_list =
  define_assert_relocs_from_elf ~map_symbol_name:(function
      | "WHOLE_READONLY" | "ltmp1" (* MacOS *)
      | "p521_jscalarmuldouble_VARIABLE_TIME_table"
      | "_p521_jscalarmuldouble_VARIABLE_TIME_table"
        -> "p521_jscalarmuldouble_VARIABLE_TIME_table_data"
      | s -> failwith ("unknown symbol: " ^ s))
    "p521_jscalarmuldouble_VARIABLE_TIME_mc"
    "arm/p521/p521_jscalarmuldouble_VARIABLE_TIME.o"
(fun w BL ADR ADRP ADD_rri64 -> [
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf7bf7;         (* arm_STP X23 X30 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd13f03ff;         (* arm_SUB SP SP (rvalue (word 4032)) *)
  w 0xaa0003f5;         (* arm_MOV X21 X0 *)
  w 0xaa0203f6;         (* arm_MOV X22 X2 *)
  w 0xaa0303f7;         (* arm_MOV X23 X3 *)
  ADRP (mk_var("p521_jscalarmuldouble_VARIABLE_TIME_table_data",`:num`),0,28,19);
  ADD_rri64 (mk_var("p521_jscalarmuldouble_VARIABLE_TIME_table_data",`:num`),0,19,19);
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x9400023e;         (* arm_BL (word 2296) *)
  w 0x910123e0;         (* arm_ADD X0 SP (rvalue (word 72)) *)
  w 0xaa1703e1;         (* arm_MOV X1 X23 *)
  w 0x9400023b;         (* arm_BL (word 2284) *)
  w 0xa94916c4;         (* arm_LDP X4 X5 X22 (Immediate_Offset (iword (&144))) *)
  w 0xa94a1ec6;         (* arm_LDP X6 X7 X22 (Immediate_Offset (iword (&160))) *)
  w 0xa94b26c8;         (* arm_LDP X8 X9 X22 (Immediate_Offset (iword (&176))) *)
  w 0xa94c2eca;         (* arm_LDP X10 X11 X22 (Immediate_Offset (iword (&192))) *)
  w 0xf9406acc;         (* arm_LDR X12 X22 (Immediate_Offset (word 208)) *)
  w 0xaa05008d;         (* arm_ORR X13 X4 X5 *)
  w 0xaa0700ce;         (* arm_ORR X14 X6 X7 *)
  w 0xaa09010f;         (* arm_ORR X15 X8 X9 *)
  w 0xaa0b0150;         (* arm_ORR X16 X10 X11 *)
  w 0xaa0e01ad;         (* arm_ORR X13 X13 X14 *)
  w 0xaa1001ef;         (* arm_ORR X15 X15 X16 *)
  w 0xaa0f01ad;         (* arm_ORR X13 X13 X15 *)
  w 0xaa0c01ad;         (* arm_ORR X13 X13 X12 *)
  w 0xeb1f01bf;         (* arm_CMP X13 XZR *)
  w 0xa9403bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&0))) *)
  w 0x9a9f11ad;         (* arm_CSEL X13 X13 XZR Condition_NE *)
  w 0x9a9f11ce;         (* arm_CSEL X14 X14 XZR Condition_NE *)
  w 0xa9003bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9413bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&16))) *)
  w 0x9a9f11ad;         (* arm_CSEL X13 X13 XZR Condition_NE *)
  w 0x9a9f11ce;         (* arm_CSEL X14 X14 XZR Condition_NE *)
  w 0xa9013bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9423bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0x9a9f11ad;         (* arm_CSEL X13 X13 XZR Condition_NE *)
  w 0x9a9f11ce;         (* arm_CSEL X14 X14 XZR Condition_NE *)
  w 0xa9023bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9433bed;         (* arm_LDP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0x9a9f11ad;         (* arm_CSEL X13 X13 XZR Condition_NE *)
  w 0x9a9f11ce;         (* arm_CSEL X14 X14 XZR Condition_NE *)
  w 0xa9033bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0xf94023ed;         (* arm_LDR X13 SP (Immediate_Offset (word 64)) *)
  w 0x9a9f11ad;         (* arm_CSEL X13 X13 XZR Condition_NE *)
  w 0xf90023ed;         (* arm_STR X13 SP (Immediate_Offset (word 64)) *)
  w 0x911d43ef;         (* arm_ADD X15 SP (rvalue (word 1872)) *)
  w 0xa9403acd;         (* arm_LDP X13 X14 X22 (Immediate_Offset (iword (&0))) *)
  w 0xa9404670;         (* arm_LDP X16 X17 X19 (Immediate_Offset (iword (&0))) *)
  w 0x9a9011ad;         (* arm_CSEL X13 X13 X16 Condition_NE *)
  w 0x9a9111ce;         (* arm_CSEL X14 X14 X17 Condition_NE *)
  w 0xa90039ed;         (* arm_STP X13 X14 X15 (Immediate_Offset (iword (&0))) *)
  w 0xa9413acd;         (* arm_LDP X13 X14 X22 (Immediate_Offset (iword (&16))) *)
  w 0xa9414670;         (* arm_LDP X16 X17 X19 (Immediate_Offset (iword (&16))) *)
  w 0x9a9011ad;         (* arm_CSEL X13 X13 X16 Condition_NE *)
  w 0x9a9111ce;         (* arm_CSEL X14 X14 X17 Condition_NE *)
  w 0xa90139ed;         (* arm_STP X13 X14 X15 (Immediate_Offset (iword (&16))) *)
  w 0xa9423acd;         (* arm_LDP X13 X14 X22 (Immediate_Offset (iword (&32))) *)
  w 0xa9424670;         (* arm_LDP X16 X17 X19 (Immediate_Offset (iword (&32))) *)
  w 0x9a9011ad;         (* arm_CSEL X13 X13 X16 Condition_NE *)
  w 0x9a9111ce;         (* arm_CSEL X14 X14 X17 Condition_NE *)
  w 0xa90239ed;         (* arm_STP X13 X14 X15 (Immediate_Offset (iword (&32))) *)
  w 0xa9433acd;         (* arm_LDP X13 X14 X22 (Immediate_Offset (iword (&48))) *)
  w 0xa9434670;         (* arm_LDP X16 X17 X19 (Immediate_Offset (iword (&48))) *)
  w 0x9a9011ad;         (* arm_CSEL X13 X13 X16 Condition_NE *)
  w 0x9a9111ce;         (* arm_CSEL X14 X14 X17 Condition_NE *)
  w 0xa90339ed;         (* arm_STP X13 X14 X15 (Immediate_Offset (iword (&48))) *)
  w 0xa9443acd;         (* arm_LDP X13 X14 X22 (Immediate_Offset (iword (&64))) *)
  w 0xa9444670;         (* arm_LDP X16 X17 X19 (Immediate_Offset (iword (&64))) *)
  w 0x9a9011ad;         (* arm_CSEL X13 X13 X16 Condition_NE *)
  w 0x9a9111ce;         (* arm_CSEL X14 X14 X17 Condition_NE *)
  w 0xa90439ed;         (* arm_STP X13 X14 X15 (Immediate_Offset (iword (&64))) *)
  w 0xa9453acd;         (* arm_LDP X13 X14 X22 (Immediate_Offset (iword (&80))) *)
  w 0xa9454670;         (* arm_LDP X16 X17 X19 (Immediate_Offset (iword (&80))) *)
  w 0x9a9011ad;         (* arm_CSEL X13 X13 X16 Condition_NE *)
  w 0x9a9111ce;         (* arm_CSEL X14 X14 X17 Condition_NE *)
  w 0xa90539ed;         (* arm_STP X13 X14 X15 (Immediate_Offset (iword (&80))) *)
  w 0xa9463acd;         (* arm_LDP X13 X14 X22 (Immediate_Offset (iword (&96))) *)
  w 0xa9464670;         (* arm_LDP X16 X17 X19 (Immediate_Offset (iword (&96))) *)
  w 0x9a9011ad;         (* arm_CSEL X13 X13 X16 Condition_NE *)
  w 0x9a9111ce;         (* arm_CSEL X14 X14 X17 Condition_NE *)
  w 0xa90639ed;         (* arm_STP X13 X14 X15 (Immediate_Offset (iword (&96))) *)
  w 0xa9473acd;         (* arm_LDP X13 X14 X22 (Immediate_Offset (iword (&112))) *)
  w 0xa9474670;         (* arm_LDP X16 X17 X19 (Immediate_Offset (iword (&112))) *)
  w 0x9a9011ad;         (* arm_CSEL X13 X13 X16 Condition_NE *)
  w 0x9a9111ce;         (* arm_CSEL X14 X14 X17 Condition_NE *)
  w 0xa90739ed;         (* arm_STP X13 X14 X15 (Immediate_Offset (iword (&112))) *)
  w 0xa9483acd;         (* arm_LDP X13 X14 X22 (Immediate_Offset (iword (&128))) *)
  w 0xa9484670;         (* arm_LDP X16 X17 X19 (Immediate_Offset (iword (&128))) *)
  w 0x9a9011ad;         (* arm_CSEL X13 X13 X16 Condition_NE *)
  w 0x9a9111ce;         (* arm_CSEL X14 X14 X17 Condition_NE *)
  w 0xa90839ed;         (* arm_STP X13 X14 X15 (Immediate_Offset (iword (&128))) *)
  w 0xd2800030;         (* arm_MOV X16 (rvalue (word 1)) *)
  w 0x9a901084;         (* arm_CSEL X4 X4 X16 Condition_NE *)
  w 0x9a9f10a5;         (* arm_CSEL X5 X5 XZR Condition_NE *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x9a9f10e7;         (* arm_CSEL X7 X7 XZR Condition_NE *)
  w 0x9a9f1108;         (* arm_CSEL X8 X8 XZR Condition_NE *)
  w 0x9a9f1129;         (* arm_CSEL X9 X9 XZR Condition_NE *)
  w 0x9a9f114a;         (* arm_CSEL X10 X10 XZR Condition_NE *)
  w 0x9a9f116b;         (* arm_CSEL X11 X11 XZR Condition_NE *)
  w 0x9a9f118c;         (* arm_CSEL X12 X12 XZR Condition_NE *)
  w 0xa90915e4;         (* arm_STP X4 X5 X15 (Immediate_Offset (iword (&144))) *)
  w 0xa90a1de6;         (* arm_STP X6 X7 X15 (Immediate_Offset (iword (&160))) *)
  w 0xa90b25e8;         (* arm_STP X8 X9 X15 (Immediate_Offset (iword (&176))) *)
  w 0xa90c2dea;         (* arm_STP X10 X11 X15 (Immediate_Offset (iword (&192))) *)
  w 0xf90069ec;         (* arm_STR X12 X15 (Immediate_Offset (word 208)) *)
  w 0x910363e0;         (* arm_ADD X0 SP (rvalue (word 216)) *)
  w 0x911d43e1;         (* arm_ADD X1 SP (rvalue (word 1872)) *)
  w 0x94000220;         (* arm_BL (word 2176) *)
  w 0x9120a3e0;         (* arm_ADD X0 SP (rvalue (word 2088)) *)
  w 0x911d43e1;         (* arm_ADD X1 SP (rvalue (word 1872)) *)
  w 0x910363e2;         (* arm_ADD X2 SP (rvalue (word 216)) *)
  w 0x940008a7;         (* arm_BL (word 8860) *)
  w 0x912403e0;         (* arm_ADD X0 SP (rvalue (word 2304)) *)
  w 0x9120a3e1;         (* arm_ADD X1 SP (rvalue (word 2088)) *)
  w 0x910363e2;         (* arm_ADD X2 SP (rvalue (word 216)) *)
  w 0x940008a3;         (* arm_BL (word 8844) *)
  w 0x912763e0;         (* arm_ADD X0 SP (rvalue (word 2520)) *)
  w 0x912403e1;         (* arm_ADD X1 SP (rvalue (word 2304)) *)
  w 0x910363e2;         (* arm_ADD X2 SP (rvalue (word 216)) *)
  w 0x9400089f;         (* arm_BL (word 8828) *)
  w 0x912ac3e0;         (* arm_ADD X0 SP (rvalue (word 2736)) *)
  w 0x912763e1;         (* arm_ADD X1 SP (rvalue (word 2520)) *)
  w 0x910363e2;         (* arm_ADD X2 SP (rvalue (word 216)) *)
  w 0x9400089b;         (* arm_BL (word 8812) *)
  w 0x912e23e0;         (* arm_ADD X0 SP (rvalue (word 2952)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x910363e2;         (* arm_ADD X2 SP (rvalue (word 216)) *)
  w 0x94000897;         (* arm_BL (word 8796) *)
  w 0x913183e0;         (* arm_ADD X0 SP (rvalue (word 3168)) *)
  w 0x912e23e1;         (* arm_ADD X1 SP (rvalue (word 2952)) *)
  w 0x910363e2;         (* arm_ADD X2 SP (rvalue (word 216)) *)
  w 0x94000893;         (* arm_BL (word 8780) *)
  w 0x9134e3e0;         (* arm_ADD X0 SP (rvalue (word 3384)) *)
  w 0x913183e1;         (* arm_ADD X1 SP (rvalue (word 3168)) *)
  w 0x910363e2;         (* arm_ADD X2 SP (rvalue (word 216)) *)
  w 0x9400088f;         (* arm_BL (word 8764) *)
  w 0x913843e0;         (* arm_ADD X0 SP (rvalue (word 3600)) *)
  w 0x911f83e1;         (* arm_ADD X1 SP (rvalue (word 2016)) *)
  w 0x9122e3e2;         (* arm_ADD X2 SP (rvalue (word 2232)) *)
  w 0x9400133c;         (* arm_BL (word 19696) *)
  w 0x913963e0;         (* arm_ADD X0 SP (rvalue (word 3672)) *)
  w 0x913843e1;         (* arm_ADD X1 SP (rvalue (word 3600)) *)
  w 0x912643e2;         (* arm_ADD X2 SP (rvalue (word 2448)) *)
  w 0x94001338;         (* arm_BL (word 19680) *)
  w 0x913a83e0;         (* arm_ADD X0 SP (rvalue (word 3744)) *)
  w 0x913963e1;         (* arm_ADD X1 SP (rvalue (word 3672)) *)
  w 0x9129a3e2;         (* arm_ADD X2 SP (rvalue (word 2664)) *)
  w 0x94001334;         (* arm_BL (word 19664) *)
  w 0x913ba3e0;         (* arm_ADD X0 SP (rvalue (word 3816)) *)
  w 0x913a83e1;         (* arm_ADD X1 SP (rvalue (word 3744)) *)
  w 0x912d03e2;         (* arm_ADD X2 SP (rvalue (word 2880)) *)
  w 0x94001330;         (* arm_BL (word 19648) *)
  w 0x913cc3e0;         (* arm_ADD X0 SP (rvalue (word 3888)) *)
  w 0x913ba3e1;         (* arm_ADD X1 SP (rvalue (word 3816)) *)
  w 0x913063e2;         (* arm_ADD X2 SP (rvalue (word 3096)) *)
  w 0x9400132c;         (* arm_BL (word 19632) *)
  w 0x913de3e0;         (* arm_ADD X0 SP (rvalue (word 3960)) *)
  w 0x913cc3e1;         (* arm_ADD X1 SP (rvalue (word 3888)) *)
  w 0x9133c3e2;         (* arm_ADD X2 SP (rvalue (word 3312)) *)
  w 0x94001328;         (* arm_BL (word 19616) *)
  w 0x9107e3e0;         (* arm_ADD X0 SP (rvalue (word 504)) *)
  w 0x913de3e1;         (* arm_ADD X1 SP (rvalue (word 3960)) *)
  w 0x913723e2;         (* arm_ADD X2 SP (rvalue (word 3528)) *)
  w 0x94001324;         (* arm_BL (word 19600) *)
  w 0x9106c3e0;         (* arm_ADD X0 SP (rvalue (word 432)) *)
  w 0x9107e3e1;         (* arm_ADD X1 SP (rvalue (word 504)) *)
  w 0x940015c4;         (* arm_BL (word 22288) *)
  w 0x9107e3e0;         (* arm_ADD X0 SP (rvalue (word 504)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x913de3e2;         (* arm_ADD X2 SP (rvalue (word 3960)) *)
  w 0x9400131d;         (* arm_BL (word 19572) *)
  w 0x9106c3e0;         (* arm_ADD X0 SP (rvalue (word 432)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x913723e2;         (* arm_ADD X2 SP (rvalue (word 3528)) *)
  w 0x94001319;         (* arm_BL (word 19556) *)
  w 0x910903e0;         (* arm_ADD X0 SP (rvalue (word 576)) *)
  w 0x9107e3e1;         (* arm_ADD X1 SP (rvalue (word 504)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x94001315;         (* arm_BL (word 19540) *)
  w 0x910a23e0;         (* arm_ADD X0 SP (rvalue (word 648)) *)
  w 0x910903e1;         (* arm_ADD X1 SP (rvalue (word 576)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x94001311;         (* arm_BL (word 19524) *)
  w 0x911b03e0;         (* arm_ADD X0 SP (rvalue (word 1728)) *)
  w 0x9134e3e1;         (* arm_ADD X1 SP (rvalue (word 3384)) *)
  w 0x910903e2;         (* arm_ADD X2 SP (rvalue (word 576)) *)
  w 0x9400130d;         (* arm_BL (word 19508) *)
  w 0x911c23e0;         (* arm_ADD X0 SP (rvalue (word 1800)) *)
  w 0x913603e1;         (* arm_ADD X1 SP (rvalue (word 3456)) *)
  w 0x910a23e2;         (* arm_ADD X2 SP (rvalue (word 648)) *)
  w 0x94001309;         (* arm_BL (word 19492) *)
  w 0x9107e3e0;         (* arm_ADD X0 SP (rvalue (word 504)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x913cc3e2;         (* arm_ADD X2 SP (rvalue (word 3888)) *)
  w 0x94001305;         (* arm_BL (word 19476) *)
  w 0x9106c3e0;         (* arm_ADD X0 SP (rvalue (word 432)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x9133c3e2;         (* arm_ADD X2 SP (rvalue (word 3312)) *)
  w 0x94001301;         (* arm_BL (word 19460) *)
  w 0x910903e0;         (* arm_ADD X0 SP (rvalue (word 576)) *)
  w 0x9107e3e1;         (* arm_ADD X1 SP (rvalue (word 504)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x940012fd;         (* arm_BL (word 19444) *)
  w 0x910a23e0;         (* arm_ADD X0 SP (rvalue (word 648)) *)
  w 0x910903e1;         (* arm_ADD X1 SP (rvalue (word 576)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x940012f9;         (* arm_BL (word 19428) *)
  w 0x9118c3e0;         (* arm_ADD X0 SP (rvalue (word 1584)) *)
  w 0x913183e1;         (* arm_ADD X1 SP (rvalue (word 3168)) *)
  w 0x910903e2;         (* arm_ADD X2 SP (rvalue (word 576)) *)
  w 0x940012f5;         (* arm_BL (word 19412) *)
  w 0x9119e3e0;         (* arm_ADD X0 SP (rvalue (word 1656)) *)
  w 0x9132a3e1;         (* arm_ADD X1 SP (rvalue (word 3240)) *)
  w 0x910a23e2;         (* arm_ADD X2 SP (rvalue (word 648)) *)
  w 0x940012f1;         (* arm_BL (word 19396) *)
  w 0x9107e3e0;         (* arm_ADD X0 SP (rvalue (word 504)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x913ba3e2;         (* arm_ADD X2 SP (rvalue (word 3816)) *)
  w 0x940012ed;         (* arm_BL (word 19380) *)
  w 0x9106c3e0;         (* arm_ADD X0 SP (rvalue (word 432)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x913063e2;         (* arm_ADD X2 SP (rvalue (word 3096)) *)
  w 0x940012e9;         (* arm_BL (word 19364) *)
  w 0x910903e0;         (* arm_ADD X0 SP (rvalue (word 576)) *)
  w 0x9107e3e1;         (* arm_ADD X1 SP (rvalue (word 504)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x940012e5;         (* arm_BL (word 19348) *)
  w 0x910a23e0;         (* arm_ADD X0 SP (rvalue (word 648)) *)
  w 0x910903e1;         (* arm_ADD X1 SP (rvalue (word 576)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x940012e1;         (* arm_BL (word 19332) *)
  w 0x911683e0;         (* arm_ADD X0 SP (rvalue (word 1440)) *)
  w 0x912e23e1;         (* arm_ADD X1 SP (rvalue (word 2952)) *)
  w 0x910903e2;         (* arm_ADD X2 SP (rvalue (word 576)) *)
  w 0x940012dd;         (* arm_BL (word 19316) *)
  w 0x9117a3e0;         (* arm_ADD X0 SP (rvalue (word 1512)) *)
  w 0x912f43e1;         (* arm_ADD X1 SP (rvalue (word 3024)) *)
  w 0x910a23e2;         (* arm_ADD X2 SP (rvalue (word 648)) *)
  w 0x940012d9;         (* arm_BL (word 19300) *)
  w 0x9107e3e0;         (* arm_ADD X0 SP (rvalue (word 504)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x913a83e2;         (* arm_ADD X2 SP (rvalue (word 3744)) *)
  w 0x940012d5;         (* arm_BL (word 19284) *)
  w 0x9106c3e0;         (* arm_ADD X0 SP (rvalue (word 432)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x912d03e2;         (* arm_ADD X2 SP (rvalue (word 2880)) *)
  w 0x940012d1;         (* arm_BL (word 19268) *)
  w 0x910903e0;         (* arm_ADD X0 SP (rvalue (word 576)) *)
  w 0x9107e3e1;         (* arm_ADD X1 SP (rvalue (word 504)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x940012cd;         (* arm_BL (word 19252) *)
  w 0x910a23e0;         (* arm_ADD X0 SP (rvalue (word 648)) *)
  w 0x910903e1;         (* arm_ADD X1 SP (rvalue (word 576)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x940012c9;         (* arm_BL (word 19236) *)
  w 0x911443e0;         (* arm_ADD X0 SP (rvalue (word 1296)) *)
  w 0x912ac3e1;         (* arm_ADD X1 SP (rvalue (word 2736)) *)
  w 0x910903e2;         (* arm_ADD X2 SP (rvalue (word 576)) *)
  w 0x940012c5;         (* arm_BL (word 19220) *)
  w 0x911563e0;         (* arm_ADD X0 SP (rvalue (word 1368)) *)
  w 0x912be3e1;         (* arm_ADD X1 SP (rvalue (word 2808)) *)
  w 0x910a23e2;         (* arm_ADD X2 SP (rvalue (word 648)) *)
  w 0x940012c1;         (* arm_BL (word 19204) *)
  w 0x9107e3e0;         (* arm_ADD X0 SP (rvalue (word 504)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x913963e2;         (* arm_ADD X2 SP (rvalue (word 3672)) *)
  w 0x940012bd;         (* arm_BL (word 19188) *)
  w 0x9106c3e0;         (* arm_ADD X0 SP (rvalue (word 432)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x9129a3e2;         (* arm_ADD X2 SP (rvalue (word 2664)) *)
  w 0x940012b9;         (* arm_BL (word 19172) *)
  w 0x910903e0;         (* arm_ADD X0 SP (rvalue (word 576)) *)
  w 0x9107e3e1;         (* arm_ADD X1 SP (rvalue (word 504)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x940012b5;         (* arm_BL (word 19156) *)
  w 0x910a23e0;         (* arm_ADD X0 SP (rvalue (word 648)) *)
  w 0x910903e1;         (* arm_ADD X1 SP (rvalue (word 576)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x940012b1;         (* arm_BL (word 19140) *)
  w 0x911203e0;         (* arm_ADD X0 SP (rvalue (word 1152)) *)
  w 0x912763e1;         (* arm_ADD X1 SP (rvalue (word 2520)) *)
  w 0x910903e2;         (* arm_ADD X2 SP (rvalue (word 576)) *)
  w 0x940012ad;         (* arm_BL (word 19124) *)
  w 0x911323e0;         (* arm_ADD X0 SP (rvalue (word 1224)) *)
  w 0x912883e1;         (* arm_ADD X1 SP (rvalue (word 2592)) *)
  w 0x910a23e2;         (* arm_ADD X2 SP (rvalue (word 648)) *)
  w 0x940012a9;         (* arm_BL (word 19108) *)
  w 0x9107e3e0;         (* arm_ADD X0 SP (rvalue (word 504)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x913843e2;         (* arm_ADD X2 SP (rvalue (word 3600)) *)
  w 0x940012a5;         (* arm_BL (word 19092) *)
  w 0x9106c3e0;         (* arm_ADD X0 SP (rvalue (word 432)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x912643e2;         (* arm_ADD X2 SP (rvalue (word 2448)) *)
  w 0x940012a1;         (* arm_BL (word 19076) *)
  w 0x910903e0;         (* arm_ADD X0 SP (rvalue (word 576)) *)
  w 0x9107e3e1;         (* arm_ADD X1 SP (rvalue (word 504)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x9400129d;         (* arm_BL (word 19060) *)
  w 0x910a23e0;         (* arm_ADD X0 SP (rvalue (word 648)) *)
  w 0x910903e1;         (* arm_ADD X1 SP (rvalue (word 576)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x94001299;         (* arm_BL (word 19044) *)
  w 0x910fc3e0;         (* arm_ADD X0 SP (rvalue (word 1008)) *)
  w 0x912403e1;         (* arm_ADD X1 SP (rvalue (word 2304)) *)
  w 0x910903e2;         (* arm_ADD X2 SP (rvalue (word 576)) *)
  w 0x94001295;         (* arm_BL (word 19028) *)
  w 0x9110e3e0;         (* arm_ADD X0 SP (rvalue (word 1080)) *)
  w 0x912523e1;         (* arm_ADD X1 SP (rvalue (word 2376)) *)
  w 0x910a23e2;         (* arm_ADD X2 SP (rvalue (word 648)) *)
  w 0x94001291;         (* arm_BL (word 19012) *)
  w 0x9107e3e0;         (* arm_ADD X0 SP (rvalue (word 504)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x911f83e2;         (* arm_ADD X2 SP (rvalue (word 2016)) *)
  w 0x9400128d;         (* arm_BL (word 18996) *)
  w 0x9106c3e0;         (* arm_ADD X0 SP (rvalue (word 432)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x9122e3e2;         (* arm_ADD X2 SP (rvalue (word 2232)) *)
  w 0x94001289;         (* arm_BL (word 18980) *)
  w 0x910903e0;         (* arm_ADD X0 SP (rvalue (word 576)) *)
  w 0x9107e3e1;         (* arm_ADD X1 SP (rvalue (word 504)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x94001285;         (* arm_BL (word 18964) *)
  w 0x910a23e0;         (* arm_ADD X0 SP (rvalue (word 648)) *)
  w 0x910903e1;         (* arm_ADD X1 SP (rvalue (word 576)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x94001281;         (* arm_BL (word 18948) *)
  w 0x910d83e0;         (* arm_ADD X0 SP (rvalue (word 864)) *)
  w 0x9120a3e1;         (* arm_ADD X1 SP (rvalue (word 2088)) *)
  w 0x910903e2;         (* arm_ADD X2 SP (rvalue (word 576)) *)
  w 0x9400127d;         (* arm_BL (word 18932) *)
  w 0x910ea3e0;         (* arm_ADD X0 SP (rvalue (word 936)) *)
  w 0x9121c3e1;         (* arm_ADD X1 SP (rvalue (word 2160)) *)
  w 0x910a23e2;         (* arm_ADD X2 SP (rvalue (word 648)) *)
  w 0x94001279;         (* arm_BL (word 18916) *)
  w 0x910903e0;         (* arm_ADD X0 SP (rvalue (word 576)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x9106c3e2;         (* arm_ADD X2 SP (rvalue (word 432)) *)
  w 0x94001275;         (* arm_BL (word 18900) *)
  w 0x910a23e0;         (* arm_ADD X0 SP (rvalue (word 648)) *)
  w 0x910903e1;         (* arm_ADD X1 SP (rvalue (word 576)) *)
  w 0x9106c3e2;         (* arm_ADD X2 SP (rvalue (word 432)) *)
  w 0x94001271;         (* arm_BL (word 18884) *)
  w 0x910b43e0;         (* arm_ADD X0 SP (rvalue (word 720)) *)
  w 0x911d43e1;         (* arm_ADD X1 SP (rvalue (word 1872)) *)
  w 0x910903e2;         (* arm_ADD X2 SP (rvalue (word 576)) *)
  w 0x9400126d;         (* arm_BL (word 18868) *)
  w 0x910c63e0;         (* arm_ADD X0 SP (rvalue (word 792)) *)
  w 0x911e63e1;         (* arm_ADD X1 SP (rvalue (word 1944)) *)
  w 0x910a23e2;         (* arm_ADD X2 SP (rvalue (word 648)) *)
  w 0x94001269;         (* arm_BL (word 18852) *)
  w 0x911d43e0;         (* arm_ADD X0 SP (rvalue (word 1872)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0xd28000a2;         (* arm_MOV X2 (rvalue (word 5)) *)
  w 0x94000044;         (* arm_BL (word 272) *)
  w 0x91256be0;         (* arm_ADD X0 SP (rvalue (word 2394)) *)
  w 0x910123e1;         (* arm_ADD X1 SP (rvalue (word 72)) *)
  w 0xd28000e2;         (* arm_MOV X2 (rvalue (word 7)) *)
  w 0x94000040;         (* arm_BL (word 256) *)
  w 0xa9007fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&0))) *)
  w 0xa9017fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&16))) *)
  w 0xa9027fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&32))) *)
  w 0xa9037fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&48))) *)
  w 0xa9047fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&64))) *)
  w 0xa9057fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&80))) *)
  w 0xa9067fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&96))) *)
  w 0xa9077fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&112))) *)
  w 0xa9087fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&128))) *)
  w 0xa9097fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a7fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b7fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&176))) *)
  w 0xa90c7fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&192))) *)
  w 0xf9006bff;         (* arm_STR XZR SP (Immediate_Offset (word 208)) *)
  w 0xd2804134;         (* arm_MOV X20 (rvalue (word 521)) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x94000113;         (* arm_BL (word 1100) *)
  w 0x911d43e0;         (* arm_ADD X0 SP (rvalue (word 1872)) *)
  w 0x38b46801;         (* arm_LDRSB X1 X0 (Register_Offset X20) *)
  w 0xb4000061;         (* arm_CBZ X1 (word 12) *)
  w 0x910b43e0;         (* arm_ADD X0 SP (rvalue (word 720)) *)
  w 0x94000044;         (* arm_BL (word 272) *)
  w 0x91256be0;         (* arm_ADD X0 SP (rvalue (word 2394)) *)
  w 0x38b46801;         (* arm_LDRSB X1 X0 (Register_Offset X20) *)
  w 0xb4000061;         (* arm_CBZ X1 (word 12) *)
  w 0xaa1303e0;         (* arm_MOV X0 X19 *)
  w 0x9400003f;         (* arm_BL (word 252) *)
  w 0xf1000694;         (* arm_SUBS X20 X20 (rvalue (word 1)) *)
  w 0x54fffe42;         (* arm_BCS (word 2097096) *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa90006a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&0))) *)
  w 0xa94107e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa90106a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&16))) *)
  w 0xa94207e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0xa90206a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&32))) *)
  w 0xa94307e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90306a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&48))) *)
  w 0xa94407e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0xa90406a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&64))) *)
  w 0xa94507e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&80))) *)
  w 0xa90506a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&80))) *)
  w 0xa94607e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0xa90606a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&96))) *)
  w 0xa94707e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&112))) *)
  w 0xa90706a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&112))) *)
  w 0xa94807e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa90806a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&128))) *)
  w 0xa94907e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&144))) *)
  w 0xa90906a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&144))) *)
  w 0xa94a07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&160))) *)
  w 0xa90a06a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&160))) *)
  w 0xa94b07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&176))) *)
  w 0xa90b06a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&176))) *)
  w 0xa94c07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&192))) *)
  w 0xa90c06a0;         (* arm_STP X0 X1 X21 (Immediate_Offset (iword (&192))) *)
  w 0xf9406be0;         (* arm_LDR X0 SP (Immediate_Offset (word 208)) *)
  w 0xf9006aa0;         (* arm_STR X0 X21 (Immediate_Offset (word 208)) *)
  w 0x913f03ff;         (* arm_ADD SP SP (rvalue (word 4032)) *)
  w 0xa8c17bf7;         (* arm_LDP X23 X30 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xd2800023;         (* arm_MOV X3 (rvalue (word 1)) *)
  w 0x9ac22064;         (* arm_LSLV X4 X3 X2 *)
  w 0xd1000445;         (* arm_SUB X5 X2 (rvalue (word 1)) *)
  w 0x9ac52065;         (* arm_LSLV X5 X3 X5 *)
  w 0xd1000486;         (* arm_SUB X6 X4 (rvalue (word 1)) *)
  w 0xf9400027;         (* arm_LDR X7 X1 (Immediate_Offset (word 0)) *)
  w 0x8a0600e7;         (* arm_AND X7 X7 X6 *)
  w 0xaa1f03e8;         (* arm_MOV X8 XZR *)
  w 0x8a0500e9;         (* arm_AND X9 X7 X5 *)
  w 0xcb0904ea;         (* arm_SUB X10 X7 (Shiftedreg X9 LSL 1) *)
  w 0xd341fceb;         (* arm_LSR X11 X7 1 *)
  w 0xf24000ff;         (* arm_TST X7 (rvalue (word 1)) *)
  w 0x9a9f114a;         (* arm_CSEL X10 X10 XZR Condition_NE *)
  w 0x9a8b1127;         (* arm_CSEL X7 X9 X11 Condition_NE *)
  w 0x3828680a;         (* arm_STRB W10 X0 (Register_Offset X8) *)
  w 0x8b02010c;         (* arm_ADD X12 X8 X2 *)
  w 0xd346fd8d;         (* arm_LSR X13 X12 6 *)
  w 0xf86d782e;         (* arm_LDR X14 X1 (Shiftreg_Offset X13 3) *)
  w 0x9acc25ce;         (* arm_LSRV X14 X14 X12 *)
  w 0x924001ce;         (* arm_AND X14 X14 (rvalue (word 1)) *)
  w 0xcb0e03ee;         (* arm_NEG X14 X14 *)
  w 0x8a0501ce;         (* arm_AND X14 X14 X5 *)
  w 0x8b0e00e7;         (* arm_ADD X7 X7 X14 *)
  w 0x91000508;         (* arm_ADD X8 X8 (rvalue (word 1)) *)
  w 0xf108291f;         (* arm_CMP X8 (rvalue (word 522)) *)
  w 0x54fffde1;         (* arm_BNE (word 2097084) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf7ffe;         (* arm_STP X30 XZR SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xeb1f003f;         (* arm_CMP X1 XZR *)
  w 0xda815422;         (* arm_CNEG X2 X1 Condition_MI *)
  w 0xd341fc42;         (* arm_LSR X2 X2 1 *)
  w 0x8b020c42;         (* arm_ADD X2 X2 (Shiftedreg X2 LSL 3) *)
  w 0x8b021000;         (* arm_ADD X0 X0 (Shiftedreg X2 LSL 4) *)
  w 0x910703ef;         (* arm_ADD X15 SP (rvalue (word 448)) *)
  w 0xa9400c02;         (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9000de2;         (* arm_STP X2 X3 X15 (Immediate_Offset (iword (&0))) *)
  w 0xa9410c02;         (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9010de2;         (* arm_STP X2 X3 X15 (Immediate_Offset (iword (&16))) *)
  w 0xa9420c02;         (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9020de2;         (* arm_STP X2 X3 X15 (Immediate_Offset (iword (&32))) *)
  w 0xa9430c02;         (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&48))) *)
  w 0xa9030de2;         (* arm_STP X2 X3 X15 (Immediate_Offset (iword (&48))) *)
  w 0xf9402002;         (* arm_LDR X2 X0 (Immediate_Offset (word 64)) *)
  w 0xf90021e2;         (* arm_STR X2 X15 (Immediate_Offset (word 64)) *)
  w 0x937ffc24;         (* arm_ASR X4 X1 63 *)
  w 0xa9448c02;         (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&72))) *)
  w 0xca040042;         (* arm_EOR X2 X2 X4 *)
  w 0xca040063;         (* arm_EOR X3 X3 X4 *)
  w 0xa9048de2;         (* arm_STP X2 X3 X15 (Immediate_Offset (iword (&72))) *)
  w 0xa9458c02;         (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&88))) *)
  w 0xca040042;         (* arm_EOR X2 X2 X4 *)
  w 0xca040063;         (* arm_EOR X3 X3 X4 *)
  w 0xa9058de2;         (* arm_STP X2 X3 X15 (Immediate_Offset (iword (&88))) *)
  w 0xa9468c02;         (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&104))) *)
  w 0xca040042;         (* arm_EOR X2 X2 X4 *)
  w 0xca040063;         (* arm_EOR X3 X3 X4 *)
  w 0xa9068de2;         (* arm_STP X2 X3 X15 (Immediate_Offset (iword (&104))) *)
  w 0xa9478c02;         (* arm_LDP X2 X3 X0 (Immediate_Offset (iword (&120))) *)
  w 0xca040042;         (* arm_EOR X2 X2 X4 *)
  w 0xca040063;         (* arm_EOR X3 X3 X4 *)
  w 0xa9078de2;         (* arm_STP X2 X3 X15 (Immediate_Offset (iword (&120))) *)
  w 0xf9404402;         (* arm_LDR X2 X0 (Immediate_Offset (word 136)) *)
  w 0x92402084;         (* arm_AND X4 X4 (rvalue (word 511)) *)
  w 0xca040042;         (* arm_EOR X2 X2 X4 *)
  w 0xf90045e2;         (* arm_STR X2 X15 (Immediate_Offset (word 136)) *)
  w 0x9103a3e0;         (* arm_ADD X0 SP (rvalue (word 232)) *)
  w 0x910043e1;         (* arm_ADD X1 SP (rvalue (word 16)) *)
  w 0x910703e2;         (* arm_ADD X2 SP (rvalue (word 448)) *)
  w 0x94000d03;         (* arm_BL (word 13324) *)
  w 0xa95787e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&376))) *)
  w 0xa9588fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&392))) *)
  w 0xa95997e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&408))) *)
  w 0xa95a9fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&424))) *)
  w 0xf940dfe8;         (* arm_LDR X8 SP (Immediate_Offset (word 440)) *)
  w 0xaa010009;         (* arm_ORR X9 X0 X1 *)
  w 0xaa03004a;         (* arm_ORR X10 X2 X3 *)
  w 0xaa05008b;         (* arm_ORR X11 X4 X5 *)
  w 0xaa0700cc;         (* arm_ORR X12 X6 X7 *)
  w 0xaa0a0129;         (* arm_ORR X9 X9 X10 *)
  w 0xaa0c016b;         (* arm_ORR X11 X11 X12 *)
  w 0xaa0b0129;         (* arm_ORR X9 X9 X11 *)
  w 0xaa080129;         (* arm_ORR X9 X9 X8 *)
  w 0xb50005e9;         (* arm_CBNZ X9 (word 188) *)
  w 0x910943e0;         (* arm_ADD X0 SP (rvalue (word 592)) *)
  w 0x910283e1;         (* arm_ADD X1 SP (rvalue (word 160)) *)
  w 0x910283e2;         (* arm_ADD X2 SP (rvalue (word 160)) *)
  w 0x940011cb;         (* arm_BL (word 18220) *)
  w 0x910a63e0;         (* arm_ADD X0 SP (rvalue (word 664)) *)
  w 0x910943e1;         (* arm_ADD X1 SP (rvalue (word 592)) *)
  w 0x910283e2;         (* arm_ADD X2 SP (rvalue (word 160)) *)
  w 0x940011c7;         (* arm_BL (word 18204) *)
  w 0x910943e0;         (* arm_ADD X0 SP (rvalue (word 592)) *)
  w 0x910823e1;         (* arm_ADD X1 SP (rvalue (word 520)) *)
  w 0x910a63e2;         (* arm_ADD X2 SP (rvalue (word 664)) *)
  w 0x940011c3;         (* arm_BL (word 18188) *)
  w 0x910943e5;         (* arm_ADD X5 SP (rvalue (word 592)) *)
  w 0x910163e6;         (* arm_ADD X6 SP (rvalue (word 88)) *)
  w 0xa94004a0;         (* arm_LDP X0 X1 X5 (Immediate_Offset (iword (&0))) *)
  w 0xa9400cc2;         (* arm_LDP X2 X3 X6 (Immediate_Offset (iword (&0))) *)
  w 0xca020000;         (* arm_EOR X0 X0 X2 *)
  w 0xca030021;         (* arm_EOR X1 X1 X3 *)
  w 0xaa010004;         (* arm_ORR X4 X0 X1 *)
  w 0xa94104a0;         (* arm_LDP X0 X1 X5 (Immediate_Offset (iword (&16))) *)
  w 0xa9410cc2;         (* arm_LDP X2 X3 X6 (Immediate_Offset (iword (&16))) *)
  w 0xca020000;         (* arm_EOR X0 X0 X2 *)
  w 0xca030021;         (* arm_EOR X1 X1 X3 *)
  w 0xaa010000;         (* arm_ORR X0 X0 X1 *)
  w 0xaa000084;         (* arm_ORR X4 X4 X0 *)
  w 0xa94204a0;         (* arm_LDP X0 X1 X5 (Immediate_Offset (iword (&32))) *)
  w 0xa9420cc2;         (* arm_LDP X2 X3 X6 (Immediate_Offset (iword (&32))) *)
  w 0xca020000;         (* arm_EOR X0 X0 X2 *)
  w 0xca030021;         (* arm_EOR X1 X1 X3 *)
  w 0xaa010000;         (* arm_ORR X0 X0 X1 *)
  w 0xaa000084;         (* arm_ORR X4 X4 X0 *)
  w 0xa94304a0;         (* arm_LDP X0 X1 X5 (Immediate_Offset (iword (&48))) *)
  w 0xa9430cc2;         (* arm_LDP X2 X3 X6 (Immediate_Offset (iword (&48))) *)
  w 0xca020000;         (* arm_EOR X0 X0 X2 *)
  w 0xca030021;         (* arm_EOR X1 X1 X3 *)
  w 0xaa010000;         (* arm_ORR X0 X0 X1 *)
  w 0xaa000084;         (* arm_ORR X4 X4 X0 *)
  w 0xf94020a0;         (* arm_LDR X0 X5 (Immediate_Offset (word 64)) *)
  w 0xf94020c2;         (* arm_LDR X2 X6 (Immediate_Offset (word 64)) *)
  w 0xca020000;         (* arm_EOR X0 X0 X2 *)
  w 0xaa000084;         (* arm_ORR X4 X4 X0 *)
  w 0xb50000a4;         (* arm_CBNZ X4 (word 20) *)
  w 0x910043e0;         (* arm_ADD X0 SP (rvalue (word 16)) *)
  w 0x910043e1;         (* arm_ADD X1 SP (rvalue (word 16)) *)
  w 0x94000066;         (* arm_BL (word 408) *)
  w 0x1400001d;         (* arm_B (word 116) *)
  w 0xa94e87e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&232))) *)
  w 0xa90107e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&16))) *)
  w 0xa94f87e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&248))) *)
  w 0xa90207e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&32))) *)
  w 0xa95087e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&264))) *)
  w 0xa90307e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&48))) *)
  w 0xa95187e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&280))) *)
  w 0xa90407e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&64))) *)
  w 0xa95287e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&296))) *)
  w 0xa90507e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&80))) *)
  w 0xa95387e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&312))) *)
  w 0xa90607e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&96))) *)
  w 0xa95487e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&328))) *)
  w 0xa90707e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&112))) *)
  w 0xa95587e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&344))) *)
  w 0xa90807e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&128))) *)
  w 0xa95687e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&360))) *)
  w 0xa90907e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&144))) *)
  w 0xa95787e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&376))) *)
  w 0xa90a07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&160))) *)
  w 0xa95887e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&392))) *)
  w 0xa90b07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&176))) *)
  w 0xa95987e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&408))) *)
  w 0xa90c07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&192))) *)
  w 0xa95a87e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&424))) *)
  w 0xa90d07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&208))) *)
  w 0xf940dfe0;         (* arm_LDR X0 SP (Immediate_Offset (word 440)) *)
  w 0xf90073e0;         (* arm_STR X0 SP (Immediate_Offset (word 224)) *)
  w 0xa8c17ffe;         (* arm_LDP X30 XZR SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xf940202e;         (* arm_LDR X14 X1 (Immediate_Offset (word 64)) *)
  w 0xd349fdcf;         (* arm_LSR X15 X14 9 *)
  w 0x910005ef;         (* arm_ADD X15 X15 (rvalue (word 1)) *)
  w 0xd2937ee2;         (* arm_MOV X2 (rvalue (word 39927)) *)
  w 0xf2add8e2;         (* arm_MOVK X2 (word 28359) 16 *)
  w 0xf2c91c22;         (* arm_MOVK X2 (word 18657) 32 *)
  w 0xf2e89202;         (* arm_MOVK X2 (word 17552) 48 *)
  w 0x9b0f7c46;         (* arm_MUL X6 X2 X15 *)
  w 0xd2970a23;         (* arm_MOV X3 (rvalue (word 47185)) *)
  w 0xf2aecc63;         (* arm_MOVK X3 (word 30307) 16 *)
  w 0xf2c6c8e3;         (* arm_MOVK X3 (word 13895) 32 *)
  w 0xf2f88943;         (* arm_MOVK X3 (word 50250) 48 *)
  w 0x9b0f7c67;         (* arm_MUL X7 X3 X15 *)
  w 0xd28b45e4;         (* arm_MOV X4 (rvalue (word 23087)) *)
  w 0xf2a11ec4;         (* arm_MOVK X4 (word 2294) 16 *)
  w 0xf2dfd6e4;         (* arm_MOVK X4 (word 65207) 32 *)
  w 0xf2f00664;         (* arm_MOVK X4 (word 32819) 48 *)
  w 0x9b0f7c88;         (* arm_MUL X8 X4 X15 *)
  w 0xd28d3285;         (* arm_MOV X5 (rvalue (word 27028)) *)
  w 0xf2a81a05;         (* arm_MOVK X5 (word 16592) 16 *)
  w 0xf2cf0f85;         (* arm_MOVK X5 (word 30844) 32 *)
  w 0xf2f5cf25;         (* arm_MOVK X5 (word 44665) 48 *)
  w 0x9b0f7ca9;         (* arm_MUL X9 X5 X15 *)
  w 0xd37ef5ea;         (* arm_LSL X10 X15 2 *)
  w 0x8b0f014a;         (* arm_ADD X10 X10 X15 *)
  w 0x9bcf7c4d;         (* arm_UMULH X13 X2 X15 *)
  w 0xab0d00e7;         (* arm_ADDS X7 X7 X13 *)
  w 0x9bcf7c6d;         (* arm_UMULH X13 X3 X15 *)
  w 0xba0d0108;         (* arm_ADCS X8 X8 X13 *)
  w 0x9bcf7c8d;         (* arm_UMULH X13 X4 X15 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0x9bcf7cad;         (* arm_UMULH X13 X5 X15 *)
  w 0x9a0d014a;         (* arm_ADC X10 X10 X13 *)
  w 0xa940342c;         (* arm_LDP X12 X13 X1 (Immediate_Offset (iword (&0))) *)
  w 0xab0c00c6;         (* arm_ADDS X6 X6 X12 *)
  w 0xba0d00e7;         (* arm_ADCS X7 X7 X13 *)
  w 0xa941342c;         (* arm_LDP X12 X13 X1 (Immediate_Offset (iword (&16))) *)
  w 0xba0c0108;         (* arm_ADCS X8 X8 X12 *)
  w 0xba0d0129;         (* arm_ADCS X9 X9 X13 *)
  w 0xa9422c2d;         (* arm_LDP X13 X11 X1 (Immediate_Offset (iword (&32))) *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xa943342c;         (* arm_LDP X12 X13 X1 (Immediate_Offset (iword (&48))) *)
  w 0xba1f018c;         (* arm_ADCS X12 X12 XZR *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0xb277d9ce;         (* arm_ORR X14 X14 (rvalue (word 18446744073709551104)) *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0x8a0f0042;         (* arm_AND X2 X2 X15 *)
  w 0xeb0200c6;         (* arm_SUBS X6 X6 X2 *)
  w 0x8a0f0063;         (* arm_AND X3 X3 X15 *)
  w 0xfa0300e7;         (* arm_SBCS X7 X7 X3 *)
  w 0x8a0f0084;         (* arm_AND X4 X4 X15 *)
  w 0xfa040108;         (* arm_SBCS X8 X8 X4 *)
  w 0x8a0f00a5;         (* arm_AND X5 X5 X15 *)
  w 0xfa050129;         (* arm_SBCS X9 X9 X5 *)
  w 0xd28000a2;         (* arm_MOV X2 (rvalue (word 5)) *)
  w 0x8a0f0042;         (* arm_AND X2 X2 X15 *)
  w 0xfa02014a;         (* arm_SBCS X10 X10 X2 *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0xda1f01ce;         (* arm_SBC X14 X14 XZR *)
  w 0x924021ce;         (* arm_AND X14 X14 (rvalue (word 511)) *)
  w 0xa9001c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9012408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9022c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa903340c;         (* arm_STP X12 X13 X0 (Immediate_Offset (iword (&48))) *)
  w 0xf900200e;         (* arm_STR X14 X0 (Immediate_Offset (word 64)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf73fb;         (* arm_STP X27 X28 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf7bfd;         (* arm_STP X29 X30 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10803ff;         (* arm_SUB SP SP (rvalue (word 512)) *)
  w 0xaa0003fb;         (* arm_MOV X27 X0 *)
  w 0xaa0103fc;         (* arm_MOV X28 X1 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x91024381;         (* arm_ADD X1 X28 (rvalue (word 144)) *)
  w 0x9400046a;         (* arm_BL (word 4520) *)
  w 0x910123e0;         (* arm_ADD X0 SP (rvalue (word 72)) *)
  w 0x91012381;         (* arm_ADD X1 X28 (rvalue (word 72)) *)
  w 0x94000467;         (* arm_BL (word 4508) *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xa9401b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xba0400a5;         (* arm_ADCS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa9412387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xa9422b89;         (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xba040129;         (* arm_ADCS X9 X9 X4 *)
  w 0xba03014a;         (* arm_ADCS X10 X10 X3 *)
  w 0xa943338b;         (* arm_LDP X11 X12 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa9430fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0xba03018c;         (* arm_ADCS X12 X12 X3 *)
  w 0xf940238d;         (* arm_LDR X13 X28 (Immediate_Offset (word 64)) *)
  w 0xf94023e4;         (* arm_LDR X4 SP (Immediate_Offset (word 64)) *)
  w 0x9a0401ad;         (* arm_ADC X13 X13 X4 *)
  w 0xf10801a4;         (* arm_SUBS X4 X13 (rvalue (word 512)) *)
  w 0xda9f33e4;         (* arm_CSETM X4 Condition_CS *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0x92770084;         (* arm_AND X4 X4 (rvalue (word 512)) *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xfa1f014a;         (* arm_SBCS X10 X10 XZR *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xda0401ad;         (* arm_SBC X13 X13 X4 *)
  w 0xa9169be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&360))) *)
  w 0xa917a3e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&376))) *)
  w 0xa918abe9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&392))) *)
  w 0xa919b3eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&408))) *)
  w 0xf900d7ed;         (* arm_STR X13 SP (Immediate_Offset (word 424)) *)
  w 0xa9401b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&0))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9412387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&16))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422b89;         (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&32))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xa943338b;         (* arm_LDP X11 X12 X28 (Immediate_Offset (iword (&48))) *)
  w 0xa9430fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0xf940238d;         (* arm_LDR X13 X28 (Immediate_Offset (word 64)) *)
  w 0xf94023e4;         (* arm_LDR X4 SP (Immediate_Offset (word 64)) *)
  w 0xfa0401ad;         (* arm_SBCS X13 X13 X4 *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xfa1f014a;         (* arm_SBCS X10 X10 XZR *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0x924021ad;         (* arm_AND X13 X13 (rvalue (word 511)) *)
  w 0xa9121be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa91323e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9142be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&320))) *)
  w 0xa91533eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&336))) *)
  w 0xf900b3ed;         (* arm_STR X13 SP (Immediate_Offset (word 352)) *)
  w 0x910243e0;         (* arm_ADD X0 SP (rvalue (word 144)) *)
  w 0x9105a3e1;         (* arm_ADD X1 SP (rvalue (word 360)) *)
  w 0x910483e2;         (* arm_ADD X2 SP (rvalue (word 288)) *)
  w 0x94000179;         (* arm_BL (word 1508) *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xa9449b85;         (* arm_LDP X5 X6 X28 (Immediate_Offset (iword (&72))) *)
  w 0xa9490f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&144))) *)
  w 0xba0400a5;         (* arm_ADCS X5 X5 X4 *)
  w 0xba0300c6;         (* arm_ADCS X6 X6 X3 *)
  w 0xa945a387;         (* arm_LDP X7 X8 X28 (Immediate_Offset (iword (&88))) *)
  w 0xa94a0f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&160))) *)
  w 0xba0400e7;         (* arm_ADCS X7 X7 X4 *)
  w 0xba030108;         (* arm_ADCS X8 X8 X3 *)
  w 0xa946ab89;         (* arm_LDP X9 X10 X28 (Immediate_Offset (iword (&104))) *)
  w 0xa94b0f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&176))) *)
  w 0xba040129;         (* arm_ADCS X9 X9 X4 *)
  w 0xba03014a;         (* arm_ADCS X10 X10 X3 *)
  w 0xa947b38b;         (* arm_LDP X11 X12 X28 (Immediate_Offset (iword (&120))) *)
  w 0xa94c0f84;         (* arm_LDP X4 X3 X28 (Immediate_Offset (iword (&192))) *)
  w 0xba04016b;         (* arm_ADCS X11 X11 X4 *)
  w 0xba03018c;         (* arm_ADCS X12 X12 X3 *)
  w 0xf940478d;         (* arm_LDR X13 X28 (Immediate_Offset (word 136)) *)
  w 0xf9406b84;         (* arm_LDR X4 X28 (Immediate_Offset (word 208)) *)
  w 0x9a0401ad;         (* arm_ADC X13 X13 X4 *)
  w 0xf10801a4;         (* arm_SUBS X4 X13 (rvalue (word 512)) *)
  w 0xda9f33e4;         (* arm_CSETM X4 Condition_CS *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0x92770084;         (* arm_AND X4 X4 (rvalue (word 512)) *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xfa1f014a;         (* arm_SBCS X10 X10 XZR *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xda0401ad;         (* arm_SBC X13 X13 X4 *)
  w 0xa9169be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&360))) *)
  w 0xa917a3e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&376))) *)
  w 0xa918abe9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&392))) *)
  w 0xa919b3eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&408))) *)
  w 0xf900d7ed;         (* arm_STR X13 SP (Immediate_Offset (word 424)) *)
  w 0x9106c3e0;         (* arm_ADD X0 SP (rvalue (word 432)) *)
  w 0x910243e1;         (* arm_ADD X1 SP (rvalue (word 144)) *)
  w 0x940003f4;         (* arm_BL (word 4048) *)
  w 0x910363e0;         (* arm_ADD X0 SP (rvalue (word 216)) *)
  w 0x91000381;         (* arm_ADD X1 X28 (rvalue (word 0)) *)
  w 0x910123e2;         (* arm_ADD X2 SP (rvalue (word 72)) *)
  w 0x9400014d;         (* arm_BL (word 1332) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x9105a3e1;         (* arm_ADD X1 SP (rvalue (word 360)) *)
  w 0x940003ed;         (* arm_BL (word 4020) *)
  w 0xa94d9fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&216))) *)
  w 0xd2800181;         (* arm_MOV X1 (rvalue (word 12)) *)
  w 0x9b067c23;         (* arm_MUL X3 X1 X6 *)
  w 0x9b077c24;         (* arm_MUL X4 X1 X7 *)
  w 0x9bc67c26;         (* arm_UMULH X6 X1 X6 *)
  w 0xab060084;         (* arm_ADDS X4 X4 X6 *)
  w 0x9bc77c27;         (* arm_UMULH X7 X1 X7 *)
  w 0xa94ea7e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&232))) *)
  w 0x9b087c25;         (* arm_MUL X5 X1 X8 *)
  w 0x9b097c26;         (* arm_MUL X6 X1 X9 *)
  w 0x9bc87c28;         (* arm_UMULH X8 X1 X8 *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0x9bc97c29;         (* arm_UMULH X9 X1 X9 *)
  w 0xba0800c6;         (* arm_ADCS X6 X6 X8 *)
  w 0xa94fafea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&248))) *)
  w 0x9b0a7c27;         (* arm_MUL X7 X1 X10 *)
  w 0x9b0b7c28;         (* arm_MUL X8 X1 X11 *)
  w 0x9bca7c2a;         (* arm_UMULH X10 X1 X10 *)
  w 0xba0900e7;         (* arm_ADCS X7 X7 X9 *)
  w 0x9bcb7c2b;         (* arm_UMULH X11 X1 X11 *)
  w 0xba0a0108;         (* arm_ADCS X8 X8 X10 *)
  w 0xa950b7ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&264))) *)
  w 0x9b0c7c29;         (* arm_MUL X9 X1 X12 *)
  w 0x9b0d7c2a;         (* arm_MUL X10 X1 X13 *)
  w 0x9bcc7c2c;         (* arm_UMULH X12 X1 X12 *)
  w 0xba0b0129;         (* arm_ADCS X9 X9 X11 *)
  w 0x9bcd7c2d;         (* arm_UMULH X13 X1 X13 *)
  w 0xba0c014a;         (* arm_ADCS X10 X10 X12 *)
  w 0xf9408fee;         (* arm_LDR X14 SP (Immediate_Offset (word 280)) *)
  w 0x9b0e7c2b;         (* arm_MUL X11 X1 X14 *)
  w 0x9a0d016b;         (* arm_ADC X11 X11 X13 *)
  w 0xd2800121;         (* arm_MOV X1 (rvalue (word 9)) *)
  w 0xa95b57f4;         (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&432))) *)
  w 0xaa3403f4;         (* arm_MVN X20 X20 *)
  w 0x9b147c20;         (* arm_MUL X0 X1 X20 *)
  w 0x9bd47c34;         (* arm_UMULH X20 X1 X20 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xaa3503f5;         (* arm_MVN X21 X21 *)
  w 0x9b157c20;         (* arm_MUL X0 X1 X21 *)
  w 0x9bd57c35;         (* arm_UMULH X21 X1 X21 *)
  w 0xba000084;         (* arm_ADCS X4 X4 X0 *)
  w 0xa95c5ff6;         (* arm_LDP X22 X23 SP (Immediate_Offset (iword (&448))) *)
  w 0xaa3603f6;         (* arm_MVN X22 X22 *)
  w 0x9b167c20;         (* arm_MUL X0 X1 X22 *)
  w 0x9bd67c36;         (* arm_UMULH X22 X1 X22 *)
  w 0xba0000a5;         (* arm_ADCS X5 X5 X0 *)
  w 0xaa3703f7;         (* arm_MVN X23 X23 *)
  w 0x9b177c20;         (* arm_MUL X0 X1 X23 *)
  w 0x9bd77c37;         (* arm_UMULH X23 X1 X23 *)
  w 0xba0000c6;         (* arm_ADCS X6 X6 X0 *)
  w 0xa95d4ff1;         (* arm_LDP X17 X19 SP (Immediate_Offset (iword (&464))) *)
  w 0xaa3103f1;         (* arm_MVN X17 X17 *)
  w 0x9b117c20;         (* arm_MUL X0 X1 X17 *)
  w 0x9bd17c31;         (* arm_UMULH X17 X1 X17 *)
  w 0xba0000e7;         (* arm_ADCS X7 X7 X0 *)
  w 0xaa3303f3;         (* arm_MVN X19 X19 *)
  w 0x9b137c20;         (* arm_MUL X0 X1 X19 *)
  w 0x9bd37c33;         (* arm_UMULH X19 X1 X19 *)
  w 0xba000108;         (* arm_ADCS X8 X8 X0 *)
  w 0xa95e43e2;         (* arm_LDP X2 X16 SP (Immediate_Offset (iword (&480))) *)
  w 0xaa2203e2;         (* arm_MVN X2 X2 *)
  w 0x9b027c20;         (* arm_MUL X0 X1 X2 *)
  w 0x9bc27c22;         (* arm_UMULH X2 X1 X2 *)
  w 0xba000129;         (* arm_ADCS X9 X9 X0 *)
  w 0xaa3003f0;         (* arm_MVN X16 X16 *)
  w 0x9b107c20;         (* arm_MUL X0 X1 X16 *)
  w 0x9bd07c30;         (* arm_UMULH X16 X1 X16 *)
  w 0xba00014a;         (* arm_ADCS X10 X10 X0 *)
  w 0xf940fbe0;         (* arm_LDR X0 SP (Immediate_Offset (word 496)) *)
  w 0xd2402000;         (* arm_EOR X0 X0 (rvalue (word 511)) *)
  w 0x9b007c20;         (* arm_MUL X0 X1 X0 *)
  w 0x9a00016b;         (* arm_ADC X11 X11 X0 *)
  w 0xab140084;         (* arm_ADDS X4 X4 X20 *)
  w 0xba1500a5;         (* arm_ADCS X5 X5 X21 *)
  w 0x8a05008f;         (* arm_AND X15 X4 X5 *)
  w 0xba1600c6;         (* arm_ADCS X6 X6 X22 *)
  w 0x8a0601ef;         (* arm_AND X15 X15 X6 *)
  w 0xba1700e7;         (* arm_ADCS X7 X7 X23 *)
  w 0x8a0701ef;         (* arm_AND X15 X15 X7 *)
  w 0xba110108;         (* arm_ADCS X8 X8 X17 *)
  w 0x8a0801ef;         (* arm_AND X15 X15 X8 *)
  w 0xba130129;         (* arm_ADCS X9 X9 X19 *)
  w 0x8a0901ef;         (* arm_AND X15 X15 X9 *)
  w 0xba02014a;         (* arm_ADCS X10 X10 X2 *)
  w 0x8a0a01ef;         (* arm_AND X15 X15 X10 *)
  w 0x9a10016b;         (* arm_ADC X11 X11 X16 *)
  w 0xd349fd6c;         (* arm_LSR X12 X11 9 *)
  w 0xb277d96b;         (* arm_ORR X11 X11 (rvalue (word 18446744073709551104)) *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xba0c007f;         (* arm_ADCS XZR X3 X12 *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f017f;         (* arm_ADCS XZR X11 XZR *)
  w 0xba0c0063;         (* arm_ADCS X3 X3 X12 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x9240216b;         (* arm_AND X11 X11 (rvalue (word 511)) *)
  w 0xa91b13e3;         (* arm_STP X3 X4 SP (Immediate_Offset (iword (&432))) *)
  w 0xa91c1be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d23e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&464))) *)
  w 0xa91e2be9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&480))) *)
  w 0xf900fbeb;         (* arm_STR X11 SP (Immediate_Offset (word 496)) *)
  w 0xa9521be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&288))) *)
  w 0xa9400fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa95323e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&304))) *)
  w 0xa9410fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9542be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&320))) *)
  w 0xa9420fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xa95533eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&336))) *)
  w 0xa9430fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&48))) *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0xf940b3ed;         (* arm_LDR X13 SP (Immediate_Offset (word 352)) *)
  w 0xf94023e4;         (* arm_LDR X4 SP (Immediate_Offset (word 64)) *)
  w 0xfa0401ad;         (* arm_SBCS X13 X13 X4 *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xfa1f014a;         (* arm_SBCS X10 X10 XZR *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0x924021ad;         (* arm_AND X13 X13 (rvalue (word 511)) *)
  w 0xa9169be5;         (* arm_STP X5 X6 SP (Immediate_Offset (iword (&360))) *)
  w 0xa917a3e7;         (* arm_STP X7 X8 SP (Immediate_Offset (iword (&376))) *)
  w 0xa918abe9;         (* arm_STP X9 X10 SP (Immediate_Offset (iword (&392))) *)
  w 0xa919b3eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&408))) *)
  w 0xf900d7ed;         (* arm_STR X13 SP (Immediate_Offset (word 424)) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x910123e1;         (* arm_ADD X1 SP (rvalue (word 72)) *)
  w 0x9400035d;         (* arm_BL (word 3444) *)
  w 0xa9569be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&360))) *)
  w 0xa9448fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&72))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa957a3e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&376))) *)
  w 0xa9458fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&88))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa958abe9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&392))) *)
  w 0xa9468fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&104))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xa959b3eb;         (* arm_LDP X11 X12 SP (Immediate_Offset (iword (&408))) *)
  w 0xa9478fe4;         (* arm_LDP X4 X3 SP (Immediate_Offset (iword (&120))) *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0xf940d7ed;         (* arm_LDR X13 SP (Immediate_Offset (word 424)) *)
  w 0xf94047e4;         (* arm_LDR X4 SP (Immediate_Offset (word 136)) *)
  w 0xfa0401ad;         (* arm_SBCS X13 X13 X4 *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xfa1f014a;         (* arm_SBCS X10 X10 XZR *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0x924021ad;         (* arm_AND X13 X13 (rvalue (word 511)) *)
  w 0xa9091b65;         (* arm_STP X5 X6 X27 (Immediate_Offset (iword (&144))) *)
  w 0xa90a2367;         (* arm_STP X7 X8 X27 (Immediate_Offset (iword (&160))) *)
  w 0xa90b2b69;         (* arm_STP X9 X10 X27 (Immediate_Offset (iword (&176))) *)
  w 0xa90c336b;         (* arm_STP X11 X12 X27 (Immediate_Offset (iword (&192))) *)
  w 0xf9006b6d;         (* arm_STR X13 X27 (Immediate_Offset (word 208)) *)
  w 0x9105a3e0;         (* arm_ADD X0 SP (rvalue (word 360)) *)
  w 0x9106c3e1;         (* arm_ADD X1 SP (rvalue (word 432)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x94000094;         (* arm_BL (word 592) *)
  w 0xa94d9fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&216))) *)
  w 0xd37ef4c3;         (* arm_LSL X3 X6 2 *)
  w 0x93c6f8e4;         (* arm_EXTR X4 X7 X6 62 *)
  w 0xa94ea7e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&232))) *)
  w 0x93c7f905;         (* arm_EXTR X5 X8 X7 62 *)
  w 0x93c8f926;         (* arm_EXTR X6 X9 X8 62 *)
  w 0xa94fafea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&248))) *)
  w 0x93c9f947;         (* arm_EXTR X7 X10 X9 62 *)
  w 0x93caf968;         (* arm_EXTR X8 X11 X10 62 *)
  w 0xa950b7ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&264))) *)
  w 0x93cbf989;         (* arm_EXTR X9 X12 X11 62 *)
  w 0x93ccf9aa;         (* arm_EXTR X10 X13 X12 62 *)
  w 0xf9408fee;         (* arm_LDR X14 SP (Immediate_Offset (word 280)) *)
  w 0x93cdf9cb;         (* arm_EXTR X11 X14 X13 62 *)
  w 0xa95b07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&432))) *)
  w 0xaa2003e0;         (* arm_MVN X0 X0 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xfa010084;         (* arm_SBCS X4 X4 X1 *)
  w 0xa95c07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&448))) *)
  w 0xfa0000a5;         (* arm_SBCS X5 X5 X0 *)
  w 0x8a05008f;         (* arm_AND X15 X4 X5 *)
  w 0xfa0100c6;         (* arm_SBCS X6 X6 X1 *)
  w 0x8a0601ef;         (* arm_AND X15 X15 X6 *)
  w 0xa95d07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&464))) *)
  w 0xfa0000e7;         (* arm_SBCS X7 X7 X0 *)
  w 0x8a0701ef;         (* arm_AND X15 X15 X7 *)
  w 0xfa010108;         (* arm_SBCS X8 X8 X1 *)
  w 0x8a0801ef;         (* arm_AND X15 X15 X8 *)
  w 0xa95e07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&480))) *)
  w 0xfa000129;         (* arm_SBCS X9 X9 X0 *)
  w 0x8a0901ef;         (* arm_AND X15 X15 X9 *)
  w 0xfa01014a;         (* arm_SBCS X10 X10 X1 *)
  w 0x8a0a01ef;         (* arm_AND X15 X15 X10 *)
  w 0xf940fbe0;         (* arm_LDR X0 SP (Immediate_Offset (word 496)) *)
  w 0xd2402000;         (* arm_EOR X0 X0 (rvalue (word 511)) *)
  w 0x9a00016b;         (* arm_ADC X11 X11 X0 *)
  w 0xd349fd6c;         (* arm_LSR X12 X11 9 *)
  w 0xb277d96b;         (* arm_ORR X11 X11 (rvalue (word 18446744073709551104)) *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xba0c007f;         (* arm_ADCS XZR X3 X12 *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f017f;         (* arm_ADCS XZR X11 XZR *)
  w 0xba0c0063;         (* arm_ADCS X3 X3 X12 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x9240216b;         (* arm_AND X11 X11 (rvalue (word 511)) *)
  w 0xa9001363;         (* arm_STP X3 X4 X27 (Immediate_Offset (iword (&0))) *)
  w 0xa9011b65;         (* arm_STP X5 X6 X27 (Immediate_Offset (iword (&16))) *)
  w 0xa9022367;         (* arm_STP X7 X8 X27 (Immediate_Offset (iword (&32))) *)
  w 0xa9032b69;         (* arm_STP X9 X10 X27 (Immediate_Offset (iword (&48))) *)
  w 0xf900236b;         (* arm_STR X11 X27 (Immediate_Offset (word 64)) *)
  w 0xa9569fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&360))) *)
  w 0xd37ff8c3;         (* arm_LSL X3 X6 1 *)
  w 0xab060063;         (* arm_ADDS X3 X3 X6 *)
  w 0x93c6fce4;         (* arm_EXTR X4 X7 X6 63 *)
  w 0xba070084;         (* arm_ADCS X4 X4 X7 *)
  w 0xa957a7e8;         (* arm_LDP X8 X9 SP (Immediate_Offset (iword (&376))) *)
  w 0x93c7fd05;         (* arm_EXTR X5 X8 X7 63 *)
  w 0xba0800a5;         (* arm_ADCS X5 X5 X8 *)
  w 0x93c8fd26;         (* arm_EXTR X6 X9 X8 63 *)
  w 0xba0900c6;         (* arm_ADCS X6 X6 X9 *)
  w 0xa958afea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&392))) *)
  w 0x93c9fd47;         (* arm_EXTR X7 X10 X9 63 *)
  w 0xba0a00e7;         (* arm_ADCS X7 X7 X10 *)
  w 0x93cafd68;         (* arm_EXTR X8 X11 X10 63 *)
  w 0xba0b0108;         (* arm_ADCS X8 X8 X11 *)
  w 0xa959b7ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&408))) *)
  w 0x93cbfd89;         (* arm_EXTR X9 X12 X11 63 *)
  w 0xba0c0129;         (* arm_ADCS X9 X9 X12 *)
  w 0x93ccfdaa;         (* arm_EXTR X10 X13 X12 63 *)
  w 0xba0d014a;         (* arm_ADCS X10 X10 X13 *)
  w 0xf940d7ee;         (* arm_LDR X14 SP (Immediate_Offset (word 424)) *)
  w 0x93cdfdcb;         (* arm_EXTR X11 X14 X13 63 *)
  w 0x9a0e016b;         (* arm_ADC X11 X11 X14 *)
  w 0xa95257f4;         (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&288))) *)
  w 0xaa3403f4;         (* arm_MVN X20 X20 *)
  w 0xd37df280;         (* arm_LSL X0 X20 3 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xaa3503f5;         (* arm_MVN X21 X21 *)
  w 0x93d4f6a0;         (* arm_EXTR X0 X21 X20 61 *)
  w 0xba000084;         (* arm_ADCS X4 X4 X0 *)
  w 0xa9535ff6;         (* arm_LDP X22 X23 SP (Immediate_Offset (iword (&304))) *)
  w 0xaa3603f6;         (* arm_MVN X22 X22 *)
  w 0x93d5f6c0;         (* arm_EXTR X0 X22 X21 61 *)
  w 0xba0000a5;         (* arm_ADCS X5 X5 X0 *)
  w 0x8a05008f;         (* arm_AND X15 X4 X5 *)
  w 0xaa3703f7;         (* arm_MVN X23 X23 *)
  w 0x93d6f6e0;         (* arm_EXTR X0 X23 X22 61 *)
  w 0xba0000c6;         (* arm_ADCS X6 X6 X0 *)
  w 0x8a0601ef;         (* arm_AND X15 X15 X6 *)
  w 0xa95457f4;         (* arm_LDP X20 X21 SP (Immediate_Offset (iword (&320))) *)
  w 0xaa3403f4;         (* arm_MVN X20 X20 *)
  w 0x93d7f680;         (* arm_EXTR X0 X20 X23 61 *)
  w 0xba0000e7;         (* arm_ADCS X7 X7 X0 *)
  w 0x8a0701ef;         (* arm_AND X15 X15 X7 *)
  w 0xaa3503f5;         (* arm_MVN X21 X21 *)
  w 0x93d4f6a0;         (* arm_EXTR X0 X21 X20 61 *)
  w 0xba000108;         (* arm_ADCS X8 X8 X0 *)
  w 0x8a0801ef;         (* arm_AND X15 X15 X8 *)
  w 0xa9555ff6;         (* arm_LDP X22 X23 SP (Immediate_Offset (iword (&336))) *)
  w 0xaa3603f6;         (* arm_MVN X22 X22 *)
  w 0x93d5f6c0;         (* arm_EXTR X0 X22 X21 61 *)
  w 0xba000129;         (* arm_ADCS X9 X9 X0 *)
  w 0x8a0901ef;         (* arm_AND X15 X15 X9 *)
  w 0xaa3703f7;         (* arm_MVN X23 X23 *)
  w 0x93d6f6e0;         (* arm_EXTR X0 X23 X22 61 *)
  w 0xba00014a;         (* arm_ADCS X10 X10 X0 *)
  w 0x8a0a01ef;         (* arm_AND X15 X15 X10 *)
  w 0xf940b3e0;         (* arm_LDR X0 SP (Immediate_Offset (word 352)) *)
  w 0xd2402000;         (* arm_EOR X0 X0 (rvalue (word 511)) *)
  w 0x93d7f400;         (* arm_EXTR X0 X0 X23 61 *)
  w 0x9a00016b;         (* arm_ADC X11 X11 X0 *)
  w 0xd349fd6c;         (* arm_LSR X12 X11 9 *)
  w 0xb277d96b;         (* arm_ORR X11 X11 (rvalue (word 18446744073709551104)) *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xba0c007f;         (* arm_ADCS XZR X3 X12 *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f017f;         (* arm_ADCS XZR X11 XZR *)
  w 0xba0c0063;         (* arm_ADCS X3 X3 X12 *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0x9a1f016b;         (* arm_ADC X11 X11 XZR *)
  w 0x9240216b;         (* arm_AND X11 X11 (rvalue (word 511)) *)
  w 0xa9049363;         (* arm_STP X3 X4 X27 (Immediate_Offset (iword (&72))) *)
  w 0xa9059b65;         (* arm_STP X5 X6 X27 (Immediate_Offset (iword (&88))) *)
  w 0xa906a367;         (* arm_STP X7 X8 X27 (Immediate_Offset (iword (&104))) *)
  w 0xa907ab69;         (* arm_STP X9 X10 X27 (Immediate_Offset (iword (&120))) *)
  w 0xf900476b;         (* arm_STR X11 X27 (Immediate_Offset (word 136)) *)
  w 0x910803ff;         (* arm_ADD SP SP (rvalue (word 512)) *)
  w 0xa8c17bfd;         (* arm_LDP X29 X30 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c173fb;         (* arm_LDP X27 X28 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10143ff;         (* arm_SUB SP SP (rvalue (word 80)) *)
  w 0x3dc00046;         (* arm_LDR Q6 X2 (Immediate_Offset (word 0)) *)
  w 0xa941442a;         (* arm_LDP X10 X17 X1 (Immediate_Offset (iword (&16))) *)
  w 0x3dc00024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 0)) *)
  w 0x3dc00850;         (* arm_LDR Q16 X2 (Immediate_Offset (word 32)) *)
  w 0xa9415045;         (* arm_LDP X5 X20 X2 (Immediate_Offset (iword (&16))) *)
  w 0x3dc00822;         (* arm_LDR Q2 X1 (Immediate_Offset (word 32)) *)
  w 0x6f00e5ff;         (* arm_MOVI Q31 (word 4294967295) *)
  w 0x4e8658d1;         (* arm_UZP2 Q17 Q6 Q6 32 *)
  w 0x4ea008c7;         (* arm_REV64_VEC Q7 Q6 32 *)
  w 0xa940542f;         (* arm_LDP X15 X21 X1 (Immediate_Offset (iword (&0))) *)
  w 0x0ea128d9;         (* arm_XTN Q25 Q6 32 *)
  w 0x0ea12896;         (* arm_XTN Q22 Q4 32 *)
  w 0xeb11014e;         (* arm_SUBS X14 X10 X17 *)
  w 0x4ea49ce7;         (* arm_MUL_VEC Q7 Q7 Q4 32 128 *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x4ea00a03;         (* arm_REV64_VEC Q3 Q16 32 *)
  w 0x0ea12a01;         (* arm_XTN Q1 Q16 32 *)
  w 0xa940404d;         (* arm_LDP X13 X16 X2 (Immediate_Offset (iword (&0))) *)
  w 0x9b057d5a;         (* arm_MUL X26 X10 X5 *)
  w 0x4e905a10;         (* arm_UZP2 Q16 Q16 Q16 32 *)
  w 0x6ea028fa;         (* arm_UADDLP Q26 Q7 32 *)
  w 0xda8e25c4;         (* arm_CNEG X4 X14 Condition_CC *)
  w 0xeb1501f8;         (* arm_SUBS X24 X15 X21 *)
  w 0x0ea12845;         (* arm_XTN Q5 Q2 32 *)
  w 0x4ea29c7c;         (* arm_MUL_VEC Q28 Q3 Q2 32 128 *)
  w 0x4f60575a;         (* arm_SHL_VEC Q26 Q26 32 64 128 *)
  w 0x9b147e36;         (* arm_MUL X22 X17 X20 *)
  w 0x2eb9c2d4;         (* arm_UMULL_VEC Q20 Q22 Q25 32 *)
  w 0x4e845886;         (* arm_UZP2 Q6 Q4 Q4 32 *)
  w 0x2eb1c2d2;         (* arm_UMULL_VEC Q18 Q22 Q17 32 *)
  w 0x4e825844;         (* arm_UZP2 Q4 Q2 Q2 32 *)
  w 0xda98270e;         (* arm_CNEG X14 X24 Condition_CC *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0x9bd47e2b;         (* arm_UMULH X11 X17 X20 *)
  w 0x6f601692;         (* arm_USRA_VEC Q18 Q20 32 64 128 *)
  w 0x6ea02b87;         (* arm_UADDLP Q7 Q28 32 *)
  w 0xeb0d0213;         (* arm_SUBS X19 X16 X13 *)
  w 0x2eb982da;         (* arm_UMLAL_VEC Q26 Q22 Q25 32 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x4f6054fc;         (* arm_SHL_VEC Q28 Q7 32 64 128 *)
  w 0x2ea1c0a7;         (* arm_UMULL_VEC Q7 Q5 Q1 32 *)
  w 0x2eb0c0be;         (* arm_UMULL_VEC Q30 Q5 Q16 32 *)
  w 0xda8720e6;         (* arm_CINV X6 X7 Condition_CC *)
  w 0x9b137dd9;         (* arm_MUL X25 X14 X19 *)
  w 0x2ea180bc;         (* arm_UMLAL_VEC Q28 Q5 Q1 32 *)
  w 0x2eb1c0d5;         (* arm_UMULL_VEC Q21 Q6 Q17 32 *)
  w 0x9bd37dce;         (* arm_UMULH X14 X14 X19 *)
  w 0x6f6014fe;         (* arm_USRA_VEC Q30 Q7 32 64 128 *)
  w 0xeb050289;         (* arm_SUBS X9 X20 X5 *)
  w 0x4e3f1e5d;         (* arm_AND_VEC Q29 Q18 Q31 128 *)
  w 0xda882117;         (* arm_CINV X23 X8 Condition_CC *)
  w 0x4e183f48;         (* arm_UMOV X8 Q26 1 8 *)
  w 0xda89252c;         (* arm_CNEG X12 X9 Condition_CC *)
  w 0x6f601655;         (* arm_USRA_VEC Q21 Q18 32 64 128 *)
  w 0x2eb980dd;         (* arm_UMLAL_VEC Q29 Q6 Q25 32 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x2eb0c092;         (* arm_UMULL_VEC Q18 Q4 Q16 32 *)
  w 0x6f00e5f9;         (* arm_MOVI Q25 (word 4294967295) *)
  w 0xca0601c9;         (* arm_EOR X9 X14 X6 *)
  w 0x4e391fc7;         (* arm_AND_VEC Q7 Q30 Q25 128 *)
  w 0x6f6017b5;         (* arm_USRA_VEC Q21 Q29 32 64 128 *)
  w 0x9bc57d47;         (* arm_UMULH X7 X10 X5 *)
  w 0x6f6017d2;         (* arm_USRA_VEC Q18 Q30 32 64 128 *)
  w 0x2ea18087;         (* arm_UMLAL_VEC Q7 Q4 Q1 32 *)
  w 0x4e083eb3;         (* arm_UMOV X19 Q21 0 8 *)
  w 0x9bcc7c83;         (* arm_UMULH X3 X4 X12 *)
  w 0x4e183eae;         (* arm_UMOV X14 Q21 1 8 *)
  w 0x6f6014f2;         (* arm_USRA_VEC Q18 Q7 32 64 128 *)
  w 0xab130104;         (* arm_ADDS X4 X8 X19 *)
  w 0x4e083f48;         (* arm_UMOV X8 Q26 0 8 *)
  w 0xba0e0353;         (* arm_ADCS X19 X26 X14 *)
  w 0xba0702ce;         (* arm_ADCS X14 X22 X7 *)
  w 0x9a1f016c;         (* arm_ADC X12 X11 XZR *)
  w 0xab08008b;         (* arm_ADDS X11 X4 X8 *)
  w 0xba04027a;         (* arm_ADCS X26 X19 X4 *)
  w 0xba1301d6;         (* arm_ADCS X22 X14 X19 *)
  w 0xca170304;         (* arm_EOR X4 X24 X23 *)
  w 0xba0e018e;         (* arm_ADCS X14 X12 X14 *)
  w 0xca060327;         (* arm_EOR X7 X25 X6 *)
  w 0x9a0c03f9;         (* arm_ADC X25 XZR X12 *)
  w 0xca170073;         (* arm_EOR X19 X3 X23 *)
  w 0xab080343;         (* arm_ADDS X3 X26 X8 *)
  w 0xba0b02d8;         (* arm_ADCS X24 X22 X11 *)
  w 0xba1a01cc;         (* arm_ADCS X12 X14 X26 *)
  w 0xba160336;         (* arm_ADCS X22 X25 X22 *)
  w 0xba0e03fa;         (* arm_ADCS X26 XZR X14 *)
  w 0x9a1903ee;         (* arm_ADC X14 XZR X25 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba0402d6;         (* arm_ADCS X22 X22 X4 *)
  w 0xba130353;         (* arm_ADCS X19 X26 X19 *)
  w 0x9a1701d9;         (* arm_ADC X25 X14 X23 *)
  w 0xeb1102ae;         (* arm_SUBS X14 X21 X17 *)
  w 0xda8e25d7;         (* arm_CNEG X23 X14 Condition_CC *)
  w 0xda9f23fa;         (* arm_CSETM X26 Condition_CC *)
  w 0xeb100284;         (* arm_SUBS X4 X20 X16 *)
  w 0xda84248e;         (* arm_CNEG X14 X4 Condition_CC *)
  w 0xda9a2344;         (* arm_CINV X4 X26 Condition_CC *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b0e7ee7;         (* arm_MUL X7 X23 X14 *)
  w 0xba090069;         (* arm_ADCS X9 X3 X9 *)
  w 0xba06031a;         (* arm_ADCS X26 X24 X6 *)
  w 0x9bce7ee3;         (* arm_UMULH X3 X23 X14 *)
  w 0xba06018e;         (* arm_ADCS X14 X12 X6 *)
  w 0xba0602d6;         (* arm_ADCS X22 X22 X6 *)
  w 0xba06026c;         (* arm_ADCS X12 X19 X6 *)
  w 0x93c8dd78;         (* arm_EXTR X24 X11 X8 55 *)
  w 0x9a060326;         (* arm_ADC X6 X25 X6 *)
  w 0xeb1101f3;         (* arm_SUBS X19 X15 X17 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xda932677;         (* arm_CNEG X23 X19 Condition_CC *)
  w 0xeb0d0293;         (* arm_SUBS X19 X20 X13 *)
  w 0xd377d919;         (* arm_LSL X25 X8 9 *)
  w 0xca0400e8;         (* arm_EOR X8 X7 X4 *)
  w 0xda932674;         (* arm_CNEG X20 X19 Condition_CC *)
  w 0x9bd47ee7;         (* arm_UMULH X7 X23 X20 *)
  w 0xda912233;         (* arm_CINV X19 X17 Condition_CC *)
  w 0xeb0a01f1;         (* arm_SUBS X17 X15 X10 *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0xa90263f9;         (* arm_STP X25 X24 SP (Immediate_Offset (iword (&32))) *)
  w 0xda912638;         (* arm_CNEG X24 X17 Condition_CC *)
  w 0x9b147ef4;         (* arm_MUL X20 X23 X20 *)
  w 0xeb0d00b9;         (* arm_SUBS X25 X5 X13 *)
  w 0xda99272d;         (* arm_CNEG X13 X25 Condition_CC *)
  w 0xda8f21ef;         (* arm_CINV X15 X15 Condition_CC *)
  w 0x9b0d7f19;         (* arm_MUL X25 X24 X13 *)
  w 0xeb0a02b5;         (* arm_SUBS X21 X21 X10 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xda9526b1;         (* arm_CNEG X17 X21 Condition_CC *)
  w 0xeb1000b5;         (* arm_SUBS X21 X5 X16 *)
  w 0x9bcd7f0d;         (* arm_UMULH X13 X24 X13 *)
  w 0xda9722ea;         (* arm_CINV X10 X23 Condition_CC *)
  w 0xda9526b7;         (* arm_CNEG X23 X21 Condition_CC *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xba0801ce;         (* arm_ADCS X14 X14 X8 *)
  w 0xca040075;         (* arm_EOR X21 X3 X4 *)
  w 0xba1502d5;         (* arm_ADCS X21 X22 X21 *)
  w 0xca130285;         (* arm_EOR X5 X20 X19 *)
  w 0xba040198;         (* arm_ADCS X24 X12 X4 *)
  w 0x9b177e2c;         (* arm_MUL X12 X17 X23 *)
  w 0xca0f0328;         (* arm_EOR X8 X25 X15 *)
  w 0x9a0400d9;         (* arm_ADC X25 X6 X4 *)
  w 0xb10005ff;         (* arm_CMN X15 (rvalue (word 1)) *)
  w 0xba080126;         (* arm_ADCS X6 X9 X8 *)
  w 0xa9432054;         (* arm_LDP X20 X8 X2 (Immediate_Offset (iword (&48))) *)
  w 0xca0f01a9;         (* arm_EOR X9 X13 X15 *)
  w 0xba090344;         (* arm_ADCS X4 X26 X9 *)
  w 0x9bd77e3a;         (* arm_UMULH X26 X17 X23 *)
  w 0xa9433431;         (* arm_LDP X17 X13 X1 (Immediate_Offset (iword (&48))) *)
  w 0xba0f01c9;         (* arm_ADCS X9 X14 X15 *)
  w 0xba0f02b0;         (* arm_ADCS X16 X21 X15 *)
  w 0xba0f030e;         (* arm_ADCS X14 X24 X15 *)
  w 0xca1300f5;         (* arm_EOR X21 X7 X19 *)
  w 0x9b147e37;         (* arm_MUL X23 X17 X20 *)
  w 0x9a0f0338;         (* arm_ADC X24 X25 X15 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba050087;         (* arm_ADCS X7 X4 X5 *)
  w 0xba150129;         (* arm_ADCS X9 X9 X21 *)
  w 0x9bc87da3;         (* arm_UMULH X3 X13 X8 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0xba1301d6;         (* arm_ADCS X22 X14 X19 *)
  w 0xca0a0185;         (* arm_EOR X5 X12 X10 *)
  w 0x9a13030c;         (* arm_ADC X12 X24 X19 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0xba0500f3;         (* arm_ADCS X19 X7 X5 *)
  w 0xca0a034e;         (* arm_EOR X14 X26 X10 *)
  w 0x4e183f87;         (* arm_UMOV X7 Q28 1 8 *)
  w 0xba0e0138;         (* arm_ADCS X24 X9 X14 *)
  w 0x93c6de64;         (* arm_EXTR X4 X19 X6 55 *)
  w 0x9bd47e2f;         (* arm_UMULH X15 X17 X20 *)
  w 0x4e183e4e;         (* arm_UMOV X14 Q18 1 8 *)
  w 0xd377fe69;         (* arm_LSR X9 X19 55 *)
  w 0xba0a0205;         (* arm_ADCS X5 X16 X10 *)
  w 0x4e083e50;         (* arm_UMOV X16 Q18 0 8 *)
  w 0xba0a02d3;         (* arm_ADCS X19 X22 X10 *)
  w 0xf90023e9;         (* arm_STR X9 SP (Immediate_Offset (word 64)) *)
  w 0x93cbdcd9;         (* arm_EXTR X25 X6 X11 55 *)
  w 0x9a0a0195;         (* arm_ADC X21 X12 X10 *)
  w 0xeb0d023a;         (* arm_SUBS X26 X17 X13 *)
  w 0xa90313f9;         (* arm_STP X25 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90157f3;         (* arm_STP X19 X21 SP (Immediate_Offset (iword (&16))) *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xda9a2744;         (* arm_CNEG X4 X26 Condition_CC *)
  w 0x9b087db3;         (* arm_MUL X19 X13 X8 *)
  w 0xeb14010b;         (* arm_SUBS X11 X8 X20 *)
  w 0xa90017f8;         (* arm_STP X24 X5 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9422835;         (* arm_LDP X21 X10 X1 (Immediate_Offset (iword (&32))) *)
  w 0xda8620cc;         (* arm_CINV X12 X6 Condition_CC *)
  w 0xda8b2566;         (* arm_CNEG X6 X11 Condition_CC *)
  w 0x4e083f89;         (* arm_UMOV X9 Q28 0 8 *)
  w 0x9bc67c99;         (* arm_UMULH X25 X4 X6 *)
  w 0xab1000f6;         (* arm_ADDS X22 X7 X16 *)
  w 0xa9421450;         (* arm_LDP X16 X5 X2 (Immediate_Offset (iword (&32))) *)
  w 0xba0e02ee;         (* arm_ADCS X14 X23 X14 *)
  w 0xba0f026b;         (* arm_ADCS X11 X19 X15 *)
  w 0x9a1f0078;         (* arm_ADC X24 X3 XZR *)
  w 0xab0902c3;         (* arm_ADDS X3 X22 X9 *)
  w 0xba1601cf;         (* arm_ADCS X15 X14 X22 *)
  w 0x9b067c96;         (* arm_MUL X22 X4 X6 *)
  w 0xba0e0166;         (* arm_ADCS X6 X11 X14 *)
  w 0xba0b0304;         (* arm_ADCS X4 X24 X11 *)
  w 0xca0c032e;         (* arm_EOR X14 X25 X12 *)
  w 0x9a1803fa;         (* arm_ADC X26 XZR X24 *)
  w 0xeb0a02a7;         (* arm_SUBS X7 X21 X10 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xda8724f3;         (* arm_CNEG X19 X7 Condition_CC *)
  w 0xeb1000b8;         (* arm_SUBS X24 X5 X16 *)
  w 0xda98270b;         (* arm_CNEG X11 X24 Condition_CC *)
  w 0xda9722e7;         (* arm_CINV X7 X23 Condition_CC *)
  w 0xab0901f9;         (* arm_ADDS X25 X15 X9 *)
  w 0xca0c02d7;         (* arm_EOR X23 X22 X12 *)
  w 0xba0300d6;         (* arm_ADCS X22 X6 X3 *)
  w 0x9b0b7e78;         (* arm_MUL X24 X19 X11 *)
  w 0xba0f008f;         (* arm_ADCS X15 X4 X15 *)
  w 0xba060346;         (* arm_ADCS X6 X26 X6 *)
  w 0x9bcb7e73;         (* arm_UMULH X19 X19 X11 *)
  w 0xba0403eb;         (* arm_ADCS X11 XZR X4 *)
  w 0x9a1a03fa;         (* arm_ADC X26 XZR X26 *)
  w 0xb100059f;         (* arm_CMN X12 (rvalue (word 1)) *)
  w 0xba1700c4;         (* arm_ADCS X4 X6 X23 *)
  w 0xca070306;         (* arm_EOR X6 X24 X7 *)
  w 0xba0e016e;         (* arm_ADCS X14 X11 X14 *)
  w 0x9a0c035a;         (* arm_ADC X26 X26 X12 *)
  w 0xeb0d014b;         (* arm_SUBS X11 X10 X13 *)
  w 0xda8b256c;         (* arm_CNEG X12 X11 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xca070273;         (* arm_EOR X19 X19 X7 *)
  w 0xeb050118;         (* arm_SUBS X24 X8 X5 *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0xba060063;         (* arm_ADCS X3 X3 X6 *)
  w 0x9b187d97;         (* arm_MUL X23 X12 X24 *)
  w 0xba130339;         (* arm_ADCS X25 X25 X19 *)
  w 0xba0702c6;         (* arm_ADCS X6 X22 X7 *)
  w 0x9bd87d93;         (* arm_UMULH X19 X12 X24 *)
  w 0xba0701f6;         (* arm_ADCS X22 X15 X7 *)
  w 0xba07008c;         (* arm_ADCS X12 X4 X7 *)
  w 0xca0b02f8;         (* arm_EOR X24 X23 X11 *)
  w 0xba0701c4;         (* arm_ADCS X4 X14 X7 *)
  w 0x9a07035a;         (* arm_ADC X26 X26 X7 *)
  w 0xca0b0273;         (* arm_EOR X19 X19 X11 *)
  w 0xeb1102ae;         (* arm_SUBS X14 X21 X17 *)
  w 0xda8e25c7;         (* arm_CNEG X7 X14 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb100297;         (* arm_SUBS X23 X20 X16 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xda9726f7;         (* arm_CNEG X23 X23 Condition_CC *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9b177cf8;         (* arm_MUL X24 X7 X23 *)
  w 0xba13018f;         (* arm_ADCS X15 X12 X19 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a0b0353;         (* arm_ADC X19 X26 X11 *)
  w 0x9bd77cfa;         (* arm_UMULH X26 X7 X23 *)
  w 0xeb0d02a7;         (* arm_SUBS X7 X21 X13 *)
  w 0xca0e030b;         (* arm_EOR X11 X24 X14 *)
  w 0xda8724f7;         (* arm_CNEG X23 X7 Condition_CC *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0xeb100107;         (* arm_SUBS X7 X8 X16 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0xda8c218c;         (* arm_CINV X12 X12 Condition_CC *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e035a;         (* arm_EOR X26 X26 X14 *)
  w 0xba0b032b;         (* arm_ADCS X11 X25 X11 *)
  w 0x9b077ef9;         (* arm_MUL X25 X23 X7 *)
  w 0xba1a00da;         (* arm_ADCS X26 X6 X26 *)
  w 0xba0e02c6;         (* arm_ADCS X6 X22 X14 *)
  w 0xba0e01f8;         (* arm_ADCS X24 X15 X14 *)
  w 0x9bc77ef7;         (* arm_UMULH X23 X23 X7 *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0x9a0e0276;         (* arm_ADC X22 X19 X14 *)
  w 0xca0c032e;         (* arm_EOR X14 X25 X12 *)
  w 0xca0c02e7;         (* arm_EOR X7 X23 X12 *)
  w 0xb100059f;         (* arm_CMN X12 (rvalue (word 1)) *)
  w 0xba0e034e;         (* arm_ADCS X14 X26 X14 *)
  w 0xa9406453;         (* arm_LDP X19 X25 X2 (Immediate_Offset (iword (&0))) *)
  w 0xa9415c4f;         (* arm_LDP X15 X23 X2 (Immediate_Offset (iword (&16))) *)
  w 0xba0700da;         (* arm_ADCS X26 X6 X7 *)
  w 0xba0c0318;         (* arm_ADCS X24 X24 X12 *)
  w 0xba0c0087;         (* arm_ADCS X7 X4 X12 *)
  w 0x9a0c02c4;         (* arm_ADC X4 X22 X12 *)
  w 0xeb100273;         (* arm_SUBS X19 X19 X16 *)
  w 0xa9405830;         (* arm_LDP X16 X22 X1 (Immediate_Offset (iword (&0))) *)
  w 0xfa050326;         (* arm_SBCS X6 X25 X5 *)
  w 0xa941642c;         (* arm_LDP X12 X25 X1 (Immediate_Offset (iword (&16))) *)
  w 0xfa1401ef;         (* arm_SBCS X15 X15 X20 *)
  w 0xfa0802e8;         (* arm_SBCS X8 X23 X8 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb1002b5;         (* arm_SUBS X21 X21 X16 *)
  w 0xca170270;         (* arm_EOR X16 X19 X23 *)
  w 0xfa160153;         (* arm_SBCS X19 X10 X22 *)
  w 0xca1700d6;         (* arm_EOR X22 X6 X23 *)
  w 0xca170108;         (* arm_EOR X8 X8 X23 *)
  w 0xfa0c0226;         (* arm_SBCS X6 X17 X12 *)
  w 0xfa1901ad;         (* arm_SBCS X13 X13 X25 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0xeb11014a;         (* arm_SUBS X10 X10 X17 *)
  w 0xda8a2551;         (* arm_CNEG X17 X10 Condition_CC *)
  w 0xda9f23f9;         (* arm_CSETM X25 Condition_CC *)
  w 0xeb050285;         (* arm_SUBS X5 X20 X5 *)
  w 0xca0c026a;         (* arm_EOR X10 X19 X12 *)
  w 0xda8524b3;         (* arm_CNEG X19 X5 Condition_CC *)
  w 0xca1701f4;         (* arm_EOR X20 X15 X23 *)
  w 0xca0c02b5;         (* arm_EOR X21 X21 X12 *)
  w 0xda99232f;         (* arm_CINV X15 X25 Condition_CC *)
  w 0x9b137e39;         (* arm_MUL X25 X17 X19 *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa1702c5;         (* arm_SBCS X5 X22 X23 *)
  w 0xca0c00c6;         (* arm_EOR X6 X6 X12 *)
  w 0xfa170294;         (* arm_SBCS X20 X20 X23 *)
  w 0xca0c01b6;         (* arm_EOR X22 X13 X12 *)
  w 0xda170108;         (* arm_SBC X8 X8 X23 *)
  w 0xeb0c02b5;         (* arm_SUBS X21 X21 X12 *)
  w 0x9bd37e33;         (* arm_UMULH X19 X17 X19 *)
  w 0xfa0c014a;         (* arm_SBCS X10 X10 X12 *)
  w 0xfa0c00d1;         (* arm_SBCS X17 X6 X12 *)
  w 0xca0f0266;         (* arm_EOR X6 X19 X15 *)
  w 0xca0f0333;         (* arm_EOR X19 X25 X15 *)
  w 0x9bd47e39;         (* arm_UMULH X25 X17 X20 *)
  w 0xda0c02cd;         (* arm_SBC X13 X22 X12 *)
  w 0xb10005ff;         (* arm_CMN X15 (rvalue (word 1)) *)
  w 0xba1301d6;         (* arm_ADCS X22 X14 X19 *)
  w 0xba060353;         (* arm_ADCS X19 X26 X6 *)
  w 0xa9406be6;         (* arm_LDP X6 X26 SP (Immediate_Offset (iword (&0))) *)
  w 0xba0f030e;         (* arm_ADCS X14 X24 X15 *)
  w 0x9bd07eb8;         (* arm_UMULH X24 X21 X16 *)
  w 0xba0f00e7;         (* arm_ADCS X7 X7 X15 *)
  w 0x9a0f008f;         (* arm_ADC X15 X4 X15 *)
  w 0xab060124;         (* arm_ADDS X4 X9 X6 *)
  w 0xca0c02e9;         (* arm_EOR X9 X23 X12 *)
  w 0xba1a006c;         (* arm_ADCS X12 X3 X26 *)
  w 0xa90033e4;         (* arm_STP X4 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9416be4;         (* arm_LDP X4 X26 SP (Immediate_Offset (iword (&16))) *)
  w 0x9bc57d4c;         (* arm_UMULH X12 X10 X5 *)
  w 0xa9425fe6;         (* arm_LDP X6 X23 SP (Immediate_Offset (iword (&32))) *)
  w 0xba040163;         (* arm_ADCS X3 X11 X4 *)
  w 0x9b087da4;         (* arm_MUL X4 X13 X8 *)
  w 0xba1a02da;         (* arm_ADCS X26 X22 X26 *)
  w 0xa9432ff6;         (* arm_LDP X22 X11 SP (Immediate_Offset (iword (&48))) *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0xa9016be3;         (* arm_STP X3 X26 SP (Immediate_Offset (iword (&16))) *)
  w 0x9b057d5a;         (* arm_MUL X26 X10 X5 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xa9023be6;         (* arm_STP X6 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0xf94023e6;         (* arm_LDR X6 SP (Immediate_Offset (word 64)) *)
  w 0xba1600f6;         (* arm_ADCS X22 X7 X22 *)
  w 0xba0b01ee;         (* arm_ADCS X14 X15 X11 *)
  w 0x9b147e2b;         (* arm_MUL X11 X17 X20 *)
  w 0x9a1f00d3;         (* arm_ADC X19 X6 XZR *)
  w 0xa9033bf6;         (* arm_STP X22 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0xab18034e;         (* arm_ADDS X14 X26 X24 *)
  w 0xf90023f3;         (* arm_STR X19 SP (Immediate_Offset (word 64)) *)
  w 0x9bc87db3;         (* arm_UMULH X19 X13 X8 *)
  w 0xba0c0167;         (* arm_ADCS X7 X11 X12 *)
  w 0xba190096;         (* arm_ADCS X22 X4 X25 *)
  w 0x9b107ea6;         (* arm_MUL X6 X21 X16 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb0d022b;         (* arm_SUBS X11 X17 X13 *)
  w 0xda8b256c;         (* arm_CNEG X12 X11 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb140118;         (* arm_SUBS X24 X8 X20 *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xab0601c4;         (* arm_ADDS X4 X14 X6 *)
  w 0xba0e00ee;         (* arm_ADCS X14 X7 X14 *)
  w 0x9b187d83;         (* arm_MUL X3 X12 X24 *)
  w 0xba0702c7;         (* arm_ADCS X7 X22 X7 *)
  w 0xba160276;         (* arm_ADCS X22 X19 X22 *)
  w 0x9bd87d8c;         (* arm_UMULH X12 X12 X24 *)
  w 0x9a1303f8;         (* arm_ADC X24 XZR X19 *)
  w 0xab0601d3;         (* arm_ADDS X19 X14 X6 *)
  w 0xca0b0063;         (* arm_EOR X3 X3 X11 *)
  w 0xba0400fa;         (* arm_ADCS X26 X7 X4 *)
  w 0xba0e02ce;         (* arm_ADCS X14 X22 X14 *)
  w 0xba070319;         (* arm_ADCS X25 X24 X7 *)
  w 0xba1603f7;         (* arm_ADCS X23 XZR X22 *)
  w 0xca0b0187;         (* arm_EOR X7 X12 X11 *)
  w 0x9a1803ec;         (* arm_ADC X12 XZR X24 *)
  w 0xeb0a02b6;         (* arm_SUBS X22 X21 X10 *)
  w 0xda9626d8;         (* arm_CNEG X24 X22 Condition_CC *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xeb1000af;         (* arm_SUBS X15 X5 X16 *)
  w 0xda9622d6;         (* arm_CINV X22 X22 Condition_CC *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba030323;         (* arm_ADCS X3 X25 X3 *)
  w 0x9b0f7f19;         (* arm_MUL X25 X24 X15 *)
  w 0xba0702f7;         (* arm_ADCS X23 X23 X7 *)
  w 0x9a0b018b;         (* arm_ADC X11 X12 X11 *)
  w 0xeb0d0147;         (* arm_SUBS X7 X10 X13 *)
  w 0x9bcf7f0f;         (* arm_UMULH X15 X24 X15 *)
  w 0xda8724ec;         (* arm_CNEG X12 X7 Condition_CC *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0xca160338;         (* arm_EOR X24 X25 X22 *)
  w 0xca1601f9;         (* arm_EOR X25 X15 X22 *)
  w 0xb10006df;         (* arm_CMN X22 (rvalue (word 1)) *)
  w 0xba180098;         (* arm_ADCS X24 X4 X24 *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0xba16034f;         (* arm_ADCS X15 X26 X22 *)
  w 0xba1601c4;         (* arm_ADCS X4 X14 X22 *)
  w 0xba16007a;         (* arm_ADCS X26 X3 X22 *)
  w 0xba1602f9;         (* arm_ADCS X25 X23 X22 *)
  w 0x9a160177;         (* arm_ADC X23 X11 X22 *)
  w 0xeb1102ae;         (* arm_SUBS X14 X21 X17 *)
  w 0xda8e25c3;         (* arm_CNEG X3 X14 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb05010e;         (* arm_SUBS X14 X8 X5 *)
  w 0xda8e25ce;         (* arm_CNEG X14 X14 Condition_CC *)
  w 0xda8720e7;         (* arm_CINV X7 X7 Condition_CC *)
  w 0xeb0d02ad;         (* arm_SUBS X13 X21 X13 *)
  w 0xda8d25b5;         (* arm_CNEG X21 X13 Condition_CC *)
  w 0xda9f23ed;         (* arm_CSETM X13 Condition_CC *)
  w 0x9b0e7d96;         (* arm_MUL X22 X12 X14 *)
  w 0xeb100108;         (* arm_SUBS X8 X8 X16 *)
  w 0xda8d21ad;         (* arm_CINV X13 X13 Condition_CC *)
  w 0x9bce7d8e;         (* arm_UMULH X14 X12 X14 *)
  w 0xda88250c;         (* arm_CNEG X12 X8 Condition_CC *)
  w 0xeb100288;         (* arm_SUBS X8 X20 X16 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0xda8b2170;         (* arm_CINV X16 X11 Condition_CC *)
  w 0xca0702d6;         (* arm_EOR X22 X22 X7 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0xca0701ce;         (* arm_EOR X14 X14 X7 *)
  w 0xba160084;         (* arm_ADCS X4 X4 X22 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0xba0e0356;         (* arm_ADCS X22 X26 X14 *)
  w 0xba07032e;         (* arm_ADCS X14 X25 X7 *)
  w 0xca090319;         (* arm_EOR X25 X24 X9 *)
  w 0x9a0702fa;         (* arm_ADC X26 X23 X7 *)
  w 0x9bc87c67;         (* arm_UMULH X7 X3 X8 *)
  w 0xeb110151;         (* arm_SUBS X17 X10 X17 *)
  w 0xda912638;         (* arm_CNEG X24 X17 Condition_CC *)
  w 0xca100163;         (* arm_EOR X3 X11 X16 *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb050294;         (* arm_SUBS X20 X20 X5 *)
  w 0xda942685;         (* arm_CNEG X5 X20 Condition_CC *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0x9b0c7eb1;         (* arm_MUL X17 X21 X12 *)
  w 0xca1000e8;         (* arm_EOR X8 X7 X16 *)
  w 0xba03026a;         (* arm_ADCS X10 X19 X3 *)
  w 0x92402133;         (* arm_AND X19 X9 (rvalue (word 511)) *)
  w 0xba0801f4;         (* arm_ADCS X20 X15 X8 *)
  w 0x9bcc7eaf;         (* arm_UMULH X15 X21 X12 *)
  w 0xca09014c;         (* arm_EOR X12 X10 X9 *)
  w 0xca0900c8;         (* arm_EOR X8 X6 X9 *)
  w 0xba100086;         (* arm_ADCS X6 X4 X16 *)
  w 0xba1002c4;         (* arm_ADCS X4 X22 X16 *)
  w 0xba1001d5;         (* arm_ADCS X21 X14 X16 *)
  w 0x9a100347;         (* arm_ADC X7 X26 X16 *)
  w 0x9b057f0a;         (* arm_MUL X10 X24 X5 *)
  w 0xb10005bf;         (* arm_CMN X13 (rvalue (word 1)) *)
  w 0xa9403823;         (* arm_LDP X3 X14 X1 (Immediate_Offset (iword (&0))) *)
  w 0xca0d0231;         (* arm_EOR X17 X17 X13 *)
  w 0x9bc57f05;         (* arm_UMULH X5 X24 X5 *)
  w 0xba110294;         (* arm_ADCS X20 X20 X17 *)
  w 0xca0d01f1;         (* arm_EOR X17 X15 X13 *)
  w 0xba1100d0;         (* arm_ADCS X16 X6 X17 *)
  w 0xca0b0156;         (* arm_EOR X22 X10 X11 *)
  w 0xba0d0097;         (* arm_ADCS X23 X4 X13 *)
  w 0x93c3d1ca;         (* arm_EXTR X10 X14 X3 52 *)
  w 0x9240cc7a;         (* arm_AND X26 X3 (rvalue (word 4503599627370495)) *)
  w 0xba0d02b8;         (* arm_ADCS X24 X21 X13 *)
  w 0x9240cd4f;         (* arm_AND X15 X10 (rvalue (word 4503599627370495)) *)
  w 0x9a0d00e6;         (* arm_ADC X6 X7 X13 *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba160291;         (* arm_ADCS X17 X20 X22 *)
  w 0xca0b00a4;         (* arm_EOR X4 X5 X11 *)
  w 0xa9402bf5;         (* arm_LDP X21 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xba040207;         (* arm_ADCS X7 X16 X4 *)
  w 0xca090230;         (* arm_EOR X16 X17 X9 *)
  w 0xca0900ed;         (* arm_EOR X13 X7 X9 *)
  w 0xa94147e3;         (* arm_LDP X3 X17 SP (Immediate_Offset (iword (&16))) *)
  w 0xba0b02e7;         (* arm_ADCS X7 X23 X11 *)
  w 0xca0900f7;         (* arm_EOR X23 X7 X9 *)
  w 0xa9425be5;         (* arm_LDP X5 X22 SP (Immediate_Offset (iword (&32))) *)
  w 0xba0b0307;         (* arm_ADCS X7 X24 X11 *)
  w 0x9a0b00d8;         (* arm_ADC X24 X6 X11 *)
  w 0xf9402046;         (* arm_LDR X6 X2 (Immediate_Offset (word 64)) *)
  w 0xab150114;         (* arm_ADDS X20 X8 X21 *)
  w 0xd377da8b;         (* arm_LSL X11 X20 9 *)
  w 0xca0900e4;         (* arm_EOR X4 X7 X9 *)
  w 0xaa130167;         (* arm_ORR X7 X11 X19 *)
  w 0xca090308;         (* arm_EOR X8 X24 X9 *)
  w 0xba0a032b;         (* arm_ADCS X11 X25 X10 *)
  w 0x9b1a7cda;         (* arm_MUL X26 X6 X26 *)
  w 0xa94363f3;         (* arm_LDP X19 X24 SP (Immediate_Offset (iword (&48))) *)
  w 0xba03018c;         (* arm_ADCS X12 X12 X3 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0xba0501a9;         (* arm_ADCS X9 X13 X5 *)
  w 0xf94023f9;         (* arm_LDR X25 SP (Immediate_Offset (word 64)) *)
  w 0x93d4dd74;         (* arm_EXTR X20 X11 X20 55 *)
  w 0xba1602ed;         (* arm_ADCS X13 X23 X22 *)
  w 0xba130084;         (* arm_ADCS X4 X4 X19 *)
  w 0x93cbdd97;         (* arm_EXTR X23 X12 X11 55 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x9a1f032b;         (* arm_ADC X11 X25 XZR *)
  w 0xab150135;         (* arm_ADDS X21 X9 X21 *)
  w 0x93ccde09;         (* arm_EXTR X9 X16 X12 55 *)
  w 0xd377fe0c;         (* arm_LSR X12 X16 55 *)
  w 0xba0a01aa;         (* arm_ADCS X10 X13 X10 *)
  w 0x9b0f7ccf;         (* arm_MUL X15 X6 X15 *)
  w 0xba03008d;         (* arm_ADCS X13 X4 X3 *)
  w 0xa9401050;         (* arm_LDP X16 X4 X2 (Immediate_Offset (iword (&0))) *)
  w 0xf9402023;         (* arm_LDR X3 X1 (Immediate_Offset (word 64)) *)
  w 0xba110111;         (* arm_ADCS X17 X8 X17 *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0xba1402d4;         (* arm_ADCS X20 X22 X20 *)
  w 0xba170268;         (* arm_ADCS X8 X19 X23 *)
  w 0x9240ce16;         (* arm_AND X22 X16 (rvalue (word 4503599627370495)) *)
  w 0xa9411c33;         (* arm_LDP X19 X7 X1 (Immediate_Offset (iword (&16))) *)
  w 0xba090309;         (* arm_ADCS X9 X24 X9 *)
  w 0x93d0d098;         (* arm_EXTR X24 X4 X16 52 *)
  w 0x9a190190;         (* arm_ADC X16 X12 X25 *)
  w 0x9b167c76;         (* arm_MUL X22 X3 X22 *)
  w 0x9240cf19;         (* arm_AND X25 X24 (rvalue (word 4503599627370495)) *)
  w 0x93cea26e;         (* arm_EXTR X14 X19 X14 40 *)
  w 0x9240cdcc;         (* arm_AND X12 X14 (rvalue (word 4503599627370495)) *)
  w 0x93d370f7;         (* arm_EXTR X23 X7 X19 28 *)
  w 0xa9416053;         (* arm_LDP X19 X24 X2 (Immediate_Offset (iword (&16))) *)
  w 0x9b197c6e;         (* arm_MUL X14 X3 X25 *)
  w 0x9240cef7;         (* arm_AND X23 X23 (rvalue (word 4503599627370495)) *)
  w 0x8b160356;         (* arm_ADD X22 X26 X22 *)
  w 0xd3503d6b;         (* arm_LSL X11 X11 48 *)
  w 0xd374feda;         (* arm_LSR X26 X22 52 *)
  w 0xd374ced9;         (* arm_LSL X25 X22 12 *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0x93c4a26c;         (* arm_EXTR X12 X19 X4 40 *)
  w 0x8b0e01e4;         (* arm_ADD X4 X15 X14 *)
  w 0x9b177ccf;         (* arm_MUL X15 X6 X23 *)
  w 0x8b1a0084;         (* arm_ADD X4 X4 X26 *)
  w 0x93d37317;         (* arm_EXTR X23 X24 X19 28 *)
  w 0xa9424c2e;         (* arm_LDP X14 X19 X1 (Immediate_Offset (iword (&32))) *)
  w 0x9240cd9a;         (* arm_AND X26 X12 (rvalue (word 4503599627370495)) *)
  w 0x93d9308c;         (* arm_EXTR X12 X4 X25 12 *)
  w 0x9240cef9;         (* arm_AND X25 X23 (rvalue (word 4503599627370495)) *)
  w 0xab0c02b5;         (* arm_ADDS X21 X21 X12 *)
  w 0x9b1a7c6c;         (* arm_MUL X12 X3 X26 *)
  w 0x93c741d7;         (* arm_EXTR X23 X14 X7 16 *)
  w 0x9240cef7;         (* arm_AND X23 X23 (rvalue (word 4503599627370495)) *)
  w 0x9b197c67;         (* arm_MUL X7 X3 X25 *)
  w 0xa9426859;         (* arm_LDP X25 X26 X2 (Immediate_Offset (iword (&32))) *)
  w 0x8b0c02cc;         (* arm_ADD X12 X22 X12 *)
  w 0x93cee276;         (* arm_EXTR X22 X19 X14 56 *)
  w 0x9b177cd7;         (* arm_MUL X23 X6 X23 *)
  w 0xd344fdce;         (* arm_LSR X14 X14 4 *)
  w 0x93d84338;         (* arm_EXTR X24 X25 X24 16 *)
  w 0x8b0701e7;         (* arm_ADD X7 X15 X7 *)
  w 0x9240cf0f;         (* arm_AND X15 X24 (rvalue (word 4503599627370495)) *)
  w 0x9240ced6;         (* arm_AND X22 X22 (rvalue (word 4503599627370495)) *)
  w 0xd374fc98;         (* arm_LSR X24 X4 52 *)
  w 0x9b0f7c6f;         (* arm_MUL X15 X3 X15 *)
  w 0x9240cdce;         (* arm_AND X14 X14 (rvalue (word 4503599627370495)) *)
  w 0x8b18018c;         (* arm_ADD X12 X12 X24 *)
  w 0xd374cc98;         (* arm_LSL X24 X4 12 *)
  w 0xd374fd84;         (* arm_LSR X4 X12 52 *)
  w 0x93d86198;         (* arm_EXTR X24 X12 X24 24 *)
  w 0xba18014a;         (* arm_ADCS X10 X10 X24 *)
  w 0xd374cd98;         (* arm_LSL X24 X12 12 *)
  w 0x8b0400ec;         (* arm_ADD X12 X7 X4 *)
  w 0x9b167cd6;         (* arm_MUL X22 X6 X22 *)
  w 0x8b0f02e4;         (* arm_ADD X4 X23 X15 *)
  w 0x93d89187;         (* arm_EXTR X7 X12 X24 36 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0xd374cd8f;         (* arm_LSL X15 X12 12 *)
  w 0x8b0b0087;         (* arm_ADD X7 X4 X11 *)
  w 0xd374fd98;         (* arm_LSR X24 X12 52 *)
  w 0xa9432c57;         (* arm_LDP X23 X11 X2 (Immediate_Offset (iword (&48))) *)
  w 0x8b1800e4;         (* arm_ADD X4 X7 X24 *)
  w 0x9b0e7ccc;         (* arm_MUL X12 X6 X14 *)
  w 0x93d9e347;         (* arm_EXTR X7 X26 X25 56 *)
  w 0x93cfc08e;         (* arm_EXTR X14 X4 X15 48 *)
  w 0x9240cce2;         (* arm_AND X2 X7 (rvalue (word 4503599627370495)) *)
  w 0x93d78178;         (* arm_EXTR X24 X11 X23 32 *)
  w 0xa9431c2f;         (* arm_LDP X15 X7 X1 (Immediate_Offset (iword (&48))) *)
  w 0x9240cf01;         (* arm_AND X1 X24 (rvalue (word 4503599627370495)) *)
  w 0xd374fc98;         (* arm_LSR X24 X4 52 *)
  w 0x9b027c62;         (* arm_MUL X2 X3 X2 *)
  w 0x93dab2fa;         (* arm_EXTR X26 X23 X26 44 *)
  w 0xd344ff37;         (* arm_LSR X23 X25 4 *)
  w 0x9240cef7;         (* arm_AND X23 X23 (rvalue (word 4503599627370495)) *)
  w 0x9240cf59;         (* arm_AND X25 X26 (rvalue (word 4503599627370495)) *)
  w 0x93cf80fa;         (* arm_EXTR X26 X7 X15 32 *)
  w 0x93d3b1f3;         (* arm_EXTR X19 X15 X19 44 *)
  w 0x9b177c77;         (* arm_MUL X23 X3 X23 *)
  w 0x9240cf4f;         (* arm_AND X15 X26 (rvalue (word 4503599627370495)) *)
  w 0xd374cc9a;         (* arm_LSL X26 X4 12 *)
  w 0x9240ce64;         (* arm_AND X4 X19 (rvalue (word 4503599627370495)) *)
  w 0xd354fd6b;         (* arm_LSR X11 X11 20 *)
  w 0x9b047cd3;         (* arm_MUL X19 X6 X4 *)
  w 0xba0e0231;         (* arm_ADCS X17 X17 X14 *)
  w 0x8b0202ce;         (* arm_ADD X14 X22 X2 *)
  w 0x8b170196;         (* arm_ADD X22 X12 X23 *)
  w 0xd354fce7;         (* arm_LSR X7 X7 20 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0x93daf2c2;         (* arm_EXTR X2 X22 X26 60 *)
  w 0x9b197c78;         (* arm_MUL X24 X3 X25 *)
  w 0xd374fed6;         (* arm_LSR X22 X22 52 *)
  w 0x8b1601ce;         (* arm_ADD X14 X14 X22 *)
  w 0xd378dc56;         (* arm_LSL X22 X2 8 *)
  w 0x93d621d6;         (* arm_EXTR X22 X14 X22 8 *)
  w 0xd374cdc2;         (* arm_LSL X2 X14 12 *)
  w 0x9b017c61;         (* arm_MUL X1 X3 X1 *)
  w 0xba1600ac;         (* arm_ADCS X12 X5 X22 *)
  w 0x9b0f7cc5;         (* arm_MUL X5 X6 X15 *)
  w 0x8a0d015a;         (* arm_AND X26 X10 X13 *)
  w 0x8a110344;         (* arm_AND X4 X26 X17 *)
  w 0x8b180277;         (* arm_ADD X23 X19 X24 *)
  w 0xd374fdce;         (* arm_LSR X14 X14 52 *)
  w 0x9b0b7c76;         (* arm_MUL X22 X3 X11 *)
  w 0x8b0e02eb;         (* arm_ADD X11 X23 X14 *)
  w 0x93c25179;         (* arm_EXTR X25 X11 X2 20 *)
  w 0xd374cd73;         (* arm_LSL X19 X11 12 *)
  w 0xba190299;         (* arm_ADCS X25 X20 X25 *)
  w 0x8a0c008e;         (* arm_AND X14 X4 X12 *)
  w 0x8b0100a1;         (* arm_ADD X1 X5 X1 *)
  w 0x8a1901ce;         (* arm_AND X14 X14 X25 *)
  w 0x9b077ccf;         (* arm_MUL X15 X6 X7 *)
  w 0x8b1601fa;         (* arm_ADD X26 X15 X22 *)
  w 0x9b037cc6;         (* arm_MUL X6 X6 X3 *)
  w 0xd374fd76;         (* arm_LSR X22 X11 52 *)
  w 0x8b160024;         (* arm_ADD X4 X1 X22 *)
  w 0xd374fc81;         (* arm_LSR X1 X4 52 *)
  w 0x93d38083;         (* arm_EXTR X3 X4 X19 32 *)
  w 0xd374cc8f;         (* arm_LSL X15 X4 12 *)
  w 0x8b010347;         (* arm_ADD X7 X26 X1 *)
  w 0xba030117;         (* arm_ADCS X23 X8 X3 *)
  w 0x93cfb0f4;         (* arm_EXTR X20 X7 X15 44 *)
  w 0x8a1701c3;         (* arm_AND X3 X14 X23 *)
  w 0xd36cfcf3;         (* arm_LSR X19 X7 44 *)
  w 0xba140127;         (* arm_ADCS X7 X9 X20 *)
  w 0x8b1300cb;         (* arm_ADD X11 X6 X19 *)
  w 0x9a0b0204;         (* arm_ADC X4 X16 X11 *)
  w 0xd349fc8e;         (* arm_LSR X14 X4 9 *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0x8a07006f;         (* arm_AND X15 X3 X7 *)
  w 0xb277d883;         (* arm_ORR X3 X4 (rvalue (word 18446744073709551104)) *)
  w 0xba0e02bf;         (* arm_ADCS XZR X21 X14 *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f007f;         (* arm_ADCS XZR X3 XZR *)
  w 0xba0e02ab;         (* arm_ADCS X11 X21 X14 *)
  w 0x9240216e;         (* arm_AND X14 X11 (rvalue (word 511)) *)
  w 0xba1f0141;         (* arm_ADCS X1 X10 XZR *)
  w 0x93cb242a;         (* arm_EXTR X10 X1 X11 9 *)
  w 0xf900200e;         (* arm_STR X14 X0 (Immediate_Offset (word 64)) *)
  w 0xba1f01ae;         (* arm_ADCS X14 X13 XZR *)
  w 0x93c125cb;         (* arm_EXTR X11 X14 X1 9 *)
  w 0xba1f0221;         (* arm_ADCS X1 X17 XZR *)
  w 0x93ce2424;         (* arm_EXTR X4 X1 X14 9 *)
  w 0xa9002c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&0))) *)
  w 0xba1f018b;         (* arm_ADCS X11 X12 XZR *)
  w 0x93c1256e;         (* arm_EXTR X14 X11 X1 9 *)
  w 0xba1f032a;         (* arm_ADCS X10 X25 XZR *)
  w 0x93cb254b;         (* arm_EXTR X11 X10 X11 9 *)
  w 0xa9013804;         (* arm_STP X4 X14 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba1f02ee;         (* arm_ADCS X14 X23 XZR *)
  w 0x93ca25ca;         (* arm_EXTR X10 X14 X10 9 *)
  w 0xba1f00e1;         (* arm_ADCS X1 X7 XZR *)
  w 0xa902280b;         (* arm_STP X11 X10 X0 (Immediate_Offset (iword (&32))) *)
  w 0x93ce242e;         (* arm_EXTR X14 X1 X14 9 *)
  w 0x9a1f006a;         (* arm_ADC X10 X3 XZR *)
  w 0x93c1255a;         (* arm_EXTR X26 X10 X1 9 *)
  w 0xa903680e;         (* arm_STP X14 X26 X0 (Immediate_Offset (iword (&48))) *)
  w 0x910143ff;         (* arm_ADD SP SP (rvalue (word 80)) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0x3dc00837;         (* arm_LDR Q23 X1 (Immediate_Offset (word 32)) *)
  w 0xa9420829;         (* arm_LDP X9 X2 X1 (Immediate_Offset (iword (&32))) *)
  w 0x3dc00830;         (* arm_LDR Q16 X1 (Immediate_Offset (word 32)) *)
  w 0x3dc00c34;         (* arm_LDR Q20 X1 (Immediate_Offset (word 48)) *)
  w 0xa9433426;         (* arm_LDP X6 X13 X1 (Immediate_Offset (iword (&48))) *)
  w 0x4ea00ae2;         (* arm_REV64_VEC Q2 Q23 32 *)
  w 0x9b027d2e;         (* arm_MUL X14 X9 X2 *)
  w 0x3dc00c3f;         (* arm_LDR Q31 X1 (Immediate_Offset (word 48)) *)
  w 0xeb020136;         (* arm_SUBS X22 X9 X2 *)
  w 0x4e975afa;         (* arm_UZP2 Q26 Q23 Q23 32 *)
  w 0x4eb09c5e;         (* arm_MUL_VEC Q30 Q2 Q16 32 128 *)
  w 0x0ea12a80;         (* arm_XTN Q0 Q20 32 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0x0ea12a15;         (* arm_XTN Q21 Q16 32 *)
  w 0x0ea12af7;         (* arm_XTN Q23 Q23 32 *)
  w 0x9bc67d2a;         (* arm_UMULH X10 X9 X6 *)
  w 0x4ea00bfb;         (* arm_REV64_VEC Q27 Q31 32 *)
  w 0x2ebac2a2;         (* arm_UMULL_VEC Q2 Q21 Q26 32 *)
  w 0xda9626d7;         (* arm_CNEG X23 X22 Condition_CC *)
  w 0x6ea02bd9;         (* arm_UADDLP Q25 Q30 32 *)
  w 0x2eb7c2b2;         (* arm_UMULL_VEC Q18 Q21 Q23 32 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0x4eb49f66;         (* arm_MUL_VEC Q6 Q27 Q20 32 128 *)
  w 0x4e945a91;         (* arm_UZP2 Q17 Q20 Q20 32 *)
  w 0x4f605734;         (* arm_SHL_VEC Q20 Q25 32 64 128 *)
  w 0x4e9f5bfb;         (* arm_UZP2 Q27 Q31 Q31 32 *)
  w 0x9b0d7c50;         (* arm_MUL X16 X2 X13 *)
  w 0x2eb782b4;         (* arm_UMLAL_VEC Q20 Q21 Q23 32 *)
  w 0x6f601642;         (* arm_USRA_VEC Q2 Q18 32 64 128 *)
  w 0xab0a02c8;         (* arm_ADDS X8 X22 X10 *)
  w 0x2ebbc239;         (* arm_UMULL_VEC Q25 Q17 Q27 32 *)
  w 0x0ea12bff;         (* arm_XTN Q31 Q31 32 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0x9a1f0143;         (* arm_ADC X3 X10 XZR *)
  w 0x9bcd7c55;         (* arm_UMULH X21 X2 X13 *)
  w 0x4e905a15;         (* arm_UZP2 Q21 Q16 Q16 32 *)
  w 0x2ebbc012;         (* arm_UMULL_VEC Q18 Q0 Q27 32 *)
  w 0xeb0601b3;         (* arm_SUBS X19 X13 X6 *)
  w 0x4e211c47;         (* arm_AND_VEC Q7 Q2 Q1 128 *)
  w 0x2ebfc01b;         (* arm_UMULL_VEC Q27 Q0 Q31 32 *)
  w 0xda932674;         (* arm_CNEG X20 X19 Condition_CC *)
  w 0x6f00e5fe;         (* arm_MOVI Q30 (word 4294967295) *)
  w 0x2ebac2b0;         (* arm_UMULL_VEC Q16 Q21 Q26 32 *)
  w 0x2eb782a7;         (* arm_UMLAL_VEC Q7 Q21 Q23 32 *)
  w 0x9b147ef3;         (* arm_MUL X19 X23 X20 *)
  w 0xda8c2187;         (* arm_CINV X7 X12 Condition_CC *)
  w 0x6ea028c6;         (* arm_UADDLP Q6 Q6 32 *)
  w 0xca07026c;         (* arm_EOR X12 X19 X7 *)
  w 0xab10010b;         (* arm_ADDS X11 X8 X16 *)
  w 0x9bd47eea;         (* arm_UMULH X10 X23 X20 *)
  w 0x3dc00021;         (* arm_LDR Q1 X1 (Immediate_Offset (word 0)) *)
  w 0x6f601450;         (* arm_USRA_VEC Q16 Q2 32 64 128 *)
  w 0xba150073;         (* arm_ADCS X19 X3 X21 *)
  w 0x4f6054c2;         (* arm_SHL_VEC Q2 Q6 32 64 128 *)
  w 0x9a1f02b4;         (* arm_ADC X20 X21 XZR *)
  w 0xab100271;         (* arm_ADDS X17 X19 X16 *)
  w 0x6f601772;         (* arm_USRA_VEC Q18 Q27 32 64 128 *)
  w 0x9a1f0293;         (* arm_ADC X19 X20 XZR *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0x2ebf8002;         (* arm_UMLAL_VEC Q2 Q0 Q31 32 *)
  w 0x9bc27d30;         (* arm_UMULH X16 X9 X2 *)
  w 0xba0c0168;         (* arm_ADCS X8 X11 X12 *)
  w 0x6f6014f0;         (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  w 0xf940202c;         (* arm_LDR X12 X1 (Immediate_Offset (word 64)) *)
  w 0xca070154;         (* arm_EOR X20 X10 X7 *)
  w 0x9bcd7cca;         (* arm_UMULH X10 X6 X13 *)
  w 0x4e083c57;         (* arm_UMOV X23 Q2 0 8 *)
  w 0x4e183c43;         (* arm_UMOV X3 Q2 1 8 *)
  w 0xba140235;         (* arm_ADCS X21 X17 X20 *)
  w 0x6f601659;         (* arm_USRA_VEC Q25 Q18 32 64 128 *)
  w 0x4e3e1e57;         (* arm_AND_VEC Q23 Q18 Q30 128 *)
  w 0x9a070267;         (* arm_ADC X7 X19 X7 *)
  w 0xab1602d6;         (* arm_ADDS X22 X22 X22 *)
  w 0x3dc00427;         (* arm_LDR Q7 X1 (Immediate_Offset (word 16)) *)
  w 0xba080111;         (* arm_ADCS X17 X8 X8 *)
  w 0x2ebf8237;         (* arm_UMLAL_VEC Q23 Q17 Q31 32 *)
  w 0x4e083e13;         (* arm_UMOV X19 Q16 0 8 *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x3dc00024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 0)) *)
  w 0x6f6016f9;         (* arm_USRA_VEC Q25 Q23 32 64 128 *)
  w 0x8b0c0185;         (* arm_ADD X5 X12 X12 *)
  w 0xba1502af;         (* arm_ADCS X15 X21 X21 *)
  w 0x3dc0003c;         (* arm_LDR Q28 X1 (Immediate_Offset (word 0)) *)
  w 0x4e183e8c;         (* arm_UMOV X12 Q20 1 8 *)
  w 0xba0700f8;         (* arm_ADCS X24 X7 X7 *)
  w 0x4e183e15;         (* arm_UMOV X21 Q16 1 8 *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xab0e0273;         (* arm_ADDS X19 X19 X14 *)
  w 0x3dc00432;         (* arm_LDR Q18 X1 (Immediate_Offset (word 16)) *)
  w 0x0ea1283a;         (* arm_XTN Q26 Q1 32 *)
  w 0xba100188;         (* arm_ADCS X8 X12 X16 *)
  w 0x9a1f02b5;         (* arm_ADC X21 X21 XZR *)
  w 0xab0e0267;         (* arm_ADDS X7 X19 X14 *)
  w 0x0ea128f7;         (* arm_XTN Q23 Q7 32 *)
  w 0x4ea00b95;         (* arm_REV64_VEC Q21 Q28 32 *)
  w 0xba10010c;         (* arm_ADCS X12 X8 X16 *)
  w 0xa9404c34;         (* arm_LDP X20 X19 X1 (Immediate_Offset (iword (&0))) *)
  w 0x4e183f30;         (* arm_UMOV X16 Q25 1 8 *)
  w 0x0ea12b96;         (* arm_XTN Q22 Q28 32 *)
  w 0x9a1f02ae;         (* arm_ADC X14 X21 XZR *)
  w 0xab0c02c8;         (* arm_ADDS X8 X22 X12 *)
  w 0x4e9c5b98;         (* arm_UZP2 Q24 Q28 Q28 32 *)
  w 0x4ea00a5c;         (* arm_REV64_VEC Q28 Q18 32 *)
  w 0x9b0d7ccc;         (* arm_MUL X12 X6 X13 *)
  w 0x4ea19eb0;         (* arm_MUL_VEC Q16 Q21 Q1 32 128 *)
  w 0x0f2084ff;         (* arm_SHRN Q31 Q7 32 32 *)
  w 0xba0e0236;         (* arm_ADCS X22 X17 X14 *)
  w 0x4e083f2e;         (* arm_UMOV X14 Q25 0 8 *)
  w 0x9240ce95;         (* arm_AND X21 X20 (rvalue (word 4503599627370495)) *)
  w 0x2eb8c351;         (* arm_UMULL_VEC Q17 Q26 Q24 32 *)
  w 0x3dc00822;         (* arm_LDR Q2 X1 (Immediate_Offset (word 32)) *)
  w 0xba1f01f1;         (* arm_ADCS X17 X15 XZR *)
  w 0x3dc00c3e;         (* arm_LDR Q30 X1 (Immediate_Offset (word 48)) *)
  w 0x2eb6c347;         (* arm_UMULL_VEC Q7 Q26 Q22 32 *)
  w 0xba1f030f;         (* arm_ADCS X15 X24 XZR *)
  w 0x3dc00420;         (* arm_LDR Q0 X1 (Immediate_Offset (word 16)) *)
  w 0x6f00e5e6;         (* arm_MOVI Q6 (word 4294967295) *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0xab0c01ce;         (* arm_ADDS X14 X14 X12 *)
  w 0x4e841a5b;         (* arm_UZP1 Q27 Q18 Q4 32 *)
  w 0x4e815833;         (* arm_UZP2 Q19 Q1 Q1 32 *)
  w 0xba0a0078;         (* arm_ADCS X24 X3 X10 *)
  w 0x9b157ca3;         (* arm_MUL X3 X5 X21 *)
  w 0x2ebfc2fd;         (* arm_UMULL_VEC Q29 Q23 Q31 32 *)
  w 0x3dc00025;         (* arm_LDR Q5 X1 (Immediate_Offset (word 0)) *)
  w 0x9a1f0215;         (* arm_ADC X21 X16 XZR *)
  w 0xab0c01d0;         (* arm_ADDS X16 X14 X12 *)
  w 0x93d4d26c;         (* arm_EXTR X12 X19 X20 52 *)
  w 0x2eb8c272;         (* arm_UMULL_VEC Q18 Q19 Q24 32 *)
  w 0xba0a0318;         (* arm_ADCS X24 X24 X10 *)
  w 0x9240cd8a;         (* arm_AND X10 X12 (rvalue (word 4503599627370495)) *)
  w 0xa941302e;         (* arm_LDP X14 X12 X1 (Immediate_Offset (iword (&16))) *)
  w 0x6f6014f1;         (* arm_USRA_VEC Q17 Q7 32 64 128 *)
  w 0x9a1f02b5;         (* arm_ADC X21 X21 XZR *)
  w 0xab1102f7;         (* arm_ADDS X23 X23 X17 *)
  w 0x9b0a7cb1;         (* arm_MUL X17 X5 X10 *)
  w 0x4f6157b5;         (* arm_SHL_VEC Q21 Q29 33 64 128 *)
  w 0xd374cc6a;         (* arm_LSL X10 X3 12 *)
  w 0xd374fc61;         (* arm_LSR X1 X3 52 *)
  w 0x4ea0085d;         (* arm_REV64_VEC Q29 Q2 32 *)
  w 0x6ea02a19;         (* arm_UADDLP Q25 Q16 32 *)
  w 0x8b010231;         (* arm_ADD X17 X17 X1 *)
  w 0xba0f0210;         (* arm_ADCS X16 X16 X15 *)
  w 0x93d3a1c3;         (* arm_EXTR X3 X14 X19 40 *)
  w 0x4e083e8f;         (* arm_UMOV X15 Q20 0 8 *)
  w 0x93ca322a;         (* arm_EXTR X10 X17 X10 12 *)
  w 0x9240cc63;         (* arm_AND X3 X3 (rvalue (word 4503599627370495)) *)
  w 0x4f605723;         (* arm_SHL_VEC Q3 Q25 32 64 128 *)
  w 0x4e261e26;         (* arm_AND_VEC Q6 Q17 Q6 128 *)
  w 0x9b037ca1;         (* arm_MUL X1 X5 X3 *)
  w 0x6f601632;         (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  w 0xba040303;         (* arm_ADCS X3 X24 X4 *)
  w 0x93ce7184;         (* arm_EXTR X4 X12 X14 28 *)
  w 0x2eb68266;         (* arm_UMLAL_VEC Q6 Q19 Q22 32 *)
  w 0x0ea12854;         (* arm_XTN Q20 Q2 32 *)
  w 0x2eb68343;         (* arm_UMLAL_VEC Q3 Q26 Q22 32 *)
  w 0x6f00e5fa;         (* arm_MOVI Q26 (word 4294967295) *)
  w 0xd374fe38;         (* arm_LSR X24 X17 52 *)
  w 0x9240cc84;         (* arm_AND X4 X4 (rvalue (word 4503599627370495)) *)
  w 0x4e825853;         (* arm_UZP2 Q19 Q2 Q2 32 *)
  w 0x8b180021;         (* arm_ADD X1 X1 X24 *)
  w 0x9b047cb8;         (* arm_MUL X24 X5 X4 *)
  w 0xd374ce24;         (* arm_LSL X4 X17 12 *)
  w 0x0ea128b8;         (* arm_XTN Q24 Q5 32 *)
  w 0x93c46031;         (* arm_EXTR X17 X1 X4 24 *)
  w 0x9a1f02b5;         (* arm_ADC X21 X21 XZR *)
  w 0x2eb782f5;         (* arm_UMLAL_VEC Q21 Q23 Q23 32 *)
  w 0xab0a01e4;         (* arm_ADDS X4 X15 X10 *)
  w 0xd374cc2a;         (* arm_LSL X10 X1 12 *)
  w 0xba1100ef;         (* arm_ADCS X15 X7 X17 *)
  w 0x4ea49f97;         (* arm_MUL_VEC Q23 Q28 Q4 32 128 *)
  w 0x92402087;         (* arm_AND X7 X4 (rvalue (word 511)) *)
  w 0xd374fc31;         (* arm_LSR X17 X1 52 *)
  w 0x9bcc7e61;         (* arm_UMULH X1 X19 X12 *)
  w 0x4e8558b1;         (* arm_UZP2 Q17 Q5 Q5 32 *)
  w 0x93c425e4;         (* arm_EXTR X4 X15 X4 9 *)
  w 0x8b110318;         (* arm_ADD X24 X24 X17 *)
  w 0x4ea59fbd;         (* arm_MUL_VEC Q29 Q29 Q5 32 128 *)
  w 0x93ca9311;         (* arm_EXTR X17 X24 X10 36 *)
  w 0x93cc412a;         (* arm_EXTR X10 X9 X12 16 *)
  w 0x4e84189c;         (* arm_UZP1 Q28 Q4 Q4 32 *)
  w 0xba110111;         (* arm_ADCS X17 X8 X17 *)
  w 0x9240cd48;         (* arm_AND X8 X10 (rvalue (word 4503599627370495)) *)
  w 0x2eb4c310;         (* arm_UMULL_VEC Q16 Q24 Q20 32 *)
  w 0x93cf262a;         (* arm_EXTR X10 X17 X15 9 *)
  w 0x9b087caf;         (* arm_MUL X15 X5 X8 *)
  w 0xa9002804;         (* arm_STP X4 X10 X0 (Immediate_Offset (iword (&0))) *)
  w 0xd374cf04;         (* arm_LSL X4 X24 12 *)
  w 0xd344fd28;         (* arm_LSR X8 X9 4 *)
  w 0x6ea02ae4;         (* arm_UADDLP Q4 Q23 32 *)
  w 0x9240cd08;         (* arm_AND X8 X8 (rvalue (word 4503599627370495)) *)
  w 0x2eb3c317;         (* arm_UMULL_VEC Q23 Q24 Q19 32 *)
  w 0x9b087ca8;         (* arm_MUL X8 X5 X8 *)
  w 0x93c9e04a;         (* arm_EXTR X10 X2 X9 56 *)
  w 0xd374ff18;         (* arm_LSR X24 X24 52 *)
  w 0x9240cd4a;         (* arm_AND X10 X10 (rvalue (word 4503599627370495)) *)
  w 0x8b1801ef;         (* arm_ADD X15 X15 X24 *)
  w 0x93c4c1e4;         (* arm_EXTR X4 X15 X4 48 *)
  w 0x9b0a7cb8;         (* arm_MUL X24 X5 X10 *)
  w 0xd374fdea;         (* arm_LSR X10 X15 52 *)
  w 0x6f601617;         (* arm_USRA_VEC Q23 Q16 32 64 128 *)
  w 0x8b0a010a;         (* arm_ADD X10 X8 X10 *)
  w 0x4f605484;         (* arm_SHL_VEC Q4 Q4 32 64 128 *)
  w 0xba0402d6;         (* arm_ADCS X22 X22 X4 *)
  w 0x93c2b0c4;         (* arm_EXTR X4 X6 X2 44 *)
  w 0xd374cdef;         (* arm_LSL X15 X15 12 *)
  w 0xd374fd48;         (* arm_LSR X8 X10 52 *)
  w 0x93cff14f;         (* arm_EXTR X15 X10 X15 60 *)
  w 0x9240cc8a;         (* arm_AND X10 X4 (rvalue (word 4503599627370495)) *)
  w 0x2ebb8384;         (* arm_UMLAL_VEC Q4 Q28 Q27 32 *)
  w 0x8b080308;         (* arm_ADD X8 X24 X8 *)
  w 0x93c681a4;         (* arm_EXTR X4 X13 X6 32 *)
  w 0x9b0a7cb8;         (* arm_MUL X24 X5 X10 *)
  w 0x4e9e5bd0;         (* arm_UZP2 Q16 Q30 Q30 32 *)
  w 0xd378ddea;         (* arm_LSL X10 X15 8 *)
  w 0x4ea00bdc;         (* arm_REV64_VEC Q28 Q30 32 *)
  w 0x9240cc8f;         (* arm_AND X15 X4 (rvalue (word 4503599627370495)) *)
  w 0x93ca2104;         (* arm_EXTR X4 X8 X10 8 *)
  w 0x9b0f7caa;         (* arm_MUL X10 X5 X15 *)
  w 0xd374cd0f;         (* arm_LSL X15 X8 12 *)
  w 0xba0402f7;         (* arm_ADCS X23 X23 X4 *)
  w 0xd374fd04;         (* arm_LSR X4 X8 52 *)
  w 0xd354fda8;         (* arm_LSR X8 X13 20 *)
  w 0x8b040304;         (* arm_ADD X4 X24 X4 *)
  w 0x9b087ca8;         (* arm_MUL X8 X5 X8 *)
  w 0xd374fc98;         (* arm_LSR X24 X4 52 *)
  w 0x93cf508f;         (* arm_EXTR X15 X4 X15 20 *)
  w 0xd374cc84;         (* arm_LSL X4 X4 12 *)
  w 0x8b18014a;         (* arm_ADD X10 X10 X24 *)
  w 0xba0f020f;         (* arm_ADCS X15 X16 X15 *)
  w 0x93c48144;         (* arm_EXTR X4 X10 X4 32 *)
  w 0x9bce7e85;         (* arm_UMULH X5 X20 X14 *)
  w 0xba040063;         (* arm_ADCS X3 X3 X4 *)
  w 0x6f6014d2;         (* arm_USRA_VEC Q18 Q6 32 64 128 *)
  w 0xd374cd50;         (* arm_LSL X16 X10 12 *)
  w 0x93d725f8;         (* arm_EXTR X24 X15 X23 9 *)
  w 0xd374fd4a;         (* arm_LSR X10 X10 52 *)
  w 0x4e80581b;         (* arm_UZP2 Q27 Q0 Q0 32 *)
  w 0x8b0a0108;         (* arm_ADD X8 X8 X10 *)
  w 0x93cf246a;         (* arm_EXTR X10 X3 X15 9 *)
  w 0x93d126c4;         (* arm_EXTR X4 X22 X17 9 *)
  w 0x4e3a1ef9;         (* arm_AND_VEC Q25 Q23 Q26 128 *)
  w 0xd36cfd11;         (* arm_LSR X17 X8 44 *)
  w 0x93d0b10f;         (* arm_EXTR X15 X8 X16 44 *)
  w 0x93d626f0;         (* arm_EXTR X16 X23 X22 9 *)
  w 0x0ea12bc7;         (* arm_XTN Q7 Q30 32 *)
  w 0x4e083c88;         (* arm_UMOV X8 Q4 0 8 *)
  w 0xa9022818;         (* arm_STP X24 X10 X0 (Immediate_Offset (iword (&32))) *)
  w 0x6ea02bbe;         (* arm_UADDLP Q30 Q29 32 *)
  w 0xa9014004;         (* arm_STP X4 X16 X0 (Immediate_Offset (iword (&16))) *)
  w 0x9bd37e98;         (* arm_UMULH X24 X20 X19 *)
  w 0xba0f02af;         (* arm_ADCS X15 X21 X15 *)
  w 0x9a110170;         (* arm_ADC X16 X11 X17 *)
  w 0xeb13028b;         (* arm_SUBS X11 X20 X19 *)
  w 0x0ea12805;         (* arm_XTN Q5 Q0 32 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x93c325e3;         (* arm_EXTR X3 X15 X3 9 *)
  w 0x4e183c96;         (* arm_UMOV X22 Q4 1 8 *)
  w 0xda8b2575;         (* arm_CNEG X21 X11 Condition_CC *)
  w 0xeb0e018a;         (* arm_SUBS X10 X12 X14 *)
  w 0x4ea09f9f;         (* arm_MUL_VEC Q31 Q28 Q0 32 128 *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0xda91222b;         (* arm_CINV X11 X17 Condition_CC *)
  w 0x4f6057c4;         (* arm_SHL_VEC Q4 Q30 32 64 128 *)
  w 0x2eb0c0bc;         (* arm_UMULL_VEC Q28 Q5 Q16 32 *)
  w 0x93cf2617;         (* arm_EXTR X23 X16 X15 9 *)
  w 0xab050104;         (* arm_ADDS X4 X8 X5 *)
  w 0x9b0a7eb1;         (* arm_MUL X17 X21 X10 *)
  w 0x2ea7c0b6;         (* arm_UMULL_VEC Q22 Q5 Q7 32 *)
  w 0x9a1f00af;         (* arm_ADC X15 X5 XZR *)
  w 0xab160084;         (* arm_ADDS X4 X4 X22 *)
  w 0x6ea02be2;         (* arm_UADDLP Q2 Q31 32 *)
  w 0xd349fe05;         (* arm_LSR X5 X16 9 *)
  w 0xba0101f0;         (* arm_ADCS X16 X15 X1 *)
  w 0x4e083e4f;         (* arm_UMOV X15 Q18 0 8 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x9bca7eaa;         (* arm_UMULH X10 X21 X10 *)
  w 0xab160216;         (* arm_ADDS X22 X16 X22 *)
  w 0x2eb48304;         (* arm_UMLAL_VEC Q4 Q24 Q20 32 *)
  w 0x2eb0c37e;         (* arm_UMULL_VEC Q30 Q27 Q16 32 *)
  w 0xa9035c03;         (* arm_STP X3 X23 X0 (Immediate_Offset (iword (&48))) *)
  w 0x8b0500e3;         (* arm_ADD X3 X7 X5 *)
  w 0x9a1f0030;         (* arm_ADC X16 X1 XZR *)
  w 0x6f6016dc;         (* arm_USRA_VEC Q28 Q22 32 64 128 *)
  w 0x9b137e97;         (* arm_MUL X23 X20 X19 *)
  w 0xca0b0221;         (* arm_EOR X1 X17 X11 *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0x4e183e51;         (* arm_UMOV X17 Q18 1 8 *)
  w 0x2eb3c232;         (* arm_UMULL_VEC Q18 Q17 Q19 32 *)
  w 0xba010087;         (* arm_ADCS X7 X4 X1 *)
  w 0xca0b0141;         (* arm_EOR X1 X10 X11 *)
  w 0x2eb48239;         (* arm_UMLAL_VEC Q25 Q17 Q20 32 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0xba0102d6;         (* arm_ADCS X22 X22 X1 *)
  w 0x6f6016f2;         (* arm_USRA_VEC Q18 Q23 32 64 128 *)
  w 0x9bce7dc4;         (* arm_UMULH X4 X14 X14 *)
  w 0x9a0b0201;         (* arm_ADC X1 X16 X11 *)
  w 0xab08010a;         (* arm_ADDS X10 X8 X8 *)
  w 0x4f605457;         (* arm_SHL_VEC Q23 Q2 32 64 128 *)
  w 0xf9002003;         (* arm_STR X3 X0 (Immediate_Offset (word 64)) *)
  w 0xba0700e5;         (* arm_ADCS X5 X7 X7 *)
  w 0x4e301f90;         (* arm_AND_VEC Q16 Q28 Q16 128 *)
  w 0x6f60179e;         (* arm_USRA_VEC Q30 Q28 32 64 128 *)
  w 0xba1602c7;         (* arm_ADCS X7 X22 X22 *)
  w 0x4e183c75;         (* arm_UMOV X21 Q3 1 8 *)
  w 0xba01002b;         (* arm_ADCS X11 X1 X1 *)
  w 0x2ea78370;         (* arm_UMLAL_VEC Q16 Q27 Q7 32 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab1701f0;         (* arm_ADDS X16 X15 X23 *)
  w 0x9b0c7dc8;         (* arm_MUL X8 X14 X12 *)
  w 0x2ea780b7;         (* arm_UMLAL_VEC Q23 Q5 Q7 32 *)
  w 0x6f601732;         (* arm_USRA_VEC Q18 Q25 32 64 128 *)
  w 0x9bcc7dcf;         (* arm_UMULH X15 X14 X12 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x6f60161e;         (* arm_USRA_VEC Q30 Q16 32 64 128 *)
  w 0x9a1f0221;         (* arm_ADC X1 X17 XZR *)
  w 0xab170203;         (* arm_ADDS X3 X16 X23 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab150158;         (* arm_ADDS X24 X10 X21 *)
  w 0x9bcc7d95;         (* arm_UMULH X21 X12 X12 *)
  w 0xba0100b0;         (* arm_ADCS X16 X5 X1 *)
  w 0xba1f00ea;         (* arm_ADCS X10 X7 XZR *)
  w 0x4e183eb1;         (* arm_UMOV X17 Q21 1 8 *)
  w 0xba1f0177;         (* arm_ADCS X23 X11 XZR *)
  w 0x9a1f02c5;         (* arm_ADC X5 X22 XZR *)
  w 0xab080081;         (* arm_ADDS X1 X4 X8 *)
  w 0xba0f0236;         (* arm_ADCS X22 X17 X15 *)
  w 0xa9401011;         (* arm_LDP X17 X4 X0 (Immediate_Offset (iword (&0))) *)
  w 0x4e083eab;         (* arm_UMOV X11 Q21 0 8 *)
  w 0x9a1f02b5;         (* arm_ADC X21 X21 XZR *)
  w 0xab080021;         (* arm_ADDS X1 X1 X8 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9a1f02a8;         (* arm_ADC X8 X21 XZR *)
  w 0xab0a0176;         (* arm_ADDS X22 X11 X10 *)
  w 0x4e083c75;         (* arm_UMOV X21 Q3 0 8 *)
  w 0xba17002b;         (* arm_ADCS X11 X1 X23 *)
  w 0xa9412801;         (* arm_LDP X1 X10 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba0501ef;         (* arm_ADCS X15 X15 X5 *)
  w 0x9a1f0107;         (* arm_ADC X7 X8 XZR *)
  w 0xab150228;         (* arm_ADDS X8 X17 X21 *)
  w 0x4e183c97;         (* arm_UMOV X23 Q4 1 8 *)
  w 0xa9425405;         (* arm_LDP X5 X21 X0 (Immediate_Offset (iword (&32))) *)
  w 0xba030091;         (* arm_ADCS X17 X4 X3 *)
  w 0xf9402004;         (* arm_LDR X4 X0 (Immediate_Offset (word 64)) *)
  w 0x4e083e43;         (* arm_UMOV X3 Q18 0 8 *)
  w 0xba180038;         (* arm_ADCS X24 X1 X24 *)
  w 0xa9004408;         (* arm_STP X8 X17 X0 (Immediate_Offset (iword (&0))) *)
  w 0xba100151;         (* arm_ADCS X17 X10 X16 *)
  w 0xa9434001;         (* arm_LDP X1 X16 X0 (Immediate_Offset (iword (&48))) *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba0b02a8;         (* arm_ADCS X8 X21 X11 *)
  w 0xa9022005;         (* arm_STP X5 X8 X0 (Immediate_Offset (iword (&32))) *)
  w 0xba0f0021;         (* arm_ADCS X1 X1 X15 *)
  w 0x4e183eef;         (* arm_UMOV X15 Q23 1 8 *)
  w 0xba070215;         (* arm_ADCS X21 X16 X7 *)
  w 0xa9035401;         (* arm_STP X1 X21 X0 (Immediate_Offset (iword (&48))) *)
  w 0x9a1f008a;         (* arm_ADC X10 X4 XZR *)
  w 0xeb0c01c7;         (* arm_SUBS X7 X14 X12 *)
  w 0x4e183e50;         (* arm_UMOV X16 Q18 1 8 *)
  w 0xda8724e5;         (* arm_CNEG X5 X7 Condition_CC *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb0601ab;         (* arm_SUBS X11 X13 X6 *)
  w 0x4e083ee8;         (* arm_UMOV X8 Q23 0 8 *)
  w 0xda8b2567;         (* arm_CNEG X7 X11 Condition_CC *)
  w 0xda842095;         (* arm_CINV X21 X4 Condition_CC *)
  w 0x4e083fcb;         (* arm_UMOV X11 Q30 0 8 *)
  w 0xab0302e4;         (* arm_ADDS X4 X23 X3 *)
  w 0x9b077cb6;         (* arm_MUL X22 X5 X7 *)
  w 0x4e183fd7;         (* arm_UMOV X23 Q30 1 8 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba0b01f0;         (* arm_ADCS X16 X15 X11 *)
  w 0x9a1f02eb;         (* arm_ADC X11 X23 XZR *)
  w 0x9bc77ca3;         (* arm_UMULH X3 X5 X7 *)
  w 0xa9014418;         (* arm_STP X24 X17 X0 (Immediate_Offset (iword (&16))) *)
  w 0x4e083c85;         (* arm_UMOV X5 Q4 0 8 *)
  w 0xeb13028f;         (* arm_SUBS X15 X20 X19 *)
  w 0xda8f25e7;         (* arm_CNEG X7 X15 Condition_CC *)
  w 0xf900200a;         (* arm_STR X10 X0 (Immediate_Offset (word 64)) *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090058;         (* arm_SUBS X24 X2 X9 *)
  w 0xda982711;         (* arm_CNEG X17 X24 Condition_CC *)
  w 0xda81202f;         (* arm_CINV X15 X1 Condition_CC *)
  w 0xab050097;         (* arm_ADDS X23 X4 X5 *)
  w 0x9bd17ce1;         (* arm_UMULH X1 X7 X17 *)
  w 0xba040118;         (* arm_ADCS X24 X8 X4 *)
  w 0xba08020a;         (* arm_ADCS X10 X16 X8 *)
  w 0xca1502c8;         (* arm_EOR X8 X22 X21 *)
  w 0xba100170;         (* arm_ADCS X16 X11 X16 *)
  w 0x9b117cf6;         (* arm_MUL X22 X7 X17 *)
  w 0xca0f0031;         (* arm_EOR X17 X1 X15 *)
  w 0x9a0b03e1;         (* arm_ADC X1 XZR X11 *)
  w 0xab05030b;         (* arm_ADDS X11 X24 X5 *)
  w 0xca150067;         (* arm_EOR X7 X3 X21 *)
  w 0xba170143;         (* arm_ADCS X3 X10 X23 *)
  w 0xba180218;         (* arm_ADCS X24 X16 X24 *)
  w 0xba0a0024;         (* arm_ADCS X4 X1 X10 *)
  w 0xca0f02ca;         (* arm_EOR X10 X22 X15 *)
  w 0xba1003f0;         (* arm_ADCS X16 XZR X16 *)
  w 0x9a0103e1;         (* arm_ADC X1 XZR X1 *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba070216;         (* arm_ADCS X22 X16 X7 *)
  w 0x9a150027;         (* arm_ADC X7 X1 X21 *)
  w 0xeb0c0275;         (* arm_SUBS X21 X19 X12 *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xda9526a1;         (* arm_CNEG X1 X21 Condition_CC *)
  w 0xeb0201b5;         (* arm_SUBS X21 X13 X2 *)
  w 0xda842090;         (* arm_CINV X16 X4 Condition_CC *)
  w 0xda9526a4;         (* arm_CNEG X4 X21 Condition_CC *)
  w 0xb10005ff;         (* arm_CMN X15 (rvalue (word 1)) *)
  w 0xba0a02f5;         (* arm_ADCS X21 X23 X10 *)
  w 0x9b047c37;         (* arm_MUL X23 X1 X4 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9bc47c21;         (* arm_UMULH X1 X1 X4 *)
  w 0xba0f0318;         (* arm_ADCS X24 X24 X15 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0xba0f02d6;         (* arm_ADCS X22 X22 X15 *)
  w 0xca1002f1;         (* arm_EOR X17 X23 X16 *)
  w 0x9a0f00ef;         (* arm_ADC X15 X7 X15 *)
  w 0xeb0e0287;         (* arm_SUBS X7 X20 X14 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb0c028a;         (* arm_SUBS X10 X20 X12 *)
  w 0xda8a2557;         (* arm_CNEG X23 X10 Condition_CC *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0xeb0900cc;         (* arm_SUBS X12 X6 X9 *)
  w 0xda842094;         (* arm_CINV X20 X4 Condition_CC *)
  w 0xda8c258c;         (* arm_CNEG X12 X12 Condition_CC *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0xba110311;         (* arm_ADCS X17 X24 X17 *)
  w 0x9b0c7ce4;         (* arm_MUL X4 X7 X12 *)
  w 0xba010108;         (* arm_ADCS X8 X8 X1 *)
  w 0x9bcc7ce1;         (* arm_UMULH X1 X7 X12 *)
  w 0xba1002d8;         (* arm_ADCS X24 X22 X16 *)
  w 0x9a1001e7;         (* arm_ADC X7 X15 X16 *)
  w 0xeb0901ac;         (* arm_SUBS X12 X13 X9 *)
  w 0xda8c258c;         (* arm_CNEG X12 X12 Condition_CC *)
  w 0xda8a214d;         (* arm_CINV X13 X10 Condition_CC *)
  w 0xeb0e0273;         (* arm_SUBS X19 X19 X14 *)
  w 0x9b0c7ee9;         (* arm_MUL X9 X23 X12 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0xca140030;         (* arm_EOR X16 X1 X20 *)
  w 0xeb0200d6;         (* arm_SUBS X22 X6 X2 *)
  w 0x9bcc7eec;         (* arm_UMULH X12 X23 X12 *)
  w 0xca140081;         (* arm_EOR X1 X4 X20 *)
  w 0xda8a2144;         (* arm_CINV X4 X10 Condition_CC *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xb100069f;         (* arm_CMN X20 (rvalue (word 1)) *)
  w 0xba01016f;         (* arm_ADCS X15 X11 X1 *)
  w 0xca0d0186;         (* arm_EOR X6 X12 X13 *)
  w 0xba10006a;         (* arm_ADCS X10 X3 X16 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0xca0d0137;         (* arm_EOR X23 X9 X13 *)
  w 0xba140102;         (* arm_ADCS X2 X8 X20 *)
  w 0x9b167e6b;         (* arm_MUL X11 X19 X22 *)
  w 0xba140318;         (* arm_ADCS X24 X24 X20 *)
  w 0x9a1400e7;         (* arm_ADC X7 X7 X20 *)
  w 0xb10005bf;         (* arm_CMN X13 (rvalue (word 1)) *)
  w 0xba170143;         (* arm_ADCS X3 X10 X23 *)
  w 0x9bd67e76;         (* arm_UMULH X22 X19 X22 *)
  w 0xba060231;         (* arm_ADCS X17 X17 X6 *)
  w 0xca0402cc;         (* arm_EOR X12 X22 X4 *)
  w 0x93d5fdf6;         (* arm_EXTR X22 X15 X21 63 *)
  w 0xba0d0048;         (* arm_ADCS X8 X2 X13 *)
  w 0x93c5feb5;         (* arm_EXTR X21 X21 X5 63 *)
  w 0xa9405c10;         (* arm_LDP X16 X23 X0 (Immediate_Offset (iword (&0))) *)
  w 0xba0d0314;         (* arm_ADCS X20 X24 X13 *)
  w 0xca040161;         (* arm_EOR X1 X11 X4 *)
  w 0x9a0d00e6;         (* arm_ADC X6 X7 X13 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xa9411c02;         (* arm_LDP X2 X7 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba010061;         (* arm_ADCS X1 X3 X1 *)
  w 0x93cffc33;         (* arm_EXTR X19 X1 X15 63 *)
  w 0xba0c022e;         (* arm_ADCS X14 X17 X12 *)
  w 0x93c1fdc1;         (* arm_EXTR X1 X14 X1 63 *)
  w 0xd37ff8b1;         (* arm_LSL X17 X5 1 *)
  w 0xba040108;         (* arm_ADCS X8 X8 X4 *)
  w 0x93ce210c;         (* arm_EXTR X12 X8 X14 8 *)
  w 0xa9422c0f;         (* arm_LDP X15 X11 X0 (Immediate_Offset (iword (&32))) *)
  w 0xba040289;         (* arm_ADCS X9 X20 X4 *)
  w 0x9a0400c3;         (* arm_ADC X3 X6 X4 *)
  w 0xab100190;         (* arm_ADDS X16 X12 X16 *)
  w 0x93c82126;         (* arm_EXTR X6 X9 X8 8 *)
  w 0xa943300e;         (* arm_LDP X14 X12 X0 (Immediate_Offset (iword (&48))) *)
  w 0x93c92068;         (* arm_EXTR X8 X3 X9 8 *)
  w 0xba1700d4;         (* arm_ADCS X20 X6 X23 *)
  w 0xf9402018;         (* arm_LDR X24 X0 (Immediate_Offset (word 64)) *)
  w 0xd348fc66;         (* arm_LSR X6 X3 8 *)
  w 0xba020108;         (* arm_ADCS X8 X8 X2 *)
  w 0x92402022;         (* arm_AND X2 X1 (rvalue (word 511)) *)
  w 0x8a080281;         (* arm_AND X1 X20 X8 *)
  w 0xba0700c4;         (* arm_ADCS X4 X6 X7 *)
  w 0xba0f0223;         (* arm_ADCS X3 X17 X15 *)
  w 0x8a040021;         (* arm_AND X1 X1 X4 *)
  w 0xba0b02a9;         (* arm_ADCS X9 X21 X11 *)
  w 0x8a030021;         (* arm_AND X1 X1 X3 *)
  w 0xba0e02c6;         (* arm_ADCS X6 X22 X14 *)
  w 0x8a090021;         (* arm_AND X1 X1 X9 *)
  w 0x8a060035;         (* arm_AND X21 X1 X6 *)
  w 0xba0c026e;         (* arm_ADCS X14 X19 X12 *)
  w 0x9a020301;         (* arm_ADC X1 X24 X2 *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xb277d82c;         (* arm_ORR X12 X1 (rvalue (word 18446744073709551104)) *)
  w 0xd349fc21;         (* arm_LSR X1 X1 9 *)
  w 0xba01021f;         (* arm_ADCS XZR X16 X1 *)
  w 0x8a0e02b5;         (* arm_AND X21 X21 X14 *)
  w 0xba1f02bf;         (* arm_ADCS XZR X21 XZR *)
  w 0xba1f019f;         (* arm_ADCS XZR X12 XZR *)
  w 0xba010215;         (* arm_ADCS X21 X16 X1 *)
  w 0xba1f0281;         (* arm_ADCS X1 X20 XZR *)
  w 0xba1f0113;         (* arm_ADCS X19 X8 XZR *)
  w 0xa9000415;         (* arm_STP X21 X1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xba1f0081;         (* arm_ADCS X1 X4 XZR *)
  w 0xba1f0075;         (* arm_ADCS X21 X3 XZR *)
  w 0xa9010413;         (* arm_STP X19 X1 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba1f0121;         (* arm_ADCS X1 X9 XZR *)
  w 0xa9020415;         (* arm_STP X21 X1 X0 (Immediate_Offset (iword (&32))) *)
  w 0xba1f00d5;         (* arm_ADCS X21 X6 XZR *)
  w 0xba1f01c1;         (* arm_ADCS X1 X14 XZR *)
  w 0xa9030415;         (* arm_STP X21 X1 X0 (Immediate_Offset (iword (&48))) *)
  w 0x9a1f0181;         (* arm_ADC X1 X12 XZR *)
  w 0x92402021;         (* arm_AND X1 X1 (rvalue (word 511)) *)
  w 0xf9002001;         (* arm_STR X1 X0 (Immediate_Offset (word 64)) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf73fb;         (* arm_STP X27 X28 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf7bfd;         (* arm_STP X29 X30 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10903ff;         (* arm_SUB SP SP (rvalue (word 576)) *)
  w 0xaa0003fa;         (* arm_MOV X26 X0 *)
  w 0xaa0103fb;         (* arm_MOV X27 X1 *)
  w 0xaa0203fc;         (* arm_MOV X28 X2 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x91024361;         (* arm_ADD X1 X27 (rvalue (word 144)) *)
  w 0x94000392;         (* arm_BL (word 3656) *)
  w 0x9105a3e0;         (* arm_ADD X0 SP (rvalue (word 360)) *)
  w 0x91024381;         (* arm_ADD X1 X28 (rvalue (word 144)) *)
  w 0x9400038f;         (* arm_BL (word 3644) *)
  w 0x9107e3e0;         (* arm_ADD X0 SP (rvalue (word 504)) *)
  w 0x91024381;         (* arm_ADD X1 X28 (rvalue (word 144)) *)
  w 0x91012362;         (* arm_ADD X2 X27 (rvalue (word 72)) *)
  w 0x940000e8;         (* arm_BL (word 928) *)
  w 0x910123e0;         (* arm_ADD X0 SP (rvalue (word 72)) *)
  w 0x91024361;         (* arm_ADD X1 X27 (rvalue (word 144)) *)
  w 0x91012382;         (* arm_ADD X2 X28 (rvalue (word 72)) *)
  w 0x940000e4;         (* arm_BL (word 912) *)
  w 0x910243e0;         (* arm_ADD X0 SP (rvalue (word 144)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x91000382;         (* arm_ADD X2 X28 (rvalue (word 0)) *)
  w 0x940000e0;         (* arm_BL (word 896) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x9105a3e1;         (* arm_ADD X1 SP (rvalue (word 360)) *)
  w 0x91000362;         (* arm_ADD X2 X27 (rvalue (word 0)) *)
  w 0x940000dc;         (* arm_BL (word 880) *)
  w 0x910123e0;         (* arm_ADD X0 SP (rvalue (word 72)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910123e2;         (* arm_ADD X2 SP (rvalue (word 72)) *)
  w 0x940000d8;         (* arm_BL (word 864) *)
  w 0x9107e3e0;         (* arm_ADD X0 SP (rvalue (word 504)) *)
  w 0x9105a3e1;         (* arm_ADD X1 SP (rvalue (word 360)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x940000d4;         (* arm_BL (word 848) *)
  w 0x9105a3e0;         (* arm_ADD X0 SP (rvalue (word 360)) *)
  w 0x910243e1;         (* arm_ADD X1 SP (rvalue (word 144)) *)
  w 0x910483e2;         (* arm_ADD X2 SP (rvalue (word 288)) *)
  w 0x94000589;         (* arm_BL (word 5668) *)
  w 0x910123e0;         (* arm_ADD X0 SP (rvalue (word 72)) *)
  w 0x910123e1;         (* arm_ADD X1 SP (rvalue (word 72)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x94000585;         (* arm_BL (word 5652) *)
  w 0x910363e0;         (* arm_ADD X0 SP (rvalue (word 216)) *)
  w 0x9105a3e1;         (* arm_ADD X1 SP (rvalue (word 360)) *)
  w 0x9400036c;         (* arm_BL (word 3504) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910123e1;         (* arm_ADD X1 SP (rvalue (word 72)) *)
  w 0x94000369;         (* arm_BL (word 3492) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x910363e1;         (* arm_ADD X1 SP (rvalue (word 216)) *)
  w 0x910483e2;         (* arm_ADD X2 SP (rvalue (word 288)) *)
  w 0x940000c2;         (* arm_BL (word 776) *)
  w 0x910243e0;         (* arm_ADD X0 SP (rvalue (word 144)) *)
  w 0x910363e1;         (* arm_ADD X1 SP (rvalue (word 216)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x940000be;         (* arm_BL (word 760) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910483e2;         (* arm_ADD X2 SP (rvalue (word 288)) *)
  w 0x94000573;         (* arm_BL (word 5580) *)
  w 0x910363e0;         (* arm_ADD X0 SP (rvalue (word 216)) *)
  w 0x910243e1;         (* arm_ADD X1 SP (rvalue (word 144)) *)
  w 0x910483e2;         (* arm_ADD X2 SP (rvalue (word 288)) *)
  w 0x9400056f;         (* arm_BL (word 5564) *)
  w 0x9105a3e0;         (* arm_ADD X0 SP (rvalue (word 360)) *)
  w 0x9105a3e1;         (* arm_ADD X1 SP (rvalue (word 360)) *)
  w 0x91024362;         (* arm_ADD X2 X27 (rvalue (word 144)) *)
  w 0x940000b2;         (* arm_BL (word 712) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x94000567;         (* arm_BL (word 5532) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x910483e1;         (* arm_ADD X1 SP (rvalue (word 288)) *)
  w 0x910003e2;         (* arm_ADD X2 SP (rvalue (word 0)) *)
  w 0x94000563;         (* arm_BL (word 5516) *)
  w 0x910363e0;         (* arm_ADD X0 SP (rvalue (word 216)) *)
  w 0x910363e1;         (* arm_ADD X1 SP (rvalue (word 216)) *)
  w 0x9107e3e2;         (* arm_ADD X2 SP (rvalue (word 504)) *)
  w 0x940000a6;         (* arm_BL (word 664) *)
  w 0x9105a3e0;         (* arm_ADD X0 SP (rvalue (word 360)) *)
  w 0x9105a3e1;         (* arm_ADD X1 SP (rvalue (word 360)) *)
  w 0x91024382;         (* arm_ADD X2 X28 (rvalue (word 144)) *)
  w 0x940000a2;         (* arm_BL (word 648) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x910123e1;         (* arm_ADD X1 SP (rvalue (word 72)) *)
  w 0x910483e2;         (* arm_ADD X2 SP (rvalue (word 288)) *)
  w 0x9400009e;         (* arm_BL (word 632) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x910483e1;         (* arm_ADD X1 SP (rvalue (word 288)) *)
  w 0x910363e2;         (* arm_ADD X2 SP (rvalue (word 216)) *)
  w 0x94000553;         (* arm_BL (word 5452) *)
  w 0xa9490760;         (* arm_LDP X0 X1 X27 (Immediate_Offset (iword (&144))) *)
  w 0xa94a0f62;         (* arm_LDP X2 X3 X27 (Immediate_Offset (iword (&160))) *)
  w 0xa94b1764;         (* arm_LDP X4 X5 X27 (Immediate_Offset (iword (&176))) *)
  w 0xa94c1f66;         (* arm_LDP X6 X7 X27 (Immediate_Offset (iword (&192))) *)
  w 0xf9406b68;         (* arm_LDR X8 X27 (Immediate_Offset (word 208)) *)
  w 0xaa010014;         (* arm_ORR X20 X0 X1 *)
  w 0xaa030055;         (* arm_ORR X21 X2 X3 *)
  w 0xaa050096;         (* arm_ORR X22 X4 X5 *)
  w 0xaa0700d7;         (* arm_ORR X23 X6 X7 *)
  w 0xaa150294;         (* arm_ORR X20 X20 X21 *)
  w 0xaa1702d6;         (* arm_ORR X22 X22 X23 *)
  w 0xaa080294;         (* arm_ORR X20 X20 X8 *)
  w 0xaa160294;         (* arm_ORR X20 X20 X22 *)
  w 0xeb1f029f;         (* arm_CMP X20 XZR *)
  w 0x9a9f07f4;         (* arm_CSET X20 Condition_NE *)
  w 0xa9492f8a;         (* arm_LDP X10 X11 X28 (Immediate_Offset (iword (&144))) *)
  w 0xa94a378c;         (* arm_LDP X12 X13 X28 (Immediate_Offset (iword (&160))) *)
  w 0xa94b3f8e;         (* arm_LDP X14 X15 X28 (Immediate_Offset (iword (&176))) *)
  w 0xa94c4790;         (* arm_LDP X16 X17 X28 (Immediate_Offset (iword (&192))) *)
  w 0xf9406b93;         (* arm_LDR X19 X28 (Immediate_Offset (word 208)) *)
  w 0xaa0b0155;         (* arm_ORR X21 X10 X11 *)
  w 0xaa0d0196;         (* arm_ORR X22 X12 X13 *)
  w 0xaa0f01d7;         (* arm_ORR X23 X14 X15 *)
  w 0xaa110218;         (* arm_ORR X24 X16 X17 *)
  w 0xaa1602b5;         (* arm_ORR X21 X21 X22 *)
  w 0xaa1802f7;         (* arm_ORR X23 X23 X24 *)
  w 0xaa1302b5;         (* arm_ORR X21 X21 X19 *)
  w 0xaa1702b5;         (* arm_ORR X21 X21 X23 *)
  w 0x9a8a1000;         (* arm_CSEL X0 X0 X10 Condition_NE *)
  w 0x9a8b1021;         (* arm_CSEL X1 X1 X11 Condition_NE *)
  w 0x9a8c1042;         (* arm_CSEL X2 X2 X12 Condition_NE *)
  w 0x9a8d1063;         (* arm_CSEL X3 X3 X13 Condition_NE *)
  w 0x9a8e1084;         (* arm_CSEL X4 X4 X14 Condition_NE *)
  w 0x9a8f10a5;         (* arm_CSEL X5 X5 X15 Condition_NE *)
  w 0x9a9010c6;         (* arm_CSEL X6 X6 X16 Condition_NE *)
  w 0x9a9110e7;         (* arm_CSEL X7 X7 X17 Condition_NE *)
  w 0x9a931108;         (* arm_CSEL X8 X8 X19 Condition_NE *)
  w 0xeb1f02bf;         (* arm_CMP X21 XZR *)
  w 0x9a9f07f5;         (* arm_CSET X21 Condition_NE *)
  w 0xeb1402bf;         (* arm_CMP X21 X20 *)
  w 0xa956afea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&360))) *)
  w 0xa957b7ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&376))) *)
  w 0xa958bfee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&392))) *)
  w 0xa959c7f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&408))) *)
  w 0xf940d7f3;         (* arm_LDR X19 SP (Immediate_Offset (word 424)) *)
  w 0x9a8a1000;         (* arm_CSEL X0 X0 X10 Condition_NE *)
  w 0x9a8b1021;         (* arm_CSEL X1 X1 X11 Condition_NE *)
  w 0x9a8c1042;         (* arm_CSEL X2 X2 X12 Condition_NE *)
  w 0x9a8d1063;         (* arm_CSEL X3 X3 X13 Condition_NE *)
  w 0x9a8e1084;         (* arm_CSEL X4 X4 X14 Condition_NE *)
  w 0x9a8f10a5;         (* arm_CSEL X5 X5 X15 Condition_NE *)
  w 0x9a9010c6;         (* arm_CSEL X6 X6 X16 Condition_NE *)
  w 0x9a9110e7;         (* arm_CSEL X7 X7 X17 Condition_NE *)
  w 0x9a931108;         (* arm_CSEL X8 X8 X19 Condition_NE *)
  w 0xa91687e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&360))) *)
  w 0xa9178fe2;         (* arm_STP X2 X3 SP (Immediate_Offset (iword (&376))) *)
  w 0xa91897e4;         (* arm_STP X4 X5 SP (Immediate_Offset (iword (&392))) *)
  w 0xa9199fe6;         (* arm_STP X6 X7 SP (Immediate_Offset (iword (&408))) *)
  w 0xf900d7e8;         (* arm_STR X8 SP (Immediate_Offset (word 424)) *)
  w 0xa9405774;         (* arm_LDP X20 X21 X27 (Immediate_Offset (iword (&0))) *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0x9a803280;         (* arm_CSEL X0 X20 X0 Condition_CC *)
  w 0x9a8132a1;         (* arm_CSEL X1 X21 X1 Condition_CC *)
  w 0xa9405794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&0))) *)
  w 0x9a808280;         (* arm_CSEL X0 X20 X0 Condition_HI *)
  w 0x9a8182a1;         (* arm_CSEL X1 X21 X1 Condition_HI *)
  w 0xa9415774;         (* arm_LDP X20 X21 X27 (Immediate_Offset (iword (&16))) *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0x9a823282;         (* arm_CSEL X2 X20 X2 Condition_CC *)
  w 0x9a8332a3;         (* arm_CSEL X3 X21 X3 Condition_CC *)
  w 0xa9415794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&16))) *)
  w 0x9a828282;         (* arm_CSEL X2 X20 X2 Condition_HI *)
  w 0x9a8382a3;         (* arm_CSEL X3 X21 X3 Condition_HI *)
  w 0xa9425774;         (* arm_LDP X20 X21 X27 (Immediate_Offset (iword (&32))) *)
  w 0xa94217e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&32))) *)
  w 0x9a843284;         (* arm_CSEL X4 X20 X4 Condition_CC *)
  w 0x9a8532a5;         (* arm_CSEL X5 X21 X5 Condition_CC *)
  w 0xa9425794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&32))) *)
  w 0x9a848284;         (* arm_CSEL X4 X20 X4 Condition_HI *)
  w 0x9a8582a5;         (* arm_CSEL X5 X21 X5 Condition_HI *)
  w 0xa9435774;         (* arm_LDP X20 X21 X27 (Immediate_Offset (iword (&48))) *)
  w 0xa9431fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&48))) *)
  w 0x9a863286;         (* arm_CSEL X6 X20 X6 Condition_CC *)
  w 0x9a8732a7;         (* arm_CSEL X7 X21 X7 Condition_CC *)
  w 0xa9435794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&48))) *)
  w 0x9a868286;         (* arm_CSEL X6 X20 X6 Condition_HI *)
  w 0x9a8782a7;         (* arm_CSEL X7 X21 X7 Condition_HI *)
  w 0xf9402374;         (* arm_LDR X20 X27 (Immediate_Offset (word 64)) *)
  w 0xf94023e8;         (* arm_LDR X8 SP (Immediate_Offset (word 64)) *)
  w 0x9a883288;         (* arm_CSEL X8 X20 X8 Condition_CC *)
  w 0xf9402395;         (* arm_LDR X21 X28 (Immediate_Offset (word 64)) *)
  w 0x9a8882a8;         (* arm_CSEL X8 X21 X8 Condition_HI *)
  w 0xa944d774;         (* arm_LDP X20 X21 X27 (Immediate_Offset (iword (&72))) *)
  w 0xa9522fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&288))) *)
  w 0x9a8a328a;         (* arm_CSEL X10 X20 X10 Condition_CC *)
  w 0x9a8b32ab;         (* arm_CSEL X11 X21 X11 Condition_CC *)
  w 0xa944d794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&72))) *)
  w 0x9a8a828a;         (* arm_CSEL X10 X20 X10 Condition_HI *)
  w 0x9a8b82ab;         (* arm_CSEL X11 X21 X11 Condition_HI *)
  w 0xa945d774;         (* arm_LDP X20 X21 X27 (Immediate_Offset (iword (&88))) *)
  w 0xa95337ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&304))) *)
  w 0x9a8c328c;         (* arm_CSEL X12 X20 X12 Condition_CC *)
  w 0x9a8d32ad;         (* arm_CSEL X13 X21 X13 Condition_CC *)
  w 0xa945d794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&88))) *)
  w 0x9a8c828c;         (* arm_CSEL X12 X20 X12 Condition_HI *)
  w 0x9a8d82ad;         (* arm_CSEL X13 X21 X13 Condition_HI *)
  w 0xa946d774;         (* arm_LDP X20 X21 X27 (Immediate_Offset (iword (&104))) *)
  w 0xa9543fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&320))) *)
  w 0x9a8e328e;         (* arm_CSEL X14 X20 X14 Condition_CC *)
  w 0x9a8f32af;         (* arm_CSEL X15 X21 X15 Condition_CC *)
  w 0xa946d794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&104))) *)
  w 0x9a8e828e;         (* arm_CSEL X14 X20 X14 Condition_HI *)
  w 0x9a8f82af;         (* arm_CSEL X15 X21 X15 Condition_HI *)
  w 0xa947d774;         (* arm_LDP X20 X21 X27 (Immediate_Offset (iword (&120))) *)
  w 0xa95547f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&336))) *)
  w 0x9a903290;         (* arm_CSEL X16 X20 X16 Condition_CC *)
  w 0x9a9132b1;         (* arm_CSEL X17 X21 X17 Condition_CC *)
  w 0xa947d794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&120))) *)
  w 0x9a908290;         (* arm_CSEL X16 X20 X16 Condition_HI *)
  w 0x9a9182b1;         (* arm_CSEL X17 X21 X17 Condition_HI *)
  w 0xf9404774;         (* arm_LDR X20 X27 (Immediate_Offset (word 136)) *)
  w 0xf940b3f3;         (* arm_LDR X19 SP (Immediate_Offset (word 352)) *)
  w 0x9a933293;         (* arm_CSEL X19 X20 X19 Condition_CC *)
  w 0xf9404795;         (* arm_LDR X21 X28 (Immediate_Offset (word 136)) *)
  w 0x9a9382b3;         (* arm_CSEL X19 X21 X19 Condition_HI *)
  w 0xa9000740;         (* arm_STP X0 X1 X26 (Immediate_Offset (iword (&0))) *)
  w 0xa9010f42;         (* arm_STP X2 X3 X26 (Immediate_Offset (iword (&16))) *)
  w 0xa9021744;         (* arm_STP X4 X5 X26 (Immediate_Offset (iword (&32))) *)
  w 0xa9031f46;         (* arm_STP X6 X7 X26 (Immediate_Offset (iword (&48))) *)
  w 0xf9002348;         (* arm_STR X8 X26 (Immediate_Offset (word 64)) *)
  w 0xa95687e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&360))) *)
  w 0xa9578fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&376))) *)
  w 0xa95897e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&392))) *)
  w 0xa9599fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&408))) *)
  w 0xf940d7e8;         (* arm_LDR X8 SP (Immediate_Offset (word 424)) *)
  w 0xa904af4a;         (* arm_STP X10 X11 X26 (Immediate_Offset (iword (&72))) *)
  w 0xa905b74c;         (* arm_STP X12 X13 X26 (Immediate_Offset (iword (&88))) *)
  w 0xa906bf4e;         (* arm_STP X14 X15 X26 (Immediate_Offset (iword (&104))) *)
  w 0xa907c750;         (* arm_STP X16 X17 X26 (Immediate_Offset (iword (&120))) *)
  w 0xf9004753;         (* arm_STR X19 X26 (Immediate_Offset (word 136)) *)
  w 0xa9090740;         (* arm_STP X0 X1 X26 (Immediate_Offset (iword (&144))) *)
  w 0xa90a0f42;         (* arm_STP X2 X3 X26 (Immediate_Offset (iword (&160))) *)
  w 0xa90b1744;         (* arm_STP X4 X5 X26 (Immediate_Offset (iword (&176))) *)
  w 0xa90c1f46;         (* arm_STP X6 X7 X26 (Immediate_Offset (iword (&192))) *)
  w 0xf9006b48;         (* arm_STR X8 X26 (Immediate_Offset (word 208)) *)
  w 0x910903ff;         (* arm_ADD SP SP (rvalue (word 576)) *)
  w 0xa8c17bfd;         (* arm_LDP X29 X30 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c173fb;         (* arm_LDP X27 X28 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10143ff;         (* arm_SUB SP SP (rvalue (word 80)) *)
  w 0x3dc00046;         (* arm_LDR Q6 X2 (Immediate_Offset (word 0)) *)
  w 0xa941442a;         (* arm_LDP X10 X17 X1 (Immediate_Offset (iword (&16))) *)
  w 0x3dc00024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 0)) *)
  w 0x3dc00850;         (* arm_LDR Q16 X2 (Immediate_Offset (word 32)) *)
  w 0xa9415045;         (* arm_LDP X5 X20 X2 (Immediate_Offset (iword (&16))) *)
  w 0x3dc00822;         (* arm_LDR Q2 X1 (Immediate_Offset (word 32)) *)
  w 0x6f00e5ff;         (* arm_MOVI Q31 (word 4294967295) *)
  w 0x4e8658d1;         (* arm_UZP2 Q17 Q6 Q6 32 *)
  w 0x4ea008c7;         (* arm_REV64_VEC Q7 Q6 32 *)
  w 0xa940542f;         (* arm_LDP X15 X21 X1 (Immediate_Offset (iword (&0))) *)
  w 0x0ea128d9;         (* arm_XTN Q25 Q6 32 *)
  w 0x0ea12896;         (* arm_XTN Q22 Q4 32 *)
  w 0xeb11014e;         (* arm_SUBS X14 X10 X17 *)
  w 0x4ea49ce7;         (* arm_MUL_VEC Q7 Q7 Q4 32 128 *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x4ea00a03;         (* arm_REV64_VEC Q3 Q16 32 *)
  w 0x0ea12a01;         (* arm_XTN Q1 Q16 32 *)
  w 0xa940404d;         (* arm_LDP X13 X16 X2 (Immediate_Offset (iword (&0))) *)
  w 0x9b057d5a;         (* arm_MUL X26 X10 X5 *)
  w 0x4e905a10;         (* arm_UZP2 Q16 Q16 Q16 32 *)
  w 0x6ea028fa;         (* arm_UADDLP Q26 Q7 32 *)
  w 0xda8e25c4;         (* arm_CNEG X4 X14 Condition_CC *)
  w 0xeb1501f8;         (* arm_SUBS X24 X15 X21 *)
  w 0x0ea12845;         (* arm_XTN Q5 Q2 32 *)
  w 0x4ea29c7c;         (* arm_MUL_VEC Q28 Q3 Q2 32 128 *)
  w 0x4f60575a;         (* arm_SHL_VEC Q26 Q26 32 64 128 *)
  w 0x9b147e36;         (* arm_MUL X22 X17 X20 *)
  w 0x2eb9c2d4;         (* arm_UMULL_VEC Q20 Q22 Q25 32 *)
  w 0x4e845886;         (* arm_UZP2 Q6 Q4 Q4 32 *)
  w 0x2eb1c2d2;         (* arm_UMULL_VEC Q18 Q22 Q17 32 *)
  w 0x4e825844;         (* arm_UZP2 Q4 Q2 Q2 32 *)
  w 0xda98270e;         (* arm_CNEG X14 X24 Condition_CC *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0x9bd47e2b;         (* arm_UMULH X11 X17 X20 *)
  w 0x6f601692;         (* arm_USRA_VEC Q18 Q20 32 64 128 *)
  w 0x6ea02b87;         (* arm_UADDLP Q7 Q28 32 *)
  w 0xeb0d0213;         (* arm_SUBS X19 X16 X13 *)
  w 0x2eb982da;         (* arm_UMLAL_VEC Q26 Q22 Q25 32 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x4f6054fc;         (* arm_SHL_VEC Q28 Q7 32 64 128 *)
  w 0x2ea1c0a7;         (* arm_UMULL_VEC Q7 Q5 Q1 32 *)
  w 0x2eb0c0be;         (* arm_UMULL_VEC Q30 Q5 Q16 32 *)
  w 0xda8720e6;         (* arm_CINV X6 X7 Condition_CC *)
  w 0x9b137dd9;         (* arm_MUL X25 X14 X19 *)
  w 0x2ea180bc;         (* arm_UMLAL_VEC Q28 Q5 Q1 32 *)
  w 0x2eb1c0d5;         (* arm_UMULL_VEC Q21 Q6 Q17 32 *)
  w 0x9bd37dce;         (* arm_UMULH X14 X14 X19 *)
  w 0x6f6014fe;         (* arm_USRA_VEC Q30 Q7 32 64 128 *)
  w 0xeb050289;         (* arm_SUBS X9 X20 X5 *)
  w 0x4e3f1e5d;         (* arm_AND_VEC Q29 Q18 Q31 128 *)
  w 0xda882117;         (* arm_CINV X23 X8 Condition_CC *)
  w 0x4e183f48;         (* arm_UMOV X8 Q26 1 8 *)
  w 0xda89252c;         (* arm_CNEG X12 X9 Condition_CC *)
  w 0x6f601655;         (* arm_USRA_VEC Q21 Q18 32 64 128 *)
  w 0x2eb980dd;         (* arm_UMLAL_VEC Q29 Q6 Q25 32 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x2eb0c092;         (* arm_UMULL_VEC Q18 Q4 Q16 32 *)
  w 0x6f00e5f9;         (* arm_MOVI Q25 (word 4294967295) *)
  w 0xca0601c9;         (* arm_EOR X9 X14 X6 *)
  w 0x4e391fc7;         (* arm_AND_VEC Q7 Q30 Q25 128 *)
  w 0x6f6017b5;         (* arm_USRA_VEC Q21 Q29 32 64 128 *)
  w 0x9bc57d47;         (* arm_UMULH X7 X10 X5 *)
  w 0x6f6017d2;         (* arm_USRA_VEC Q18 Q30 32 64 128 *)
  w 0x2ea18087;         (* arm_UMLAL_VEC Q7 Q4 Q1 32 *)
  w 0x4e083eb3;         (* arm_UMOV X19 Q21 0 8 *)
  w 0x9bcc7c83;         (* arm_UMULH X3 X4 X12 *)
  w 0x4e183eae;         (* arm_UMOV X14 Q21 1 8 *)
  w 0x6f6014f2;         (* arm_USRA_VEC Q18 Q7 32 64 128 *)
  w 0xab130104;         (* arm_ADDS X4 X8 X19 *)
  w 0x4e083f48;         (* arm_UMOV X8 Q26 0 8 *)
  w 0xba0e0353;         (* arm_ADCS X19 X26 X14 *)
  w 0xba0702ce;         (* arm_ADCS X14 X22 X7 *)
  w 0x9a1f016c;         (* arm_ADC X12 X11 XZR *)
  w 0xab08008b;         (* arm_ADDS X11 X4 X8 *)
  w 0xba04027a;         (* arm_ADCS X26 X19 X4 *)
  w 0xba1301d6;         (* arm_ADCS X22 X14 X19 *)
  w 0xca170304;         (* arm_EOR X4 X24 X23 *)
  w 0xba0e018e;         (* arm_ADCS X14 X12 X14 *)
  w 0xca060327;         (* arm_EOR X7 X25 X6 *)
  w 0x9a0c03f9;         (* arm_ADC X25 XZR X12 *)
  w 0xca170073;         (* arm_EOR X19 X3 X23 *)
  w 0xab080343;         (* arm_ADDS X3 X26 X8 *)
  w 0xba0b02d8;         (* arm_ADCS X24 X22 X11 *)
  w 0xba1a01cc;         (* arm_ADCS X12 X14 X26 *)
  w 0xba160336;         (* arm_ADCS X22 X25 X22 *)
  w 0xba0e03fa;         (* arm_ADCS X26 XZR X14 *)
  w 0x9a1903ee;         (* arm_ADC X14 XZR X25 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba0402d6;         (* arm_ADCS X22 X22 X4 *)
  w 0xba130353;         (* arm_ADCS X19 X26 X19 *)
  w 0x9a1701d9;         (* arm_ADC X25 X14 X23 *)
  w 0xeb1102ae;         (* arm_SUBS X14 X21 X17 *)
  w 0xda8e25d7;         (* arm_CNEG X23 X14 Condition_CC *)
  w 0xda9f23fa;         (* arm_CSETM X26 Condition_CC *)
  w 0xeb100284;         (* arm_SUBS X4 X20 X16 *)
  w 0xda84248e;         (* arm_CNEG X14 X4 Condition_CC *)
  w 0xda9a2344;         (* arm_CINV X4 X26 Condition_CC *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b0e7ee7;         (* arm_MUL X7 X23 X14 *)
  w 0xba090069;         (* arm_ADCS X9 X3 X9 *)
  w 0xba06031a;         (* arm_ADCS X26 X24 X6 *)
  w 0x9bce7ee3;         (* arm_UMULH X3 X23 X14 *)
  w 0xba06018e;         (* arm_ADCS X14 X12 X6 *)
  w 0xba0602d6;         (* arm_ADCS X22 X22 X6 *)
  w 0xba06026c;         (* arm_ADCS X12 X19 X6 *)
  w 0x93c8dd78;         (* arm_EXTR X24 X11 X8 55 *)
  w 0x9a060326;         (* arm_ADC X6 X25 X6 *)
  w 0xeb1101f3;         (* arm_SUBS X19 X15 X17 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xda932677;         (* arm_CNEG X23 X19 Condition_CC *)
  w 0xeb0d0293;         (* arm_SUBS X19 X20 X13 *)
  w 0xd377d919;         (* arm_LSL X25 X8 9 *)
  w 0xca0400e8;         (* arm_EOR X8 X7 X4 *)
  w 0xda932674;         (* arm_CNEG X20 X19 Condition_CC *)
  w 0x9bd47ee7;         (* arm_UMULH X7 X23 X20 *)
  w 0xda912233;         (* arm_CINV X19 X17 Condition_CC *)
  w 0xeb0a01f1;         (* arm_SUBS X17 X15 X10 *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0xa90263f9;         (* arm_STP X25 X24 SP (Immediate_Offset (iword (&32))) *)
  w 0xda912638;         (* arm_CNEG X24 X17 Condition_CC *)
  w 0x9b147ef4;         (* arm_MUL X20 X23 X20 *)
  w 0xeb0d00b9;         (* arm_SUBS X25 X5 X13 *)
  w 0xda99272d;         (* arm_CNEG X13 X25 Condition_CC *)
  w 0xda8f21ef;         (* arm_CINV X15 X15 Condition_CC *)
  w 0x9b0d7f19;         (* arm_MUL X25 X24 X13 *)
  w 0xeb0a02b5;         (* arm_SUBS X21 X21 X10 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xda9526b1;         (* arm_CNEG X17 X21 Condition_CC *)
  w 0xeb1000b5;         (* arm_SUBS X21 X5 X16 *)
  w 0x9bcd7f0d;         (* arm_UMULH X13 X24 X13 *)
  w 0xda9722ea;         (* arm_CINV X10 X23 Condition_CC *)
  w 0xda9526b7;         (* arm_CNEG X23 X21 Condition_CC *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xba0801ce;         (* arm_ADCS X14 X14 X8 *)
  w 0xca040075;         (* arm_EOR X21 X3 X4 *)
  w 0xba1502d5;         (* arm_ADCS X21 X22 X21 *)
  w 0xca130285;         (* arm_EOR X5 X20 X19 *)
  w 0xba040198;         (* arm_ADCS X24 X12 X4 *)
  w 0x9b177e2c;         (* arm_MUL X12 X17 X23 *)
  w 0xca0f0328;         (* arm_EOR X8 X25 X15 *)
  w 0x9a0400d9;         (* arm_ADC X25 X6 X4 *)
  w 0xb10005ff;         (* arm_CMN X15 (rvalue (word 1)) *)
  w 0xba080126;         (* arm_ADCS X6 X9 X8 *)
  w 0xa9432054;         (* arm_LDP X20 X8 X2 (Immediate_Offset (iword (&48))) *)
  w 0xca0f01a9;         (* arm_EOR X9 X13 X15 *)
  w 0xba090344;         (* arm_ADCS X4 X26 X9 *)
  w 0x9bd77e3a;         (* arm_UMULH X26 X17 X23 *)
  w 0xa9433431;         (* arm_LDP X17 X13 X1 (Immediate_Offset (iword (&48))) *)
  w 0xba0f01c9;         (* arm_ADCS X9 X14 X15 *)
  w 0xba0f02b0;         (* arm_ADCS X16 X21 X15 *)
  w 0xba0f030e;         (* arm_ADCS X14 X24 X15 *)
  w 0xca1300f5;         (* arm_EOR X21 X7 X19 *)
  w 0x9b147e37;         (* arm_MUL X23 X17 X20 *)
  w 0x9a0f0338;         (* arm_ADC X24 X25 X15 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba050087;         (* arm_ADCS X7 X4 X5 *)
  w 0xba150129;         (* arm_ADCS X9 X9 X21 *)
  w 0x9bc87da3;         (* arm_UMULH X3 X13 X8 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0xba1301d6;         (* arm_ADCS X22 X14 X19 *)
  w 0xca0a0185;         (* arm_EOR X5 X12 X10 *)
  w 0x9a13030c;         (* arm_ADC X12 X24 X19 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0xba0500f3;         (* arm_ADCS X19 X7 X5 *)
  w 0xca0a034e;         (* arm_EOR X14 X26 X10 *)
  w 0x4e183f87;         (* arm_UMOV X7 Q28 1 8 *)
  w 0xba0e0138;         (* arm_ADCS X24 X9 X14 *)
  w 0x93c6de64;         (* arm_EXTR X4 X19 X6 55 *)
  w 0x9bd47e2f;         (* arm_UMULH X15 X17 X20 *)
  w 0x4e183e4e;         (* arm_UMOV X14 Q18 1 8 *)
  w 0xd377fe69;         (* arm_LSR X9 X19 55 *)
  w 0xba0a0205;         (* arm_ADCS X5 X16 X10 *)
  w 0x4e083e50;         (* arm_UMOV X16 Q18 0 8 *)
  w 0xba0a02d3;         (* arm_ADCS X19 X22 X10 *)
  w 0xf90023e9;         (* arm_STR X9 SP (Immediate_Offset (word 64)) *)
  w 0x93cbdcd9;         (* arm_EXTR X25 X6 X11 55 *)
  w 0x9a0a0195;         (* arm_ADC X21 X12 X10 *)
  w 0xeb0d023a;         (* arm_SUBS X26 X17 X13 *)
  w 0xa90313f9;         (* arm_STP X25 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90157f3;         (* arm_STP X19 X21 SP (Immediate_Offset (iword (&16))) *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xda9a2744;         (* arm_CNEG X4 X26 Condition_CC *)
  w 0x9b087db3;         (* arm_MUL X19 X13 X8 *)
  w 0xeb14010b;         (* arm_SUBS X11 X8 X20 *)
  w 0xa90017f8;         (* arm_STP X24 X5 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9422835;         (* arm_LDP X21 X10 X1 (Immediate_Offset (iword (&32))) *)
  w 0xda8620cc;         (* arm_CINV X12 X6 Condition_CC *)
  w 0xda8b2566;         (* arm_CNEG X6 X11 Condition_CC *)
  w 0x4e083f89;         (* arm_UMOV X9 Q28 0 8 *)
  w 0x9bc67c99;         (* arm_UMULH X25 X4 X6 *)
  w 0xab1000f6;         (* arm_ADDS X22 X7 X16 *)
  w 0xa9421450;         (* arm_LDP X16 X5 X2 (Immediate_Offset (iword (&32))) *)
  w 0xba0e02ee;         (* arm_ADCS X14 X23 X14 *)
  w 0xba0f026b;         (* arm_ADCS X11 X19 X15 *)
  w 0x9a1f0078;         (* arm_ADC X24 X3 XZR *)
  w 0xab0902c3;         (* arm_ADDS X3 X22 X9 *)
  w 0xba1601cf;         (* arm_ADCS X15 X14 X22 *)
  w 0x9b067c96;         (* arm_MUL X22 X4 X6 *)
  w 0xba0e0166;         (* arm_ADCS X6 X11 X14 *)
  w 0xba0b0304;         (* arm_ADCS X4 X24 X11 *)
  w 0xca0c032e;         (* arm_EOR X14 X25 X12 *)
  w 0x9a1803fa;         (* arm_ADC X26 XZR X24 *)
  w 0xeb0a02a7;         (* arm_SUBS X7 X21 X10 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xda8724f3;         (* arm_CNEG X19 X7 Condition_CC *)
  w 0xeb1000b8;         (* arm_SUBS X24 X5 X16 *)
  w 0xda98270b;         (* arm_CNEG X11 X24 Condition_CC *)
  w 0xda9722e7;         (* arm_CINV X7 X23 Condition_CC *)
  w 0xab0901f9;         (* arm_ADDS X25 X15 X9 *)
  w 0xca0c02d7;         (* arm_EOR X23 X22 X12 *)
  w 0xba0300d6;         (* arm_ADCS X22 X6 X3 *)
  w 0x9b0b7e78;         (* arm_MUL X24 X19 X11 *)
  w 0xba0f008f;         (* arm_ADCS X15 X4 X15 *)
  w 0xba060346;         (* arm_ADCS X6 X26 X6 *)
  w 0x9bcb7e73;         (* arm_UMULH X19 X19 X11 *)
  w 0xba0403eb;         (* arm_ADCS X11 XZR X4 *)
  w 0x9a1a03fa;         (* arm_ADC X26 XZR X26 *)
  w 0xb100059f;         (* arm_CMN X12 (rvalue (word 1)) *)
  w 0xba1700c4;         (* arm_ADCS X4 X6 X23 *)
  w 0xca070306;         (* arm_EOR X6 X24 X7 *)
  w 0xba0e016e;         (* arm_ADCS X14 X11 X14 *)
  w 0x9a0c035a;         (* arm_ADC X26 X26 X12 *)
  w 0xeb0d014b;         (* arm_SUBS X11 X10 X13 *)
  w 0xda8b256c;         (* arm_CNEG X12 X11 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xca070273;         (* arm_EOR X19 X19 X7 *)
  w 0xeb050118;         (* arm_SUBS X24 X8 X5 *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0xba060063;         (* arm_ADCS X3 X3 X6 *)
  w 0x9b187d97;         (* arm_MUL X23 X12 X24 *)
  w 0xba130339;         (* arm_ADCS X25 X25 X19 *)
  w 0xba0702c6;         (* arm_ADCS X6 X22 X7 *)
  w 0x9bd87d93;         (* arm_UMULH X19 X12 X24 *)
  w 0xba0701f6;         (* arm_ADCS X22 X15 X7 *)
  w 0xba07008c;         (* arm_ADCS X12 X4 X7 *)
  w 0xca0b02f8;         (* arm_EOR X24 X23 X11 *)
  w 0xba0701c4;         (* arm_ADCS X4 X14 X7 *)
  w 0x9a07035a;         (* arm_ADC X26 X26 X7 *)
  w 0xca0b0273;         (* arm_EOR X19 X19 X11 *)
  w 0xeb1102ae;         (* arm_SUBS X14 X21 X17 *)
  w 0xda8e25c7;         (* arm_CNEG X7 X14 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb100297;         (* arm_SUBS X23 X20 X16 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xda9726f7;         (* arm_CNEG X23 X23 Condition_CC *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9b177cf8;         (* arm_MUL X24 X7 X23 *)
  w 0xba13018f;         (* arm_ADCS X15 X12 X19 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a0b0353;         (* arm_ADC X19 X26 X11 *)
  w 0x9bd77cfa;         (* arm_UMULH X26 X7 X23 *)
  w 0xeb0d02a7;         (* arm_SUBS X7 X21 X13 *)
  w 0xca0e030b;         (* arm_EOR X11 X24 X14 *)
  w 0xda8724f7;         (* arm_CNEG X23 X7 Condition_CC *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0xeb100107;         (* arm_SUBS X7 X8 X16 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0xda8c218c;         (* arm_CINV X12 X12 Condition_CC *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e035a;         (* arm_EOR X26 X26 X14 *)
  w 0xba0b032b;         (* arm_ADCS X11 X25 X11 *)
  w 0x9b077ef9;         (* arm_MUL X25 X23 X7 *)
  w 0xba1a00da;         (* arm_ADCS X26 X6 X26 *)
  w 0xba0e02c6;         (* arm_ADCS X6 X22 X14 *)
  w 0xba0e01f8;         (* arm_ADCS X24 X15 X14 *)
  w 0x9bc77ef7;         (* arm_UMULH X23 X23 X7 *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0x9a0e0276;         (* arm_ADC X22 X19 X14 *)
  w 0xca0c032e;         (* arm_EOR X14 X25 X12 *)
  w 0xca0c02e7;         (* arm_EOR X7 X23 X12 *)
  w 0xb100059f;         (* arm_CMN X12 (rvalue (word 1)) *)
  w 0xba0e034e;         (* arm_ADCS X14 X26 X14 *)
  w 0xa9406453;         (* arm_LDP X19 X25 X2 (Immediate_Offset (iword (&0))) *)
  w 0xa9415c4f;         (* arm_LDP X15 X23 X2 (Immediate_Offset (iword (&16))) *)
  w 0xba0700da;         (* arm_ADCS X26 X6 X7 *)
  w 0xba0c0318;         (* arm_ADCS X24 X24 X12 *)
  w 0xba0c0087;         (* arm_ADCS X7 X4 X12 *)
  w 0x9a0c02c4;         (* arm_ADC X4 X22 X12 *)
  w 0xeb100273;         (* arm_SUBS X19 X19 X16 *)
  w 0xa9405830;         (* arm_LDP X16 X22 X1 (Immediate_Offset (iword (&0))) *)
  w 0xfa050326;         (* arm_SBCS X6 X25 X5 *)
  w 0xa941642c;         (* arm_LDP X12 X25 X1 (Immediate_Offset (iword (&16))) *)
  w 0xfa1401ef;         (* arm_SBCS X15 X15 X20 *)
  w 0xfa0802e8;         (* arm_SBCS X8 X23 X8 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb1002b5;         (* arm_SUBS X21 X21 X16 *)
  w 0xca170270;         (* arm_EOR X16 X19 X23 *)
  w 0xfa160153;         (* arm_SBCS X19 X10 X22 *)
  w 0xca1700d6;         (* arm_EOR X22 X6 X23 *)
  w 0xca170108;         (* arm_EOR X8 X8 X23 *)
  w 0xfa0c0226;         (* arm_SBCS X6 X17 X12 *)
  w 0xfa1901ad;         (* arm_SBCS X13 X13 X25 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0xeb11014a;         (* arm_SUBS X10 X10 X17 *)
  w 0xda8a2551;         (* arm_CNEG X17 X10 Condition_CC *)
  w 0xda9f23f9;         (* arm_CSETM X25 Condition_CC *)
  w 0xeb050285;         (* arm_SUBS X5 X20 X5 *)
  w 0xca0c026a;         (* arm_EOR X10 X19 X12 *)
  w 0xda8524b3;         (* arm_CNEG X19 X5 Condition_CC *)
  w 0xca1701f4;         (* arm_EOR X20 X15 X23 *)
  w 0xca0c02b5;         (* arm_EOR X21 X21 X12 *)
  w 0xda99232f;         (* arm_CINV X15 X25 Condition_CC *)
  w 0x9b137e39;         (* arm_MUL X25 X17 X19 *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa1702c5;         (* arm_SBCS X5 X22 X23 *)
  w 0xca0c00c6;         (* arm_EOR X6 X6 X12 *)
  w 0xfa170294;         (* arm_SBCS X20 X20 X23 *)
  w 0xca0c01b6;         (* arm_EOR X22 X13 X12 *)
  w 0xda170108;         (* arm_SBC X8 X8 X23 *)
  w 0xeb0c02b5;         (* arm_SUBS X21 X21 X12 *)
  w 0x9bd37e33;         (* arm_UMULH X19 X17 X19 *)
  w 0xfa0c014a;         (* arm_SBCS X10 X10 X12 *)
  w 0xfa0c00d1;         (* arm_SBCS X17 X6 X12 *)
  w 0xca0f0266;         (* arm_EOR X6 X19 X15 *)
  w 0xca0f0333;         (* arm_EOR X19 X25 X15 *)
  w 0x9bd47e39;         (* arm_UMULH X25 X17 X20 *)
  w 0xda0c02cd;         (* arm_SBC X13 X22 X12 *)
  w 0xb10005ff;         (* arm_CMN X15 (rvalue (word 1)) *)
  w 0xba1301d6;         (* arm_ADCS X22 X14 X19 *)
  w 0xba060353;         (* arm_ADCS X19 X26 X6 *)
  w 0xa9406be6;         (* arm_LDP X6 X26 SP (Immediate_Offset (iword (&0))) *)
  w 0xba0f030e;         (* arm_ADCS X14 X24 X15 *)
  w 0x9bd07eb8;         (* arm_UMULH X24 X21 X16 *)
  w 0xba0f00e7;         (* arm_ADCS X7 X7 X15 *)
  w 0x9a0f008f;         (* arm_ADC X15 X4 X15 *)
  w 0xab060124;         (* arm_ADDS X4 X9 X6 *)
  w 0xca0c02e9;         (* arm_EOR X9 X23 X12 *)
  w 0xba1a006c;         (* arm_ADCS X12 X3 X26 *)
  w 0xa90033e4;         (* arm_STP X4 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9416be4;         (* arm_LDP X4 X26 SP (Immediate_Offset (iword (&16))) *)
  w 0x9bc57d4c;         (* arm_UMULH X12 X10 X5 *)
  w 0xa9425fe6;         (* arm_LDP X6 X23 SP (Immediate_Offset (iword (&32))) *)
  w 0xba040163;         (* arm_ADCS X3 X11 X4 *)
  w 0x9b087da4;         (* arm_MUL X4 X13 X8 *)
  w 0xba1a02da;         (* arm_ADCS X26 X22 X26 *)
  w 0xa9432ff6;         (* arm_LDP X22 X11 SP (Immediate_Offset (iword (&48))) *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0xa9016be3;         (* arm_STP X3 X26 SP (Immediate_Offset (iword (&16))) *)
  w 0x9b057d5a;         (* arm_MUL X26 X10 X5 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xa9023be6;         (* arm_STP X6 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0xf94023e6;         (* arm_LDR X6 SP (Immediate_Offset (word 64)) *)
  w 0xba1600f6;         (* arm_ADCS X22 X7 X22 *)
  w 0xba0b01ee;         (* arm_ADCS X14 X15 X11 *)
  w 0x9b147e2b;         (* arm_MUL X11 X17 X20 *)
  w 0x9a1f00d3;         (* arm_ADC X19 X6 XZR *)
  w 0xa9033bf6;         (* arm_STP X22 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0xab18034e;         (* arm_ADDS X14 X26 X24 *)
  w 0xf90023f3;         (* arm_STR X19 SP (Immediate_Offset (word 64)) *)
  w 0x9bc87db3;         (* arm_UMULH X19 X13 X8 *)
  w 0xba0c0167;         (* arm_ADCS X7 X11 X12 *)
  w 0xba190096;         (* arm_ADCS X22 X4 X25 *)
  w 0x9b107ea6;         (* arm_MUL X6 X21 X16 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb0d022b;         (* arm_SUBS X11 X17 X13 *)
  w 0xda8b256c;         (* arm_CNEG X12 X11 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb140118;         (* arm_SUBS X24 X8 X20 *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xab0601c4;         (* arm_ADDS X4 X14 X6 *)
  w 0xba0e00ee;         (* arm_ADCS X14 X7 X14 *)
  w 0x9b187d83;         (* arm_MUL X3 X12 X24 *)
  w 0xba0702c7;         (* arm_ADCS X7 X22 X7 *)
  w 0xba160276;         (* arm_ADCS X22 X19 X22 *)
  w 0x9bd87d8c;         (* arm_UMULH X12 X12 X24 *)
  w 0x9a1303f8;         (* arm_ADC X24 XZR X19 *)
  w 0xab0601d3;         (* arm_ADDS X19 X14 X6 *)
  w 0xca0b0063;         (* arm_EOR X3 X3 X11 *)
  w 0xba0400fa;         (* arm_ADCS X26 X7 X4 *)
  w 0xba0e02ce;         (* arm_ADCS X14 X22 X14 *)
  w 0xba070319;         (* arm_ADCS X25 X24 X7 *)
  w 0xba1603f7;         (* arm_ADCS X23 XZR X22 *)
  w 0xca0b0187;         (* arm_EOR X7 X12 X11 *)
  w 0x9a1803ec;         (* arm_ADC X12 XZR X24 *)
  w 0xeb0a02b6;         (* arm_SUBS X22 X21 X10 *)
  w 0xda9626d8;         (* arm_CNEG X24 X22 Condition_CC *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xeb1000af;         (* arm_SUBS X15 X5 X16 *)
  w 0xda9622d6;         (* arm_CINV X22 X22 Condition_CC *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba030323;         (* arm_ADCS X3 X25 X3 *)
  w 0x9b0f7f19;         (* arm_MUL X25 X24 X15 *)
  w 0xba0702f7;         (* arm_ADCS X23 X23 X7 *)
  w 0x9a0b018b;         (* arm_ADC X11 X12 X11 *)
  w 0xeb0d0147;         (* arm_SUBS X7 X10 X13 *)
  w 0x9bcf7f0f;         (* arm_UMULH X15 X24 X15 *)
  w 0xda8724ec;         (* arm_CNEG X12 X7 Condition_CC *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0xca160338;         (* arm_EOR X24 X25 X22 *)
  w 0xca1601f9;         (* arm_EOR X25 X15 X22 *)
  w 0xb10006df;         (* arm_CMN X22 (rvalue (word 1)) *)
  w 0xba180098;         (* arm_ADCS X24 X4 X24 *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0xba16034f;         (* arm_ADCS X15 X26 X22 *)
  w 0xba1601c4;         (* arm_ADCS X4 X14 X22 *)
  w 0xba16007a;         (* arm_ADCS X26 X3 X22 *)
  w 0xba1602f9;         (* arm_ADCS X25 X23 X22 *)
  w 0x9a160177;         (* arm_ADC X23 X11 X22 *)
  w 0xeb1102ae;         (* arm_SUBS X14 X21 X17 *)
  w 0xda8e25c3;         (* arm_CNEG X3 X14 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb05010e;         (* arm_SUBS X14 X8 X5 *)
  w 0xda8e25ce;         (* arm_CNEG X14 X14 Condition_CC *)
  w 0xda8720e7;         (* arm_CINV X7 X7 Condition_CC *)
  w 0xeb0d02ad;         (* arm_SUBS X13 X21 X13 *)
  w 0xda8d25b5;         (* arm_CNEG X21 X13 Condition_CC *)
  w 0xda9f23ed;         (* arm_CSETM X13 Condition_CC *)
  w 0x9b0e7d96;         (* arm_MUL X22 X12 X14 *)
  w 0xeb100108;         (* arm_SUBS X8 X8 X16 *)
  w 0xda8d21ad;         (* arm_CINV X13 X13 Condition_CC *)
  w 0x9bce7d8e;         (* arm_UMULH X14 X12 X14 *)
  w 0xda88250c;         (* arm_CNEG X12 X8 Condition_CC *)
  w 0xeb100288;         (* arm_SUBS X8 X20 X16 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0xda8b2170;         (* arm_CINV X16 X11 Condition_CC *)
  w 0xca0702d6;         (* arm_EOR X22 X22 X7 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0xca0701ce;         (* arm_EOR X14 X14 X7 *)
  w 0xba160084;         (* arm_ADCS X4 X4 X22 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0xba0e0356;         (* arm_ADCS X22 X26 X14 *)
  w 0xba07032e;         (* arm_ADCS X14 X25 X7 *)
  w 0xca090319;         (* arm_EOR X25 X24 X9 *)
  w 0x9a0702fa;         (* arm_ADC X26 X23 X7 *)
  w 0x9bc87c67;         (* arm_UMULH X7 X3 X8 *)
  w 0xeb110151;         (* arm_SUBS X17 X10 X17 *)
  w 0xda912638;         (* arm_CNEG X24 X17 Condition_CC *)
  w 0xca100163;         (* arm_EOR X3 X11 X16 *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb050294;         (* arm_SUBS X20 X20 X5 *)
  w 0xda942685;         (* arm_CNEG X5 X20 Condition_CC *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0x9b0c7eb1;         (* arm_MUL X17 X21 X12 *)
  w 0xca1000e8;         (* arm_EOR X8 X7 X16 *)
  w 0xba03026a;         (* arm_ADCS X10 X19 X3 *)
  w 0x92402133;         (* arm_AND X19 X9 (rvalue (word 511)) *)
  w 0xba0801f4;         (* arm_ADCS X20 X15 X8 *)
  w 0x9bcc7eaf;         (* arm_UMULH X15 X21 X12 *)
  w 0xca09014c;         (* arm_EOR X12 X10 X9 *)
  w 0xca0900c8;         (* arm_EOR X8 X6 X9 *)
  w 0xba100086;         (* arm_ADCS X6 X4 X16 *)
  w 0xba1002c4;         (* arm_ADCS X4 X22 X16 *)
  w 0xba1001d5;         (* arm_ADCS X21 X14 X16 *)
  w 0x9a100347;         (* arm_ADC X7 X26 X16 *)
  w 0x9b057f0a;         (* arm_MUL X10 X24 X5 *)
  w 0xb10005bf;         (* arm_CMN X13 (rvalue (word 1)) *)
  w 0xa9403823;         (* arm_LDP X3 X14 X1 (Immediate_Offset (iword (&0))) *)
  w 0xca0d0231;         (* arm_EOR X17 X17 X13 *)
  w 0x9bc57f05;         (* arm_UMULH X5 X24 X5 *)
  w 0xba110294;         (* arm_ADCS X20 X20 X17 *)
  w 0xca0d01f1;         (* arm_EOR X17 X15 X13 *)
  w 0xba1100d0;         (* arm_ADCS X16 X6 X17 *)
  w 0xca0b0156;         (* arm_EOR X22 X10 X11 *)
  w 0xba0d0097;         (* arm_ADCS X23 X4 X13 *)
  w 0x93c3d1ca;         (* arm_EXTR X10 X14 X3 52 *)
  w 0x9240cc7a;         (* arm_AND X26 X3 (rvalue (word 4503599627370495)) *)
  w 0xba0d02b8;         (* arm_ADCS X24 X21 X13 *)
  w 0x9240cd4f;         (* arm_AND X15 X10 (rvalue (word 4503599627370495)) *)
  w 0x9a0d00e6;         (* arm_ADC X6 X7 X13 *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba160291;         (* arm_ADCS X17 X20 X22 *)
  w 0xca0b00a4;         (* arm_EOR X4 X5 X11 *)
  w 0xa9402bf5;         (* arm_LDP X21 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xba040207;         (* arm_ADCS X7 X16 X4 *)
  w 0xca090230;         (* arm_EOR X16 X17 X9 *)
  w 0xca0900ed;         (* arm_EOR X13 X7 X9 *)
  w 0xa94147e3;         (* arm_LDP X3 X17 SP (Immediate_Offset (iword (&16))) *)
  w 0xba0b02e7;         (* arm_ADCS X7 X23 X11 *)
  w 0xca0900f7;         (* arm_EOR X23 X7 X9 *)
  w 0xa9425be5;         (* arm_LDP X5 X22 SP (Immediate_Offset (iword (&32))) *)
  w 0xba0b0307;         (* arm_ADCS X7 X24 X11 *)
  w 0x9a0b00d8;         (* arm_ADC X24 X6 X11 *)
  w 0xf9402046;         (* arm_LDR X6 X2 (Immediate_Offset (word 64)) *)
  w 0xab150114;         (* arm_ADDS X20 X8 X21 *)
  w 0xd377da8b;         (* arm_LSL X11 X20 9 *)
  w 0xca0900e4;         (* arm_EOR X4 X7 X9 *)
  w 0xaa130167;         (* arm_ORR X7 X11 X19 *)
  w 0xca090308;         (* arm_EOR X8 X24 X9 *)
  w 0xba0a032b;         (* arm_ADCS X11 X25 X10 *)
  w 0x9b1a7cda;         (* arm_MUL X26 X6 X26 *)
  w 0xa94363f3;         (* arm_LDP X19 X24 SP (Immediate_Offset (iword (&48))) *)
  w 0xba03018c;         (* arm_ADCS X12 X12 X3 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0xba0501a9;         (* arm_ADCS X9 X13 X5 *)
  w 0xf94023f9;         (* arm_LDR X25 SP (Immediate_Offset (word 64)) *)
  w 0x93d4dd74;         (* arm_EXTR X20 X11 X20 55 *)
  w 0xba1602ed;         (* arm_ADCS X13 X23 X22 *)
  w 0xba130084;         (* arm_ADCS X4 X4 X19 *)
  w 0x93cbdd97;         (* arm_EXTR X23 X12 X11 55 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x9a1f032b;         (* arm_ADC X11 X25 XZR *)
  w 0xab150135;         (* arm_ADDS X21 X9 X21 *)
  w 0x93ccde09;         (* arm_EXTR X9 X16 X12 55 *)
  w 0xd377fe0c;         (* arm_LSR X12 X16 55 *)
  w 0xba0a01aa;         (* arm_ADCS X10 X13 X10 *)
  w 0x9b0f7ccf;         (* arm_MUL X15 X6 X15 *)
  w 0xba03008d;         (* arm_ADCS X13 X4 X3 *)
  w 0xa9401050;         (* arm_LDP X16 X4 X2 (Immediate_Offset (iword (&0))) *)
  w 0xf9402023;         (* arm_LDR X3 X1 (Immediate_Offset (word 64)) *)
  w 0xba110111;         (* arm_ADCS X17 X8 X17 *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0xba1402d4;         (* arm_ADCS X20 X22 X20 *)
  w 0xba170268;         (* arm_ADCS X8 X19 X23 *)
  w 0x9240ce16;         (* arm_AND X22 X16 (rvalue (word 4503599627370495)) *)
  w 0xa9411c33;         (* arm_LDP X19 X7 X1 (Immediate_Offset (iword (&16))) *)
  w 0xba090309;         (* arm_ADCS X9 X24 X9 *)
  w 0x93d0d098;         (* arm_EXTR X24 X4 X16 52 *)
  w 0x9a190190;         (* arm_ADC X16 X12 X25 *)
  w 0x9b167c76;         (* arm_MUL X22 X3 X22 *)
  w 0x9240cf19;         (* arm_AND X25 X24 (rvalue (word 4503599627370495)) *)
  w 0x93cea26e;         (* arm_EXTR X14 X19 X14 40 *)
  w 0x9240cdcc;         (* arm_AND X12 X14 (rvalue (word 4503599627370495)) *)
  w 0x93d370f7;         (* arm_EXTR X23 X7 X19 28 *)
  w 0xa9416053;         (* arm_LDP X19 X24 X2 (Immediate_Offset (iword (&16))) *)
  w 0x9b197c6e;         (* arm_MUL X14 X3 X25 *)
  w 0x9240cef7;         (* arm_AND X23 X23 (rvalue (word 4503599627370495)) *)
  w 0x8b160356;         (* arm_ADD X22 X26 X22 *)
  w 0xd3503d6b;         (* arm_LSL X11 X11 48 *)
  w 0xd374feda;         (* arm_LSR X26 X22 52 *)
  w 0xd374ced9;         (* arm_LSL X25 X22 12 *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0x93c4a26c;         (* arm_EXTR X12 X19 X4 40 *)
  w 0x8b0e01e4;         (* arm_ADD X4 X15 X14 *)
  w 0x9b177ccf;         (* arm_MUL X15 X6 X23 *)
  w 0x8b1a0084;         (* arm_ADD X4 X4 X26 *)
  w 0x93d37317;         (* arm_EXTR X23 X24 X19 28 *)
  w 0xa9424c2e;         (* arm_LDP X14 X19 X1 (Immediate_Offset (iword (&32))) *)
  w 0x9240cd9a;         (* arm_AND X26 X12 (rvalue (word 4503599627370495)) *)
  w 0x93d9308c;         (* arm_EXTR X12 X4 X25 12 *)
  w 0x9240cef9;         (* arm_AND X25 X23 (rvalue (word 4503599627370495)) *)
  w 0xab0c02b5;         (* arm_ADDS X21 X21 X12 *)
  w 0x9b1a7c6c;         (* arm_MUL X12 X3 X26 *)
  w 0x93c741d7;         (* arm_EXTR X23 X14 X7 16 *)
  w 0x9240cef7;         (* arm_AND X23 X23 (rvalue (word 4503599627370495)) *)
  w 0x9b197c67;         (* arm_MUL X7 X3 X25 *)
  w 0xa9426859;         (* arm_LDP X25 X26 X2 (Immediate_Offset (iword (&32))) *)
  w 0x8b0c02cc;         (* arm_ADD X12 X22 X12 *)
  w 0x93cee276;         (* arm_EXTR X22 X19 X14 56 *)
  w 0x9b177cd7;         (* arm_MUL X23 X6 X23 *)
  w 0xd344fdce;         (* arm_LSR X14 X14 4 *)
  w 0x93d84338;         (* arm_EXTR X24 X25 X24 16 *)
  w 0x8b0701e7;         (* arm_ADD X7 X15 X7 *)
  w 0x9240cf0f;         (* arm_AND X15 X24 (rvalue (word 4503599627370495)) *)
  w 0x9240ced6;         (* arm_AND X22 X22 (rvalue (word 4503599627370495)) *)
  w 0xd374fc98;         (* arm_LSR X24 X4 52 *)
  w 0x9b0f7c6f;         (* arm_MUL X15 X3 X15 *)
  w 0x9240cdce;         (* arm_AND X14 X14 (rvalue (word 4503599627370495)) *)
  w 0x8b18018c;         (* arm_ADD X12 X12 X24 *)
  w 0xd374cc98;         (* arm_LSL X24 X4 12 *)
  w 0xd374fd84;         (* arm_LSR X4 X12 52 *)
  w 0x93d86198;         (* arm_EXTR X24 X12 X24 24 *)
  w 0xba18014a;         (* arm_ADCS X10 X10 X24 *)
  w 0xd374cd98;         (* arm_LSL X24 X12 12 *)
  w 0x8b0400ec;         (* arm_ADD X12 X7 X4 *)
  w 0x9b167cd6;         (* arm_MUL X22 X6 X22 *)
  w 0x8b0f02e4;         (* arm_ADD X4 X23 X15 *)
  w 0x93d89187;         (* arm_EXTR X7 X12 X24 36 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0xd374cd8f;         (* arm_LSL X15 X12 12 *)
  w 0x8b0b0087;         (* arm_ADD X7 X4 X11 *)
  w 0xd374fd98;         (* arm_LSR X24 X12 52 *)
  w 0xa9432c57;         (* arm_LDP X23 X11 X2 (Immediate_Offset (iword (&48))) *)
  w 0x8b1800e4;         (* arm_ADD X4 X7 X24 *)
  w 0x9b0e7ccc;         (* arm_MUL X12 X6 X14 *)
  w 0x93d9e347;         (* arm_EXTR X7 X26 X25 56 *)
  w 0x93cfc08e;         (* arm_EXTR X14 X4 X15 48 *)
  w 0x9240cce2;         (* arm_AND X2 X7 (rvalue (word 4503599627370495)) *)
  w 0x93d78178;         (* arm_EXTR X24 X11 X23 32 *)
  w 0xa9431c2f;         (* arm_LDP X15 X7 X1 (Immediate_Offset (iword (&48))) *)
  w 0x9240cf01;         (* arm_AND X1 X24 (rvalue (word 4503599627370495)) *)
  w 0xd374fc98;         (* arm_LSR X24 X4 52 *)
  w 0x9b027c62;         (* arm_MUL X2 X3 X2 *)
  w 0x93dab2fa;         (* arm_EXTR X26 X23 X26 44 *)
  w 0xd344ff37;         (* arm_LSR X23 X25 4 *)
  w 0x9240cef7;         (* arm_AND X23 X23 (rvalue (word 4503599627370495)) *)
  w 0x9240cf59;         (* arm_AND X25 X26 (rvalue (word 4503599627370495)) *)
  w 0x93cf80fa;         (* arm_EXTR X26 X7 X15 32 *)
  w 0x93d3b1f3;         (* arm_EXTR X19 X15 X19 44 *)
  w 0x9b177c77;         (* arm_MUL X23 X3 X23 *)
  w 0x9240cf4f;         (* arm_AND X15 X26 (rvalue (word 4503599627370495)) *)
  w 0xd374cc9a;         (* arm_LSL X26 X4 12 *)
  w 0x9240ce64;         (* arm_AND X4 X19 (rvalue (word 4503599627370495)) *)
  w 0xd354fd6b;         (* arm_LSR X11 X11 20 *)
  w 0x9b047cd3;         (* arm_MUL X19 X6 X4 *)
  w 0xba0e0231;         (* arm_ADCS X17 X17 X14 *)
  w 0x8b0202ce;         (* arm_ADD X14 X22 X2 *)
  w 0x8b170196;         (* arm_ADD X22 X12 X23 *)
  w 0xd354fce7;         (* arm_LSR X7 X7 20 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0x93daf2c2;         (* arm_EXTR X2 X22 X26 60 *)
  w 0x9b197c78;         (* arm_MUL X24 X3 X25 *)
  w 0xd374fed6;         (* arm_LSR X22 X22 52 *)
  w 0x8b1601ce;         (* arm_ADD X14 X14 X22 *)
  w 0xd378dc56;         (* arm_LSL X22 X2 8 *)
  w 0x93d621d6;         (* arm_EXTR X22 X14 X22 8 *)
  w 0xd374cdc2;         (* arm_LSL X2 X14 12 *)
  w 0x9b017c61;         (* arm_MUL X1 X3 X1 *)
  w 0xba1600ac;         (* arm_ADCS X12 X5 X22 *)
  w 0x9b0f7cc5;         (* arm_MUL X5 X6 X15 *)
  w 0x8a0d015a;         (* arm_AND X26 X10 X13 *)
  w 0x8a110344;         (* arm_AND X4 X26 X17 *)
  w 0x8b180277;         (* arm_ADD X23 X19 X24 *)
  w 0xd374fdce;         (* arm_LSR X14 X14 52 *)
  w 0x9b0b7c76;         (* arm_MUL X22 X3 X11 *)
  w 0x8b0e02eb;         (* arm_ADD X11 X23 X14 *)
  w 0x93c25179;         (* arm_EXTR X25 X11 X2 20 *)
  w 0xd374cd73;         (* arm_LSL X19 X11 12 *)
  w 0xba190299;         (* arm_ADCS X25 X20 X25 *)
  w 0x8a0c008e;         (* arm_AND X14 X4 X12 *)
  w 0x8b0100a1;         (* arm_ADD X1 X5 X1 *)
  w 0x8a1901ce;         (* arm_AND X14 X14 X25 *)
  w 0x9b077ccf;         (* arm_MUL X15 X6 X7 *)
  w 0x8b1601fa;         (* arm_ADD X26 X15 X22 *)
  w 0x9b037cc6;         (* arm_MUL X6 X6 X3 *)
  w 0xd374fd76;         (* arm_LSR X22 X11 52 *)
  w 0x8b160024;         (* arm_ADD X4 X1 X22 *)
  w 0xd374fc81;         (* arm_LSR X1 X4 52 *)
  w 0x93d38083;         (* arm_EXTR X3 X4 X19 32 *)
  w 0xd374cc8f;         (* arm_LSL X15 X4 12 *)
  w 0x8b010347;         (* arm_ADD X7 X26 X1 *)
  w 0xba030117;         (* arm_ADCS X23 X8 X3 *)
  w 0x93cfb0f4;         (* arm_EXTR X20 X7 X15 44 *)
  w 0x8a1701c3;         (* arm_AND X3 X14 X23 *)
  w 0xd36cfcf3;         (* arm_LSR X19 X7 44 *)
  w 0xba140127;         (* arm_ADCS X7 X9 X20 *)
  w 0x8b1300cb;         (* arm_ADD X11 X6 X19 *)
  w 0x9a0b0204;         (* arm_ADC X4 X16 X11 *)
  w 0xd349fc8e;         (* arm_LSR X14 X4 9 *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0x8a07006f;         (* arm_AND X15 X3 X7 *)
  w 0xb277d883;         (* arm_ORR X3 X4 (rvalue (word 18446744073709551104)) *)
  w 0xba0e02bf;         (* arm_ADCS XZR X21 X14 *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f007f;         (* arm_ADCS XZR X3 XZR *)
  w 0xba0e02ab;         (* arm_ADCS X11 X21 X14 *)
  w 0x9240216e;         (* arm_AND X14 X11 (rvalue (word 511)) *)
  w 0xba1f0141;         (* arm_ADCS X1 X10 XZR *)
  w 0x93cb242a;         (* arm_EXTR X10 X1 X11 9 *)
  w 0xf900200e;         (* arm_STR X14 X0 (Immediate_Offset (word 64)) *)
  w 0xba1f01ae;         (* arm_ADCS X14 X13 XZR *)
  w 0x93c125cb;         (* arm_EXTR X11 X14 X1 9 *)
  w 0xba1f0221;         (* arm_ADCS X1 X17 XZR *)
  w 0x93ce2424;         (* arm_EXTR X4 X1 X14 9 *)
  w 0xa9002c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&0))) *)
  w 0xba1f018b;         (* arm_ADCS X11 X12 XZR *)
  w 0x93c1256e;         (* arm_EXTR X14 X11 X1 9 *)
  w 0xba1f032a;         (* arm_ADCS X10 X25 XZR *)
  w 0x93cb254b;         (* arm_EXTR X11 X10 X11 9 *)
  w 0xa9013804;         (* arm_STP X4 X14 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba1f02ee;         (* arm_ADCS X14 X23 XZR *)
  w 0x93ca25ca;         (* arm_EXTR X10 X14 X10 9 *)
  w 0xba1f00e1;         (* arm_ADCS X1 X7 XZR *)
  w 0xa902280b;         (* arm_STP X11 X10 X0 (Immediate_Offset (iword (&32))) *)
  w 0x93ce242e;         (* arm_EXTR X14 X1 X14 9 *)
  w 0x9a1f006a;         (* arm_ADC X10 X3 XZR *)
  w 0x93c1255a;         (* arm_EXTR X26 X10 X1 9 *)
  w 0xa903680e;         (* arm_STP X14 X26 X0 (Immediate_Offset (iword (&48))) *)
  w 0x910143ff;         (* arm_ADD SP SP (rvalue (word 80)) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0x3dc00837;         (* arm_LDR Q23 X1 (Immediate_Offset (word 32)) *)
  w 0xa9420829;         (* arm_LDP X9 X2 X1 (Immediate_Offset (iword (&32))) *)
  w 0x3dc00830;         (* arm_LDR Q16 X1 (Immediate_Offset (word 32)) *)
  w 0x3dc00c34;         (* arm_LDR Q20 X1 (Immediate_Offset (word 48)) *)
  w 0xa9433426;         (* arm_LDP X6 X13 X1 (Immediate_Offset (iword (&48))) *)
  w 0x4ea00ae2;         (* arm_REV64_VEC Q2 Q23 32 *)
  w 0x9b027d2e;         (* arm_MUL X14 X9 X2 *)
  w 0x3dc00c3f;         (* arm_LDR Q31 X1 (Immediate_Offset (word 48)) *)
  w 0xeb020136;         (* arm_SUBS X22 X9 X2 *)
  w 0x4e975afa;         (* arm_UZP2 Q26 Q23 Q23 32 *)
  w 0x4eb09c5e;         (* arm_MUL_VEC Q30 Q2 Q16 32 128 *)
  w 0x0ea12a80;         (* arm_XTN Q0 Q20 32 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0x0ea12a15;         (* arm_XTN Q21 Q16 32 *)
  w 0x0ea12af7;         (* arm_XTN Q23 Q23 32 *)
  w 0x9bc67d2a;         (* arm_UMULH X10 X9 X6 *)
  w 0x4ea00bfb;         (* arm_REV64_VEC Q27 Q31 32 *)
  w 0x2ebac2a2;         (* arm_UMULL_VEC Q2 Q21 Q26 32 *)
  w 0xda9626d7;         (* arm_CNEG X23 X22 Condition_CC *)
  w 0x6ea02bd9;         (* arm_UADDLP Q25 Q30 32 *)
  w 0x2eb7c2b2;         (* arm_UMULL_VEC Q18 Q21 Q23 32 *)
  w 0x9b067d36;         (* arm_MUL X22 X9 X6 *)
  w 0x4eb49f66;         (* arm_MUL_VEC Q6 Q27 Q20 32 128 *)
  w 0x4e945a91;         (* arm_UZP2 Q17 Q20 Q20 32 *)
  w 0x4f605734;         (* arm_SHL_VEC Q20 Q25 32 64 128 *)
  w 0x4e9f5bfb;         (* arm_UZP2 Q27 Q31 Q31 32 *)
  w 0x9b0d7c50;         (* arm_MUL X16 X2 X13 *)
  w 0x2eb782b4;         (* arm_UMLAL_VEC Q20 Q21 Q23 32 *)
  w 0x6f601642;         (* arm_USRA_VEC Q2 Q18 32 64 128 *)
  w 0xab0a02c8;         (* arm_ADDS X8 X22 X10 *)
  w 0x2ebbc239;         (* arm_UMULL_VEC Q25 Q17 Q27 32 *)
  w 0x0ea12bff;         (* arm_XTN Q31 Q31 32 *)
  w 0x6f00e5e1;         (* arm_MOVI Q1 (word 4294967295) *)
  w 0x9a1f0143;         (* arm_ADC X3 X10 XZR *)
  w 0x9bcd7c55;         (* arm_UMULH X21 X2 X13 *)
  w 0x4e905a15;         (* arm_UZP2 Q21 Q16 Q16 32 *)
  w 0x2ebbc012;         (* arm_UMULL_VEC Q18 Q0 Q27 32 *)
  w 0xeb0601b3;         (* arm_SUBS X19 X13 X6 *)
  w 0x4e211c47;         (* arm_AND_VEC Q7 Q2 Q1 128 *)
  w 0x2ebfc01b;         (* arm_UMULL_VEC Q27 Q0 Q31 32 *)
  w 0xda932674;         (* arm_CNEG X20 X19 Condition_CC *)
  w 0x6f00e5fe;         (* arm_MOVI Q30 (word 4294967295) *)
  w 0x2ebac2b0;         (* arm_UMULL_VEC Q16 Q21 Q26 32 *)
  w 0x2eb782a7;         (* arm_UMLAL_VEC Q7 Q21 Q23 32 *)
  w 0x9b147ef3;         (* arm_MUL X19 X23 X20 *)
  w 0xda8c2187;         (* arm_CINV X7 X12 Condition_CC *)
  w 0x6ea028c6;         (* arm_UADDLP Q6 Q6 32 *)
  w 0xca07026c;         (* arm_EOR X12 X19 X7 *)
  w 0xab10010b;         (* arm_ADDS X11 X8 X16 *)
  w 0x9bd47eea;         (* arm_UMULH X10 X23 X20 *)
  w 0x3dc00021;         (* arm_LDR Q1 X1 (Immediate_Offset (word 0)) *)
  w 0x6f601450;         (* arm_USRA_VEC Q16 Q2 32 64 128 *)
  w 0xba150073;         (* arm_ADCS X19 X3 X21 *)
  w 0x4f6054c2;         (* arm_SHL_VEC Q2 Q6 32 64 128 *)
  w 0x9a1f02b4;         (* arm_ADC X20 X21 XZR *)
  w 0xab100271;         (* arm_ADDS X17 X19 X16 *)
  w 0x6f601772;         (* arm_USRA_VEC Q18 Q27 32 64 128 *)
  w 0x9a1f0293;         (* arm_ADC X19 X20 XZR *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0x2ebf8002;         (* arm_UMLAL_VEC Q2 Q0 Q31 32 *)
  w 0x9bc27d30;         (* arm_UMULH X16 X9 X2 *)
  w 0xba0c0168;         (* arm_ADCS X8 X11 X12 *)
  w 0x6f6014f0;         (* arm_USRA_VEC Q16 Q7 32 64 128 *)
  w 0xf940202c;         (* arm_LDR X12 X1 (Immediate_Offset (word 64)) *)
  w 0xca070154;         (* arm_EOR X20 X10 X7 *)
  w 0x9bcd7cca;         (* arm_UMULH X10 X6 X13 *)
  w 0x4e083c57;         (* arm_UMOV X23 Q2 0 8 *)
  w 0x4e183c43;         (* arm_UMOV X3 Q2 1 8 *)
  w 0xba140235;         (* arm_ADCS X21 X17 X20 *)
  w 0x6f601659;         (* arm_USRA_VEC Q25 Q18 32 64 128 *)
  w 0x4e3e1e57;         (* arm_AND_VEC Q23 Q18 Q30 128 *)
  w 0x9a070267;         (* arm_ADC X7 X19 X7 *)
  w 0xab1602d6;         (* arm_ADDS X22 X22 X22 *)
  w 0x3dc00427;         (* arm_LDR Q7 X1 (Immediate_Offset (word 16)) *)
  w 0xba080111;         (* arm_ADCS X17 X8 X8 *)
  w 0x2ebf8237;         (* arm_UMLAL_VEC Q23 Q17 Q31 32 *)
  w 0x4e083e13;         (* arm_UMOV X19 Q16 0 8 *)
  w 0x9b0c7d8b;         (* arm_MUL X11 X12 X12 *)
  w 0x3dc00024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 0)) *)
  w 0x6f6016f9;         (* arm_USRA_VEC Q25 Q23 32 64 128 *)
  w 0x8b0c0185;         (* arm_ADD X5 X12 X12 *)
  w 0xba1502af;         (* arm_ADCS X15 X21 X21 *)
  w 0x3dc0003c;         (* arm_LDR Q28 X1 (Immediate_Offset (word 0)) *)
  w 0x4e183e8c;         (* arm_UMOV X12 Q20 1 8 *)
  w 0xba0700f8;         (* arm_ADCS X24 X7 X7 *)
  w 0x4e183e15;         (* arm_UMOV X21 Q16 1 8 *)
  w 0x9a1f03e4;         (* arm_ADC X4 XZR XZR *)
  w 0xab0e0273;         (* arm_ADDS X19 X19 X14 *)
  w 0x3dc00432;         (* arm_LDR Q18 X1 (Immediate_Offset (word 16)) *)
  w 0x0ea1283a;         (* arm_XTN Q26 Q1 32 *)
  w 0xba100188;         (* arm_ADCS X8 X12 X16 *)
  w 0x9a1f02b5;         (* arm_ADC X21 X21 XZR *)
  w 0xab0e0267;         (* arm_ADDS X7 X19 X14 *)
  w 0x0ea128f7;         (* arm_XTN Q23 Q7 32 *)
  w 0x4ea00b95;         (* arm_REV64_VEC Q21 Q28 32 *)
  w 0xba10010c;         (* arm_ADCS X12 X8 X16 *)
  w 0xa9404c34;         (* arm_LDP X20 X19 X1 (Immediate_Offset (iword (&0))) *)
  w 0x4e183f30;         (* arm_UMOV X16 Q25 1 8 *)
  w 0x0ea12b96;         (* arm_XTN Q22 Q28 32 *)
  w 0x9a1f02ae;         (* arm_ADC X14 X21 XZR *)
  w 0xab0c02c8;         (* arm_ADDS X8 X22 X12 *)
  w 0x4e9c5b98;         (* arm_UZP2 Q24 Q28 Q28 32 *)
  w 0x4ea00a5c;         (* arm_REV64_VEC Q28 Q18 32 *)
  w 0x9b0d7ccc;         (* arm_MUL X12 X6 X13 *)
  w 0x4ea19eb0;         (* arm_MUL_VEC Q16 Q21 Q1 32 128 *)
  w 0x0f2084ff;         (* arm_SHRN Q31 Q7 32 32 *)
  w 0xba0e0236;         (* arm_ADCS X22 X17 X14 *)
  w 0x4e083f2e;         (* arm_UMOV X14 Q25 0 8 *)
  w 0x9240ce95;         (* arm_AND X21 X20 (rvalue (word 4503599627370495)) *)
  w 0x2eb8c351;         (* arm_UMULL_VEC Q17 Q26 Q24 32 *)
  w 0x3dc00822;         (* arm_LDR Q2 X1 (Immediate_Offset (word 32)) *)
  w 0xba1f01f1;         (* arm_ADCS X17 X15 XZR *)
  w 0x3dc00c3e;         (* arm_LDR Q30 X1 (Immediate_Offset (word 48)) *)
  w 0x2eb6c347;         (* arm_UMULL_VEC Q7 Q26 Q22 32 *)
  w 0xba1f030f;         (* arm_ADCS X15 X24 XZR *)
  w 0x3dc00420;         (* arm_LDR Q0 X1 (Immediate_Offset (word 16)) *)
  w 0x6f00e5e6;         (* arm_MOVI Q6 (word 4294967295) *)
  w 0x9a1f0084;         (* arm_ADC X4 X4 XZR *)
  w 0xab0c01ce;         (* arm_ADDS X14 X14 X12 *)
  w 0x4e841a5b;         (* arm_UZP1 Q27 Q18 Q4 32 *)
  w 0x4e815833;         (* arm_UZP2 Q19 Q1 Q1 32 *)
  w 0xba0a0078;         (* arm_ADCS X24 X3 X10 *)
  w 0x9b157ca3;         (* arm_MUL X3 X5 X21 *)
  w 0x2ebfc2fd;         (* arm_UMULL_VEC Q29 Q23 Q31 32 *)
  w 0x3dc00025;         (* arm_LDR Q5 X1 (Immediate_Offset (word 0)) *)
  w 0x9a1f0215;         (* arm_ADC X21 X16 XZR *)
  w 0xab0c01d0;         (* arm_ADDS X16 X14 X12 *)
  w 0x93d4d26c;         (* arm_EXTR X12 X19 X20 52 *)
  w 0x2eb8c272;         (* arm_UMULL_VEC Q18 Q19 Q24 32 *)
  w 0xba0a0318;         (* arm_ADCS X24 X24 X10 *)
  w 0x9240cd8a;         (* arm_AND X10 X12 (rvalue (word 4503599627370495)) *)
  w 0xa941302e;         (* arm_LDP X14 X12 X1 (Immediate_Offset (iword (&16))) *)
  w 0x6f6014f1;         (* arm_USRA_VEC Q17 Q7 32 64 128 *)
  w 0x9a1f02b5;         (* arm_ADC X21 X21 XZR *)
  w 0xab1102f7;         (* arm_ADDS X23 X23 X17 *)
  w 0x9b0a7cb1;         (* arm_MUL X17 X5 X10 *)
  w 0x4f6157b5;         (* arm_SHL_VEC Q21 Q29 33 64 128 *)
  w 0xd374cc6a;         (* arm_LSL X10 X3 12 *)
  w 0xd374fc61;         (* arm_LSR X1 X3 52 *)
  w 0x4ea0085d;         (* arm_REV64_VEC Q29 Q2 32 *)
  w 0x6ea02a19;         (* arm_UADDLP Q25 Q16 32 *)
  w 0x8b010231;         (* arm_ADD X17 X17 X1 *)
  w 0xba0f0210;         (* arm_ADCS X16 X16 X15 *)
  w 0x93d3a1c3;         (* arm_EXTR X3 X14 X19 40 *)
  w 0x4e083e8f;         (* arm_UMOV X15 Q20 0 8 *)
  w 0x93ca322a;         (* arm_EXTR X10 X17 X10 12 *)
  w 0x9240cc63;         (* arm_AND X3 X3 (rvalue (word 4503599627370495)) *)
  w 0x4f605723;         (* arm_SHL_VEC Q3 Q25 32 64 128 *)
  w 0x4e261e26;         (* arm_AND_VEC Q6 Q17 Q6 128 *)
  w 0x9b037ca1;         (* arm_MUL X1 X5 X3 *)
  w 0x6f601632;         (* arm_USRA_VEC Q18 Q17 32 64 128 *)
  w 0xba040303;         (* arm_ADCS X3 X24 X4 *)
  w 0x93ce7184;         (* arm_EXTR X4 X12 X14 28 *)
  w 0x2eb68266;         (* arm_UMLAL_VEC Q6 Q19 Q22 32 *)
  w 0x0ea12854;         (* arm_XTN Q20 Q2 32 *)
  w 0x2eb68343;         (* arm_UMLAL_VEC Q3 Q26 Q22 32 *)
  w 0x6f00e5fa;         (* arm_MOVI Q26 (word 4294967295) *)
  w 0xd374fe38;         (* arm_LSR X24 X17 52 *)
  w 0x9240cc84;         (* arm_AND X4 X4 (rvalue (word 4503599627370495)) *)
  w 0x4e825853;         (* arm_UZP2 Q19 Q2 Q2 32 *)
  w 0x8b180021;         (* arm_ADD X1 X1 X24 *)
  w 0x9b047cb8;         (* arm_MUL X24 X5 X4 *)
  w 0xd374ce24;         (* arm_LSL X4 X17 12 *)
  w 0x0ea128b8;         (* arm_XTN Q24 Q5 32 *)
  w 0x93c46031;         (* arm_EXTR X17 X1 X4 24 *)
  w 0x9a1f02b5;         (* arm_ADC X21 X21 XZR *)
  w 0x2eb782f5;         (* arm_UMLAL_VEC Q21 Q23 Q23 32 *)
  w 0xab0a01e4;         (* arm_ADDS X4 X15 X10 *)
  w 0xd374cc2a;         (* arm_LSL X10 X1 12 *)
  w 0xba1100ef;         (* arm_ADCS X15 X7 X17 *)
  w 0x4ea49f97;         (* arm_MUL_VEC Q23 Q28 Q4 32 128 *)
  w 0x92402087;         (* arm_AND X7 X4 (rvalue (word 511)) *)
  w 0xd374fc31;         (* arm_LSR X17 X1 52 *)
  w 0x9bcc7e61;         (* arm_UMULH X1 X19 X12 *)
  w 0x4e8558b1;         (* arm_UZP2 Q17 Q5 Q5 32 *)
  w 0x93c425e4;         (* arm_EXTR X4 X15 X4 9 *)
  w 0x8b110318;         (* arm_ADD X24 X24 X17 *)
  w 0x4ea59fbd;         (* arm_MUL_VEC Q29 Q29 Q5 32 128 *)
  w 0x93ca9311;         (* arm_EXTR X17 X24 X10 36 *)
  w 0x93cc412a;         (* arm_EXTR X10 X9 X12 16 *)
  w 0x4e84189c;         (* arm_UZP1 Q28 Q4 Q4 32 *)
  w 0xba110111;         (* arm_ADCS X17 X8 X17 *)
  w 0x9240cd48;         (* arm_AND X8 X10 (rvalue (word 4503599627370495)) *)
  w 0x2eb4c310;         (* arm_UMULL_VEC Q16 Q24 Q20 32 *)
  w 0x93cf262a;         (* arm_EXTR X10 X17 X15 9 *)
  w 0x9b087caf;         (* arm_MUL X15 X5 X8 *)
  w 0xa9002804;         (* arm_STP X4 X10 X0 (Immediate_Offset (iword (&0))) *)
  w 0xd374cf04;         (* arm_LSL X4 X24 12 *)
  w 0xd344fd28;         (* arm_LSR X8 X9 4 *)
  w 0x6ea02ae4;         (* arm_UADDLP Q4 Q23 32 *)
  w 0x9240cd08;         (* arm_AND X8 X8 (rvalue (word 4503599627370495)) *)
  w 0x2eb3c317;         (* arm_UMULL_VEC Q23 Q24 Q19 32 *)
  w 0x9b087ca8;         (* arm_MUL X8 X5 X8 *)
  w 0x93c9e04a;         (* arm_EXTR X10 X2 X9 56 *)
  w 0xd374ff18;         (* arm_LSR X24 X24 52 *)
  w 0x9240cd4a;         (* arm_AND X10 X10 (rvalue (word 4503599627370495)) *)
  w 0x8b1801ef;         (* arm_ADD X15 X15 X24 *)
  w 0x93c4c1e4;         (* arm_EXTR X4 X15 X4 48 *)
  w 0x9b0a7cb8;         (* arm_MUL X24 X5 X10 *)
  w 0xd374fdea;         (* arm_LSR X10 X15 52 *)
  w 0x6f601617;         (* arm_USRA_VEC Q23 Q16 32 64 128 *)
  w 0x8b0a010a;         (* arm_ADD X10 X8 X10 *)
  w 0x4f605484;         (* arm_SHL_VEC Q4 Q4 32 64 128 *)
  w 0xba0402d6;         (* arm_ADCS X22 X22 X4 *)
  w 0x93c2b0c4;         (* arm_EXTR X4 X6 X2 44 *)
  w 0xd374cdef;         (* arm_LSL X15 X15 12 *)
  w 0xd374fd48;         (* arm_LSR X8 X10 52 *)
  w 0x93cff14f;         (* arm_EXTR X15 X10 X15 60 *)
  w 0x9240cc8a;         (* arm_AND X10 X4 (rvalue (word 4503599627370495)) *)
  w 0x2ebb8384;         (* arm_UMLAL_VEC Q4 Q28 Q27 32 *)
  w 0x8b080308;         (* arm_ADD X8 X24 X8 *)
  w 0x93c681a4;         (* arm_EXTR X4 X13 X6 32 *)
  w 0x9b0a7cb8;         (* arm_MUL X24 X5 X10 *)
  w 0x4e9e5bd0;         (* arm_UZP2 Q16 Q30 Q30 32 *)
  w 0xd378ddea;         (* arm_LSL X10 X15 8 *)
  w 0x4ea00bdc;         (* arm_REV64_VEC Q28 Q30 32 *)
  w 0x9240cc8f;         (* arm_AND X15 X4 (rvalue (word 4503599627370495)) *)
  w 0x93ca2104;         (* arm_EXTR X4 X8 X10 8 *)
  w 0x9b0f7caa;         (* arm_MUL X10 X5 X15 *)
  w 0xd374cd0f;         (* arm_LSL X15 X8 12 *)
  w 0xba0402f7;         (* arm_ADCS X23 X23 X4 *)
  w 0xd374fd04;         (* arm_LSR X4 X8 52 *)
  w 0xd354fda8;         (* arm_LSR X8 X13 20 *)
  w 0x8b040304;         (* arm_ADD X4 X24 X4 *)
  w 0x9b087ca8;         (* arm_MUL X8 X5 X8 *)
  w 0xd374fc98;         (* arm_LSR X24 X4 52 *)
  w 0x93cf508f;         (* arm_EXTR X15 X4 X15 20 *)
  w 0xd374cc84;         (* arm_LSL X4 X4 12 *)
  w 0x8b18014a;         (* arm_ADD X10 X10 X24 *)
  w 0xba0f020f;         (* arm_ADCS X15 X16 X15 *)
  w 0x93c48144;         (* arm_EXTR X4 X10 X4 32 *)
  w 0x9bce7e85;         (* arm_UMULH X5 X20 X14 *)
  w 0xba040063;         (* arm_ADCS X3 X3 X4 *)
  w 0x6f6014d2;         (* arm_USRA_VEC Q18 Q6 32 64 128 *)
  w 0xd374cd50;         (* arm_LSL X16 X10 12 *)
  w 0x93d725f8;         (* arm_EXTR X24 X15 X23 9 *)
  w 0xd374fd4a;         (* arm_LSR X10 X10 52 *)
  w 0x4e80581b;         (* arm_UZP2 Q27 Q0 Q0 32 *)
  w 0x8b0a0108;         (* arm_ADD X8 X8 X10 *)
  w 0x93cf246a;         (* arm_EXTR X10 X3 X15 9 *)
  w 0x93d126c4;         (* arm_EXTR X4 X22 X17 9 *)
  w 0x4e3a1ef9;         (* arm_AND_VEC Q25 Q23 Q26 128 *)
  w 0xd36cfd11;         (* arm_LSR X17 X8 44 *)
  w 0x93d0b10f;         (* arm_EXTR X15 X8 X16 44 *)
  w 0x93d626f0;         (* arm_EXTR X16 X23 X22 9 *)
  w 0x0ea12bc7;         (* arm_XTN Q7 Q30 32 *)
  w 0x4e083c88;         (* arm_UMOV X8 Q4 0 8 *)
  w 0xa9022818;         (* arm_STP X24 X10 X0 (Immediate_Offset (iword (&32))) *)
  w 0x6ea02bbe;         (* arm_UADDLP Q30 Q29 32 *)
  w 0xa9014004;         (* arm_STP X4 X16 X0 (Immediate_Offset (iword (&16))) *)
  w 0x9bd37e98;         (* arm_UMULH X24 X20 X19 *)
  w 0xba0f02af;         (* arm_ADCS X15 X21 X15 *)
  w 0x9a110170;         (* arm_ADC X16 X11 X17 *)
  w 0xeb13028b;         (* arm_SUBS X11 X20 X19 *)
  w 0x0ea12805;         (* arm_XTN Q5 Q0 32 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0x93c325e3;         (* arm_EXTR X3 X15 X3 9 *)
  w 0x4e183c96;         (* arm_UMOV X22 Q4 1 8 *)
  w 0xda8b2575;         (* arm_CNEG X21 X11 Condition_CC *)
  w 0xeb0e018a;         (* arm_SUBS X10 X12 X14 *)
  w 0x4ea09f9f;         (* arm_MUL_VEC Q31 Q28 Q0 32 128 *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0xda91222b;         (* arm_CINV X11 X17 Condition_CC *)
  w 0x4f6057c4;         (* arm_SHL_VEC Q4 Q30 32 64 128 *)
  w 0x2eb0c0bc;         (* arm_UMULL_VEC Q28 Q5 Q16 32 *)
  w 0x93cf2617;         (* arm_EXTR X23 X16 X15 9 *)
  w 0xab050104;         (* arm_ADDS X4 X8 X5 *)
  w 0x9b0a7eb1;         (* arm_MUL X17 X21 X10 *)
  w 0x2ea7c0b6;         (* arm_UMULL_VEC Q22 Q5 Q7 32 *)
  w 0x9a1f00af;         (* arm_ADC X15 X5 XZR *)
  w 0xab160084;         (* arm_ADDS X4 X4 X22 *)
  w 0x6ea02be2;         (* arm_UADDLP Q2 Q31 32 *)
  w 0xd349fe05;         (* arm_LSR X5 X16 9 *)
  w 0xba0101f0;         (* arm_ADCS X16 X15 X1 *)
  w 0x4e083e4f;         (* arm_UMOV X15 Q18 0 8 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0x9bca7eaa;         (* arm_UMULH X10 X21 X10 *)
  w 0xab160216;         (* arm_ADDS X22 X16 X22 *)
  w 0x2eb48304;         (* arm_UMLAL_VEC Q4 Q24 Q20 32 *)
  w 0x2eb0c37e;         (* arm_UMULL_VEC Q30 Q27 Q16 32 *)
  w 0xa9035c03;         (* arm_STP X3 X23 X0 (Immediate_Offset (iword (&48))) *)
  w 0x8b0500e3;         (* arm_ADD X3 X7 X5 *)
  w 0x9a1f0030;         (* arm_ADC X16 X1 XZR *)
  w 0x6f6016dc;         (* arm_USRA_VEC Q28 Q22 32 64 128 *)
  w 0x9b137e97;         (* arm_MUL X23 X20 X19 *)
  w 0xca0b0221;         (* arm_EOR X1 X17 X11 *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0x4e183e51;         (* arm_UMOV X17 Q18 1 8 *)
  w 0x2eb3c232;         (* arm_UMULL_VEC Q18 Q17 Q19 32 *)
  w 0xba010087;         (* arm_ADCS X7 X4 X1 *)
  w 0xca0b0141;         (* arm_EOR X1 X10 X11 *)
  w 0x2eb48239;         (* arm_UMLAL_VEC Q25 Q17 Q20 32 *)
  w 0x6f00e5f0;         (* arm_MOVI Q16 (word 4294967295) *)
  w 0xba0102d6;         (* arm_ADCS X22 X22 X1 *)
  w 0x6f6016f2;         (* arm_USRA_VEC Q18 Q23 32 64 128 *)
  w 0x9bce7dc4;         (* arm_UMULH X4 X14 X14 *)
  w 0x9a0b0201;         (* arm_ADC X1 X16 X11 *)
  w 0xab08010a;         (* arm_ADDS X10 X8 X8 *)
  w 0x4f605457;         (* arm_SHL_VEC Q23 Q2 32 64 128 *)
  w 0xf9002003;         (* arm_STR X3 X0 (Immediate_Offset (word 64)) *)
  w 0xba0700e5;         (* arm_ADCS X5 X7 X7 *)
  w 0x4e301f90;         (* arm_AND_VEC Q16 Q28 Q16 128 *)
  w 0x6f60179e;         (* arm_USRA_VEC Q30 Q28 32 64 128 *)
  w 0xba1602c7;         (* arm_ADCS X7 X22 X22 *)
  w 0x4e183c75;         (* arm_UMOV X21 Q3 1 8 *)
  w 0xba01002b;         (* arm_ADCS X11 X1 X1 *)
  w 0x2ea78370;         (* arm_UMLAL_VEC Q16 Q27 Q7 32 *)
  w 0x9a1f03f6;         (* arm_ADC X22 XZR XZR *)
  w 0xab1701f0;         (* arm_ADDS X16 X15 X23 *)
  w 0x9b0c7dc8;         (* arm_MUL X8 X14 X12 *)
  w 0x2ea780b7;         (* arm_UMLAL_VEC Q23 Q5 Q7 32 *)
  w 0x6f601732;         (* arm_USRA_VEC Q18 Q25 32 64 128 *)
  w 0x9bcc7dcf;         (* arm_UMULH X15 X14 X12 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x6f60161e;         (* arm_USRA_VEC Q30 Q16 32 64 128 *)
  w 0x9a1f0221;         (* arm_ADC X1 X17 XZR *)
  w 0xab170203;         (* arm_ADDS X3 X16 X23 *)
  w 0xba1802b5;         (* arm_ADCS X21 X21 X24 *)
  w 0x9a1f0021;         (* arm_ADC X1 X1 XZR *)
  w 0xab150158;         (* arm_ADDS X24 X10 X21 *)
  w 0x9bcc7d95;         (* arm_UMULH X21 X12 X12 *)
  w 0xba0100b0;         (* arm_ADCS X16 X5 X1 *)
  w 0xba1f00ea;         (* arm_ADCS X10 X7 XZR *)
  w 0x4e183eb1;         (* arm_UMOV X17 Q21 1 8 *)
  w 0xba1f0177;         (* arm_ADCS X23 X11 XZR *)
  w 0x9a1f02c5;         (* arm_ADC X5 X22 XZR *)
  w 0xab080081;         (* arm_ADDS X1 X4 X8 *)
  w 0xba0f0236;         (* arm_ADCS X22 X17 X15 *)
  w 0xa9401011;         (* arm_LDP X17 X4 X0 (Immediate_Offset (iword (&0))) *)
  w 0x4e083eab;         (* arm_UMOV X11 Q21 0 8 *)
  w 0x9a1f02b5;         (* arm_ADC X21 X21 XZR *)
  w 0xab080021;         (* arm_ADDS X1 X1 X8 *)
  w 0xba0f02cf;         (* arm_ADCS X15 X22 X15 *)
  w 0x9a1f02a8;         (* arm_ADC X8 X21 XZR *)
  w 0xab0a0176;         (* arm_ADDS X22 X11 X10 *)
  w 0x4e083c75;         (* arm_UMOV X21 Q3 0 8 *)
  w 0xba17002b;         (* arm_ADCS X11 X1 X23 *)
  w 0xa9412801;         (* arm_LDP X1 X10 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba0501ef;         (* arm_ADCS X15 X15 X5 *)
  w 0x9a1f0107;         (* arm_ADC X7 X8 XZR *)
  w 0xab150228;         (* arm_ADDS X8 X17 X21 *)
  w 0x4e183c97;         (* arm_UMOV X23 Q4 1 8 *)
  w 0xa9425405;         (* arm_LDP X5 X21 X0 (Immediate_Offset (iword (&32))) *)
  w 0xba030091;         (* arm_ADCS X17 X4 X3 *)
  w 0xf9402004;         (* arm_LDR X4 X0 (Immediate_Offset (word 64)) *)
  w 0x4e083e43;         (* arm_UMOV X3 Q18 0 8 *)
  w 0xba180038;         (* arm_ADCS X24 X1 X24 *)
  w 0xa9004408;         (* arm_STP X8 X17 X0 (Immediate_Offset (iword (&0))) *)
  w 0xba100151;         (* arm_ADCS X17 X10 X16 *)
  w 0xa9434001;         (* arm_LDP X1 X16 X0 (Immediate_Offset (iword (&48))) *)
  w 0xba1600a5;         (* arm_ADCS X5 X5 X22 *)
  w 0xba0b02a8;         (* arm_ADCS X8 X21 X11 *)
  w 0xa9022005;         (* arm_STP X5 X8 X0 (Immediate_Offset (iword (&32))) *)
  w 0xba0f0021;         (* arm_ADCS X1 X1 X15 *)
  w 0x4e183eef;         (* arm_UMOV X15 Q23 1 8 *)
  w 0xba070215;         (* arm_ADCS X21 X16 X7 *)
  w 0xa9035401;         (* arm_STP X1 X21 X0 (Immediate_Offset (iword (&48))) *)
  w 0x9a1f008a;         (* arm_ADC X10 X4 XZR *)
  w 0xeb0c01c7;         (* arm_SUBS X7 X14 X12 *)
  w 0x4e183e50;         (* arm_UMOV X16 Q18 1 8 *)
  w 0xda8724e5;         (* arm_CNEG X5 X7 Condition_CC *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb0601ab;         (* arm_SUBS X11 X13 X6 *)
  w 0x4e083ee8;         (* arm_UMOV X8 Q23 0 8 *)
  w 0xda8b2567;         (* arm_CNEG X7 X11 Condition_CC *)
  w 0xda842095;         (* arm_CINV X21 X4 Condition_CC *)
  w 0x4e083fcb;         (* arm_UMOV X11 Q30 0 8 *)
  w 0xab0302e4;         (* arm_ADDS X4 X23 X3 *)
  w 0x9b077cb6;         (* arm_MUL X22 X5 X7 *)
  w 0x4e183fd7;         (* arm_UMOV X23 Q30 1 8 *)
  w 0xba100108;         (* arm_ADCS X8 X8 X16 *)
  w 0xba0b01f0;         (* arm_ADCS X16 X15 X11 *)
  w 0x9a1f02eb;         (* arm_ADC X11 X23 XZR *)
  w 0x9bc77ca3;         (* arm_UMULH X3 X5 X7 *)
  w 0xa9014418;         (* arm_STP X24 X17 X0 (Immediate_Offset (iword (&16))) *)
  w 0x4e083c85;         (* arm_UMOV X5 Q4 0 8 *)
  w 0xeb13028f;         (* arm_SUBS X15 X20 X19 *)
  w 0xda8f25e7;         (* arm_CNEG X7 X15 Condition_CC *)
  w 0xf900200a;         (* arm_STR X10 X0 (Immediate_Offset (word 64)) *)
  w 0xda9f23e1;         (* arm_CSETM X1 Condition_CC *)
  w 0xeb090058;         (* arm_SUBS X24 X2 X9 *)
  w 0xda982711;         (* arm_CNEG X17 X24 Condition_CC *)
  w 0xda81202f;         (* arm_CINV X15 X1 Condition_CC *)
  w 0xab050097;         (* arm_ADDS X23 X4 X5 *)
  w 0x9bd17ce1;         (* arm_UMULH X1 X7 X17 *)
  w 0xba040118;         (* arm_ADCS X24 X8 X4 *)
  w 0xba08020a;         (* arm_ADCS X10 X16 X8 *)
  w 0xca1502c8;         (* arm_EOR X8 X22 X21 *)
  w 0xba100170;         (* arm_ADCS X16 X11 X16 *)
  w 0x9b117cf6;         (* arm_MUL X22 X7 X17 *)
  w 0xca0f0031;         (* arm_EOR X17 X1 X15 *)
  w 0x9a0b03e1;         (* arm_ADC X1 XZR X11 *)
  w 0xab05030b;         (* arm_ADDS X11 X24 X5 *)
  w 0xca150067;         (* arm_EOR X7 X3 X21 *)
  w 0xba170143;         (* arm_ADCS X3 X10 X23 *)
  w 0xba180218;         (* arm_ADCS X24 X16 X24 *)
  w 0xba0a0024;         (* arm_ADCS X4 X1 X10 *)
  w 0xca0f02ca;         (* arm_EOR X10 X22 X15 *)
  w 0xba1003f0;         (* arm_ADCS X16 XZR X16 *)
  w 0x9a0103e1;         (* arm_ADC X1 XZR X1 *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xba080088;         (* arm_ADCS X8 X4 X8 *)
  w 0xba070216;         (* arm_ADCS X22 X16 X7 *)
  w 0x9a150027;         (* arm_ADC X7 X1 X21 *)
  w 0xeb0c0275;         (* arm_SUBS X21 X19 X12 *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xda9526a1;         (* arm_CNEG X1 X21 Condition_CC *)
  w 0xeb0201b5;         (* arm_SUBS X21 X13 X2 *)
  w 0xda842090;         (* arm_CINV X16 X4 Condition_CC *)
  w 0xda9526a4;         (* arm_CNEG X4 X21 Condition_CC *)
  w 0xb10005ff;         (* arm_CMN X15 (rvalue (word 1)) *)
  w 0xba0a02f5;         (* arm_ADCS X21 X23 X10 *)
  w 0x9b047c37;         (* arm_MUL X23 X1 X4 *)
  w 0xba11016b;         (* arm_ADCS X11 X11 X17 *)
  w 0xba0f0063;         (* arm_ADCS X3 X3 X15 *)
  w 0x9bc47c21;         (* arm_UMULH X1 X1 X4 *)
  w 0xba0f0318;         (* arm_ADCS X24 X24 X15 *)
  w 0xba0f0108;         (* arm_ADCS X8 X8 X15 *)
  w 0xba0f02d6;         (* arm_ADCS X22 X22 X15 *)
  w 0xca1002f1;         (* arm_EOR X17 X23 X16 *)
  w 0x9a0f00ef;         (* arm_ADC X15 X7 X15 *)
  w 0xeb0e0287;         (* arm_SUBS X7 X20 X14 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0xda9f23e4;         (* arm_CSETM X4 Condition_CC *)
  w 0xeb0c028a;         (* arm_SUBS X10 X20 X12 *)
  w 0xda8a2557;         (* arm_CNEG X23 X10 Condition_CC *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0xeb0900cc;         (* arm_SUBS X12 X6 X9 *)
  w 0xda842094;         (* arm_CINV X20 X4 Condition_CC *)
  w 0xda8c258c;         (* arm_CNEG X12 X12 Condition_CC *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0xca100021;         (* arm_EOR X1 X1 X16 *)
  w 0xba110311;         (* arm_ADCS X17 X24 X17 *)
  w 0x9b0c7ce4;         (* arm_MUL X4 X7 X12 *)
  w 0xba010108;         (* arm_ADCS X8 X8 X1 *)
  w 0x9bcc7ce1;         (* arm_UMULH X1 X7 X12 *)
  w 0xba1002d8;         (* arm_ADCS X24 X22 X16 *)
  w 0x9a1001e7;         (* arm_ADC X7 X15 X16 *)
  w 0xeb0901ac;         (* arm_SUBS X12 X13 X9 *)
  w 0xda8c258c;         (* arm_CNEG X12 X12 Condition_CC *)
  w 0xda8a214d;         (* arm_CINV X13 X10 Condition_CC *)
  w 0xeb0e0273;         (* arm_SUBS X19 X19 X14 *)
  w 0x9b0c7ee9;         (* arm_MUL X9 X23 X12 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0xda9f23ea;         (* arm_CSETM X10 Condition_CC *)
  w 0xca140030;         (* arm_EOR X16 X1 X20 *)
  w 0xeb0200d6;         (* arm_SUBS X22 X6 X2 *)
  w 0x9bcc7eec;         (* arm_UMULH X12 X23 X12 *)
  w 0xca140081;         (* arm_EOR X1 X4 X20 *)
  w 0xda8a2144;         (* arm_CINV X4 X10 Condition_CC *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xb100069f;         (* arm_CMN X20 (rvalue (word 1)) *)
  w 0xba01016f;         (* arm_ADCS X15 X11 X1 *)
  w 0xca0d0186;         (* arm_EOR X6 X12 X13 *)
  w 0xba10006a;         (* arm_ADCS X10 X3 X16 *)
  w 0xba140231;         (* arm_ADCS X17 X17 X20 *)
  w 0xca0d0137;         (* arm_EOR X23 X9 X13 *)
  w 0xba140102;         (* arm_ADCS X2 X8 X20 *)
  w 0x9b167e6b;         (* arm_MUL X11 X19 X22 *)
  w 0xba140318;         (* arm_ADCS X24 X24 X20 *)
  w 0x9a1400e7;         (* arm_ADC X7 X7 X20 *)
  w 0xb10005bf;         (* arm_CMN X13 (rvalue (word 1)) *)
  w 0xba170143;         (* arm_ADCS X3 X10 X23 *)
  w 0x9bd67e76;         (* arm_UMULH X22 X19 X22 *)
  w 0xba060231;         (* arm_ADCS X17 X17 X6 *)
  w 0xca0402cc;         (* arm_EOR X12 X22 X4 *)
  w 0x93d5fdf6;         (* arm_EXTR X22 X15 X21 63 *)
  w 0xba0d0048;         (* arm_ADCS X8 X2 X13 *)
  w 0x93c5feb5;         (* arm_EXTR X21 X21 X5 63 *)
  w 0xa9405c10;         (* arm_LDP X16 X23 X0 (Immediate_Offset (iword (&0))) *)
  w 0xba0d0314;         (* arm_ADCS X20 X24 X13 *)
  w 0xca040161;         (* arm_EOR X1 X11 X4 *)
  w 0x9a0d00e6;         (* arm_ADC X6 X7 X13 *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xa9411c02;         (* arm_LDP X2 X7 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba010061;         (* arm_ADCS X1 X3 X1 *)
  w 0x93cffc33;         (* arm_EXTR X19 X1 X15 63 *)
  w 0xba0c022e;         (* arm_ADCS X14 X17 X12 *)
  w 0x93c1fdc1;         (* arm_EXTR X1 X14 X1 63 *)
  w 0xd37ff8b1;         (* arm_LSL X17 X5 1 *)
  w 0xba040108;         (* arm_ADCS X8 X8 X4 *)
  w 0x93ce210c;         (* arm_EXTR X12 X8 X14 8 *)
  w 0xa9422c0f;         (* arm_LDP X15 X11 X0 (Immediate_Offset (iword (&32))) *)
  w 0xba040289;         (* arm_ADCS X9 X20 X4 *)
  w 0x9a0400c3;         (* arm_ADC X3 X6 X4 *)
  w 0xab100190;         (* arm_ADDS X16 X12 X16 *)
  w 0x93c82126;         (* arm_EXTR X6 X9 X8 8 *)
  w 0xa943300e;         (* arm_LDP X14 X12 X0 (Immediate_Offset (iword (&48))) *)
  w 0x93c92068;         (* arm_EXTR X8 X3 X9 8 *)
  w 0xba1700d4;         (* arm_ADCS X20 X6 X23 *)
  w 0xf9402018;         (* arm_LDR X24 X0 (Immediate_Offset (word 64)) *)
  w 0xd348fc66;         (* arm_LSR X6 X3 8 *)
  w 0xba020108;         (* arm_ADCS X8 X8 X2 *)
  w 0x92402022;         (* arm_AND X2 X1 (rvalue (word 511)) *)
  w 0x8a080281;         (* arm_AND X1 X20 X8 *)
  w 0xba0700c4;         (* arm_ADCS X4 X6 X7 *)
  w 0xba0f0223;         (* arm_ADCS X3 X17 X15 *)
  w 0x8a040021;         (* arm_AND X1 X1 X4 *)
  w 0xba0b02a9;         (* arm_ADCS X9 X21 X11 *)
  w 0x8a030021;         (* arm_AND X1 X1 X3 *)
  w 0xba0e02c6;         (* arm_ADCS X6 X22 X14 *)
  w 0x8a090021;         (* arm_AND X1 X1 X9 *)
  w 0x8a060035;         (* arm_AND X21 X1 X6 *)
  w 0xba0c026e;         (* arm_ADCS X14 X19 X12 *)
  w 0x9a020301;         (* arm_ADC X1 X24 X2 *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xb277d82c;         (* arm_ORR X12 X1 (rvalue (word 18446744073709551104)) *)
  w 0xd349fc21;         (* arm_LSR X1 X1 9 *)
  w 0xba01021f;         (* arm_ADCS XZR X16 X1 *)
  w 0x8a0e02b5;         (* arm_AND X21 X21 X14 *)
  w 0xba1f02bf;         (* arm_ADCS XZR X21 XZR *)
  w 0xba1f019f;         (* arm_ADCS XZR X12 XZR *)
  w 0xba010215;         (* arm_ADCS X21 X16 X1 *)
  w 0xba1f0281;         (* arm_ADCS X1 X20 XZR *)
  w 0xba1f0113;         (* arm_ADCS X19 X8 XZR *)
  w 0xa9000415;         (* arm_STP X21 X1 X0 (Immediate_Offset (iword (&0))) *)
  w 0xba1f0081;         (* arm_ADCS X1 X4 XZR *)
  w 0xba1f0075;         (* arm_ADCS X21 X3 XZR *)
  w 0xa9010413;         (* arm_STP X19 X1 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba1f0121;         (* arm_ADCS X1 X9 XZR *)
  w 0xa9020415;         (* arm_STP X21 X1 X0 (Immediate_Offset (iword (&32))) *)
  w 0xba1f00d5;         (* arm_ADCS X21 X6 XZR *)
  w 0xba1f01c1;         (* arm_ADCS X1 X14 XZR *)
  w 0xa9030415;         (* arm_STP X21 X1 X0 (Immediate_Offset (iword (&48))) *)
  w 0x9a1f0181;         (* arm_ADC X1 X12 XZR *)
  w 0x92402021;         (* arm_AND X1 X1 (rvalue (word 511)) *)
  w 0xf9002001;         (* arm_STR X1 X0 (Immediate_Offset (word 64)) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9401825;         (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9400c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9412027;         (* arm_LDP X7 X8 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9410c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422829;         (* arm_LDP X9 X10 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9420c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xa943302b;         (* arm_LDP X11 X12 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa9430c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&48))) *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0xf940202d;         (* arm_LDR X13 X1 (Immediate_Offset (word 64)) *)
  w 0xf9402044;         (* arm_LDR X4 X2 (Immediate_Offset (word 64)) *)
  w 0xfa0401ad;         (* arm_SBCS X13 X13 X4 *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xfa1f014a;         (* arm_SBCS X10 X10 XZR *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0x924021ad;         (* arm_AND X13 X13 (rvalue (word 511)) *)
  w 0xa9001805;         (* arm_STP X5 X6 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9012007;         (* arm_STP X7 X8 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9022809;         (* arm_STP X9 X10 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa903300b;         (* arm_STP X11 X12 X0 (Immediate_Offset (iword (&48))) *)
  w 0xf900200d;         (* arm_STR X13 X0 (Immediate_Offset (word 64)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf73fb;         (* arm_STP X27 X28 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf7bfd;         (* arm_STP X29 X30 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10803ff;         (* arm_SUB SP SP (rvalue (word 512)) *)
  w 0xaa0003fa;         (* arm_MOV X26 X0 *)
  w 0xaa0103fb;         (* arm_MOV X27 X1 *)
  w 0xaa0203fc;         (* arm_MOV X28 X2 *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x91024361;         (* arm_ADD X1 X27 (rvalue (word 144)) *)
  w 0x9400030e;         (* arm_BL (word 3128) *)
  w 0x910123e0;         (* arm_ADD X0 SP (rvalue (word 72)) *)
  w 0x91024361;         (* arm_ADD X1 X27 (rvalue (word 144)) *)
  w 0x91012382;         (* arm_ADD X2 X28 (rvalue (word 72)) *)
  w 0x94000099;         (* arm_BL (word 612) *)
  w 0x910243e0;         (* arm_ADD X0 SP (rvalue (word 144)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x91000382;         (* arm_ADD X2 X28 (rvalue (word 0)) *)
  w 0x94000095;         (* arm_BL (word 596) *)
  w 0x910123e0;         (* arm_ADD X0 SP (rvalue (word 72)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910123e2;         (* arm_ADD X2 SP (rvalue (word 72)) *)
  w 0x94000091;         (* arm_BL (word 580) *)
  w 0x9105a3e0;         (* arm_ADD X0 SP (rvalue (word 360)) *)
  w 0x910243e1;         (* arm_ADD X1 SP (rvalue (word 144)) *)
  w 0x91000362;         (* arm_ADD X2 X27 (rvalue (word 0)) *)
  w 0x9400049b;         (* arm_BL (word 4716) *)
  w 0x910123e0;         (* arm_ADD X0 SP (rvalue (word 72)) *)
  w 0x910123e1;         (* arm_ADD X1 SP (rvalue (word 72)) *)
  w 0x91012362;         (* arm_ADD X2 X27 (rvalue (word 72)) *)
  w 0x94000497;         (* arm_BL (word 4700) *)
  w 0x910363e0;         (* arm_ADD X0 SP (rvalue (word 216)) *)
  w 0x9105a3e1;         (* arm_ADD X1 SP (rvalue (word 360)) *)
  w 0x940002f7;         (* arm_BL (word 3036) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910123e1;         (* arm_ADD X1 SP (rvalue (word 72)) *)
  w 0x940002f4;         (* arm_BL (word 3024) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x910363e1;         (* arm_ADD X1 SP (rvalue (word 216)) *)
  w 0x91000362;         (* arm_ADD X2 X27 (rvalue (word 0)) *)
  w 0x9400007f;         (* arm_BL (word 508) *)
  w 0x910243e0;         (* arm_ADD X0 SP (rvalue (word 144)) *)
  w 0x910363e1;         (* arm_ADD X1 SP (rvalue (word 216)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x9400007b;         (* arm_BL (word 492) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910483e2;         (* arm_ADD X2 SP (rvalue (word 288)) *)
  w 0x94000485;         (* arm_BL (word 4628) *)
  w 0x910363e0;         (* arm_ADD X0 SP (rvalue (word 216)) *)
  w 0x910243e1;         (* arm_ADD X1 SP (rvalue (word 144)) *)
  w 0x910483e2;         (* arm_ADD X2 SP (rvalue (word 288)) *)
  w 0x94000481;         (* arm_BL (word 4612) *)
  w 0x9105a3e0;         (* arm_ADD X0 SP (rvalue (word 360)) *)
  w 0x9105a3e1;         (* arm_ADD X1 SP (rvalue (word 360)) *)
  w 0x91024362;         (* arm_ADD X2 X27 (rvalue (word 144)) *)
  w 0x9400006f;         (* arm_BL (word 444) *)
  w 0x910003e0;         (* arm_ADD X0 SP (rvalue (word 0)) *)
  w 0x910003e1;         (* arm_ADD X1 SP (rvalue (word 0)) *)
  w 0x910243e2;         (* arm_ADD X2 SP (rvalue (word 144)) *)
  w 0x94000479;         (* arm_BL (word 4580) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x910483e1;         (* arm_ADD X1 SP (rvalue (word 288)) *)
  w 0x910003e2;         (* arm_ADD X2 SP (rvalue (word 0)) *)
  w 0x94000475;         (* arm_BL (word 4564) *)
  w 0x910363e0;         (* arm_ADD X0 SP (rvalue (word 216)) *)
  w 0x910363e1;         (* arm_ADD X1 SP (rvalue (word 216)) *)
  w 0x91012362;         (* arm_ADD X2 X27 (rvalue (word 72)) *)
  w 0x94000063;         (* arm_BL (word 396) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x910123e1;         (* arm_ADD X1 SP (rvalue (word 72)) *)
  w 0x910483e2;         (* arm_ADD X2 SP (rvalue (word 288)) *)
  w 0x9400005f;         (* arm_BL (word 380) *)
  w 0x910483e0;         (* arm_ADD X0 SP (rvalue (word 288)) *)
  w 0x910483e1;         (* arm_ADD X1 SP (rvalue (word 288)) *)
  w 0x910363e2;         (* arm_ADD X2 SP (rvalue (word 216)) *)
  w 0x94000469;         (* arm_BL (word 4516) *)
  w 0xa9490760;         (* arm_LDP X0 X1 X27 (Immediate_Offset (iword (&144))) *)
  w 0xaa010000;         (* arm_ORR X0 X0 X1 *)
  w 0xa94a0f62;         (* arm_LDP X2 X3 X27 (Immediate_Offset (iword (&160))) *)
  w 0xaa030042;         (* arm_ORR X2 X2 X3 *)
  w 0xa94b1764;         (* arm_LDP X4 X5 X27 (Immediate_Offset (iword (&176))) *)
  w 0xaa050084;         (* arm_ORR X4 X4 X5 *)
  w 0xa94c1f66;         (* arm_LDP X6 X7 X27 (Immediate_Offset (iword (&192))) *)
  w 0xaa0700c6;         (* arm_ORR X6 X6 X7 *)
  w 0xf9406b68;         (* arm_LDR X8 X27 (Immediate_Offset (word 208)) *)
  w 0xaa020000;         (* arm_ORR X0 X0 X2 *)
  w 0xaa060084;         (* arm_ORR X4 X4 X6 *)
  w 0xaa040000;         (* arm_ORR X0 X0 X4 *)
  w 0xaa080000;         (* arm_ORR X0 X0 X8 *)
  w 0xeb1f001f;         (* arm_CMP X0 XZR *)
  w 0xa94007e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9405794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&0))) *)
  w 0x9a941000;         (* arm_CSEL X0 X0 X20 Condition_NE *)
  w 0x9a951021;         (* arm_CSEL X1 X1 X21 Condition_NE *)
  w 0xa9410fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9415794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&16))) *)
  w 0x9a941042;         (* arm_CSEL X2 X2 X20 Condition_NE *)
  w 0x9a951063;         (* arm_CSEL X3 X3 X21 Condition_NE *)
  w 0xa94217e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9425794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&32))) *)
  w 0x9a941084;         (* arm_CSEL X4 X4 X20 Condition_NE *)
  w 0x9a9510a5;         (* arm_CSEL X5 X5 X21 Condition_NE *)
  w 0xa9431fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&48))) *)
  w 0xa9435794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&48))) *)
  w 0x9a9410c6;         (* arm_CSEL X6 X6 X20 Condition_NE *)
  w 0x9a9510e7;         (* arm_CSEL X7 X7 X21 Condition_NE *)
  w 0xf94023e8;         (* arm_LDR X8 SP (Immediate_Offset (word 64)) *)
  w 0xf9402394;         (* arm_LDR X20 X28 (Immediate_Offset (word 64)) *)
  w 0x9a941108;         (* arm_CSEL X8 X8 X20 Condition_NE *)
  w 0xa9522fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&288))) *)
  w 0xa944d794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&72))) *)
  w 0x9a94114a;         (* arm_CSEL X10 X10 X20 Condition_NE *)
  w 0x9a95116b;         (* arm_CSEL X11 X11 X21 Condition_NE *)
  w 0xa95337ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&304))) *)
  w 0xa945d794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&88))) *)
  w 0x9a94118c;         (* arm_CSEL X12 X12 X20 Condition_NE *)
  w 0x9a9511ad;         (* arm_CSEL X13 X13 X21 Condition_NE *)
  w 0xa9543fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&320))) *)
  w 0xa946d794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&104))) *)
  w 0x9a9411ce;         (* arm_CSEL X14 X14 X20 Condition_NE *)
  w 0x9a9511ef;         (* arm_CSEL X15 X15 X21 Condition_NE *)
  w 0xa95547f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&336))) *)
  w 0xa947d794;         (* arm_LDP X20 X21 X28 (Immediate_Offset (iword (&120))) *)
  w 0x9a941210;         (* arm_CSEL X16 X16 X20 Condition_NE *)
  w 0x9a951231;         (* arm_CSEL X17 X17 X21 Condition_NE *)
  w 0xf940b3f3;         (* arm_LDR X19 SP (Immediate_Offset (word 352)) *)
  w 0xf9404794;         (* arm_LDR X20 X28 (Immediate_Offset (word 136)) *)
  w 0x9a941273;         (* arm_CSEL X19 X19 X20 Condition_NE *)
  w 0xa9000740;         (* arm_STP X0 X1 X26 (Immediate_Offset (iword (&0))) *)
  w 0xa9010f42;         (* arm_STP X2 X3 X26 (Immediate_Offset (iword (&16))) *)
  w 0xa9021744;         (* arm_STP X4 X5 X26 (Immediate_Offset (iword (&32))) *)
  w 0xa9031f46;         (* arm_STP X6 X7 X26 (Immediate_Offset (iword (&48))) *)
  w 0xf9002348;         (* arm_STR X8 X26 (Immediate_Offset (word 64)) *)
  w 0xa904af4a;         (* arm_STP X10 X11 X26 (Immediate_Offset (iword (&72))) *)
  w 0xa905b74c;         (* arm_STP X12 X13 X26 (Immediate_Offset (iword (&88))) *)
  w 0xa906bf4e;         (* arm_STP X14 X15 X26 (Immediate_Offset (iword (&104))) *)
  w 0xa907c750;         (* arm_STP X16 X17 X26 (Immediate_Offset (iword (&120))) *)
  w 0xf9004753;         (* arm_STR X19 X26 (Immediate_Offset (word 136)) *)
  w 0xa95687e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&360))) *)
  w 0xd2800034;         (* arm_MOV X20 (rvalue (word 1)) *)
  w 0x9a941000;         (* arm_CSEL X0 X0 X20 Condition_NE *)
  w 0x9a9f1021;         (* arm_CSEL X1 X1 XZR Condition_NE *)
  w 0xa9578fe2;         (* arm_LDP X2 X3 SP (Immediate_Offset (iword (&376))) *)
  w 0x9a9f1042;         (* arm_CSEL X2 X2 XZR Condition_NE *)
  w 0x9a9f1063;         (* arm_CSEL X3 X3 XZR Condition_NE *)
  w 0xa95897e4;         (* arm_LDP X4 X5 SP (Immediate_Offset (iword (&392))) *)
  w 0x9a9f1084;         (* arm_CSEL X4 X4 XZR Condition_NE *)
  w 0x9a9f10a5;         (* arm_CSEL X5 X5 XZR Condition_NE *)
  w 0xa9599fe6;         (* arm_LDP X6 X7 SP (Immediate_Offset (iword (&408))) *)
  w 0x9a9f10c6;         (* arm_CSEL X6 X6 XZR Condition_NE *)
  w 0x9a9f10e7;         (* arm_CSEL X7 X7 XZR Condition_NE *)
  w 0xf940d7e8;         (* arm_LDR X8 SP (Immediate_Offset (word 424)) *)
  w 0x9a9f1108;         (* arm_CSEL X8 X8 XZR Condition_NE *)
  w 0xa9090740;         (* arm_STP X0 X1 X26 (Immediate_Offset (iword (&144))) *)
  w 0xa90a0f42;         (* arm_STP X2 X3 X26 (Immediate_Offset (iword (&160))) *)
  w 0xa90b1744;         (* arm_STP X4 X5 X26 (Immediate_Offset (iword (&176))) *)
  w 0xa90c1f46;         (* arm_STP X6 X7 X26 (Immediate_Offset (iword (&192))) *)
  w 0xf9006b48;         (* arm_STR X8 X26 (Immediate_Offset (word 208)) *)
  w 0x910803ff;         (* arm_ADD SP SP (rvalue (word 512)) *)
  w 0xa8c17bfd;         (* arm_LDP X29 X30 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c173fb;         (* arm_LDP X27 X28 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9401023;         (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411825;         (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9402047;         (* arm_LDP X7 X8 X2 (Immediate_Offset (iword (&0))) *)
  w 0xa9412849;         (* arm_LDP X9 X10 X2 (Immediate_Offset (iword (&16))) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8f;         (* arm_MUL X15 X4 X8 *)
  w 0x9b097cb0;         (* arm_MUL X16 X5 X9 *)
  w 0x9b0a7cd1;         (* arm_MUL X17 X6 X10 *)
  w 0x9bc77c73;         (* arm_UMULH X19 X3 X7 *)
  w 0xab1301ef;         (* arm_ADDS X15 X15 X19 *)
  w 0x9bc87c93;         (* arm_UMULH X19 X4 X8 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9bc97cb3;         (* arm_UMULH X19 X5 X9 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bca7cd3;         (* arm_UMULH X19 X6 X10 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xab0b01ec;         (* arm_ADDS X12 X15 X11 *)
  w 0xba0f020f;         (* arm_ADCS X15 X16 X15 *)
  w 0xba100230;         (* arm_ADCS X16 X17 X16 *)
  w 0xba110271;         (* arm_ADCS X17 X19 X17 *)
  w 0x9a1303f3;         (* arm_ADC X19 XZR X19 *)
  w 0xab0b01ed;         (* arm_ADDS X13 X15 X11 *)
  w 0xba0c020e;         (* arm_ADCS X14 X16 X12 *)
  w 0xba0f022f;         (* arm_ADCS X15 X17 X15 *)
  w 0xba100270;         (* arm_ADCS X16 X19 X16 *)
  w 0xba1103f1;         (* arm_ADCS X17 XZR X17 *)
  w 0x9a1303f3;         (* arm_ADC X19 XZR X19 *)
  w 0xeb0600b8;         (* arm_SUBS X24 X5 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb040078;         (* arm_SUBS X24 X3 X4 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070116;         (* arm_SUBS X22 X8 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0xba1501ce;         (* arm_ADCS X14 X14 X21 *)
  w 0xba1501ef;         (* arm_ADCS X15 X15 X21 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb060098;         (* arm_SUBS X24 X4 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb080156;         (* arm_SUBS X22 X10 X8 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ef;         (* arm_ADCS X15 X15 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb050078;         (* arm_SUBS X24 X3 X5 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070136;         (* arm_SUBS X22 X9 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ce;         (* arm_ADCS X14 X14 X22 *)
  w 0xba1501ef;         (* arm_ADCS X15 X15 X21 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb060078;         (* arm_SUBS X24 X3 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070156;         (* arm_SUBS X22 X10 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb050098;         (* arm_SUBS X24 X4 X5 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb080136;         (* arm_SUBS X22 X9 X8 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xd377d975;         (* arm_LSL X21 X11 9 *)
  w 0x93cbdd8b;         (* arm_EXTR X11 X12 X11 55 *)
  w 0x93ccddac;         (* arm_EXTR X12 X13 X12 55 *)
  w 0x93cdddcd;         (* arm_EXTR X13 X14 X13 55 *)
  w 0xd377fdce;         (* arm_LSR X14 X14 55 *)
  w 0xa9421023;         (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9431825;         (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa9422047;         (* arm_LDP X7 X8 X2 (Immediate_Offset (iword (&32))) *)
  w 0xa9432849;         (* arm_LDP X9 X10 X2 (Immediate_Offset (iword (&48))) *)
  w 0xa91b43ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&432))) *)
  w 0xa91c4ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&448))) *)
  w 0xa91d2ff5;         (* arm_STP X21 X11 SP (Immediate_Offset (iword (&464))) *)
  w 0xa91e37ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&480))) *)
  w 0xf900fbee;         (* arm_STR X14 SP (Immediate_Offset (word 496)) *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8f;         (* arm_MUL X15 X4 X8 *)
  w 0x9b097cb0;         (* arm_MUL X16 X5 X9 *)
  w 0x9b0a7cd1;         (* arm_MUL X17 X6 X10 *)
  w 0x9bc77c73;         (* arm_UMULH X19 X3 X7 *)
  w 0xab1301ef;         (* arm_ADDS X15 X15 X19 *)
  w 0x9bc87c93;         (* arm_UMULH X19 X4 X8 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9bc97cb3;         (* arm_UMULH X19 X5 X9 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bca7cd3;         (* arm_UMULH X19 X6 X10 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xab0b01ec;         (* arm_ADDS X12 X15 X11 *)
  w 0xba0f020f;         (* arm_ADCS X15 X16 X15 *)
  w 0xba100230;         (* arm_ADCS X16 X17 X16 *)
  w 0xba110271;         (* arm_ADCS X17 X19 X17 *)
  w 0x9a1303f3;         (* arm_ADC X19 XZR X19 *)
  w 0xab0b01ed;         (* arm_ADDS X13 X15 X11 *)
  w 0xba0c020e;         (* arm_ADCS X14 X16 X12 *)
  w 0xba0f022f;         (* arm_ADCS X15 X17 X15 *)
  w 0xba100270;         (* arm_ADCS X16 X19 X16 *)
  w 0xba1103f1;         (* arm_ADCS X17 XZR X17 *)
  w 0x9a1303f3;         (* arm_ADC X19 XZR X19 *)
  w 0xeb0600b8;         (* arm_SUBS X24 X5 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb040078;         (* arm_SUBS X24 X3 X4 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070116;         (* arm_SUBS X22 X8 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0xba1501ce;         (* arm_ADCS X14 X14 X21 *)
  w 0xba1501ef;         (* arm_ADCS X15 X15 X21 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb060098;         (* arm_SUBS X24 X4 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb080156;         (* arm_SUBS X22 X10 X8 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ef;         (* arm_ADCS X15 X15 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb050078;         (* arm_SUBS X24 X3 X5 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070136;         (* arm_SUBS X22 X9 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ce;         (* arm_ADCS X14 X14 X22 *)
  w 0xba1501ef;         (* arm_ADCS X15 X15 X21 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb060078;         (* arm_SUBS X24 X3 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070156;         (* arm_SUBS X22 X10 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb050098;         (* arm_SUBS X24 X4 X5 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb080136;         (* arm_SUBS X22 X9 X8 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xa95b5bf7;         (* arm_LDP X23 X22 SP (Immediate_Offset (iword (&432))) *)
  w 0xab17016b;         (* arm_ADDS X11 X11 X23 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0xa91b33eb;         (* arm_STP X11 X12 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95c5bf7;         (* arm_LDP X23 X22 SP (Immediate_Offset (iword (&448))) *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0xba1601ce;         (* arm_ADCS X14 X14 X22 *)
  w 0xa91c3bed;         (* arm_STP X13 X14 SP (Immediate_Offset (iword (&448))) *)
  w 0xa95d5bf7;         (* arm_LDP X23 X22 SP (Immediate_Offset (iword (&464))) *)
  w 0xba1701ef;         (* arm_ADCS X15 X15 X23 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xa91d43ef;         (* arm_STP X15 X16 SP (Immediate_Offset (iword (&464))) *)
  w 0xa95e5bf7;         (* arm_LDP X23 X22 SP (Immediate_Offset (iword (&480))) *)
  w 0xba170231;         (* arm_ADCS X17 X17 X23 *)
  w 0xba160273;         (* arm_ADCS X19 X19 X22 *)
  w 0xa91e4ff1;         (* arm_STP X17 X19 SP (Immediate_Offset (iword (&480))) *)
  w 0xf940fbf5;         (* arm_LDR X21 SP (Immediate_Offset (word 496)) *)
  w 0x9a1f02b5;         (* arm_ADC X21 X21 XZR *)
  w 0xf900fbf5;         (* arm_STR X21 SP (Immediate_Offset (word 496)) *)
  w 0xa9405837;         (* arm_LDP X23 X22 X1 (Immediate_Offset (iword (&0))) *)
  w 0xeb170063;         (* arm_SUBS X3 X3 X23 *)
  w 0xfa160084;         (* arm_SBCS X4 X4 X22 *)
  w 0xa9415837;         (* arm_LDP X23 X22 X1 (Immediate_Offset (iword (&16))) *)
  w 0xfa1700a5;         (* arm_SBCS X5 X5 X23 *)
  w 0xfa1600c6;         (* arm_SBCS X6 X6 X22 *)
  w 0xda9f23f8;         (* arm_CSETM X24 Condition_CC *)
  w 0xa9405857;         (* arm_LDP X23 X22 X2 (Immediate_Offset (iword (&0))) *)
  w 0xeb0702e7;         (* arm_SUBS X7 X23 X7 *)
  w 0xfa0802c8;         (* arm_SBCS X8 X22 X8 *)
  w 0xa9415857;         (* arm_LDP X23 X22 X2 (Immediate_Offset (iword (&16))) *)
  w 0xfa0902e9;         (* arm_SBCS X9 X23 X9 *)
  w 0xfa0a02ca;         (* arm_SBCS X10 X22 X10 *)
  w 0xda9f23f9;         (* arm_CSETM X25 Condition_CC *)
  w 0xca180063;         (* arm_EOR X3 X3 X24 *)
  w 0xeb180063;         (* arm_SUBS X3 X3 X24 *)
  w 0xca180084;         (* arm_EOR X4 X4 X24 *)
  w 0xfa180084;         (* arm_SBCS X4 X4 X24 *)
  w 0xca1800a5;         (* arm_EOR X5 X5 X24 *)
  w 0xfa1800a5;         (* arm_SBCS X5 X5 X24 *)
  w 0xca1800c6;         (* arm_EOR X6 X6 X24 *)
  w 0xda1800c6;         (* arm_SBC X6 X6 X24 *)
  w 0xca1900e7;         (* arm_EOR X7 X7 X25 *)
  w 0xeb1900e7;         (* arm_SUBS X7 X7 X25 *)
  w 0xca190108;         (* arm_EOR X8 X8 X25 *)
  w 0xfa190108;         (* arm_SBCS X8 X8 X25 *)
  w 0xca190129;         (* arm_EOR X9 X9 X25 *)
  w 0xfa190129;         (* arm_SBCS X9 X9 X25 *)
  w 0xca19014a;         (* arm_EOR X10 X10 X25 *)
  w 0xda19014a;         (* arm_SBC X10 X10 X25 *)
  w 0xca180339;         (* arm_EOR X25 X25 X24 *)
  w 0x9b077c6b;         (* arm_MUL X11 X3 X7 *)
  w 0x9b087c8f;         (* arm_MUL X15 X4 X8 *)
  w 0x9b097cb0;         (* arm_MUL X16 X5 X9 *)
  w 0x9b0a7cd1;         (* arm_MUL X17 X6 X10 *)
  w 0x9bc77c73;         (* arm_UMULH X19 X3 X7 *)
  w 0xab1301ef;         (* arm_ADDS X15 X15 X19 *)
  w 0x9bc87c93;         (* arm_UMULH X19 X4 X8 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9bc97cb3;         (* arm_UMULH X19 X5 X9 *)
  w 0xba130231;         (* arm_ADCS X17 X17 X19 *)
  w 0x9bca7cd3;         (* arm_UMULH X19 X6 X10 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xab0b01ec;         (* arm_ADDS X12 X15 X11 *)
  w 0xba0f020f;         (* arm_ADCS X15 X16 X15 *)
  w 0xba100230;         (* arm_ADCS X16 X17 X16 *)
  w 0xba110271;         (* arm_ADCS X17 X19 X17 *)
  w 0x9a1303f3;         (* arm_ADC X19 XZR X19 *)
  w 0xab0b01ed;         (* arm_ADDS X13 X15 X11 *)
  w 0xba0c020e;         (* arm_ADCS X14 X16 X12 *)
  w 0xba0f022f;         (* arm_ADCS X15 X17 X15 *)
  w 0xba100270;         (* arm_ADCS X16 X19 X16 *)
  w 0xba1103f1;         (* arm_ADCS X17 XZR X17 *)
  w 0x9a1303f3;         (* arm_ADC X19 XZR X19 *)
  w 0xeb0600b8;         (* arm_SUBS X24 X5 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb090156;         (* arm_SUBS X22 X10 X9 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba170210;         (* arm_ADCS X16 X16 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb040078;         (* arm_SUBS X24 X3 X4 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070116;         (* arm_SUBS X22 X8 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba17018c;         (* arm_ADCS X12 X12 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0xba1501ce;         (* arm_ADCS X14 X14 X21 *)
  w 0xba1501ef;         (* arm_ADCS X15 X15 X21 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb060098;         (* arm_SUBS X24 X4 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb080156;         (* arm_SUBS X22 X10 X8 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ef;         (* arm_ADCS X15 X15 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb050078;         (* arm_SUBS X24 X3 X5 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070136;         (* arm_SUBS X22 X9 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ad;         (* arm_ADCS X13 X13 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ce;         (* arm_ADCS X14 X14 X22 *)
  w 0xba1501ef;         (* arm_ADCS X15 X15 X21 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb060078;         (* arm_SUBS X24 X3 X6 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb070156;         (* arm_SUBS X22 X10 X7 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xeb050098;         (* arm_SUBS X24 X4 X5 *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xda9f23f5;         (* arm_CSETM X21 Condition_CC *)
  w 0xeb080136;         (* arm_SUBS X22 X9 X8 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0x9b167f17;         (* arm_MUL X23 X24 X22 *)
  w 0x9bd67f16;         (* arm_UMULH X22 X24 X22 *)
  w 0xda9522b5;         (* arm_CINV X21 X21 Condition_CC *)
  w 0xb10006bf;         (* arm_CMN X21 (rvalue (word 1)) *)
  w 0xca1502f7;         (* arm_EOR X23 X23 X21 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xca1502d6;         (* arm_EOR X22 X22 X21 *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0xba150210;         (* arm_ADCS X16 X16 X21 *)
  w 0xba150231;         (* arm_ADCS X17 X17 X21 *)
  w 0x9a150273;         (* arm_ADC X19 X19 X21 *)
  w 0xa95b13e3;         (* arm_LDP X3 X4 SP (Immediate_Offset (iword (&432))) *)
  w 0xa95c1be5;         (* arm_LDP X5 X6 SP (Immediate_Offset (iword (&448))) *)
  w 0xca19016b;         (* arm_EOR X11 X11 X25 *)
  w 0xab03016b;         (* arm_ADDS X11 X11 X3 *)
  w 0xca19018c;         (* arm_EOR X12 X12 X25 *)
  w 0xba04018c;         (* arm_ADCS X12 X12 X4 *)
  w 0xca1901ad;         (* arm_EOR X13 X13 X25 *)
  w 0xba0501ad;         (* arm_ADCS X13 X13 X5 *)
  w 0xca1901ce;         (* arm_EOR X14 X14 X25 *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0xca1901ef;         (* arm_EOR X15 X15 X25 *)
  w 0xa95d23e7;         (* arm_LDP X7 X8 SP (Immediate_Offset (iword (&464))) *)
  w 0xa95e2be9;         (* arm_LDP X9 X10 SP (Immediate_Offset (iword (&480))) *)
  w 0xf940fbf4;         (* arm_LDR X20 SP (Immediate_Offset (word 496)) *)
  w 0xba0701ef;         (* arm_ADCS X15 X15 X7 *)
  w 0xca190210;         (* arm_EOR X16 X16 X25 *)
  w 0xba080210;         (* arm_ADCS X16 X16 X8 *)
  w 0xca190231;         (* arm_EOR X17 X17 X25 *)
  w 0xba090231;         (* arm_ADCS X17 X17 X9 *)
  w 0xca190273;         (* arm_EOR X19 X19 X25 *)
  w 0xba0a0273;         (* arm_ADCS X19 X19 X10 *)
  w 0x9a1f0295;         (* arm_ADC X21 X20 XZR *)
  w 0xab0301ef;         (* arm_ADDS X15 X15 X3 *)
  w 0xba040210;         (* arm_ADCS X16 X16 X4 *)
  w 0xba050231;         (* arm_ADCS X17 X17 X5 *)
  w 0xba060273;         (* arm_ADCS X19 X19 X6 *)
  w 0x92402339;         (* arm_AND X25 X25 (rvalue (word 511)) *)
  w 0xd377d978;         (* arm_LSL X24 X11 9 *)
  w 0xaa190318;         (* arm_ORR X24 X24 X25 *)
  w 0xba1800e7;         (* arm_ADCS X7 X7 X24 *)
  w 0x93cbdd98;         (* arm_EXTR X24 X12 X11 55 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x93ccddb8;         (* arm_EXTR X24 X13 X12 55 *)
  w 0xba180129;         (* arm_ADCS X9 X9 X24 *)
  w 0x93cdddd8;         (* arm_EXTR X24 X14 X13 55 *)
  w 0xba18014a;         (* arm_ADCS X10 X10 X24 *)
  w 0xd377fdd8;         (* arm_LSR X24 X14 55 *)
  w 0x9a140314;         (* arm_ADC X20 X24 X20 *)
  w 0xf9402046;         (* arm_LDR X6 X2 (Immediate_Offset (word 64)) *)
  w 0xa9401023;         (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  w 0x9240cc77;         (* arm_AND X23 X3 (rvalue (word 4503599627370495)) *)
  w 0x9b177cd7;         (* arm_MUL X23 X6 X23 *)
  w 0xf940202e;         (* arm_LDR X14 X1 (Immediate_Offset (word 64)) *)
  w 0xa940304b;         (* arm_LDP X11 X12 X2 (Immediate_Offset (iword (&0))) *)
  w 0x9240cd78;         (* arm_AND X24 X11 (rvalue (word 4503599627370495)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0x93c3d098;         (* arm_EXTR X24 X4 X3 52 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187cd6;         (* arm_MUL X22 X6 X24 *)
  w 0x93cbd198;         (* arm_EXTR X24 X12 X11 52 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374fef8;         (* arm_LSR X24 X23 52 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374cef7;         (* arm_LSL X23 X23 12 *)
  w 0x93d732d8;         (* arm_EXTR X24 X22 X23 12 *)
  w 0xab1801ef;         (* arm_ADDS X15 X15 X24 *)
  w 0xa9410c25;         (* arm_LDP X5 X3 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9412c4d;         (* arm_LDP X13 X11 X2 (Immediate_Offset (iword (&16))) *)
  w 0x93c4a0b8;         (* arm_EXTR X24 X5 X4 40 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187cd7;         (* arm_MUL X23 X6 X24 *)
  w 0x93cca1b8;         (* arm_EXTR X24 X13 X12 40 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0xd374fed8;         (* arm_LSR X24 X22 52 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0xd374ced6;         (* arm_LSL X22 X22 12 *)
  w 0x93d662f8;         (* arm_EXTR X24 X23 X22 24 *)
  w 0xba180210;         (* arm_ADCS X16 X16 X24 *)
  w 0x93c57078;         (* arm_EXTR X24 X3 X5 28 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187cd6;         (* arm_MUL X22 X6 X24 *)
  w 0x93cd7178;         (* arm_EXTR X24 X11 X13 28 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374fef8;         (* arm_LSR X24 X23 52 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374cef7;         (* arm_LSL X23 X23 12 *)
  w 0x93d792d8;         (* arm_EXTR X24 X22 X23 36 *)
  w 0xba180231;         (* arm_ADCS X17 X17 X24 *)
  w 0x8a110219;         (* arm_AND X25 X16 X17 *)
  w 0xa9421424;         (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa942344c;         (* arm_LDP X12 X13 X2 (Immediate_Offset (iword (&32))) *)
  w 0x93c34098;         (* arm_EXTR X24 X4 X3 16 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187cd7;         (* arm_MUL X23 X6 X24 *)
  w 0x93cb4198;         (* arm_EXTR X24 X12 X11 16 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0xd3503eb5;         (* arm_LSL X21 X21 48 *)
  w 0x8b1502f7;         (* arm_ADD X23 X23 X21 *)
  w 0xd374fed8;         (* arm_LSR X24 X22 52 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0xd374ced6;         (* arm_LSL X22 X22 12 *)
  w 0x93d6c2f8;         (* arm_EXTR X24 X23 X22 48 *)
  w 0xba180273;         (* arm_ADCS X19 X19 X24 *)
  w 0x8a130339;         (* arm_AND X25 X25 X19 *)
  w 0xd344fc98;         (* arm_LSR X24 X4 4 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187cd6;         (* arm_MUL X22 X6 X24 *)
  w 0xd344fd98;         (* arm_LSR X24 X12 4 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374fef8;         (* arm_LSR X24 X23 52 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374cef7;         (* arm_LSL X23 X23 12 *)
  w 0x93d7f2d5;         (* arm_EXTR X21 X22 X23 60 *)
  w 0x93c4e0b8;         (* arm_EXTR X24 X5 X4 56 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187cd7;         (* arm_MUL X23 X6 X24 *)
  w 0x93cce1b8;         (* arm_EXTR X24 X13 X12 56 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0xd374fed8;         (* arm_LSR X24 X22 52 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0xd378deb5;         (* arm_LSL X21 X21 8 *)
  w 0x93d522f8;         (* arm_EXTR X24 X23 X21 8 *)
  w 0xba1800e7;         (* arm_ADCS X7 X7 X24 *)
  w 0x8a070339;         (* arm_AND X25 X25 X7 *)
  w 0xa9431023;         (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa943304b;         (* arm_LDP X11 X12 X2 (Immediate_Offset (iword (&48))) *)
  w 0x93c5b078;         (* arm_EXTR X24 X3 X5 44 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187cd6;         (* arm_MUL X22 X6 X24 *)
  w 0x93cdb178;         (* arm_EXTR X24 X11 X13 44 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374fef8;         (* arm_LSR X24 X23 52 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374cef7;         (* arm_LSL X23 X23 12 *)
  w 0x93d752d8;         (* arm_EXTR X24 X22 X23 20 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x8a080339;         (* arm_AND X25 X25 X8 *)
  w 0x93c38098;         (* arm_EXTR X24 X4 X3 32 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187cd7;         (* arm_MUL X23 X6 X24 *)
  w 0x93cb8198;         (* arm_EXTR X24 X12 X11 32 *)
  w 0x9240cf18;         (* arm_AND X24 X24 (rvalue (word 4503599627370495)) *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0xd374fed8;         (* arm_LSR X24 X22 52 *)
  w 0x8b1802f7;         (* arm_ADD X23 X23 X24 *)
  w 0xd374ced6;         (* arm_LSL X22 X22 12 *)
  w 0x93d682f8;         (* arm_EXTR X24 X23 X22 32 *)
  w 0xba180129;         (* arm_ADCS X9 X9 X24 *)
  w 0x8a090339;         (* arm_AND X25 X25 X9 *)
  w 0xd354fc98;         (* arm_LSR X24 X4 20 *)
  w 0x9b187cd6;         (* arm_MUL X22 X6 X24 *)
  w 0xd354fd98;         (* arm_LSR X24 X12 20 *)
  w 0x9b187dd8;         (* arm_MUL X24 X14 X24 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374fef8;         (* arm_LSR X24 X23 52 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0xd374cef7;         (* arm_LSL X23 X23 12 *)
  w 0x93d7b2d8;         (* arm_EXTR X24 X22 X23 44 *)
  w 0xba18014a;         (* arm_ADCS X10 X10 X24 *)
  w 0x8a0a0339;         (* arm_AND X25 X25 X10 *)
  w 0x9b0e7cd8;         (* arm_MUL X24 X6 X14 *)
  w 0xd36cfed6;         (* arm_LSR X22 X22 44 *)
  w 0x8b160318;         (* arm_ADD X24 X24 X22 *)
  w 0x9a180294;         (* arm_ADC X20 X20 X24 *)
  w 0xd349fe96;         (* arm_LSR X22 X20 9 *)
  w 0xb277da94;         (* arm_ORR X20 X20 (rvalue (word 18446744073709551104)) *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xba1601ff;         (* arm_ADCS XZR X15 X22 *)
  w 0xba1f033f;         (* arm_ADCS XZR X25 XZR *)
  w 0xba1f029f;         (* arm_ADCS XZR X20 XZR *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0xba1f0210;         (* arm_ADCS X16 X16 XZR *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0xba1f0273;         (* arm_ADCS X19 X19 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0xba1f014a;         (* arm_ADCS X10 X10 XZR *)
  w 0x9a1f0294;         (* arm_ADC X20 X20 XZR *)
  w 0x924021f6;         (* arm_AND X22 X15 (rvalue (word 511)) *)
  w 0x93cf260f;         (* arm_EXTR X15 X16 X15 9 *)
  w 0x93d02630;         (* arm_EXTR X16 X17 X16 9 *)
  w 0xa900400f;         (* arm_STP X15 X16 X0 (Immediate_Offset (iword (&0))) *)
  w 0x93d12671;         (* arm_EXTR X17 X19 X17 9 *)
  w 0x93d324f3;         (* arm_EXTR X19 X7 X19 9 *)
  w 0xa9014c11;         (* arm_STP X17 X19 X0 (Immediate_Offset (iword (&16))) *)
  w 0x93c72507;         (* arm_EXTR X7 X8 X7 9 *)
  w 0x93c82528;         (* arm_EXTR X8 X9 X8 9 *)
  w 0xa9022007;         (* arm_STP X7 X8 X0 (Immediate_Offset (iword (&32))) *)
  w 0x93c92549;         (* arm_EXTR X9 X10 X9 9 *)
  w 0x93ca268a;         (* arm_EXTR X10 X20 X10 9 *)
  w 0xa9032809;         (* arm_STP X9 X10 X0 (Immediate_Offset (iword (&48))) *)
  w 0xf9002016;         (* arm_STR X22 X0 (Immediate_Offset (word 64)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9400c22;         (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9411424;         (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9421c26;         (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9432428;         (* arm_LDP X8 X9 X1 (Immediate_Offset (iword (&48))) *)
  w 0x9b087ccc;         (* arm_MUL X12 X6 X8 *)
  w 0x9b097cf1;         (* arm_MUL X17 X7 X9 *)
  w 0x9bc87cd6;         (* arm_UMULH X22 X6 X8 *)
  w 0xeb0700d7;         (* arm_SUBS X23 X6 X7 *)
  w 0xda9726f7;         (* arm_CNEG X23 X23 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb08012a;         (* arm_SUBS X10 X9 X8 *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0x9b0a7ef0;         (* arm_MUL X16 X23 X10 *)
  w 0x9bca7eea;         (* arm_UMULH X10 X23 X10 *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xca0b0210;         (* arm_EOR X16 X16 X11 *)
  w 0xca0b014a;         (* arm_EOR X10 X10 X11 *)
  w 0xab16018d;         (* arm_ADDS X13 X12 X22 *)
  w 0x9a1f02d6;         (* arm_ADC X22 X22 XZR *)
  w 0x9bc97cf7;         (* arm_UMULH X23 X7 X9 *)
  w 0xab1101ad;         (* arm_ADDS X13 X13 X17 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0a02d6;         (* arm_ADCS X22 X22 X10 *)
  w 0x9a0b02f7;         (* arm_ADC X23 X23 X11 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0xba1702f7;         (* arm_ADCS X23 X23 X23 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9b067cca;         (* arm_MUL X10 X6 X6 *)
  w 0x9b077cf0;         (* arm_MUL X16 X7 X7 *)
  w 0x9b077cd5;         (* arm_MUL X21 X6 X7 *)
  w 0x9bc67ccb;         (* arm_UMULH X11 X6 X6 *)
  w 0x9bc77cf1;         (* arm_UMULH X17 X7 X7 *)
  w 0x9bc77cd4;         (* arm_UMULH X20 X6 X7 *)
  w 0xab15016b;         (* arm_ADDS X11 X11 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab15016b;         (* arm_ADDS X11 X11 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1f02d6;         (* arm_ADCS X22 X22 XZR *)
  w 0xba1f02f7;         (* arm_ADCS X23 X23 XZR *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0x9b087d0e;         (* arm_MUL X14 X8 X8 *)
  w 0x9b097d30;         (* arm_MUL X16 X9 X9 *)
  w 0x9b097d15;         (* arm_MUL X21 X8 X9 *)
  w 0x9bc87d0f;         (* arm_UMULH X15 X8 X8 *)
  w 0x9bc97d31;         (* arm_UMULH X17 X9 X9 *)
  w 0x9bc97d14;         (* arm_UMULH X20 X8 X9 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab1601ce;         (* arm_ADDS X14 X14 X22 *)
  w 0xba1701ef;         (* arm_ADCS X15 X15 X23 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xf9402033;         (* arm_LDR X19 X1 (Immediate_Offset (word 64)) *)
  w 0x8b130277;         (* arm_ADD X23 X19 X19 *)
  w 0x9b137e73;         (* arm_MUL X19 X19 X19 *)
  w 0x9240cc55;         (* arm_AND X21 X2 (rvalue (word 4503599627370495)) *)
  w 0x9b157ef5;         (* arm_MUL X21 X23 X21 *)
  w 0x93c2d074;         (* arm_EXTR X20 X3 X2 52 *)
  w 0x9240ce94;         (* arm_AND X20 X20 (rvalue (word 4503599627370495)) *)
  w 0x9b147ef4;         (* arm_MUL X20 X23 X20 *)
  w 0xd374feb6;         (* arm_LSR X22 X21 52 *)
  w 0x8b160294;         (* arm_ADD X20 X20 X22 *)
  w 0xd374ceb5;         (* arm_LSL X21 X21 12 *)
  w 0x93d53296;         (* arm_EXTR X22 X20 X21 12 *)
  w 0xab16014a;         (* arm_ADDS X10 X10 X22 *)
  w 0x93c3a095;         (* arm_EXTR X21 X4 X3 40 *)
  w 0x9240ceb5;         (* arm_AND X21 X21 (rvalue (word 4503599627370495)) *)
  w 0x9b157ef5;         (* arm_MUL X21 X23 X21 *)
  w 0xd374fe96;         (* arm_LSR X22 X20 52 *)
  w 0x8b1602b5;         (* arm_ADD X21 X21 X22 *)
  w 0xd374ce94;         (* arm_LSL X20 X20 12 *)
  w 0x93d462b6;         (* arm_EXTR X22 X21 X20 24 *)
  w 0xba16016b;         (* arm_ADCS X11 X11 X22 *)
  w 0x93c470b4;         (* arm_EXTR X20 X5 X4 28 *)
  w 0x9240ce94;         (* arm_AND X20 X20 (rvalue (word 4503599627370495)) *)
  w 0x9b147ef4;         (* arm_MUL X20 X23 X20 *)
  w 0xd374feb6;         (* arm_LSR X22 X21 52 *)
  w 0x8b160294;         (* arm_ADD X20 X20 X22 *)
  w 0xd374ceb5;         (* arm_LSL X21 X21 12 *)
  w 0x93d59296;         (* arm_EXTR X22 X20 X21 36 *)
  w 0xba16018c;         (* arm_ADCS X12 X12 X22 *)
  w 0x93c540d5;         (* arm_EXTR X21 X6 X5 16 *)
  w 0x9240ceb5;         (* arm_AND X21 X21 (rvalue (word 4503599627370495)) *)
  w 0x9b157ef5;         (* arm_MUL X21 X23 X21 *)
  w 0xd374fe96;         (* arm_LSR X22 X20 52 *)
  w 0x8b1602b5;         (* arm_ADD X21 X21 X22 *)
  w 0xd374ce94;         (* arm_LSL X20 X20 12 *)
  w 0x93d4c2b6;         (* arm_EXTR X22 X21 X20 48 *)
  w 0xba1601ad;         (* arm_ADCS X13 X13 X22 *)
  w 0xd344fcd4;         (* arm_LSR X20 X6 4 *)
  w 0x9240ce94;         (* arm_AND X20 X20 (rvalue (word 4503599627370495)) *)
  w 0x9b147ef4;         (* arm_MUL X20 X23 X20 *)
  w 0xd374feb6;         (* arm_LSR X22 X21 52 *)
  w 0x8b160294;         (* arm_ADD X20 X20 X22 *)
  w 0xd374ceb5;         (* arm_LSL X21 X21 12 *)
  w 0x93d5f298;         (* arm_EXTR X24 X20 X21 60 *)
  w 0x93c6e0f5;         (* arm_EXTR X21 X7 X6 56 *)
  w 0x9240ceb5;         (* arm_AND X21 X21 (rvalue (word 4503599627370495)) *)
  w 0x9b157ef5;         (* arm_MUL X21 X23 X21 *)
  w 0xd374fe96;         (* arm_LSR X22 X20 52 *)
  w 0x8b1602b5;         (* arm_ADD X21 X21 X22 *)
  w 0xd378df18;         (* arm_LSL X24 X24 8 *)
  w 0x93d822b6;         (* arm_EXTR X22 X21 X24 8 *)
  w 0xba1601ce;         (* arm_ADCS X14 X14 X22 *)
  w 0x93c7b114;         (* arm_EXTR X20 X8 X7 44 *)
  w 0x9240ce94;         (* arm_AND X20 X20 (rvalue (word 4503599627370495)) *)
  w 0x9b147ef4;         (* arm_MUL X20 X23 X20 *)
  w 0xd374feb6;         (* arm_LSR X22 X21 52 *)
  w 0x8b160294;         (* arm_ADD X20 X20 X22 *)
  w 0xd374ceb5;         (* arm_LSL X21 X21 12 *)
  w 0x93d55296;         (* arm_EXTR X22 X20 X21 20 *)
  w 0xba1601ef;         (* arm_ADCS X15 X15 X22 *)
  w 0x93c88135;         (* arm_EXTR X21 X9 X8 32 *)
  w 0x9240ceb5;         (* arm_AND X21 X21 (rvalue (word 4503599627370495)) *)
  w 0x9b157ef5;         (* arm_MUL X21 X23 X21 *)
  w 0xd374fe96;         (* arm_LSR X22 X20 52 *)
  w 0x8b1602b5;         (* arm_ADD X21 X21 X22 *)
  w 0xd374ce94;         (* arm_LSL X20 X20 12 *)
  w 0x93d482b6;         (* arm_EXTR X22 X21 X20 32 *)
  w 0xba160210;         (* arm_ADCS X16 X16 X22 *)
  w 0xd354fd34;         (* arm_LSR X20 X9 20 *)
  w 0x9b147ef4;         (* arm_MUL X20 X23 X20 *)
  w 0xd374feb6;         (* arm_LSR X22 X21 52 *)
  w 0x8b160294;         (* arm_ADD X20 X20 X22 *)
  w 0xd374ceb5;         (* arm_LSL X21 X21 12 *)
  w 0x93d5b296;         (* arm_EXTR X22 X20 X21 44 *)
  w 0xba160231;         (* arm_ADCS X17 X17 X22 *)
  w 0xd36cfe94;         (* arm_LSR X20 X20 44 *)
  w 0x9a140273;         (* arm_ADC X19 X19 X20 *)
  w 0x93ca2575;         (* arm_EXTR X21 X11 X10 9 *)
  w 0x93cb2594;         (* arm_EXTR X20 X12 X11 9 *)
  w 0xa9005015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&0))) *)
  w 0x93cc25b5;         (* arm_EXTR X21 X13 X12 9 *)
  w 0x93cd25d4;         (* arm_EXTR X20 X14 X13 9 *)
  w 0xa9015015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&16))) *)
  w 0x93ce25f5;         (* arm_EXTR X21 X15 X14 9 *)
  w 0x93cf2614;         (* arm_EXTR X20 X16 X15 9 *)
  w 0xa9025015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&32))) *)
  w 0x93d02635;         (* arm_EXTR X21 X17 X16 9 *)
  w 0x93d12674;         (* arm_EXTR X20 X19 X17 9 *)
  w 0xa9035015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&48))) *)
  w 0x92402156;         (* arm_AND X22 X10 (rvalue (word 511)) *)
  w 0xd349fe73;         (* arm_LSR X19 X19 9 *)
  w 0x8b1302d6;         (* arm_ADD X22 X22 X19 *)
  w 0xf9002016;         (* arm_STR X22 X0 (Immediate_Offset (word 64)) *)
  w 0x9b047c4c;         (* arm_MUL X12 X2 X4 *)
  w 0x9b057c71;         (* arm_MUL X17 X3 X5 *)
  w 0x9bc47c56;         (* arm_UMULH X22 X2 X4 *)
  w 0xeb030057;         (* arm_SUBS X23 X2 X3 *)
  w 0xda9726f7;         (* arm_CNEG X23 X23 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb0400aa;         (* arm_SUBS X10 X5 X4 *)
  w 0xda8a254a;         (* arm_CNEG X10 X10 Condition_CC *)
  w 0x9b0a7ef0;         (* arm_MUL X16 X23 X10 *)
  w 0x9bca7eea;         (* arm_UMULH X10 X23 X10 *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xca0b0210;         (* arm_EOR X16 X16 X11 *)
  w 0xca0b014a;         (* arm_EOR X10 X10 X11 *)
  w 0xab16018d;         (* arm_ADDS X13 X12 X22 *)
  w 0x9a1f02d6;         (* arm_ADC X22 X22 XZR *)
  w 0x9bc57c77;         (* arm_UMULH X23 X3 X5 *)
  w 0xab1101ad;         (* arm_ADDS X13 X13 X17 *)
  w 0xba1702d6;         (* arm_ADCS X22 X22 X23 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0xab1102d6;         (* arm_ADDS X22 X22 X17 *)
  w 0x9a1f02f7;         (* arm_ADC X23 X23 XZR *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba1001ad;         (* arm_ADCS X13 X13 X16 *)
  w 0xba0a02d6;         (* arm_ADCS X22 X22 X10 *)
  w 0x9a0b02f7;         (* arm_ADC X23 X23 X11 *)
  w 0xab0c018c;         (* arm_ADDS X12 X12 X12 *)
  w 0xba0d01ad;         (* arm_ADCS X13 X13 X13 *)
  w 0xba1602d6;         (* arm_ADCS X22 X22 X22 *)
  w 0xba1702f7;         (* arm_ADCS X23 X23 X23 *)
  w 0x9a1f03f3;         (* arm_ADC X19 XZR XZR *)
  w 0x9b027c4a;         (* arm_MUL X10 X2 X2 *)
  w 0x9b037c70;         (* arm_MUL X16 X3 X3 *)
  w 0x9b037c55;         (* arm_MUL X21 X2 X3 *)
  w 0x9bc27c4b;         (* arm_UMULH X11 X2 X2 *)
  w 0x9bc37c71;         (* arm_UMULH X17 X3 X3 *)
  w 0x9bc37c54;         (* arm_UMULH X20 X2 X3 *)
  w 0xab15016b;         (* arm_ADDS X11 X11 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab15016b;         (* arm_ADDS X11 X11 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab10018c;         (* arm_ADDS X12 X12 X16 *)
  w 0xba1101ad;         (* arm_ADCS X13 X13 X17 *)
  w 0xba1f02d6;         (* arm_ADCS X22 X22 XZR *)
  w 0xba1f02f7;         (* arm_ADCS X23 X23 XZR *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0x9b047c8e;         (* arm_MUL X14 X4 X4 *)
  w 0x9b057cb0;         (* arm_MUL X16 X5 X5 *)
  w 0x9b057c95;         (* arm_MUL X21 X4 X5 *)
  w 0x9bc47c8f;         (* arm_UMULH X15 X4 X4 *)
  w 0x9bc57cb1;         (* arm_UMULH X17 X5 X5 *)
  w 0x9bc57c94;         (* arm_UMULH X20 X4 X5 *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab1501ef;         (* arm_ADDS X15 X15 X21 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab1601ce;         (* arm_ADDS X14 X14 X22 *)
  w 0xba1701ef;         (* arm_ADCS X15 X15 X23 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xa9405015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&0))) *)
  w 0xab0a02b5;         (* arm_ADDS X21 X21 X10 *)
  w 0xba0b0294;         (* arm_ADCS X20 X20 X11 *)
  w 0xa9005015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9415015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba0c02b5;         (* arm_ADCS X21 X21 X12 *)
  w 0xba0d0294;         (* arm_ADCS X20 X20 X13 *)
  w 0xa9015015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9425015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&32))) *)
  w 0xba0e02b5;         (* arm_ADCS X21 X21 X14 *)
  w 0xba0f0294;         (* arm_ADCS X20 X20 X15 *)
  w 0xa9025015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9435015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&48))) *)
  w 0xba1002b5;         (* arm_ADCS X21 X21 X16 *)
  w 0xba110294;         (* arm_ADCS X20 X20 X17 *)
  w 0xa9035015;         (* arm_STP X21 X20 X0 (Immediate_Offset (iword (&48))) *)
  w 0xf9402016;         (* arm_LDR X22 X0 (Immediate_Offset (word 64)) *)
  w 0x9a1f02d6;         (* arm_ADC X22 X22 XZR *)
  w 0xf9002016;         (* arm_STR X22 X0 (Immediate_Offset (word 64)) *)
  w 0x9b067c4a;         (* arm_MUL X10 X2 X6 *)
  w 0x9b077c6e;         (* arm_MUL X14 X3 X7 *)
  w 0x9b087c8f;         (* arm_MUL X15 X4 X8 *)
  w 0x9b097cb0;         (* arm_MUL X16 X5 X9 *)
  w 0x9bc67c51;         (* arm_UMULH X17 X2 X6 *)
  w 0xab1101ce;         (* arm_ADDS X14 X14 X17 *)
  w 0x9bc77c71;         (* arm_UMULH X17 X3 X7 *)
  w 0xba1101ef;         (* arm_ADCS X15 X15 X17 *)
  w 0x9bc87c91;         (* arm_UMULH X17 X4 X8 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0x9bc97cb1;         (* arm_UMULH X17 X5 X9 *)
  w 0x9a1f0231;         (* arm_ADC X17 X17 XZR *)
  w 0xab0a01cb;         (* arm_ADDS X11 X14 X10 *)
  w 0xba0e01ee;         (* arm_ADCS X14 X15 X14 *)
  w 0xba0f020f;         (* arm_ADCS X15 X16 X15 *)
  w 0xba100230;         (* arm_ADCS X16 X17 X16 *)
  w 0x9a1103f1;         (* arm_ADC X17 XZR X17 *)
  w 0xab0a01cc;         (* arm_ADDS X12 X14 X10 *)
  w 0xba0b01ed;         (* arm_ADCS X13 X15 X11 *)
  w 0xba0e020e;         (* arm_ADCS X14 X16 X14 *)
  w 0xba0f022f;         (* arm_ADCS X15 X17 X15 *)
  w 0xba1003f0;         (* arm_ADCS X16 XZR X16 *)
  w 0x9a1103f1;         (* arm_ADC X17 XZR X17 *)
  w 0xeb050096;         (* arm_SUBS X22 X4 X5 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb080134;         (* arm_SUBS X20 X9 X8 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147ed5;         (* arm_MUL X21 X22 X20 *)
  w 0x9bd47ed4;         (* arm_UMULH X20 X22 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xca1302b5;         (* arm_EOR X21 X21 X19 *)
  w 0xba1501ef;         (* arm_ADCS X15 X15 X21 *)
  w 0xca130294;         (* arm_EOR X20 X20 X19 *)
  w 0xba140210;         (* arm_ADCS X16 X16 X20 *)
  w 0x9a130231;         (* arm_ADC X17 X17 X19 *)
  w 0xeb030056;         (* arm_SUBS X22 X2 X3 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb0600f4;         (* arm_SUBS X20 X7 X6 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147ed5;         (* arm_MUL X21 X22 X20 *)
  w 0x9bd47ed4;         (* arm_UMULH X20 X22 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xca1302b5;         (* arm_EOR X21 X21 X19 *)
  w 0xba15016b;         (* arm_ADCS X11 X11 X21 *)
  w 0xca130294;         (* arm_EOR X20 X20 X19 *)
  w 0xba14018c;         (* arm_ADCS X12 X12 X20 *)
  w 0xba1301ad;         (* arm_ADCS X13 X13 X19 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9a130231;         (* arm_ADC X17 X17 X19 *)
  w 0xeb050076;         (* arm_SUBS X22 X3 X5 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb070134;         (* arm_SUBS X20 X9 X7 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147ed5;         (* arm_MUL X21 X22 X20 *)
  w 0x9bd47ed4;         (* arm_UMULH X20 X22 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xca1302b5;         (* arm_EOR X21 X21 X19 *)
  w 0xba1501ce;         (* arm_ADCS X14 X14 X21 *)
  w 0xca130294;         (* arm_EOR X20 X20 X19 *)
  w 0xba1401ef;         (* arm_ADCS X15 X15 X20 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9a130231;         (* arm_ADC X17 X17 X19 *)
  w 0xeb040056;         (* arm_SUBS X22 X2 X4 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb060114;         (* arm_SUBS X20 X8 X6 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147ed5;         (* arm_MUL X21 X22 X20 *)
  w 0x9bd47ed4;         (* arm_UMULH X20 X22 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xca1302b5;         (* arm_EOR X21 X21 X19 *)
  w 0xba15018c;         (* arm_ADCS X12 X12 X21 *)
  w 0xca130294;         (* arm_EOR X20 X20 X19 *)
  w 0xba1401ad;         (* arm_ADCS X13 X13 X20 *)
  w 0xba1301ce;         (* arm_ADCS X14 X14 X19 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9a130231;         (* arm_ADC X17 X17 X19 *)
  w 0xeb050056;         (* arm_SUBS X22 X2 X5 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb060134;         (* arm_SUBS X20 X9 X6 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147ed5;         (* arm_MUL X21 X22 X20 *)
  w 0x9bd47ed4;         (* arm_UMULH X20 X22 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xca1302b5;         (* arm_EOR X21 X21 X19 *)
  w 0xba1501ad;         (* arm_ADCS X13 X13 X21 *)
  w 0xca130294;         (* arm_EOR X20 X20 X19 *)
  w 0xba1401ce;         (* arm_ADCS X14 X14 X20 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9a130231;         (* arm_ADC X17 X17 X19 *)
  w 0xeb040076;         (* arm_SUBS X22 X3 X4 *)
  w 0xda9626d6;         (* arm_CNEG X22 X22 Condition_CC *)
  w 0xda9f23f3;         (* arm_CSETM X19 Condition_CC *)
  w 0xeb070114;         (* arm_SUBS X20 X8 X7 *)
  w 0xda942694;         (* arm_CNEG X20 X20 Condition_CC *)
  w 0x9b147ed5;         (* arm_MUL X21 X22 X20 *)
  w 0x9bd47ed4;         (* arm_UMULH X20 X22 X20 *)
  w 0xda932273;         (* arm_CINV X19 X19 Condition_CC *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xca1302b5;         (* arm_EOR X21 X21 X19 *)
  w 0xba1501ad;         (* arm_ADCS X13 X13 X21 *)
  w 0xca130294;         (* arm_EOR X20 X20 X19 *)
  w 0xba1401ce;         (* arm_ADCS X14 X14 X20 *)
  w 0xba1301ef;         (* arm_ADCS X15 X15 X19 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0x9a130231;         (* arm_ADC X17 X17 X19 *)
  w 0xa9405015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&0))) *)
  w 0x93ce21e2;         (* arm_EXTR X2 X15 X14 8 *)
  w 0xab150042;         (* arm_ADDS X2 X2 X21 *)
  w 0x93cf2203;         (* arm_EXTR X3 X16 X15 8 *)
  w 0xba140063;         (* arm_ADCS X3 X3 X20 *)
  w 0xa9415015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&16))) *)
  w 0x93d02224;         (* arm_EXTR X4 X17 X16 8 *)
  w 0xba150084;         (* arm_ADCS X4 X4 X21 *)
  w 0x8a040076;         (* arm_AND X22 X3 X4 *)
  w 0xd348fe25;         (* arm_LSR X5 X17 8 *)
  w 0xba1400a5;         (* arm_ADCS X5 X5 X20 *)
  w 0x8a0502d6;         (* arm_AND X22 X22 X5 *)
  w 0xa9425015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&32))) *)
  w 0xd37ff946;         (* arm_LSL X6 X10 1 *)
  w 0xba1500c6;         (* arm_ADCS X6 X6 X21 *)
  w 0x8a0602d6;         (* arm_AND X22 X22 X6 *)
  w 0x93cafd67;         (* arm_EXTR X7 X11 X10 63 *)
  w 0xba1400e7;         (* arm_ADCS X7 X7 X20 *)
  w 0x8a0702d6;         (* arm_AND X22 X22 X7 *)
  w 0xa9435015;         (* arm_LDP X21 X20 X0 (Immediate_Offset (iword (&48))) *)
  w 0x93cbfd88;         (* arm_EXTR X8 X12 X11 63 *)
  w 0xba150108;         (* arm_ADCS X8 X8 X21 *)
  w 0x8a0802d6;         (* arm_AND X22 X22 X8 *)
  w 0x93ccfda9;         (* arm_EXTR X9 X13 X12 63 *)
  w 0xba140129;         (* arm_ADCS X9 X9 X20 *)
  w 0x8a0902d6;         (* arm_AND X22 X22 X9 *)
  w 0xf9402015;         (* arm_LDR X21 X0 (Immediate_Offset (word 64)) *)
  w 0x93cdfdca;         (* arm_EXTR X10 X14 X13 63 *)
  w 0x9240214a;         (* arm_AND X10 X10 (rvalue (word 511)) *)
  w 0x9a0a02aa;         (* arm_ADC X10 X21 X10 *)
  w 0xd349fd54;         (* arm_LSR X20 X10 9 *)
  w 0xb277d94a;         (* arm_ORR X10 X10 (rvalue (word 18446744073709551104)) *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xba14005f;         (* arm_ADCS XZR X2 X20 *)
  w 0xba1f02df;         (* arm_ADCS XZR X22 XZR *)
  w 0xba1f015f;         (* arm_ADCS XZR X10 XZR *)
  w 0xba140042;         (* arm_ADCS X2 X2 X20 *)
  w 0xba1f0063;         (* arm_ADCS X3 X3 XZR *)
  w 0xba1f0084;         (* arm_ADCS X4 X4 XZR *)
  w 0xba1f00a5;         (* arm_ADCS X5 X5 XZR *)
  w 0xba1f00c6;         (* arm_ADCS X6 X6 XZR *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xba1f0108;         (* arm_ADCS X8 X8 XZR *)
  w 0xba1f0129;         (* arm_ADCS X9 X9 XZR *)
  w 0x9a1f014a;         (* arm_ADC X10 X10 XZR *)
  w 0x9240214a;         (* arm_AND X10 X10 (rvalue (word 511)) *)
  w 0xa9000c02;         (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9011404;         (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9021c06;         (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa9032408;         (* arm_STP X8 X9 X0 (Immediate_Offset (iword (&48))) *)
  w 0xf900200a;         (* arm_STR X10 X0 (Immediate_Offset (word 64)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9401825;         (* arm_LDP X5 X6 X1 (Immediate_Offset (iword (&0))) *)
  w 0xa9400c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&0))) *)
  w 0xeb0400a5;         (* arm_SUBS X5 X5 X4 *)
  w 0xfa0300c6;         (* arm_SBCS X6 X6 X3 *)
  w 0xa9412027;         (* arm_LDP X7 X8 X1 (Immediate_Offset (iword (&16))) *)
  w 0xa9410c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&16))) *)
  w 0xfa0400e7;         (* arm_SBCS X7 X7 X4 *)
  w 0xfa030108;         (* arm_SBCS X8 X8 X3 *)
  w 0xa9422829;         (* arm_LDP X9 X10 X1 (Immediate_Offset (iword (&32))) *)
  w 0xa9420c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&32))) *)
  w 0xfa040129;         (* arm_SBCS X9 X9 X4 *)
  w 0xfa03014a;         (* arm_SBCS X10 X10 X3 *)
  w 0xa943302b;         (* arm_LDP X11 X12 X1 (Immediate_Offset (iword (&48))) *)
  w 0xa9430c44;         (* arm_LDP X4 X3 X2 (Immediate_Offset (iword (&48))) *)
  w 0xfa04016b;         (* arm_SBCS X11 X11 X4 *)
  w 0xfa03018c;         (* arm_SBCS X12 X12 X3 *)
  w 0xf940202d;         (* arm_LDR X13 X1 (Immediate_Offset (word 64)) *)
  w 0xf9402044;         (* arm_LDR X4 X2 (Immediate_Offset (word 64)) *)
  w 0xfa0401ad;         (* arm_SBCS X13 X13 X4 *)
  w 0xfa1f00a5;         (* arm_SBCS X5 X5 XZR *)
  w 0xfa1f00c6;         (* arm_SBCS X6 X6 XZR *)
  w 0xfa1f00e7;         (* arm_SBCS X7 X7 XZR *)
  w 0xfa1f0108;         (* arm_SBCS X8 X8 XZR *)
  w 0xfa1f0129;         (* arm_SBCS X9 X9 XZR *)
  w 0xfa1f014a;         (* arm_SBCS X10 X10 XZR *)
  w 0xfa1f016b;         (* arm_SBCS X11 X11 XZR *)
  w 0xfa1f018c;         (* arm_SBCS X12 X12 XZR *)
  w 0xfa1f01ad;         (* arm_SBCS X13 X13 XZR *)
  w 0x924021ad;         (* arm_AND X13 X13 (rvalue (word 511)) *)
  w 0xa9001805;         (* arm_STP X5 X6 X0 (Immediate_Offset (iword (&0))) *)
  w 0xa9012007;         (* arm_STP X7 X8 X0 (Immediate_Offset (iword (&16))) *)
  w 0xa9022809;         (* arm_STP X9 X10 X0 (Immediate_Offset (iword (&32))) *)
  w 0xa903300b;         (* arm_STP X11 X12 X0 (Immediate_Offset (iword (&48))) *)
  w 0xf900200d;         (* arm_STR X13 X0 (Immediate_Offset (word 64)) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf63f7;         (* arm_STP X23 X24 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf6bf9;         (* arm_STP X25 X26 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10143ff;         (* arm_SUB SP SP (rvalue (word 80)) *)
  w 0x3dc00046;         (* arm_LDR Q6 X2 (Immediate_Offset (word 0)) *)
  w 0xa941442a;         (* arm_LDP X10 X17 X1 (Immediate_Offset (iword (&16))) *)
  w 0x3dc00024;         (* arm_LDR Q4 X1 (Immediate_Offset (word 0)) *)
  w 0x3dc00850;         (* arm_LDR Q16 X2 (Immediate_Offset (word 32)) *)
  w 0xa9415045;         (* arm_LDP X5 X20 X2 (Immediate_Offset (iword (&16))) *)
  w 0x3dc00822;         (* arm_LDR Q2 X1 (Immediate_Offset (word 32)) *)
  w 0x6f00e5ff;         (* arm_MOVI Q31 (word 4294967295) *)
  w 0x4e8658d1;         (* arm_UZP2 Q17 Q6 Q6 32 *)
  w 0x4ea008c7;         (* arm_REV64_VEC Q7 Q6 32 *)
  w 0xa940542f;         (* arm_LDP X15 X21 X1 (Immediate_Offset (iword (&0))) *)
  w 0x0ea128d9;         (* arm_XTN Q25 Q6 32 *)
  w 0x0ea12896;         (* arm_XTN Q22 Q4 32 *)
  w 0xeb11014e;         (* arm_SUBS X14 X10 X17 *)
  w 0x4ea49ce7;         (* arm_MUL_VEC Q7 Q7 Q4 32 128 *)
  w 0xda9f23e8;         (* arm_CSETM X8 Condition_CC *)
  w 0x4ea00a03;         (* arm_REV64_VEC Q3 Q16 32 *)
  w 0x0ea12a01;         (* arm_XTN Q1 Q16 32 *)
  w 0xa940404d;         (* arm_LDP X13 X16 X2 (Immediate_Offset (iword (&0))) *)
  w 0x9b057d5a;         (* arm_MUL X26 X10 X5 *)
  w 0x4e905a10;         (* arm_UZP2 Q16 Q16 Q16 32 *)
  w 0x6ea028fa;         (* arm_UADDLP Q26 Q7 32 *)
  w 0xda8e25c4;         (* arm_CNEG X4 X14 Condition_CC *)
  w 0xeb1501f8;         (* arm_SUBS X24 X15 X21 *)
  w 0x0ea12845;         (* arm_XTN Q5 Q2 32 *)
  w 0x4ea29c7c;         (* arm_MUL_VEC Q28 Q3 Q2 32 128 *)
  w 0x4f60575a;         (* arm_SHL_VEC Q26 Q26 32 64 128 *)
  w 0x9b147e36;         (* arm_MUL X22 X17 X20 *)
  w 0x2eb9c2d4;         (* arm_UMULL_VEC Q20 Q22 Q25 32 *)
  w 0x4e845886;         (* arm_UZP2 Q6 Q4 Q4 32 *)
  w 0x2eb1c2d2;         (* arm_UMULL_VEC Q18 Q22 Q17 32 *)
  w 0x4e825844;         (* arm_UZP2 Q4 Q2 Q2 32 *)
  w 0xda98270e;         (* arm_CNEG X14 X24 Condition_CC *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0x9bd47e2b;         (* arm_UMULH X11 X17 X20 *)
  w 0x6f601692;         (* arm_USRA_VEC Q18 Q20 32 64 128 *)
  w 0x6ea02b87;         (* arm_UADDLP Q7 Q28 32 *)
  w 0xeb0d0213;         (* arm_SUBS X19 X16 X13 *)
  w 0x2eb982da;         (* arm_UMLAL_VEC Q26 Q22 Q25 32 *)
  w 0xda932673;         (* arm_CNEG X19 X19 Condition_CC *)
  w 0x4f6054fc;         (* arm_SHL_VEC Q28 Q7 32 64 128 *)
  w 0x2ea1c0a7;         (* arm_UMULL_VEC Q7 Q5 Q1 32 *)
  w 0x2eb0c0be;         (* arm_UMULL_VEC Q30 Q5 Q16 32 *)
  w 0xda8720e6;         (* arm_CINV X6 X7 Condition_CC *)
  w 0x9b137dd9;         (* arm_MUL X25 X14 X19 *)
  w 0x2ea180bc;         (* arm_UMLAL_VEC Q28 Q5 Q1 32 *)
  w 0x2eb1c0d5;         (* arm_UMULL_VEC Q21 Q6 Q17 32 *)
  w 0x9bd37dce;         (* arm_UMULH X14 X14 X19 *)
  w 0x6f6014fe;         (* arm_USRA_VEC Q30 Q7 32 64 128 *)
  w 0xeb050289;         (* arm_SUBS X9 X20 X5 *)
  w 0x4e3f1e5d;         (* arm_AND_VEC Q29 Q18 Q31 128 *)
  w 0xda882117;         (* arm_CINV X23 X8 Condition_CC *)
  w 0x4e183f48;         (* arm_UMOV X8 Q26 1 8 *)
  w 0xda89252c;         (* arm_CNEG X12 X9 Condition_CC *)
  w 0x6f601655;         (* arm_USRA_VEC Q21 Q18 32 64 128 *)
  w 0x2eb980dd;         (* arm_UMLAL_VEC Q29 Q6 Q25 32 *)
  w 0x9b0c7c98;         (* arm_MUL X24 X4 X12 *)
  w 0x2eb0c092;         (* arm_UMULL_VEC Q18 Q4 Q16 32 *)
  w 0x6f00e5f9;         (* arm_MOVI Q25 (word 4294967295) *)
  w 0xca0601c9;         (* arm_EOR X9 X14 X6 *)
  w 0x4e391fc7;         (* arm_AND_VEC Q7 Q30 Q25 128 *)
  w 0x6f6017b5;         (* arm_USRA_VEC Q21 Q29 32 64 128 *)
  w 0x9bc57d47;         (* arm_UMULH X7 X10 X5 *)
  w 0x6f6017d2;         (* arm_USRA_VEC Q18 Q30 32 64 128 *)
  w 0x2ea18087;         (* arm_UMLAL_VEC Q7 Q4 Q1 32 *)
  w 0x4e083eb3;         (* arm_UMOV X19 Q21 0 8 *)
  w 0x9bcc7c83;         (* arm_UMULH X3 X4 X12 *)
  w 0x4e183eae;         (* arm_UMOV X14 Q21 1 8 *)
  w 0x6f6014f2;         (* arm_USRA_VEC Q18 Q7 32 64 128 *)
  w 0xab130104;         (* arm_ADDS X4 X8 X19 *)
  w 0x4e083f48;         (* arm_UMOV X8 Q26 0 8 *)
  w 0xba0e0353;         (* arm_ADCS X19 X26 X14 *)
  w 0xba0702ce;         (* arm_ADCS X14 X22 X7 *)
  w 0x9a1f016c;         (* arm_ADC X12 X11 XZR *)
  w 0xab08008b;         (* arm_ADDS X11 X4 X8 *)
  w 0xba04027a;         (* arm_ADCS X26 X19 X4 *)
  w 0xba1301d6;         (* arm_ADCS X22 X14 X19 *)
  w 0xca170304;         (* arm_EOR X4 X24 X23 *)
  w 0xba0e018e;         (* arm_ADCS X14 X12 X14 *)
  w 0xca060327;         (* arm_EOR X7 X25 X6 *)
  w 0x9a0c03f9;         (* arm_ADC X25 XZR X12 *)
  w 0xca170073;         (* arm_EOR X19 X3 X23 *)
  w 0xab080343;         (* arm_ADDS X3 X26 X8 *)
  w 0xba0b02d8;         (* arm_ADCS X24 X22 X11 *)
  w 0xba1a01cc;         (* arm_ADCS X12 X14 X26 *)
  w 0xba160336;         (* arm_ADCS X22 X25 X22 *)
  w 0xba0e03fa;         (* arm_ADCS X26 XZR X14 *)
  w 0x9a1903ee;         (* arm_ADC X14 XZR X25 *)
  w 0xb10006ff;         (* arm_CMN X23 (rvalue (word 1)) *)
  w 0xba0402d6;         (* arm_ADCS X22 X22 X4 *)
  w 0xba130353;         (* arm_ADCS X19 X26 X19 *)
  w 0x9a1701d9;         (* arm_ADC X25 X14 X23 *)
  w 0xeb1102ae;         (* arm_SUBS X14 X21 X17 *)
  w 0xda8e25d7;         (* arm_CNEG X23 X14 Condition_CC *)
  w 0xda9f23fa;         (* arm_CSETM X26 Condition_CC *)
  w 0xeb100284;         (* arm_SUBS X4 X20 X16 *)
  w 0xda84248e;         (* arm_CNEG X14 X4 Condition_CC *)
  w 0xda9a2344;         (* arm_CINV X4 X26 Condition_CC *)
  w 0xb10004df;         (* arm_CMN X6 (rvalue (word 1)) *)
  w 0xba07016b;         (* arm_ADCS X11 X11 X7 *)
  w 0x9b0e7ee7;         (* arm_MUL X7 X23 X14 *)
  w 0xba090069;         (* arm_ADCS X9 X3 X9 *)
  w 0xba06031a;         (* arm_ADCS X26 X24 X6 *)
  w 0x9bce7ee3;         (* arm_UMULH X3 X23 X14 *)
  w 0xba06018e;         (* arm_ADCS X14 X12 X6 *)
  w 0xba0602d6;         (* arm_ADCS X22 X22 X6 *)
  w 0xba06026c;         (* arm_ADCS X12 X19 X6 *)
  w 0x93c8dd78;         (* arm_EXTR X24 X11 X8 55 *)
  w 0x9a060326;         (* arm_ADC X6 X25 X6 *)
  w 0xeb1101f3;         (* arm_SUBS X19 X15 X17 *)
  w 0xda9f23f1;         (* arm_CSETM X17 Condition_CC *)
  w 0xda932677;         (* arm_CNEG X23 X19 Condition_CC *)
  w 0xeb0d0293;         (* arm_SUBS X19 X20 X13 *)
  w 0xd377d919;         (* arm_LSL X25 X8 9 *)
  w 0xca0400e8;         (* arm_EOR X8 X7 X4 *)
  w 0xda932674;         (* arm_CNEG X20 X19 Condition_CC *)
  w 0x9bd47ee7;         (* arm_UMULH X7 X23 X20 *)
  w 0xda912233;         (* arm_CINV X19 X17 Condition_CC *)
  w 0xeb0a01f1;         (* arm_SUBS X17 X15 X10 *)
  w 0xda9f23ef;         (* arm_CSETM X15 Condition_CC *)
  w 0xa90263f9;         (* arm_STP X25 X24 SP (Immediate_Offset (iword (&32))) *)
  w 0xda912638;         (* arm_CNEG X24 X17 Condition_CC *)
  w 0x9b147ef4;         (* arm_MUL X20 X23 X20 *)
  w 0xeb0d00b9;         (* arm_SUBS X25 X5 X13 *)
  w 0xda99272d;         (* arm_CNEG X13 X25 Condition_CC *)
  w 0xda8f21ef;         (* arm_CINV X15 X15 Condition_CC *)
  w 0x9b0d7f19;         (* arm_MUL X25 X24 X13 *)
  w 0xeb0a02b5;         (* arm_SUBS X21 X21 X10 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xda9526b1;         (* arm_CNEG X17 X21 Condition_CC *)
  w 0xeb1000b5;         (* arm_SUBS X21 X5 X16 *)
  w 0x9bcd7f0d;         (* arm_UMULH X13 X24 X13 *)
  w 0xda9722ea;         (* arm_CINV X10 X23 Condition_CC *)
  w 0xda9526b7;         (* arm_CNEG X23 X21 Condition_CC *)
  w 0xb100049f;         (* arm_CMN X4 (rvalue (word 1)) *)
  w 0xba0801ce;         (* arm_ADCS X14 X14 X8 *)
  w 0xca040075;         (* arm_EOR X21 X3 X4 *)
  w 0xba1502d5;         (* arm_ADCS X21 X22 X21 *)
  w 0xca130285;         (* arm_EOR X5 X20 X19 *)
  w 0xba040198;         (* arm_ADCS X24 X12 X4 *)
  w 0x9b177e2c;         (* arm_MUL X12 X17 X23 *)
  w 0xca0f0328;         (* arm_EOR X8 X25 X15 *)
  w 0x9a0400d9;         (* arm_ADC X25 X6 X4 *)
  w 0xb10005ff;         (* arm_CMN X15 (rvalue (word 1)) *)
  w 0xba080126;         (* arm_ADCS X6 X9 X8 *)
  w 0xa9432054;         (* arm_LDP X20 X8 X2 (Immediate_Offset (iword (&48))) *)
  w 0xca0f01a9;         (* arm_EOR X9 X13 X15 *)
  w 0xba090344;         (* arm_ADCS X4 X26 X9 *)
  w 0x9bd77e3a;         (* arm_UMULH X26 X17 X23 *)
  w 0xa9433431;         (* arm_LDP X17 X13 X1 (Immediate_Offset (iword (&48))) *)
  w 0xba0f01c9;         (* arm_ADCS X9 X14 X15 *)
  w 0xba0f02b0;         (* arm_ADCS X16 X21 X15 *)
  w 0xba0f030e;         (* arm_ADCS X14 X24 X15 *)
  w 0xca1300f5;         (* arm_EOR X21 X7 X19 *)
  w 0x9b147e37;         (* arm_MUL X23 X17 X20 *)
  w 0x9a0f0338;         (* arm_ADC X24 X25 X15 *)
  w 0xb100067f;         (* arm_CMN X19 (rvalue (word 1)) *)
  w 0xba050087;         (* arm_ADCS X7 X4 X5 *)
  w 0xba150129;         (* arm_ADCS X9 X9 X21 *)
  w 0x9bc87da3;         (* arm_UMULH X3 X13 X8 *)
  w 0xba130210;         (* arm_ADCS X16 X16 X19 *)
  w 0xba1301d6;         (* arm_ADCS X22 X14 X19 *)
  w 0xca0a0185;         (* arm_EOR X5 X12 X10 *)
  w 0x9a13030c;         (* arm_ADC X12 X24 X19 *)
  w 0xb100055f;         (* arm_CMN X10 (rvalue (word 1)) *)
  w 0xba0500f3;         (* arm_ADCS X19 X7 X5 *)
  w 0xca0a034e;         (* arm_EOR X14 X26 X10 *)
  w 0x4e183f87;         (* arm_UMOV X7 Q28 1 8 *)
  w 0xba0e0138;         (* arm_ADCS X24 X9 X14 *)
  w 0x93c6de64;         (* arm_EXTR X4 X19 X6 55 *)
  w 0x9bd47e2f;         (* arm_UMULH X15 X17 X20 *)
  w 0x4e183e4e;         (* arm_UMOV X14 Q18 1 8 *)
  w 0xd377fe69;         (* arm_LSR X9 X19 55 *)
  w 0xba0a0205;         (* arm_ADCS X5 X16 X10 *)
  w 0x4e083e50;         (* arm_UMOV X16 Q18 0 8 *)
  w 0xba0a02d3;         (* arm_ADCS X19 X22 X10 *)
  w 0xf90023e9;         (* arm_STR X9 SP (Immediate_Offset (word 64)) *)
  w 0x93cbdcd9;         (* arm_EXTR X25 X6 X11 55 *)
  w 0x9a0a0195;         (* arm_ADC X21 X12 X10 *)
  w 0xeb0d023a;         (* arm_SUBS X26 X17 X13 *)
  w 0xa90313f9;         (* arm_STP X25 X4 SP (Immediate_Offset (iword (&48))) *)
  w 0xa90157f3;         (* arm_STP X19 X21 SP (Immediate_Offset (iword (&16))) *)
  w 0xda9f23e6;         (* arm_CSETM X6 Condition_CC *)
  w 0xda9a2744;         (* arm_CNEG X4 X26 Condition_CC *)
  w 0x9b087db3;         (* arm_MUL X19 X13 X8 *)
  w 0xeb14010b;         (* arm_SUBS X11 X8 X20 *)
  w 0xa90017f8;         (* arm_STP X24 X5 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9422835;         (* arm_LDP X21 X10 X1 (Immediate_Offset (iword (&32))) *)
  w 0xda8620cc;         (* arm_CINV X12 X6 Condition_CC *)
  w 0xda8b2566;         (* arm_CNEG X6 X11 Condition_CC *)
  w 0x4e083f89;         (* arm_UMOV X9 Q28 0 8 *)
  w 0x9bc67c99;         (* arm_UMULH X25 X4 X6 *)
  w 0xab1000f6;         (* arm_ADDS X22 X7 X16 *)
  w 0xa9421450;         (* arm_LDP X16 X5 X2 (Immediate_Offset (iword (&32))) *)
  w 0xba0e02ee;         (* arm_ADCS X14 X23 X14 *)
  w 0xba0f026b;         (* arm_ADCS X11 X19 X15 *)
  w 0x9a1f0078;         (* arm_ADC X24 X3 XZR *)
  w 0xab0902c3;         (* arm_ADDS X3 X22 X9 *)
  w 0xba1601cf;         (* arm_ADCS X15 X14 X22 *)
  w 0x9b067c96;         (* arm_MUL X22 X4 X6 *)
  w 0xba0e0166;         (* arm_ADCS X6 X11 X14 *)
  w 0xba0b0304;         (* arm_ADCS X4 X24 X11 *)
  w 0xca0c032e;         (* arm_EOR X14 X25 X12 *)
  w 0x9a1803fa;         (* arm_ADC X26 XZR X24 *)
  w 0xeb0a02a7;         (* arm_SUBS X7 X21 X10 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xda8724f3;         (* arm_CNEG X19 X7 Condition_CC *)
  w 0xeb1000b8;         (* arm_SUBS X24 X5 X16 *)
  w 0xda98270b;         (* arm_CNEG X11 X24 Condition_CC *)
  w 0xda9722e7;         (* arm_CINV X7 X23 Condition_CC *)
  w 0xab0901f9;         (* arm_ADDS X25 X15 X9 *)
  w 0xca0c02d7;         (* arm_EOR X23 X22 X12 *)
  w 0xba0300d6;         (* arm_ADCS X22 X6 X3 *)
  w 0x9b0b7e78;         (* arm_MUL X24 X19 X11 *)
  w 0xba0f008f;         (* arm_ADCS X15 X4 X15 *)
  w 0xba060346;         (* arm_ADCS X6 X26 X6 *)
  w 0x9bcb7e73;         (* arm_UMULH X19 X19 X11 *)
  w 0xba0403eb;         (* arm_ADCS X11 XZR X4 *)
  w 0x9a1a03fa;         (* arm_ADC X26 XZR X26 *)
  w 0xb100059f;         (* arm_CMN X12 (rvalue (word 1)) *)
  w 0xba1700c4;         (* arm_ADCS X4 X6 X23 *)
  w 0xca070306;         (* arm_EOR X6 X24 X7 *)
  w 0xba0e016e;         (* arm_ADCS X14 X11 X14 *)
  w 0x9a0c035a;         (* arm_ADC X26 X26 X12 *)
  w 0xeb0d014b;         (* arm_SUBS X11 X10 X13 *)
  w 0xda8b256c;         (* arm_CNEG X12 X11 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xca070273;         (* arm_EOR X19 X19 X7 *)
  w 0xeb050118;         (* arm_SUBS X24 X8 X5 *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0xba060063;         (* arm_ADCS X3 X3 X6 *)
  w 0x9b187d97;         (* arm_MUL X23 X12 X24 *)
  w 0xba130339;         (* arm_ADCS X25 X25 X19 *)
  w 0xba0702c6;         (* arm_ADCS X6 X22 X7 *)
  w 0x9bd87d93;         (* arm_UMULH X19 X12 X24 *)
  w 0xba0701f6;         (* arm_ADCS X22 X15 X7 *)
  w 0xba07008c;         (* arm_ADCS X12 X4 X7 *)
  w 0xca0b02f8;         (* arm_EOR X24 X23 X11 *)
  w 0xba0701c4;         (* arm_ADCS X4 X14 X7 *)
  w 0x9a07035a;         (* arm_ADC X26 X26 X7 *)
  w 0xca0b0273;         (* arm_EOR X19 X19 X11 *)
  w 0xeb1102ae;         (* arm_SUBS X14 X21 X17 *)
  w 0xda8e25c7;         (* arm_CNEG X7 X14 Condition_CC *)
  w 0xda9f23ee;         (* arm_CSETM X14 Condition_CC *)
  w 0xeb100297;         (* arm_SUBS X23 X20 X16 *)
  w 0xda8e21ce;         (* arm_CINV X14 X14 Condition_CC *)
  w 0xda9726f7;         (* arm_CNEG X23 X23 Condition_CC *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba1802d6;         (* arm_ADCS X22 X22 X24 *)
  w 0x9b177cf8;         (* arm_MUL X24 X7 X23 *)
  w 0xba13018f;         (* arm_ADCS X15 X12 X19 *)
  w 0xba0b0084;         (* arm_ADCS X4 X4 X11 *)
  w 0x9a0b0353;         (* arm_ADC X19 X26 X11 *)
  w 0x9bd77cfa;         (* arm_UMULH X26 X7 X23 *)
  w 0xeb0d02a7;         (* arm_SUBS X7 X21 X13 *)
  w 0xca0e030b;         (* arm_EOR X11 X24 X14 *)
  w 0xda8724f7;         (* arm_CNEG X23 X7 Condition_CC *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0xeb100107;         (* arm_SUBS X7 X8 X16 *)
  w 0xda8724e7;         (* arm_CNEG X7 X7 Condition_CC *)
  w 0xda8c218c;         (* arm_CINV X12 X12 Condition_CC *)
  w 0xb10005df;         (* arm_CMN X14 (rvalue (word 1)) *)
  w 0xca0e035a;         (* arm_EOR X26 X26 X14 *)
  w 0xba0b032b;         (* arm_ADCS X11 X25 X11 *)
  w 0x9b077ef9;         (* arm_MUL X25 X23 X7 *)
  w 0xba1a00da;         (* arm_ADCS X26 X6 X26 *)
  w 0xba0e02c6;         (* arm_ADCS X6 X22 X14 *)
  w 0xba0e01f8;         (* arm_ADCS X24 X15 X14 *)
  w 0x9bc77ef7;         (* arm_UMULH X23 X23 X7 *)
  w 0xba0e0084;         (* arm_ADCS X4 X4 X14 *)
  w 0x9a0e0276;         (* arm_ADC X22 X19 X14 *)
  w 0xca0c032e;         (* arm_EOR X14 X25 X12 *)
  w 0xca0c02e7;         (* arm_EOR X7 X23 X12 *)
  w 0xb100059f;         (* arm_CMN X12 (rvalue (word 1)) *)
  w 0xba0e034e;         (* arm_ADCS X14 X26 X14 *)
  w 0xa9406453;         (* arm_LDP X19 X25 X2 (Immediate_Offset (iword (&0))) *)
  w 0xa9415c4f;         (* arm_LDP X15 X23 X2 (Immediate_Offset (iword (&16))) *)
  w 0xba0700da;         (* arm_ADCS X26 X6 X7 *)
  w 0xba0c0318;         (* arm_ADCS X24 X24 X12 *)
  w 0xba0c0087;         (* arm_ADCS X7 X4 X12 *)
  w 0x9a0c02c4;         (* arm_ADC X4 X22 X12 *)
  w 0xeb100273;         (* arm_SUBS X19 X19 X16 *)
  w 0xa9405830;         (* arm_LDP X16 X22 X1 (Immediate_Offset (iword (&0))) *)
  w 0xfa050326;         (* arm_SBCS X6 X25 X5 *)
  w 0xa941642c;         (* arm_LDP X12 X25 X1 (Immediate_Offset (iword (&16))) *)
  w 0xfa1401ef;         (* arm_SBCS X15 X15 X20 *)
  w 0xfa0802e8;         (* arm_SBCS X8 X23 X8 *)
  w 0xda9f23f7;         (* arm_CSETM X23 Condition_CC *)
  w 0xeb1002b5;         (* arm_SUBS X21 X21 X16 *)
  w 0xca170270;         (* arm_EOR X16 X19 X23 *)
  w 0xfa160153;         (* arm_SBCS X19 X10 X22 *)
  w 0xca1700d6;         (* arm_EOR X22 X6 X23 *)
  w 0xca170108;         (* arm_EOR X8 X8 X23 *)
  w 0xfa0c0226;         (* arm_SBCS X6 X17 X12 *)
  w 0xfa1901ad;         (* arm_SBCS X13 X13 X25 *)
  w 0xda9f23ec;         (* arm_CSETM X12 Condition_CC *)
  w 0xeb11014a;         (* arm_SUBS X10 X10 X17 *)
  w 0xda8a2551;         (* arm_CNEG X17 X10 Condition_CC *)
  w 0xda9f23f9;         (* arm_CSETM X25 Condition_CC *)
  w 0xeb050285;         (* arm_SUBS X5 X20 X5 *)
  w 0xca0c026a;         (* arm_EOR X10 X19 X12 *)
  w 0xda8524b3;         (* arm_CNEG X19 X5 Condition_CC *)
  w 0xca1701f4;         (* arm_EOR X20 X15 X23 *)
  w 0xca0c02b5;         (* arm_EOR X21 X21 X12 *)
  w 0xda99232f;         (* arm_CINV X15 X25 Condition_CC *)
  w 0x9b137e39;         (* arm_MUL X25 X17 X19 *)
  w 0xeb170210;         (* arm_SUBS X16 X16 X23 *)
  w 0xfa1702c5;         (* arm_SBCS X5 X22 X23 *)
  w 0xca0c00c6;         (* arm_EOR X6 X6 X12 *)
  w 0xfa170294;         (* arm_SBCS X20 X20 X23 *)
  w 0xca0c01b6;         (* arm_EOR X22 X13 X12 *)
  w 0xda170108;         (* arm_SBC X8 X8 X23 *)
  w 0xeb0c02b5;         (* arm_SUBS X21 X21 X12 *)
  w 0x9bd37e33;         (* arm_UMULH X19 X17 X19 *)
  w 0xfa0c014a;         (* arm_SBCS X10 X10 X12 *)
  w 0xfa0c00d1;         (* arm_SBCS X17 X6 X12 *)
  w 0xca0f0266;         (* arm_EOR X6 X19 X15 *)
  w 0xca0f0333;         (* arm_EOR X19 X25 X15 *)
  w 0x9bd47e39;         (* arm_UMULH X25 X17 X20 *)
  w 0xda0c02cd;         (* arm_SBC X13 X22 X12 *)
  w 0xb10005ff;         (* arm_CMN X15 (rvalue (word 1)) *)
  w 0xba1301d6;         (* arm_ADCS X22 X14 X19 *)
  w 0xba060353;         (* arm_ADCS X19 X26 X6 *)
  w 0xa9406be6;         (* arm_LDP X6 X26 SP (Immediate_Offset (iword (&0))) *)
  w 0xba0f030e;         (* arm_ADCS X14 X24 X15 *)
  w 0x9bd07eb8;         (* arm_UMULH X24 X21 X16 *)
  w 0xba0f00e7;         (* arm_ADCS X7 X7 X15 *)
  w 0x9a0f008f;         (* arm_ADC X15 X4 X15 *)
  w 0xab060124;         (* arm_ADDS X4 X9 X6 *)
  w 0xca0c02e9;         (* arm_EOR X9 X23 X12 *)
  w 0xba1a006c;         (* arm_ADCS X12 X3 X26 *)
  w 0xa90033e4;         (* arm_STP X4 X12 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9416be4;         (* arm_LDP X4 X26 SP (Immediate_Offset (iword (&16))) *)
  w 0x9bc57d4c;         (* arm_UMULH X12 X10 X5 *)
  w 0xa9425fe6;         (* arm_LDP X6 X23 SP (Immediate_Offset (iword (&32))) *)
  w 0xba040163;         (* arm_ADCS X3 X11 X4 *)
  w 0x9b087da4;         (* arm_MUL X4 X13 X8 *)
  w 0xba1a02da;         (* arm_ADCS X26 X22 X26 *)
  w 0xa9432ff6;         (* arm_LDP X22 X11 SP (Immediate_Offset (iword (&48))) *)
  w 0xba060266;         (* arm_ADCS X6 X19 X6 *)
  w 0xa9016be3;         (* arm_STP X3 X26 SP (Immediate_Offset (iword (&16))) *)
  w 0x9b057d5a;         (* arm_MUL X26 X10 X5 *)
  w 0xba1701ce;         (* arm_ADCS X14 X14 X23 *)
  w 0xa9023be6;         (* arm_STP X6 X14 SP (Immediate_Offset (iword (&32))) *)
  w 0xf94023e6;         (* arm_LDR X6 SP (Immediate_Offset (word 64)) *)
  w 0xba1600f6;         (* arm_ADCS X22 X7 X22 *)
  w 0xba0b01ee;         (* arm_ADCS X14 X15 X11 *)
  w 0x9b147e2b;         (* arm_MUL X11 X17 X20 *)
  w 0x9a1f00d3;         (* arm_ADC X19 X6 XZR *)
  w 0xa9033bf6;         (* arm_STP X22 X14 SP (Immediate_Offset (iword (&48))) *)
  w 0xab18034e;         (* arm_ADDS X14 X26 X24 *)
  w 0xf90023f3;         (* arm_STR X19 SP (Immediate_Offset (word 64)) *)
  w 0x9bc87db3;         (* arm_UMULH X19 X13 X8 *)
  w 0xba0c0167;         (* arm_ADCS X7 X11 X12 *)
  w 0xba190096;         (* arm_ADCS X22 X4 X25 *)
  w 0x9b107ea6;         (* arm_MUL X6 X21 X16 *)
  w 0x9a1f0273;         (* arm_ADC X19 X19 XZR *)
  w 0xeb0d022b;         (* arm_SUBS X11 X17 X13 *)
  w 0xda8b256c;         (* arm_CNEG X12 X11 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb140118;         (* arm_SUBS X24 X8 X20 *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xda982718;         (* arm_CNEG X24 X24 Condition_CC *)
  w 0xab0601c4;         (* arm_ADDS X4 X14 X6 *)
  w 0xba0e00ee;         (* arm_ADCS X14 X7 X14 *)
  w 0x9b187d83;         (* arm_MUL X3 X12 X24 *)
  w 0xba0702c7;         (* arm_ADCS X7 X22 X7 *)
  w 0xba160276;         (* arm_ADCS X22 X19 X22 *)
  w 0x9bd87d8c;         (* arm_UMULH X12 X12 X24 *)
  w 0x9a1303f8;         (* arm_ADC X24 XZR X19 *)
  w 0xab0601d3;         (* arm_ADDS X19 X14 X6 *)
  w 0xca0b0063;         (* arm_EOR X3 X3 X11 *)
  w 0xba0400fa;         (* arm_ADCS X26 X7 X4 *)
  w 0xba0e02ce;         (* arm_ADCS X14 X22 X14 *)
  w 0xba070319;         (* arm_ADCS X25 X24 X7 *)
  w 0xba1603f7;         (* arm_ADCS X23 XZR X22 *)
  w 0xca0b0187;         (* arm_EOR X7 X12 X11 *)
  w 0x9a1803ec;         (* arm_ADC X12 XZR X24 *)
  w 0xeb0a02b6;         (* arm_SUBS X22 X21 X10 *)
  w 0xda9626d8;         (* arm_CNEG X24 X22 Condition_CC *)
  w 0xda9f23f6;         (* arm_CSETM X22 Condition_CC *)
  w 0xeb1000af;         (* arm_SUBS X15 X5 X16 *)
  w 0xda9622d6;         (* arm_CINV X22 X22 Condition_CC *)
  w 0xda8f25ef;         (* arm_CNEG X15 X15 Condition_CC *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba030323;         (* arm_ADCS X3 X25 X3 *)
  w 0x9b0f7f19;         (* arm_MUL X25 X24 X15 *)
  w 0xba0702f7;         (* arm_ADCS X23 X23 X7 *)
  w 0x9a0b018b;         (* arm_ADC X11 X12 X11 *)
  w 0xeb0d0147;         (* arm_SUBS X7 X10 X13 *)
  w 0x9bcf7f0f;         (* arm_UMULH X15 X24 X15 *)
  w 0xda8724ec;         (* arm_CNEG X12 X7 Condition_CC *)
  w 0xda9f23e7;         (* arm_CSETM X7 Condition_CC *)
  w 0xca160338;         (* arm_EOR X24 X25 X22 *)
  w 0xca1601f9;         (* arm_EOR X25 X15 X22 *)
  w 0xb10006df;         (* arm_CMN X22 (rvalue (word 1)) *)
  w 0xba180098;         (* arm_ADCS X24 X4 X24 *)
  w 0xba190273;         (* arm_ADCS X19 X19 X25 *)
  w 0xba16034f;         (* arm_ADCS X15 X26 X22 *)
  w 0xba1601c4;         (* arm_ADCS X4 X14 X22 *)
  w 0xba16007a;         (* arm_ADCS X26 X3 X22 *)
  w 0xba1602f9;         (* arm_ADCS X25 X23 X22 *)
  w 0x9a160177;         (* arm_ADC X23 X11 X22 *)
  w 0xeb1102ae;         (* arm_SUBS X14 X21 X17 *)
  w 0xda8e25c3;         (* arm_CNEG X3 X14 Condition_CC *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb05010e;         (* arm_SUBS X14 X8 X5 *)
  w 0xda8e25ce;         (* arm_CNEG X14 X14 Condition_CC *)
  w 0xda8720e7;         (* arm_CINV X7 X7 Condition_CC *)
  w 0xeb0d02ad;         (* arm_SUBS X13 X21 X13 *)
  w 0xda8d25b5;         (* arm_CNEG X21 X13 Condition_CC *)
  w 0xda9f23ed;         (* arm_CSETM X13 Condition_CC *)
  w 0x9b0e7d96;         (* arm_MUL X22 X12 X14 *)
  w 0xeb100108;         (* arm_SUBS X8 X8 X16 *)
  w 0xda8d21ad;         (* arm_CINV X13 X13 Condition_CC *)
  w 0x9bce7d8e;         (* arm_UMULH X14 X12 X14 *)
  w 0xda88250c;         (* arm_CNEG X12 X8 Condition_CC *)
  w 0xeb100288;         (* arm_SUBS X8 X20 X16 *)
  w 0xda882508;         (* arm_CNEG X8 X8 Condition_CC *)
  w 0xda8b2170;         (* arm_CINV X16 X11 Condition_CC *)
  w 0xca0702d6;         (* arm_EOR X22 X22 X7 *)
  w 0xb10004ff;         (* arm_CMN X7 (rvalue (word 1)) *)
  w 0xca0701ce;         (* arm_EOR X14 X14 X7 *)
  w 0xba160084;         (* arm_ADCS X4 X4 X22 *)
  w 0x9b087c6b;         (* arm_MUL X11 X3 X8 *)
  w 0xba0e0356;         (* arm_ADCS X22 X26 X14 *)
  w 0xba07032e;         (* arm_ADCS X14 X25 X7 *)
  w 0xca090319;         (* arm_EOR X25 X24 X9 *)
  w 0x9a0702fa;         (* arm_ADC X26 X23 X7 *)
  w 0x9bc87c67;         (* arm_UMULH X7 X3 X8 *)
  w 0xeb110151;         (* arm_SUBS X17 X10 X17 *)
  w 0xda912638;         (* arm_CNEG X24 X17 Condition_CC *)
  w 0xca100163;         (* arm_EOR X3 X11 X16 *)
  w 0xda9f23eb;         (* arm_CSETM X11 Condition_CC *)
  w 0xeb050294;         (* arm_SUBS X20 X20 X5 *)
  w 0xda942685;         (* arm_CNEG X5 X20 Condition_CC *)
  w 0xda8b216b;         (* arm_CINV X11 X11 Condition_CC *)
  w 0xb100061f;         (* arm_CMN X16 (rvalue (word 1)) *)
  w 0x9b0c7eb1;         (* arm_MUL X17 X21 X12 *)
  w 0xca1000e8;         (* arm_EOR X8 X7 X16 *)
  w 0xba03026a;         (* arm_ADCS X10 X19 X3 *)
  w 0x92402133;         (* arm_AND X19 X9 (rvalue (word 511)) *)
  w 0xba0801f4;         (* arm_ADCS X20 X15 X8 *)
  w 0x9bcc7eaf;         (* arm_UMULH X15 X21 X12 *)
  w 0xca09014c;         (* arm_EOR X12 X10 X9 *)
  w 0xca0900c8;         (* arm_EOR X8 X6 X9 *)
  w 0xba100086;         (* arm_ADCS X6 X4 X16 *)
  w 0xba1002c4;         (* arm_ADCS X4 X22 X16 *)
  w 0xba1001d5;         (* arm_ADCS X21 X14 X16 *)
  w 0x9a100347;         (* arm_ADC X7 X26 X16 *)
  w 0x9b057f0a;         (* arm_MUL X10 X24 X5 *)
  w 0xb10005bf;         (* arm_CMN X13 (rvalue (word 1)) *)
  w 0xa9403823;         (* arm_LDP X3 X14 X1 (Immediate_Offset (iword (&0))) *)
  w 0xca0d0231;         (* arm_EOR X17 X17 X13 *)
  w 0x9bc57f05;         (* arm_UMULH X5 X24 X5 *)
  w 0xba110294;         (* arm_ADCS X20 X20 X17 *)
  w 0xca0d01f1;         (* arm_EOR X17 X15 X13 *)
  w 0xba1100d0;         (* arm_ADCS X16 X6 X17 *)
  w 0xca0b0156;         (* arm_EOR X22 X10 X11 *)
  w 0xba0d0097;         (* arm_ADCS X23 X4 X13 *)
  w 0x93c3d1ca;         (* arm_EXTR X10 X14 X3 52 *)
  w 0x9240cc7a;         (* arm_AND X26 X3 (rvalue (word 4503599627370495)) *)
  w 0xba0d02b8;         (* arm_ADCS X24 X21 X13 *)
  w 0x9240cd4f;         (* arm_AND X15 X10 (rvalue (word 4503599627370495)) *)
  w 0x9a0d00e6;         (* arm_ADC X6 X7 X13 *)
  w 0xb100057f;         (* arm_CMN X11 (rvalue (word 1)) *)
  w 0xba160291;         (* arm_ADCS X17 X20 X22 *)
  w 0xca0b00a4;         (* arm_EOR X4 X5 X11 *)
  w 0xa9402bf5;         (* arm_LDP X21 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xba040207;         (* arm_ADCS X7 X16 X4 *)
  w 0xca090230;         (* arm_EOR X16 X17 X9 *)
  w 0xca0900ed;         (* arm_EOR X13 X7 X9 *)
  w 0xa94147e3;         (* arm_LDP X3 X17 SP (Immediate_Offset (iword (&16))) *)
  w 0xba0b02e7;         (* arm_ADCS X7 X23 X11 *)
  w 0xca0900f7;         (* arm_EOR X23 X7 X9 *)
  w 0xa9425be5;         (* arm_LDP X5 X22 SP (Immediate_Offset (iword (&32))) *)
  w 0xba0b0307;         (* arm_ADCS X7 X24 X11 *)
  w 0x9a0b00d8;         (* arm_ADC X24 X6 X11 *)
  w 0xf9402046;         (* arm_LDR X6 X2 (Immediate_Offset (word 64)) *)
  w 0xab150114;         (* arm_ADDS X20 X8 X21 *)
  w 0xd377da8b;         (* arm_LSL X11 X20 9 *)
  w 0xca0900e4;         (* arm_EOR X4 X7 X9 *)
  w 0xaa130167;         (* arm_ORR X7 X11 X19 *)
  w 0xca090308;         (* arm_EOR X8 X24 X9 *)
  w 0xba0a032b;         (* arm_ADCS X11 X25 X10 *)
  w 0x9b1a7cda;         (* arm_MUL X26 X6 X26 *)
  w 0xa94363f3;         (* arm_LDP X19 X24 SP (Immediate_Offset (iword (&48))) *)
  w 0xba03018c;         (* arm_ADCS X12 X12 X3 *)
  w 0xba110210;         (* arm_ADCS X16 X16 X17 *)
  w 0xba0501a9;         (* arm_ADCS X9 X13 X5 *)
  w 0xf94023f9;         (* arm_LDR X25 SP (Immediate_Offset (word 64)) *)
  w 0x93d4dd74;         (* arm_EXTR X20 X11 X20 55 *)
  w 0xba1602ed;         (* arm_ADCS X13 X23 X22 *)
  w 0xba130084;         (* arm_ADCS X4 X4 X19 *)
  w 0x93cbdd97;         (* arm_EXTR X23 X12 X11 55 *)
  w 0xba180108;         (* arm_ADCS X8 X8 X24 *)
  w 0x9a1f032b;         (* arm_ADC X11 X25 XZR *)
  w 0xab150135;         (* arm_ADDS X21 X9 X21 *)
  w 0x93ccde09;         (* arm_EXTR X9 X16 X12 55 *)
  w 0xd377fe0c;         (* arm_LSR X12 X16 55 *)
  w 0xba0a01aa;         (* arm_ADCS X10 X13 X10 *)
  w 0x9b0f7ccf;         (* arm_MUL X15 X6 X15 *)
  w 0xba03008d;         (* arm_ADCS X13 X4 X3 *)
  w 0xa9401050;         (* arm_LDP X16 X4 X2 (Immediate_Offset (iword (&0))) *)
  w 0xf9402023;         (* arm_LDR X3 X1 (Immediate_Offset (word 64)) *)
  w 0xba110111;         (* arm_ADCS X17 X8 X17 *)
  w 0xba0700a5;         (* arm_ADCS X5 X5 X7 *)
  w 0xba1402d4;         (* arm_ADCS X20 X22 X20 *)
  w 0xba170268;         (* arm_ADCS X8 X19 X23 *)
  w 0x9240ce16;         (* arm_AND X22 X16 (rvalue (word 4503599627370495)) *)
  w 0xa9411c33;         (* arm_LDP X19 X7 X1 (Immediate_Offset (iword (&16))) *)
  w 0xba090309;         (* arm_ADCS X9 X24 X9 *)
  w 0x93d0d098;         (* arm_EXTR X24 X4 X16 52 *)
  w 0x9a190190;         (* arm_ADC X16 X12 X25 *)
  w 0x9b167c76;         (* arm_MUL X22 X3 X22 *)
  w 0x9240cf19;         (* arm_AND X25 X24 (rvalue (word 4503599627370495)) *)
  w 0x93cea26e;         (* arm_EXTR X14 X19 X14 40 *)
  w 0x9240cdcc;         (* arm_AND X12 X14 (rvalue (word 4503599627370495)) *)
  w 0x93d370f7;         (* arm_EXTR X23 X7 X19 28 *)
  w 0xa9416053;         (* arm_LDP X19 X24 X2 (Immediate_Offset (iword (&16))) *)
  w 0x9b197c6e;         (* arm_MUL X14 X3 X25 *)
  w 0x9240cef7;         (* arm_AND X23 X23 (rvalue (word 4503599627370495)) *)
  w 0x8b160356;         (* arm_ADD X22 X26 X22 *)
  w 0xd3503d6b;         (* arm_LSL X11 X11 48 *)
  w 0xd374feda;         (* arm_LSR X26 X22 52 *)
  w 0xd374ced9;         (* arm_LSL X25 X22 12 *)
  w 0x9b0c7cd6;         (* arm_MUL X22 X6 X12 *)
  w 0x93c4a26c;         (* arm_EXTR X12 X19 X4 40 *)
  w 0x8b0e01e4;         (* arm_ADD X4 X15 X14 *)
  w 0x9b177ccf;         (* arm_MUL X15 X6 X23 *)
  w 0x8b1a0084;         (* arm_ADD X4 X4 X26 *)
  w 0x93d37317;         (* arm_EXTR X23 X24 X19 28 *)
  w 0xa9424c2e;         (* arm_LDP X14 X19 X1 (Immediate_Offset (iword (&32))) *)
  w 0x9240cd9a;         (* arm_AND X26 X12 (rvalue (word 4503599627370495)) *)
  w 0x93d9308c;         (* arm_EXTR X12 X4 X25 12 *)
  w 0x9240cef9;         (* arm_AND X25 X23 (rvalue (word 4503599627370495)) *)
  w 0xab0c02b5;         (* arm_ADDS X21 X21 X12 *)
  w 0x9b1a7c6c;         (* arm_MUL X12 X3 X26 *)
  w 0x93c741d7;         (* arm_EXTR X23 X14 X7 16 *)
  w 0x9240cef7;         (* arm_AND X23 X23 (rvalue (word 4503599627370495)) *)
  w 0x9b197c67;         (* arm_MUL X7 X3 X25 *)
  w 0xa9426859;         (* arm_LDP X25 X26 X2 (Immediate_Offset (iword (&32))) *)
  w 0x8b0c02cc;         (* arm_ADD X12 X22 X12 *)
  w 0x93cee276;         (* arm_EXTR X22 X19 X14 56 *)
  w 0x9b177cd7;         (* arm_MUL X23 X6 X23 *)
  w 0xd344fdce;         (* arm_LSR X14 X14 4 *)
  w 0x93d84338;         (* arm_EXTR X24 X25 X24 16 *)
  w 0x8b0701e7;         (* arm_ADD X7 X15 X7 *)
  w 0x9240cf0f;         (* arm_AND X15 X24 (rvalue (word 4503599627370495)) *)
  w 0x9240ced6;         (* arm_AND X22 X22 (rvalue (word 4503599627370495)) *)
  w 0xd374fc98;         (* arm_LSR X24 X4 52 *)
  w 0x9b0f7c6f;         (* arm_MUL X15 X3 X15 *)
  w 0x9240cdce;         (* arm_AND X14 X14 (rvalue (word 4503599627370495)) *)
  w 0x8b18018c;         (* arm_ADD X12 X12 X24 *)
  w 0xd374cc98;         (* arm_LSL X24 X4 12 *)
  w 0xd374fd84;         (* arm_LSR X4 X12 52 *)
  w 0x93d86198;         (* arm_EXTR X24 X12 X24 24 *)
  w 0xba18014a;         (* arm_ADCS X10 X10 X24 *)
  w 0xd374cd98;         (* arm_LSL X24 X12 12 *)
  w 0x8b0400ec;         (* arm_ADD X12 X7 X4 *)
  w 0x9b167cd6;         (* arm_MUL X22 X6 X22 *)
  w 0x8b0f02e4;         (* arm_ADD X4 X23 X15 *)
  w 0x93d89187;         (* arm_EXTR X7 X12 X24 36 *)
  w 0xba0701ad;         (* arm_ADCS X13 X13 X7 *)
  w 0xd374cd8f;         (* arm_LSL X15 X12 12 *)
  w 0x8b0b0087;         (* arm_ADD X7 X4 X11 *)
  w 0xd374fd98;         (* arm_LSR X24 X12 52 *)
  w 0xa9432c57;         (* arm_LDP X23 X11 X2 (Immediate_Offset (iword (&48))) *)
  w 0x8b1800e4;         (* arm_ADD X4 X7 X24 *)
  w 0x9b0e7ccc;         (* arm_MUL X12 X6 X14 *)
  w 0x93d9e347;         (* arm_EXTR X7 X26 X25 56 *)
  w 0x93cfc08e;         (* arm_EXTR X14 X4 X15 48 *)
  w 0x9240cce2;         (* arm_AND X2 X7 (rvalue (word 4503599627370495)) *)
  w 0x93d78178;         (* arm_EXTR X24 X11 X23 32 *)
  w 0xa9431c2f;         (* arm_LDP X15 X7 X1 (Immediate_Offset (iword (&48))) *)
  w 0x9240cf01;         (* arm_AND X1 X24 (rvalue (word 4503599627370495)) *)
  w 0xd374fc98;         (* arm_LSR X24 X4 52 *)
  w 0x9b027c62;         (* arm_MUL X2 X3 X2 *)
  w 0x93dab2fa;         (* arm_EXTR X26 X23 X26 44 *)
  w 0xd344ff37;         (* arm_LSR X23 X25 4 *)
  w 0x9240cef7;         (* arm_AND X23 X23 (rvalue (word 4503599627370495)) *)
  w 0x9240cf59;         (* arm_AND X25 X26 (rvalue (word 4503599627370495)) *)
  w 0x93cf80fa;         (* arm_EXTR X26 X7 X15 32 *)
  w 0x93d3b1f3;         (* arm_EXTR X19 X15 X19 44 *)
  w 0x9b177c77;         (* arm_MUL X23 X3 X23 *)
  w 0x9240cf4f;         (* arm_AND X15 X26 (rvalue (word 4503599627370495)) *)
  w 0xd374cc9a;         (* arm_LSL X26 X4 12 *)
  w 0x9240ce64;         (* arm_AND X4 X19 (rvalue (word 4503599627370495)) *)
  w 0xd354fd6b;         (* arm_LSR X11 X11 20 *)
  w 0x9b047cd3;         (* arm_MUL X19 X6 X4 *)
  w 0xba0e0231;         (* arm_ADCS X17 X17 X14 *)
  w 0x8b0202ce;         (* arm_ADD X14 X22 X2 *)
  w 0x8b170196;         (* arm_ADD X22 X12 X23 *)
  w 0xd354fce7;         (* arm_LSR X7 X7 20 *)
  w 0x8b1802d6;         (* arm_ADD X22 X22 X24 *)
  w 0x93daf2c2;         (* arm_EXTR X2 X22 X26 60 *)
  w 0x9b197c78;         (* arm_MUL X24 X3 X25 *)
  w 0xd374fed6;         (* arm_LSR X22 X22 52 *)
  w 0x8b1601ce;         (* arm_ADD X14 X14 X22 *)
  w 0xd378dc56;         (* arm_LSL X22 X2 8 *)
  w 0x93d621d6;         (* arm_EXTR X22 X14 X22 8 *)
  w 0xd374cdc2;         (* arm_LSL X2 X14 12 *)
  w 0x9b017c61;         (* arm_MUL X1 X3 X1 *)
  w 0xba1600ac;         (* arm_ADCS X12 X5 X22 *)
  w 0x9b0f7cc5;         (* arm_MUL X5 X6 X15 *)
  w 0x8a0d015a;         (* arm_AND X26 X10 X13 *)
  w 0x8a110344;         (* arm_AND X4 X26 X17 *)
  w 0x8b180277;         (* arm_ADD X23 X19 X24 *)
  w 0xd374fdce;         (* arm_LSR X14 X14 52 *)
  w 0x9b0b7c76;         (* arm_MUL X22 X3 X11 *)
  w 0x8b0e02eb;         (* arm_ADD X11 X23 X14 *)
  w 0x93c25179;         (* arm_EXTR X25 X11 X2 20 *)
  w 0xd374cd73;         (* arm_LSL X19 X11 12 *)
  w 0xba190299;         (* arm_ADCS X25 X20 X25 *)
  w 0x8a0c008e;         (* arm_AND X14 X4 X12 *)
  w 0x8b0100a1;         (* arm_ADD X1 X5 X1 *)
  w 0x8a1901ce;         (* arm_AND X14 X14 X25 *)
  w 0x9b077ccf;         (* arm_MUL X15 X6 X7 *)
  w 0x8b1601fa;         (* arm_ADD X26 X15 X22 *)
  w 0x9b037cc6;         (* arm_MUL X6 X6 X3 *)
  w 0xd374fd76;         (* arm_LSR X22 X11 52 *)
  w 0x8b160024;         (* arm_ADD X4 X1 X22 *)
  w 0xd374fc81;         (* arm_LSR X1 X4 52 *)
  w 0x93d38083;         (* arm_EXTR X3 X4 X19 32 *)
  w 0xd374cc8f;         (* arm_LSL X15 X4 12 *)
  w 0x8b010347;         (* arm_ADD X7 X26 X1 *)
  w 0xba030117;         (* arm_ADCS X23 X8 X3 *)
  w 0x93cfb0f4;         (* arm_EXTR X20 X7 X15 44 *)
  w 0x8a1701c3;         (* arm_AND X3 X14 X23 *)
  w 0xd36cfcf3;         (* arm_LSR X19 X7 44 *)
  w 0xba140127;         (* arm_ADCS X7 X9 X20 *)
  w 0x8b1300cb;         (* arm_ADD X11 X6 X19 *)
  w 0x9a0b0204;         (* arm_ADC X4 X16 X11 *)
  w 0xd349fc8e;         (* arm_LSR X14 X4 9 *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0x8a07006f;         (* arm_AND X15 X3 X7 *)
  w 0xb277d883;         (* arm_ORR X3 X4 (rvalue (word 18446744073709551104)) *)
  w 0xba0e02bf;         (* arm_ADCS XZR X21 X14 *)
  w 0xba1f01ff;         (* arm_ADCS XZR X15 XZR *)
  w 0xba1f007f;         (* arm_ADCS XZR X3 XZR *)
  w 0xba0e02ab;         (* arm_ADCS X11 X21 X14 *)
  w 0x9240216e;         (* arm_AND X14 X11 (rvalue (word 511)) *)
  w 0xba1f0141;         (* arm_ADCS X1 X10 XZR *)
  w 0x93cb242a;         (* arm_EXTR X10 X1 X11 9 *)
  w 0xf900200e;         (* arm_STR X14 X0 (Immediate_Offset (word 64)) *)
  w 0xba1f01ae;         (* arm_ADCS X14 X13 XZR *)
  w 0x93c125cb;         (* arm_EXTR X11 X14 X1 9 *)
  w 0xba1f0221;         (* arm_ADCS X1 X17 XZR *)
  w 0x93ce2424;         (* arm_EXTR X4 X1 X14 9 *)
  w 0xa9002c0a;         (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&0))) *)
  w 0xba1f018b;         (* arm_ADCS X11 X12 XZR *)
  w 0x93c1256e;         (* arm_EXTR X14 X11 X1 9 *)
  w 0xba1f032a;         (* arm_ADCS X10 X25 XZR *)
  w 0x93cb254b;         (* arm_EXTR X11 X10 X11 9 *)
  w 0xa9013804;         (* arm_STP X4 X14 X0 (Immediate_Offset (iword (&16))) *)
  w 0xba1f02ee;         (* arm_ADCS X14 X23 XZR *)
  w 0x93ca25ca;         (* arm_EXTR X10 X14 X10 9 *)
  w 0xba1f00e1;         (* arm_ADCS X1 X7 XZR *)
  w 0xa902280b;         (* arm_STP X11 X10 X0 (Immediate_Offset (iword (&32))) *)
  w 0x93ce242e;         (* arm_EXTR X14 X1 X14 9 *)
  w 0x9a1f006a;         (* arm_ADC X10 X3 XZR *)
  w 0x93c1255a;         (* arm_EXTR X26 X10 X1 9 *)
  w 0xa903680e;         (* arm_STP X14 X26 X0 (Immediate_Offset (iword (&48))) *)
  w 0x910143ff;         (* arm_ADD SP SP (rvalue (word 80)) *)
  w 0xa8c16bf9;         (* arm_LDP X25 X26 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c163f7;         (* arm_LDP X23 X24 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0;         (* arm_RET X30 *)
  w 0xa9bf53f3;         (* arm_STP X19 X20 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xa9bf5bf5;         (* arm_STP X21 X22 SP (Preimmediate_Offset (iword (-- &16))) *)
  w 0xd10483ff;         (* arm_SUB SP SP (rvalue (word 288)) *)
  w 0xaa0003f4;         (* arm_MOV X20 X0 *)
  w 0x9280000a;         (* arm_MOVN X10 (word 0) 0 *)
  w 0xa9002bea;         (* arm_STP X10 X10 SP (Immediate_Offset (iword (&0))) *)
  w 0xa9012bea;         (* arm_STP X10 X10 SP (Immediate_Offset (iword (&16))) *)
  w 0xa9022bea;         (* arm_STP X10 X10 SP (Immediate_Offset (iword (&32))) *)
  w 0xa9032bea;         (* arm_STP X10 X10 SP (Immediate_Offset (iword (&48))) *)
  w 0xd2803feb;         (* arm_MOV X11 (rvalue (word 511)) *)
  w 0xf90023eb;         (* arm_STR X11 SP (Immediate_Offset (word 64)) *)
  w 0xf9402028;         (* arm_LDR X8 X1 (Immediate_Offset (word 64)) *)
  w 0xd349fd09;         (* arm_LSR X9 X8 9 *)
  w 0xeb1f03ff;         (* arm_CMP XZR XZR *)
  w 0xa9402c2a;         (* arm_LDP X10 X11 X1 (Immediate_Offset (iword (&0))) *)
  w 0xba09015f;         (* arm_ADCS XZR X10 X9 *)
  w 0xba1f017f;         (* arm_ADCS XZR X11 XZR *)
  w 0xa941342c;         (* arm_LDP X12 X13 X1 (Immediate_Offset (iword (&16))) *)
  w 0x8a0d0187;         (* arm_AND X7 X12 X13 *)
  w 0xba1f00ff;         (* arm_ADCS XZR X7 XZR *)
  w 0xa9423c2e;         (* arm_LDP X14 X15 X1 (Immediate_Offset (iword (&32))) *)
  w 0x8a0f01c7;         (* arm_AND X7 X14 X15 *)
  w 0xba1f00ff;         (* arm_ADCS XZR X7 XZR *)
  w 0xa9434430;         (* arm_LDP X16 X17 X1 (Immediate_Offset (iword (&48))) *)
  w 0x8a110207;         (* arm_AND X7 X16 X17 *)
  w 0xba1f00ff;         (* arm_ADCS XZR X7 XZR *)
  w 0xb277d907;         (* arm_ORR X7 X8 (rvalue (word 18446744073709551104)) *)
  w 0xba1f00e7;         (* arm_ADCS X7 X7 XZR *)
  w 0xba09014a;         (* arm_ADCS X10 X10 X9 *)
  w 0xba1f016b;         (* arm_ADCS X11 X11 XZR *)
  w 0xba1f018c;         (* arm_ADCS X12 X12 XZR *)
  w 0xba1f01ad;         (* arm_ADCS X13 X13 XZR *)
  w 0xba1f01ce;         (* arm_ADCS X14 X14 XZR *)
  w 0xba1f01ef;         (* arm_ADCS X15 X15 XZR *)
  w 0xba1f0210;         (* arm_ADCS X16 X16 XZR *)
  w 0xba1f0231;         (* arm_ADCS X17 X17 XZR *)
  w 0x9a1f0108;         (* arm_ADC X8 X8 XZR *)
  w 0x92402108;         (* arm_AND X8 X8 (rvalue (word 511)) *)
  w 0xa904afea;         (* arm_STP X10 X11 SP (Immediate_Offset (iword (&72))) *)
  w 0xa905b7ec;         (* arm_STP X12 X13 SP (Immediate_Offset (iword (&88))) *)
  w 0xa906bfee;         (* arm_STP X14 X15 SP (Immediate_Offset (iword (&104))) *)
  w 0xa907c7f0;         (* arm_STP X16 X17 SP (Immediate_Offset (iword (&120))) *)
  w 0xf90047e8;         (* arm_STR X8 SP (Immediate_Offset (word 136)) *)
  w 0xa9097fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&144))) *)
  w 0xa90a7fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&160))) *)
  w 0xa90b7fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&176))) *)
  w 0xa90c7fff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&192))) *)
  w 0xf9006bff;         (* arm_STR XZR SP (Immediate_Offset (word 208)) *)
  w 0xd280020a;         (* arm_MOV X10 (rvalue (word 16)) *)
  w 0xa90dffff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&216))) *)
  w 0xa90effff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&232))) *)
  w 0xa90fabff;         (* arm_STP XZR X10 SP (Immediate_Offset (iword (&248))) *)
  w 0xa910ffff;         (* arm_STP XZR XZR SP (Immediate_Offset (iword (&264))) *)
  w 0xf9008fff;         (* arm_STR XZR SP (Immediate_Offset (word 280)) *)
  w 0xd28002b5;         (* arm_MOV X21 (rvalue (word 21)) *)
  w 0xd2800036;         (* arm_MOV X22 (rvalue (word 1)) *)
  w 0x14000213;         (* arm_B (word 2124) *)
  w 0xeb1f015f;         (* arm_CMP X10 XZR *)
  w 0xda9f53ee;         (* arm_CSETM X14 Condition_MI *)
  w 0xda8a554a;         (* arm_CNEG X10 X10 Condition_MI *)
  w 0xeb1f017f;         (* arm_CMP X11 XZR *)
  w 0xda9f53ef;         (* arm_CSETM X15 Condition_MI *)
  w 0xda8b556b;         (* arm_CNEG X11 X11 Condition_MI *)
  w 0xeb1f019f;         (* arm_CMP X12 XZR *)
  w 0xda9f53f0;         (* arm_CSETM X16 Condition_MI *)
  w 0xda8c558c;         (* arm_CNEG X12 X12 Condition_MI *)
  w 0xeb1f01bf;         (* arm_CMP X13 XZR *)
  w 0xda9f53f1;         (* arm_CSETM X17 Condition_MI *)
  w 0xda8d55ad;         (* arm_CNEG X13 X13 Condition_MI *)
  w 0x8a0e0140;         (* arm_AND X0 X10 X14 *)
  w 0x8a0f0161;         (* arm_AND X1 X11 X15 *)
  w 0x8b010009;         (* arm_ADD X9 X0 X1 *)
  w 0x8a100180;         (* arm_AND X0 X12 X16 *)
  w 0x8a1101a1;         (* arm_AND X1 X13 X17 *)
  w 0x8b010013;         (* arm_ADD X19 X0 X1 *)
  w 0xf94003e7;         (* arm_LDR X7 SP (Immediate_Offset (word 0)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000124;         (* arm_ADDS X4 X9 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf94027e8;         (* arm_LDR X8 SP (Immediate_Offset (word 72)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000265;         (* arm_ADDS X5 X19 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xf94007e7;         (* arm_LDR X7 SP (Immediate_Offset (word 8)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xf9402be8;         (* arm_LDR X8 SP (Immediate_Offset (word 80)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0x93c4ec44;         (* arm_EXTR X4 X2 X4 59 *)
  w 0xf90003e4;         (* arm_STR X4 SP (Immediate_Offset (word 0)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0x93c5ec65;         (* arm_EXTR X5 X3 X5 59 *)
  w 0xf90027e5;         (* arm_STR X5 SP (Immediate_Offset (word 72)) *)
  w 0xf9400be7;         (* arm_LDR X7 SP (Immediate_Offset (word 16)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xf9402fe8;         (* arm_LDR X8 SP (Immediate_Offset (word 88)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0x93c2ecc2;         (* arm_EXTR X2 X6 X2 59 *)
  w 0xf90007e2;         (* arm_STR X2 SP (Immediate_Offset (word 8)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0x93c3ec83;         (* arm_EXTR X3 X4 X3 59 *)
  w 0xf9002be3;         (* arm_STR X3 SP (Immediate_Offset (word 80)) *)
  w 0xf9400fe7;         (* arm_LDR X7 SP (Immediate_Offset (word 24)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xf94033e8;         (* arm_LDR X8 SP (Immediate_Offset (word 96)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0x93c6eca6;         (* arm_EXTR X6 X5 X6 59 *)
  w 0xf9000be6;         (* arm_STR X6 SP (Immediate_Offset (word 16)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0x93c4ec44;         (* arm_EXTR X4 X2 X4 59 *)
  w 0xf9002fe4;         (* arm_STR X4 SP (Immediate_Offset (word 88)) *)
  w 0xf94013e7;         (* arm_LDR X7 SP (Immediate_Offset (word 32)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xf94037e8;         (* arm_LDR X8 SP (Immediate_Offset (word 104)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0x93c5ec65;         (* arm_EXTR X5 X3 X5 59 *)
  w 0xf9000fe5;         (* arm_STR X5 SP (Immediate_Offset (word 24)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0x93c2ecc2;         (* arm_EXTR X2 X6 X2 59 *)
  w 0xf90033e2;         (* arm_STR X2 SP (Immediate_Offset (word 96)) *)
  w 0xf94017e7;         (* arm_LDR X7 SP (Immediate_Offset (word 40)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf9403be8;         (* arm_LDR X8 SP (Immediate_Offset (word 112)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0x93c3ec83;         (* arm_EXTR X3 X4 X3 59 *)
  w 0xf90013e3;         (* arm_STR X3 SP (Immediate_Offset (word 32)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0x93c6eca6;         (* arm_EXTR X6 X5 X6 59 *)
  w 0xf90037e6;         (* arm_STR X6 SP (Immediate_Offset (word 104)) *)
  w 0xf9401be7;         (* arm_LDR X7 SP (Immediate_Offset (word 48)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xf9403fe8;         (* arm_LDR X8 SP (Immediate_Offset (word 120)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0x93c4ec44;         (* arm_EXTR X4 X2 X4 59 *)
  w 0xf90017e4;         (* arm_STR X4 SP (Immediate_Offset (word 40)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0x93c5ec65;         (* arm_EXTR X5 X3 X5 59 *)
  w 0xf9003be5;         (* arm_STR X5 SP (Immediate_Offset (word 112)) *)
  w 0xf9401fe7;         (* arm_LDR X7 SP (Immediate_Offset (word 56)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xf94043e8;         (* arm_LDR X8 SP (Immediate_Offset (word 128)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0x93c2ecc2;         (* arm_EXTR X2 X6 X2 59 *)
  w 0xf9001be2;         (* arm_STR X2 SP (Immediate_Offset (word 48)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0x93c3ec83;         (* arm_EXTR X3 X4 X3 59 *)
  w 0xf9003fe3;         (* arm_STR X3 SP (Immediate_Offset (word 120)) *)
  w 0xf94023e7;         (* arm_LDR X7 SP (Immediate_Offset (word 64)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x937ffc23;         (* arm_ASR X3 X1 63 *)
  w 0x8a0a0063;         (* arm_AND X3 X3 X10 *)
  w 0xcb0303e3;         (* arm_NEG X3 X3 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xf94047e8;         (* arm_LDR X8 SP (Immediate_Offset (word 136)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x937ffc20;         (* arm_ASR X0 X1 63 *)
  w 0x8a0b0000;         (* arm_AND X0 X0 X11 *)
  w 0xcb000063;         (* arm_SUB X3 X3 X0 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0x93c6eca6;         (* arm_EXTR X6 X5 X6 59 *)
  w 0xf9001fe6;         (* arm_STR X6 SP (Immediate_Offset (word 56)) *)
  w 0x93c5ec65;         (* arm_EXTR X5 X3 X5 59 *)
  w 0xf90023e5;         (* arm_STR X5 SP (Immediate_Offset (word 64)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x937ffc25;         (* arm_ASR X5 X1 63 *)
  w 0x8a0c00a5;         (* arm_AND X5 X5 X12 *)
  w 0xcb0503e5;         (* arm_NEG X5 X5 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x937ffc20;         (* arm_ASR X0 X1 63 *)
  w 0x8a0d0000;         (* arm_AND X0 X0 X13 *)
  w 0xcb0000a5;         (* arm_SUB X5 X5 X0 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0x93c4ec44;         (* arm_EXTR X4 X2 X4 59 *)
  w 0xf90043e4;         (* arm_STR X4 SP (Immediate_Offset (word 128)) *)
  w 0x93c2eca2;         (* arm_EXTR X2 X5 X2 59 *)
  w 0xf90047e2;         (* arm_STR X2 SP (Immediate_Offset (word 136)) *)
  w 0xf9404be7;         (* arm_LDR X7 SP (Immediate_Offset (word 144)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000124;         (* arm_ADDS X4 X9 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf9406fe8;         (* arm_LDR X8 SP (Immediate_Offset (word 216)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf9004be4;         (* arm_STR X4 SP (Immediate_Offset (word 144)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000265;         (* arm_ADDS X5 X19 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0xf9006fe5;         (* arm_STR X5 SP (Immediate_Offset (word 216)) *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xf9404fe7;         (* arm_LDR X7 SP (Immediate_Offset (word 152)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xf94073e8;         (* arm_LDR X8 SP (Immediate_Offset (word 224)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0xf9004fe2;         (* arm_STR X2 SP (Immediate_Offset (word 152)) *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xf90073e3;         (* arm_STR X3 SP (Immediate_Offset (word 224)) *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xf94053e7;         (* arm_LDR X7 SP (Immediate_Offset (word 160)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xf94077e8;         (* arm_LDR X8 SP (Immediate_Offset (word 232)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0xf90053e6;         (* arm_STR X6 SP (Immediate_Offset (word 160)) *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf90077e4;         (* arm_STR X4 SP (Immediate_Offset (word 232)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xf94057e7;         (* arm_LDR X7 SP (Immediate_Offset (word 168)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xf9407be8;         (* arm_LDR X8 SP (Immediate_Offset (word 240)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0xf90057e5;         (* arm_STR X5 SP (Immediate_Offset (word 168)) *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0xf9007be2;         (* arm_STR X2 SP (Immediate_Offset (word 240)) *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xf9405be7;         (* arm_LDR X7 SP (Immediate_Offset (word 176)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xf9407fe8;         (* arm_LDR X8 SP (Immediate_Offset (word 248)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xf9005be3;         (* arm_STR X3 SP (Immediate_Offset (word 176)) *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0xf9007fe6;         (* arm_STR X6 SP (Immediate_Offset (word 248)) *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0xf9405fe7;         (* arm_LDR X7 SP (Immediate_Offset (word 184)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf94083e8;         (* arm_LDR X8 SP (Immediate_Offset (word 256)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf9005fe4;         (* arm_STR X4 SP (Immediate_Offset (word 184)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0xf90083e5;         (* arm_STR X5 SP (Immediate_Offset (word 256)) *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xf94063e7;         (* arm_LDR X7 SP (Immediate_Offset (word 192)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xf94087e8;         (* arm_LDR X8 SP (Immediate_Offset (word 264)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0xf90063e2;         (* arm_STR X2 SP (Immediate_Offset (word 192)) *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xf90087e3;         (* arm_STR X3 SP (Immediate_Offset (word 264)) *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xf94067e7;         (* arm_LDR X7 SP (Immediate_Offset (word 200)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xf9408be8;         (* arm_LDR X8 SP (Immediate_Offset (word 272)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0xf90067e6;         (* arm_STR X6 SP (Immediate_Offset (word 200)) *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf9008be4;         (* arm_STR X4 SP (Immediate_Offset (word 272)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xf9406be7;         (* arm_LDR X7 SP (Immediate_Offset (word 208)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x8a0a01c3;         (* arm_AND X3 X14 X10 *)
  w 0xcb0303e3;         (* arm_NEG X3 X3 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xf9408fe8;         (* arm_LDR X8 SP (Immediate_Offset (word 280)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x8a0b01e0;         (* arm_AND X0 X15 X11 *)
  w 0xcb000063;         (* arm_SUB X3 X3 X0 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0x93c52466;         (* arm_EXTR X6 X3 X5 9 *)
  w 0xa94907e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&144))) *)
  w 0x8b83fcc6;         (* arm_ADD X6 X6 (Shiftedreg X3 ASR 63) *)
  w 0xcb0624a5;         (* arm_SUB X5 X5 (Shiftedreg X6 LSL 9) *)
  w 0xab060000;         (* arm_ADDS X0 X0 X6 *)
  w 0x937ffcc6;         (* arm_ASR X6 X6 63 *)
  w 0xba060021;         (* arm_ADCS X1 X1 X6 *)
  w 0xa90907e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&144))) *)
  w 0xa94a07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&160))) *)
  w 0xba060000;         (* arm_ADCS X0 X0 X6 *)
  w 0xba060021;         (* arm_ADCS X1 X1 X6 *)
  w 0xa90a07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&160))) *)
  w 0xa94b07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&176))) *)
  w 0xba060000;         (* arm_ADCS X0 X0 X6 *)
  w 0xba060021;         (* arm_ADCS X1 X1 X6 *)
  w 0xa90b07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&176))) *)
  w 0xa94c07e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&192))) *)
  w 0xba060000;         (* arm_ADCS X0 X0 X6 *)
  w 0xba060021;         (* arm_ADCS X1 X1 X6 *)
  w 0xa90c07e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&192))) *)
  w 0x9a0600a5;         (* arm_ADC X5 X5 X6 *)
  w 0xf9006be5;         (* arm_STR X5 SP (Immediate_Offset (word 208)) *)
  w 0xca1000e1;         (* arm_EOR X1 X7 X16 *)
  w 0x8a0c0205;         (* arm_AND X5 X16 X12 *)
  w 0xcb0503e5;         (* arm_NEG X5 X5 *)
  w 0x9b0c7c20;         (* arm_MUL X0 X1 X12 *)
  w 0x9bcc7c21;         (* arm_UMULH X1 X1 X12 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0xca110101;         (* arm_EOR X1 X8 X17 *)
  w 0x8a0d0220;         (* arm_AND X0 X17 X13 *)
  w 0xcb0000a5;         (* arm_SUB X5 X5 X0 *)
  w 0x9b0d7c20;         (* arm_MUL X0 X1 X13 *)
  w 0x9bcd7c21;         (* arm_UMULH X1 X1 X13 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0x93c224a6;         (* arm_EXTR X6 X5 X2 9 *)
  w 0xa94d87e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&216))) *)
  w 0x8b85fcc6;         (* arm_ADD X6 X6 (Shiftedreg X5 ASR 63) *)
  w 0xcb062442;         (* arm_SUB X2 X2 (Shiftedreg X6 LSL 9) *)
  w 0xab060000;         (* arm_ADDS X0 X0 X6 *)
  w 0x937ffcc6;         (* arm_ASR X6 X6 63 *)
  w 0xba060021;         (* arm_ADCS X1 X1 X6 *)
  w 0xa90d87e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&216))) *)
  w 0xa94e87e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&232))) *)
  w 0xba060000;         (* arm_ADCS X0 X0 X6 *)
  w 0xba060021;         (* arm_ADCS X1 X1 X6 *)
  w 0xa90e87e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&232))) *)
  w 0xa94f87e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&248))) *)
  w 0xba060000;         (* arm_ADCS X0 X0 X6 *)
  w 0xba060021;         (* arm_ADCS X1 X1 X6 *)
  w 0xa90f87e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&248))) *)
  w 0xa95087e0;         (* arm_LDP X0 X1 SP (Immediate_Offset (iword (&264))) *)
  w 0xba060000;         (* arm_ADCS X0 X0 X6 *)
  w 0xba060021;         (* arm_ADCS X1 X1 X6 *)
  w 0xa91087e0;         (* arm_STP X0 X1 SP (Immediate_Offset (iword (&264))) *)
  w 0x9a060042;         (* arm_ADC X2 X2 X6 *)
  w 0xf9008fe2;         (* arm_STR X2 SP (Immediate_Offset (word 280)) *)
  w 0xaa1603e1;         (* arm_MOV X1 X22 *)
  w 0xf94003e2;         (* arm_LDR X2 SP (Immediate_Offset (word 0)) *)
  w 0xf94027e3;         (* arm_LDR X3 SP (Immediate_Offset (word 72)) *)
  w 0x92404c44;         (* arm_AND X4 X2 (rvalue (word 1048575)) *)
  w 0xb2575884;         (* arm_ORR X4 X4 (rvalue (word 18446741874686296064)) *)
  w 0x92404c65;         (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  w 0xb24204a5;         (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x91440088;         (* arm_ADD X8 X4 (rvalue (word 1048576)) *)
  w 0x9355a508;         (* arm_SBFM X8 X8 21 41 *)
  w 0xd2a0020b;         (* arm_MOVZ X11 (word 16) 16 *)
  w 0x8b0b556b;         (* arm_ADD X11 X11 (Shiftedreg X11 LSL 21) *)
  w 0x8b0b0089;         (* arm_ADD X9 X4 X11 *)
  w 0x936afd29;         (* arm_ASR X9 X9 42 *)
  w 0x914400aa;         (* arm_ADD X10 X5 (rvalue (word 1048576)) *)
  w 0x9355a54a;         (* arm_SBFM X10 X10 21 41 *)
  w 0x8b0b00ab;         (* arm_ADD X11 X5 X11 *)
  w 0x936afd6b;         (* arm_ASR X11 X11 42 *)
  w 0x9b027d06;         (* arm_MUL X6 X8 X2 *)
  w 0x9b037d27;         (* arm_MUL X7 X9 X3 *)
  w 0x9b027d42;         (* arm_MUL X2 X10 X2 *)
  w 0x9b037d63;         (* arm_MUL X3 X11 X3 *)
  w 0x8b0700c4;         (* arm_ADD X4 X6 X7 *)
  w 0x8b030045;         (* arm_ADD X5 X2 X3 *)
  w 0x9354fc82;         (* arm_ASR X2 X4 20 *)
  w 0x9354fca3;         (* arm_ASR X3 X5 20 *)
  w 0x92404c44;         (* arm_AND X4 X2 (rvalue (word 1048575)) *)
  w 0xb2575884;         (* arm_ORR X4 X4 (rvalue (word 18446741874686296064)) *)
  w 0x92404c65;         (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  w 0xb24204a5;         (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9144008c;         (* arm_ADD X12 X4 (rvalue (word 1048576)) *)
  w 0x9355a58c;         (* arm_SBFM X12 X12 21 41 *)
  w 0xd2a0020f;         (* arm_MOVZ X15 (word 16) 16 *)
  w 0x8b0f55ef;         (* arm_ADD X15 X15 (Shiftedreg X15 LSL 21) *)
  w 0x8b0f008d;         (* arm_ADD X13 X4 X15 *)
  w 0x936afdad;         (* arm_ASR X13 X13 42 *)
  w 0x914400ae;         (* arm_ADD X14 X5 (rvalue (word 1048576)) *)
  w 0x9355a5ce;         (* arm_SBFM X14 X14 21 41 *)
  w 0x8b0f00af;         (* arm_ADD X15 X5 X15 *)
  w 0x936afdef;         (* arm_ASR X15 X15 42 *)
  w 0x9b027d86;         (* arm_MUL X6 X12 X2 *)
  w 0x9b037da7;         (* arm_MUL X7 X13 X3 *)
  w 0x9b027dc2;         (* arm_MUL X2 X14 X2 *)
  w 0x9b037de3;         (* arm_MUL X3 X15 X3 *)
  w 0x8b0700c4;         (* arm_ADD X4 X6 X7 *)
  w 0x8b030045;         (* arm_ADD X5 X2 X3 *)
  w 0x9354fc82;         (* arm_ASR X2 X4 20 *)
  w 0x9354fca3;         (* arm_ASR X3 X5 20 *)
  w 0x92404c44;         (* arm_AND X4 X2 (rvalue (word 1048575)) *)
  w 0xb2575884;         (* arm_ORR X4 X4 (rvalue (word 18446741874686296064)) *)
  w 0x92404c65;         (* arm_AND X5 X3 (rvalue (word 1048575)) *)
  w 0xb24204a5;         (* arm_ORR X5 X5 (rvalue (word 13835058055282163712)) *)
  w 0xf24000bf;         (* arm_TST X5 (rvalue (word 1)) *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9b087d82;         (* arm_MUL X2 X12 X8 *)
  w 0x9b097d83;         (* arm_MUL X3 X12 X9 *)
  w 0x9b087dc6;         (* arm_MUL X6 X14 X8 *)
  w 0x9b097dc7;         (* arm_MUL X7 X14 X9 *)
  w 0x9b0a09a8;         (* arm_MADD X8 X13 X10 X2 *)
  w 0x9b0b0da9;         (* arm_MADD X9 X13 X11 X3 *)
  w 0x9b0a19f0;         (* arm_MADD X16 X15 X10 X6 *)
  w 0x9b0b1df1;         (* arm_MADD X17 X15 X11 X7 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0xf27f00bf;         (* arm_TST X5 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9a9f1086;         (* arm_CSEL X6 X4 XZR Condition_NE *)
  w 0xfa5f1028;         (* arm_CCMP X1 XZR (word 8) Condition_NE *)
  w 0xda81b421;         (* arm_CNEG X1 X1 Condition_GE *)
  w 0xda86b4c6;         (* arm_CNEG X6 X6 Condition_GE *)
  w 0x9a84a0a4;         (* arm_CSEL X4 X5 X4 Condition_GE *)
  w 0x8b0600a5;         (* arm_ADD X5 X5 X6 *)
  w 0x91000821;         (* arm_ADD X1 X1 (rvalue (word 2)) *)
  w 0x9341fca5;         (* arm_ASR X5 X5 1 *)
  w 0x9144008c;         (* arm_ADD X12 X4 (rvalue (word 1048576)) *)
  w 0x9356a98c;         (* arm_SBFM X12 X12 22 42 *)
  w 0xd2a0020f;         (* arm_MOVZ X15 (word 16) 16 *)
  w 0x8b0f55ef;         (* arm_ADD X15 X15 (Shiftedreg X15 LSL 21) *)
  w 0x8b0f008d;         (* arm_ADD X13 X4 X15 *)
  w 0x936bfdad;         (* arm_ASR X13 X13 43 *)
  w 0x914400ae;         (* arm_ADD X14 X5 (rvalue (word 1048576)) *)
  w 0x9356a9ce;         (* arm_SBFM X14 X14 22 42 *)
  w 0x8b0f00af;         (* arm_ADD X15 X5 X15 *)
  w 0x936bfdef;         (* arm_ASR X15 X15 43 *)
  w 0x9b08fd82;         (* arm_MNEG X2 X12 X8 *)
  w 0x9b09fd83;         (* arm_MNEG X3 X12 X9 *)
  w 0x9b08fdc4;         (* arm_MNEG X4 X14 X8 *)
  w 0x9b09fdc5;         (* arm_MNEG X5 X14 X9 *)
  w 0x9b1089aa;         (* arm_MSUB X10 X13 X16 X2 *)
  w 0x9b118dab;         (* arm_MSUB X11 X13 X17 X3 *)
  w 0x9b1091ec;         (* arm_MSUB X12 X15 X16 X4 *)
  w 0x9b1195ed;         (* arm_MSUB X13 X15 X17 X5 *)
  w 0xaa0103f6;         (* arm_MOV X22 X1 *)
  w 0xf10006b5;         (* arm_SUBS X21 X21 (rvalue (word 1)) *)
  w 0x54ff7181;         (* arm_BNE (word 2092592) *)
  w 0xf94003e0;         (* arm_LDR X0 SP (Immediate_Offset (word 0)) *)
  w 0xf94027e1;         (* arm_LDR X1 SP (Immediate_Offset (word 72)) *)
  w 0x9b0a7c00;         (* arm_MUL X0 X0 X10 *)
  w 0x9b0b0021;         (* arm_MADD X1 X1 X11 X0 *)
  w 0x937ffc20;         (* arm_ASR X0 X1 63 *)
  w 0xeb1f015f;         (* arm_CMP X10 XZR *)
  w 0xda9f53ee;         (* arm_CSETM X14 Condition_MI *)
  w 0xda8a554a;         (* arm_CNEG X10 X10 Condition_MI *)
  w 0xca0001ce;         (* arm_EOR X14 X14 X0 *)
  w 0xeb1f017f;         (* arm_CMP X11 XZR *)
  w 0xda9f53ef;         (* arm_CSETM X15 Condition_MI *)
  w 0xda8b556b;         (* arm_CNEG X11 X11 Condition_MI *)
  w 0xca0001ef;         (* arm_EOR X15 X15 X0 *)
  w 0xeb1f019f;         (* arm_CMP X12 XZR *)
  w 0xda9f53f0;         (* arm_CSETM X16 Condition_MI *)
  w 0xda8c558c;         (* arm_CNEG X12 X12 Condition_MI *)
  w 0xca000210;         (* arm_EOR X16 X16 X0 *)
  w 0xeb1f01bf;         (* arm_CMP X13 XZR *)
  w 0xda9f53f1;         (* arm_CSETM X17 Condition_MI *)
  w 0xda8d55ad;         (* arm_CNEG X13 X13 Condition_MI *)
  w 0xca000231;         (* arm_EOR X17 X17 X0 *)
  w 0x8a0e0140;         (* arm_AND X0 X10 X14 *)
  w 0x8a0f0161;         (* arm_AND X1 X11 X15 *)
  w 0x8b010009;         (* arm_ADD X9 X0 X1 *)
  w 0xf9404be7;         (* arm_LDR X7 SP (Immediate_Offset (word 144)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000124;         (* arm_ADDS X4 X9 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf9406fe8;         (* arm_LDR X8 SP (Immediate_Offset (word 216)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf9004be4;         (* arm_STR X4 SP (Immediate_Offset (word 144)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xf9404fe7;         (* arm_LDR X7 SP (Immediate_Offset (word 152)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xf94073e8;         (* arm_LDR X8 SP (Immediate_Offset (word 224)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0xf9004fe2;         (* arm_STR X2 SP (Immediate_Offset (word 152)) *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xf94053e7;         (* arm_LDR X7 SP (Immediate_Offset (word 160)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xf94077e8;         (* arm_LDR X8 SP (Immediate_Offset (word 232)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0xf90053e6;         (* arm_STR X6 SP (Immediate_Offset (word 160)) *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0xf94057e7;         (* arm_LDR X7 SP (Immediate_Offset (word 168)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a0103e3;         (* arm_ADC X3 XZR X1 *)
  w 0xf9407be8;         (* arm_LDR X8 SP (Immediate_Offset (word 240)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0xf90057e5;         (* arm_STR X5 SP (Immediate_Offset (word 168)) *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xf9405be7;         (* arm_LDR X7 SP (Immediate_Offset (word 176)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0x9a0103e4;         (* arm_ADC X4 XZR X1 *)
  w 0xf9407fe8;         (* arm_LDR X8 SP (Immediate_Offset (word 248)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000063;         (* arm_ADDS X3 X3 X0 *)
  w 0xf9005be3;         (* arm_STR X3 SP (Immediate_Offset (word 176)) *)
  w 0x9a010084;         (* arm_ADC X4 X4 X1 *)
  w 0xf9405fe7;         (* arm_LDR X7 SP (Immediate_Offset (word 184)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0x9a0103e2;         (* arm_ADC X2 XZR X1 *)
  w 0xf94083e8;         (* arm_LDR X8 SP (Immediate_Offset (word 256)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000084;         (* arm_ADDS X4 X4 X0 *)
  w 0xf9005fe4;         (* arm_STR X4 SP (Immediate_Offset (word 184)) *)
  w 0x9a010042;         (* arm_ADC X2 X2 X1 *)
  w 0xf94063e7;         (* arm_LDR X7 SP (Immediate_Offset (word 192)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0x9a0103e6;         (* arm_ADC X6 XZR X1 *)
  w 0xf94087e8;         (* arm_LDR X8 SP (Immediate_Offset (word 264)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab000042;         (* arm_ADDS X2 X2 X0 *)
  w 0xf90063e2;         (* arm_STR X2 SP (Immediate_Offset (word 192)) *)
  w 0x9a0100c6;         (* arm_ADC X6 X6 X1 *)
  w 0xf94067e7;         (* arm_LDR X7 SP (Immediate_Offset (word 200)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0x9a0103e5;         (* arm_ADC X5 XZR X1 *)
  w 0xf9408be8;         (* arm_LDR X8 SP (Immediate_Offset (word 272)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000c6;         (* arm_ADDS X6 X6 X0 *)
  w 0xf90067e6;         (* arm_STR X6 SP (Immediate_Offset (word 200)) *)
  w 0x9a0100a5;         (* arm_ADC X5 X5 X1 *)
  w 0xf9406be7;         (* arm_LDR X7 SP (Immediate_Offset (word 208)) *)
  w 0xca0e00e1;         (* arm_EOR X1 X7 X14 *)
  w 0x8a0a01c3;         (* arm_AND X3 X14 X10 *)
  w 0xcb0303e3;         (* arm_NEG X3 X3 *)
  w 0x9b0a7c20;         (* arm_MUL X0 X1 X10 *)
  w 0x9bca7c21;         (* arm_UMULH X1 X1 X10 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0xf9408fe8;         (* arm_LDR X8 SP (Immediate_Offset (word 280)) *)
  w 0xca0f0101;         (* arm_EOR X1 X8 X15 *)
  w 0x8a0b01e0;         (* arm_AND X0 X15 X11 *)
  w 0xcb000063;         (* arm_SUB X3 X3 X0 *)
  w 0x9b0b7c20;         (* arm_MUL X0 X1 X11 *)
  w 0x9bcb7c21;         (* arm_UMULH X1 X1 X11 *)
  w 0xab0000a5;         (* arm_ADDS X5 X5 X0 *)
  w 0x9a010063;         (* arm_ADC X3 X3 X1 *)
  w 0x93c52466;         (* arm_EXTR X6 X3 X5 9 *)
  w 0xa9492fea;         (* arm_LDP X10 X11 SP (Immediate_Offset (iword (&144))) *)
  w 0x8b83fcc6;         (* arm_ADD X6 X6 (Shiftedreg X3 ASR 63) *)
  w 0xcb0624a5;         (* arm_SUB X5 X5 (Shiftedreg X6 LSL 9) *)
  w 0xab06014a;         (* arm_ADDS X10 X10 X6 *)
  w 0x937ffcc6;         (* arm_ASR X6 X6 63 *)
  w 0xba06016b;         (* arm_ADCS X11 X11 X6 *)
  w 0xa94a37ec;         (* arm_LDP X12 X13 SP (Immediate_Offset (iword (&160))) *)
  w 0xba06018c;         (* arm_ADCS X12 X12 X6 *)
  w 0xba0601ad;         (* arm_ADCS X13 X13 X6 *)
  w 0xa94b3fee;         (* arm_LDP X14 X15 SP (Immediate_Offset (iword (&176))) *)
  w 0xba0601ce;         (* arm_ADCS X14 X14 X6 *)
  w 0xba0601ef;         (* arm_ADCS X15 X15 X6 *)
  w 0xa94c47f0;         (* arm_LDP X16 X17 SP (Immediate_Offset (iword (&192))) *)
  w 0xba060210;         (* arm_ADCS X16 X16 X6 *)
  w 0xba060231;         (* arm_ADCS X17 X17 X6 *)
  w 0x9a0600b3;         (* arm_ADC X19 X5 X6 *)
  w 0xb1000540;         (* arm_ADDS X0 X10 (rvalue (word 1)) *)
  w 0xba1f0161;         (* arm_ADCS X1 X11 XZR *)
  w 0xba1f0182;         (* arm_ADCS X2 X12 XZR *)
  w 0xba1f01a3;         (* arm_ADCS X3 X13 XZR *)
  w 0xba1f01c4;         (* arm_ADCS X4 X14 XZR *)
  w 0xba1f01e5;         (* arm_ADCS X5 X15 XZR *)
  w 0xba1f0206;         (* arm_ADCS X6 X16 XZR *)
  w 0xba1f0227;         (* arm_ADCS X7 X17 XZR *)
  w 0xd2803fe8;         (* arm_MOV X8 (rvalue (word 511)) *)
  w 0xfa080268;         (* arm_SBCS X8 X19 X8 *)
  w 0x9a8a2000;         (* arm_CSEL X0 X0 X10 Condition_CS *)
  w 0x9a8b2021;         (* arm_CSEL X1 X1 X11 Condition_CS *)
  w 0x9a8c2042;         (* arm_CSEL X2 X2 X12 Condition_CS *)
  w 0x9a8d2063;         (* arm_CSEL X3 X3 X13 Condition_CS *)
  w 0x9a8e2084;         (* arm_CSEL X4 X4 X14 Condition_CS *)
  w 0x9a8f20a5;         (* arm_CSEL X5 X5 X15 Condition_CS *)
  w 0x9a9020c6;         (* arm_CSEL X6 X6 X16 Condition_CS *)
  w 0x9a9120e7;         (* arm_CSEL X7 X7 X17 Condition_CS *)
  w 0x9a932108;         (* arm_CSEL X8 X8 X19 Condition_CS *)
  w 0xa9000680;         (* arm_STP X0 X1 X20 (Immediate_Offset (iword (&0))) *)
  w 0xa9010e82;         (* arm_STP X2 X3 X20 (Immediate_Offset (iword (&16))) *)
  w 0xa9021684;         (* arm_STP X4 X5 X20 (Immediate_Offset (iword (&32))) *)
  w 0xa9031e86;         (* arm_STP X6 X7 X20 (Immediate_Offset (iword (&48))) *)
  w 0xf9002288;         (* arm_STR X8 X20 (Immediate_Offset (word 64)) *)
  w 0x910483ff;         (* arm_ADD SP SP (rvalue (word 288)) *)
  w 0xa8c15bf5;         (* arm_LDP X21 X22 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xa8c153f3;         (* arm_LDP X19 X20 SP (Postimmediate_Offset (iword (&16))) *)
  w 0xd65f03c0          (* arm_RET X30 *)
]);;

let p521_jscalarmuldouble_VARIABLE_TIME_table_data =
  last p521_jscalarmuldouble_VARIABLE_TIME_const_data_list;;

let P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC =
  ARM_MK_EXEC_RULE p521_jscalarmuldouble_VARIABLE_TIME_mc;;

(* ------------------------------------------------------------------------- *)
(* Small lemmas for the main body.                                           *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_MOD_N521_BOUND = prove
 (`!n. n MOD n_521 < 2 EXP 521`,
  GEN_TAC THEN MATCH_MP_TAC LT_TRANS THEN EXISTS_TAC `n_521` THEN
  REWRITE_TAC[MOD_LT_EQ] THEN REWRITE_TAC[n_521] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The zero test of the z coordinate of the input point by an orr tree. *)

let P521_DMUL_ORTREE9_EQ_0 = prove
 (`!a b c d e f g h i:int64.
     val(word_or (word_or (word_or (word_or a b) (word_or c d))
                          (word_or (word_or e f) (word_or g h))) i) = 0 <=>
     bignum_of_wordlist [a;b;c;d;e;f;g;h;i] = 0`,
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0; BIGNUM_OF_WORDLIST_EQ_0; ALL] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Simulation of the calls of the local copies of the library functions,     *)
(* each by its SUBROUTINE theorem at its offset in the code (for the mixed   *)
(* addition the strong form P521_JMIXADD_STRONG_SUBROUTINE_LEMMA).           *)
(* ------------------------------------------------------------------------- *)

let dmul_mc' =
  SPECL [`pc:num`; `tables:num`] p521_jscalarmuldouble_VARIABLE_TIME_mc;;

let dmul_triple_of r =
  subst [r,`r:int64`]
   `read(memory :> bytes(r,8 * 9)) s,
    read(memory :> bytes(word_add r (word 72),8 * 9)) s,
    read(memory :> bytes(word_add r (word 144),8 * 9)) s`;;

let dmul_pair_of r =
  subst [r,`r:int64`]
   `read(memory :> bytes(r,8 * 9)) s,
    read(memory :> bytes(word_add r (word 72),8 * 9)) s`;;

let dmul_flat th =
  CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
   (REWRITE_RULE[bignum_triple_from_memory; bignum_pair_from_memory] th);;

let LOCAL_MOD_N521_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (dmul_mc',P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC,
    0x920,bignum_mod_n521_9_mc,BIGNUM_MOD_N521_9_SUBROUTINE_CORRECT)
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 9)) s`;
   `pc + 0x920`; `read X30 s`];;

let LOCAL_JDOUBLE_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (dmul_mc',P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC,
    0xa38,p521_jdouble_mc,dmul_flat P521_JDOUBLE_SUBROUTINE_CORRECT)
  [`read X0 s`; `read X1 s`; dmul_triple_of `read X1 s`;
   `pc + 0xa38`; `read SP s`; `read X30 s`];;

let LOCAL_JADD_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (dmul_mc',P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC,
    0x2464,p521_jadd_mc,dmul_flat P521_JADD_SUBROUTINE_CORRECT)
  [`read X0 s`; `read X1 s`; dmul_triple_of `read X1 s`;
   `read X2 s`; dmul_triple_of `read X2 s`;
   `pc + 0x2464`; `read SP s`; `read X30 s`];;

let LOCAL_JMIXADD_STRONG_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (dmul_mc',P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC,
    0x3bc0,p521_jmixadd_mc,dmul_flat P521_JMIXADD_STRONG_SUBROUTINE_LEMMA)
  [`read X0 s`; `read X1 s`; dmul_triple_of `read X1 s`;
   `read X2 s`; dmul_pair_of `read X2 s`;
   `pc + 0x3bc0`; `read SP s`; `read X30 s`];;

let LOCAL_MUL_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (dmul_mc',P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC,
    0x4f28,bignum_mul_p521_mc,BIGNUM_MUL_P521_SUBROUTINE_CORRECT)
  [`read X0 s`; `read X1 s`; `read X2 s`;
   `read(memory :> bytes(read X1 s,8 * 9)) s`;
   `read(memory :> bytes(read X2 s,8 * 9)) s`;
   `pc + 0x4f28`; `read SP s`; `read X30 s`];;

let LOCAL_INV_P521_TAC =
  ARM_SUBROUTINE_SIM_TAC
   (dmul_mc',P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC,
    0x59b4,bignum_inv_p521_mc,BIGNUM_INV_P521_SUBROUTINE_CORRECT)
  [`read X0 s`; `read X1 s`;
   `read(memory :> bytes(read X1 s,8 * 9)) s`;
   `pc + 0x59b4`; `read SP s`; `read X30 s`];;

(* Simulation of a call of a local subroutine (recoding, checked addition)
   or of a segment proved separately, by its theorem th stated on the whole
   code (PC = word(pc + offset)), instantiated with ilist (in which s stands
   for the state before the call), as in the ARM P-384 proofs. *)

let P521_DMUL_LOCAL_SIM_TAC (execth,subth) ilist0 n =
  let sname' = "s"^string_of_int n in
  let ilist = map (vsubst[mk_var("s"^string_of_int(n-1),`:armstate`),
                          `s:armstate`]) ilist0 in
  MP_TAC(SPECL ilist subth) THEN
  ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                  MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                  MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                  MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
  REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
  TRY(ANTS_TAC THENL
   [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
    (NONOVERLAPPING_TAC ORELSE
     DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
     DISJ2_TAC THEN NONOVERLAPPING_TAC);
    ALL_TAC]) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
  ASM_REWRITE_TAC[] THEN
  ARM_BIGSTEP_TAC execth sname' THEN
  RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV));;

(* ------------------------------------------------------------------------- *)
(* The local wNAF recoding subroutine (as in the ARM P-384 codes, for 522    *)
(* digits of a 9-word scalar). Its functional correctness and memory safety  *)
(* are proved together, since the memory safety of the table lookups in the  *)
(* main loop depends on the digits; the plain correctness form follows.      *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_WORD_JSHL_1 = prove
 (`!n. n < 64 ==> word_jshl (word 1:int64) (word n) = word(2 EXP n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_jshl; VAL_WORD; DIMINDEX_64] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `n < 64 ==> n < 2 EXP 64`] THEN
  REWRITE_TAC[word_shl; VAL_WORD_1; MULT_CLAUSES]);;

let P521_DMUL_RECODE_BIT = prove
 (`!k j. j < 2 EXP 64
         ==> word_and (word_jushr (word (bigdigit k (j DIV 64)):int64)
                                  (word j))
                      (word 1) =
             word(bitval(ODD(k DIV 2 EXP j)))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[word_jushr; WORD_AND_1; BIT_WORD_USHR; BIT_WORD;
              DIMINDEX_64] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  REWRITE_TAC[ADD_CLAUSES; MOD_LT_EQ; ARITH_EQ; P521_DMUL_ODD_BIGDIGIT] THEN
  REWRITE_TAC[WORD_BITVAL]);;

let P521_DMUL_RECODE_WIN = prove
 (`!w k i.
        2 <= w /\ w <= 8 /\ i < 522
        ==> word_add
             (if ~(val (word_and (word (p521_wnaf_win w k i)) (word 1):int64)
                   = 0)
              then word_and (word (p521_wnaf_win w k i)) (word (2 EXP (w - 1)))
              else word_ushr (word (p521_wnaf_win w k i)) 1)
             (word_and
               (word_sub (word 0)
                 (word_and (word_jushr (word (bigdigit k ((i + w) DIV 64)))
                                       (word (i + w)))
                           (word 1)))
               (word (2 EXP (w - 1)))) =
            word (p521_wnaf_win w k (i + 1)):int64`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[P521_DMUL_RECODE_BIT;
               ARITH_RULE `i < 522 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
  REWRITE_TAC[WORD_SUB_LZERO; WORD_AND_MASK; P521_DMUL_VAL_WORD_AND_1] THEN
  REWRITE_TAC[GSYM ADD1; p521_wnaf_win; GSYM BITVAL_ODD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P521_WNAF_WIN_BOUND) THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P521_WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `ODD(p521_wnaf_win w k i)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THENL
   [ASM_SIMP_TAC[P521_DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
                 ARITH_RULE `w <= 8 ==> w <= 64`];
    SUBGOAL_THEN `p521_wnaf_win w k i < 2 EXP 64` ASSUME_TAC THENL
     [TRANS_TAC LET_TRANS `2 EXP w` THEN ASM_REWRITE_TAC[LT_EXP] THEN
      ASM_ARITH_TAC;
      ASM_SIMP_TAC[P521_DMUL_WORD_USHR_WORD_SMALL; EXP_1]]] THEN
  ASM_CASES_TAC `ODD(k DIV 2 EXP (i + w))` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; MULT_CLAUSES; ADD_CLAUSES; WORD_ADD_0] THEN
  REWRITE_TAC[WORD_ADD]);;

let P521_DMUL_RECODE_DIGIT = prove
 (`!w k i.
        2 <= w /\ w <= 8
        ==> (if ~(val (word_and (word (p521_wnaf_win w k i)) (word 1):int64)
                  = 0)
             then word_sub (word (p521_wnaf_win w k i))
                   (word_shl (word_and (word (p521_wnaf_win w k i))
                                       (word (2 EXP (w - 1)))) 1)
             else word 0) = iword(p521_wnaf_digit w k i):int64`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[P521_DMUL_VAL_WORD_AND_1; p521_wnaf_digit] THEN
  ASM_CASES_TAC `ODD(p521_wnaf_win w k i)` THEN
  ASM_REWRITE_TAC[GSYM WORD_IWORD] THEN
  MP_TAC(SPECL [`w:num`; `k:num`; `i:num`] P521_WNAF_WIN_ODD_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[P521_DMUL_WORD_AND_POW2_WIN; ARITH_RULE `2 <= w ==> 1 <= w`;
               ARITH_RULE `w <= 8 ==> w <= 64`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `2 EXP (w - 1) < 2 EXP 64` ASSUME_TAC THENL
     [REWRITE_TAC[LT_EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[P521_DMUL_WORD_SHL_WORD_SMALL] THEN
    REWRITE_TAC[GSYM EXP_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `2 <= w ==> 1 + (w - 1) = w`] THEN
    REWRITE_TAC[INT_OF_NUM_POW; IWORD_INT_SUB; GSYM WORD_IWORD];
    REWRITE_TAC[WORD_SHL_0; WORD_SUB_0; GSYM WORD_IWORD]]);;

let P521_DMUL_LOCAL_RECODE_MEMSAFE = prove
 (`!out sc w k pc tables returnaddress e.
        2 <= w /\ w <= 8 /\
        nonoverlapping (out,522) (word pc,0x6f60) /\
        nonoverlapping (out,522) (sc,72)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p521_jscalarmuldouble_VARIABLE_TIME_mc pc tables) /\
                  read PC s = word(pc + 0x6a4) /\
                  read X30 s = returnaddress /\
                  read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
                  bignum_from_memory (sc,9) s = k /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,522)) s =
                  p521_wnaf_bytes w k 522 /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2 [sc,72; out,522] [out,522])
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,522)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ENSURES_WHILE_PUP_TAC `522` `pc + 0x6c4` `pc + 0x708`
   `\i s. (read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
           read X5 s = word(2 EXP (w - 1)) /\
           read X7 s = word(p521_wnaf_win w k i) /\ read X8 s = word i /\
           read X30 s = returnaddress /\
           read (memory :> bytes(sc,72)) s = k /\
           read (memory :> bytes(out,i)) s = p521_wnaf_bytes w k i /\
           (exists ea. read events s = APPEND ea e /\
                       memaccess_inbounds ea [sc,72; out,522] [out,522])) /\
          (read ZF s <=> i = 522)` THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `read (memory :> bytes64 sc) s0 = word(bigdigit k 0)`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[ARITH_RULE `72 = 8 * 9`; GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WORD_ADD_0; WORD_VAL];
      ALL_TAC] THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC (1--8) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    P521_DMUL_MEMSAFE_CONJ_TAC THEN
    ASM_SIMP_TAC[P521_DMUL_WORD_JSHL_1;
                 ARITH_RULE `w <= 8 ==> w < 64 /\ w - 1 < 64`;
                 P521_DMUL_WORD_SUB_LE; ARITH_RULE `2 <= w ==> 1 <= w`; LE_1;
                 EXP_EQ_0; ARITH_EQ; WORD_AND_MASK_WORD; p521_wnaf_win;
                 VAL_WORD_BIGDIGIT] THEN
    REWRITE_TAC[p521_wnaf_bytes; bigdigit; MULT_CLAUSES; EXP; DIV_1] THEN
    ASM_SIMP_TAC[MOD_MOD_EXP_MIN; ARITH_RULE `w <= 8 ==> MIN 64 w = w`];

    (*** Loop body ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[P521_DMUL_READ_MEMORY_BYTES_STEP] THEN
    ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC (1--9) THEN
    SUBGOAL_THEN `read X13 s9:int64 = word((i + w) DIV 64)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD] THEN
      ASM_SIMP_TAC[P521_DMUL_WORD_USHR_WORD_SMALL;
                   ARITH_RULE `i < 522 /\ w <= 8 ==> i + w < 2 EXP 64`] THEN
      CONV_TAC NUM_REDUCE_CONV;
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read X13 s9 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word((i + w) DIV 64):int64) = (i + w) DIV 64`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 522` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(i + w) DIV 64 < 9` ASSUME_TAC THENL
     [UNDISCH_TAC `i < 522` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `read (memory :> bytes64
             (word_add sc (word(8 * ((i + w) DIV 64))))) s9 =
      word(bigdigit k ((i + w) DIV 64))`
    ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN
      REWRITE_TAC[ARITH_RULE `72 = 8 * 9`;
                  GSYM BIGNUM_FROM_MEMORY_BYTES] THEN
      REWRITE_TAC[BIGDIGIT_BIGNUM_FROM_MEMORY] THEN
      ASM_SIMP_TAC[ARITH_RULE
       `i < 522 /\ w <= 8 ==> (i + w) DIV 64 < 9`] THEN
      REWRITE_TAC[WORD_VAL];
      ALL_TAC] THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC (10--10) THEN
    SUBGOAL_THEN `read X12 s10:int64 = word(i + w)` MP_TAC THENL
     [ASM_REWRITE_TAC[GSYM WORD_ADD];
      FIRST_X_ASSUM(K ALL_TAC o check
       (can (term_match [] `read X12 s10 = a`) o concl)) THEN
      DISCH_TAC] THEN
    SUBGOAL_THEN `val(word(i + w):int64) = i + w` ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
      UNDISCH_TAC `i < 522` THEN UNDISCH_TAC `w <= 8` THEN ARITH_TAC;
      ALL_TAC] THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC (11--17) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P521_DMUL_MEMSAFE_CONJ_TAC THEN
    ASM_SIMP_TAC[P521_DMUL_RECODE_WIN; P521_DMUL_RECODE_DIGIT;
                 P521_DMUL_ZF_522] THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM ADD1; p521_wnaf_bytes] THEN
    REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
                MOD_MOD_EXP_MIN] THEN
    CONV_TAC NUM_REDUCE_CONV;

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LT_IMP_NE] THEN
    ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P521_DMUL_MEMSAFE_CONJ_TAC;

    (*** Exit ***)

    REWRITE_TAC[] THEN
    ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC (1--2) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P521_DMUL_MEMSAFE_CONJ_TAC]);;

let P521_DMUL_LOCAL_RECODE_CORRECT = prove
 (`!out sc w k pc tables returnaddress.
        2 <= w /\ w <= 8 /\
        nonoverlapping (out,522) (word pc,0x6f60) /\
        nonoverlapping (out,522) (sc,72)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p521_jscalarmuldouble_VARIABLE_TIME_mc pc tables) /\
                  read PC s = word(pc + 0x6a4) /\
                  read X30 s = returnaddress /\
                  read X0 s = out /\ read X1 s = sc /\ read X2 s = word w /\
                  bignum_from_memory (sc,9) s = k)
             (\s. read PC s = returnaddress /\
                  read (memory :> bytes(out,522)) s =
                  p521_wnaf_bytes w k 522)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bytes(out,522)])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s:armstate` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`out:int64`; `sc:int64`; `w:num`; `k:num`; `pc:num`;
                `tables:num`; `returnaddress:int64`; `read events s`]
         P521_DMUL_LOCAL_RECODE_MEMSAFE) THEN
  ASM_REWRITE_TAC[ensures] THEN DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] EVENTUALLY_MONO) THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The local checked mixed addition subroutine at pc + 0x710: acc := acc +   *)
(* (+/-)E for the affine table entry E selected by the odd digit d, doubling *)
(* instead when the points coincide. The accumulator is at the SP of the     *)
(* call, stackpointer + 816; the stack region is (stackpointer,1536).        *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_ADDCHK_SIGN = prove
 (`!neg idx.
        idx < 32
        ==> (ival(word_sub (if neg then word_neg (word (2 * idx + 1))
                            else word (2 * idx + 1)) (word 0):int64) < &0 <=>
             neg)`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  BOOL_CASES_TAC `neg:bool` THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let P521_DMUL_ADDCHK_ABS = prove
 (`!neg idx.
        idx < 32
        ==> (if ~(ival(word_sub (if neg then word_neg (word (2 * idx + 1))
                                 else word (2 * idx + 1)) (word 0):int64) < &0)
             then (if neg then word_neg (word (2 * idx + 1))
                   else word (2 * idx + 1))
             else word_neg (if neg then word_neg (word (2 * idx + 1))
                            else word (2 * idx + 1))) =
            word(2 * idx + 1):int64`,
  SIMP_TAC[P521_DMUL_ADDCHK_SIGN] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  BOOL_CASES_TAC `neg:bool` THEN REWRITE_TAC[WORD_NEG_NEG]);;

(* The entry offset 144 * (|d| >> 1) as computed by lsr #1; add x2,x2,x2,  *)
(* lsl #3; add x0,x0,x2,lsl #4.                                             *)

let P521_DMUL_ADDCHK_OFFSET = prove
 (`!idx. idx < 32
         ==> word_shl (word_add (word_ushr (word(2 * idx + 1)) 1)
                         (word_shl (word_ushr (word (2 * idx + 1)) 1) 3))
                      4:int64 =
             word(144 * idx)`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV);;

(* The negation mask asr x4,x1,#63 and its top-word part and x4,x4,#0x1ff. *)

let P521_DMUL_ADDCHK_MASK = prove
 (`!neg idx.
        idx < 32
        ==> word_ishr (if neg then word_neg (word (2 * idx + 1))
                       else word (2 * idx + 1):int64) 63 =
            (if neg then word 18446744073709551615 else word 0)`,
  GEN_TAC THEN CONV_TAC EXPAND_CASES_CONV THEN
  BOOL_CASES_TAC `neg:bool` THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC WORD_REDUCE_CONV);;

let P521_DMUL_ADDCHK_MASK_TOP = prove
 (`!neg. word_and (if neg then word 18446744073709551615 else word 0)
                  (word 511):int64 =
         (if neg then word 511 else word 0)`,
  GEN_TAC THEN BOOL_CASES_TAC `neg:bool` THEN CONV_TAC WORD_REDUCE_CONV);;

let P521_DMUL_XOR_ONES = prove
 (`!x:int64. word_xor x (word 18446744073709551615) = word_not x`,
  CONV_TAC WORD_BLAST);;

(* The negation p_521 - y of a reduced y by complementing its 521 bits: NOT
   on the low 8 words and XOR 0x1FF on the top word. *)

let P521_DMUL_NEG9 = prove
 (`!y0 y1 y2 y3 y4 y5 y6 y7 y8:int64.
     bignum_of_wordlist [y0;y1;y2;y3;y4;y5;y6;y7;y8] <= p_521
     ==> bignum_of_wordlist
          [word_not y0; word_not y1; word_not y2; word_not y3; word_not y4;
           word_not y5; word_not y6; word_not y7; word_xor y8 (word 511)] =
         p_521 - bignum_of_wordlist [y0;y1;y2;y3;y4;y5;y6;y7;y8]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(ARITH_RULE `n + m:num = p ==> m = p - n`) THEN
  SUBGOAL_THEN `val(y8:int64) < 2 EXP 9` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE
     `n <= p ==> n DIV 2 EXP 512 <= p DIV 2 EXP 512`)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BIGNUM_OF_WORDLIST_DIV_CONV) THEN
    REWRITE_TAC[p_521] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `word_and (y8:int64) (word 511) = y8` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    REWRITE_TAC[ARITH_RULE `511 = 2 EXP 9 - 1`; VAL_WORD_AND_MASK_WORD] THEN
    ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
  ASM_REWRITE_TAC[REAL_VAL_WORD_XOR; REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
  CONV_TAC WORD_REDUCE_CONV THEN REWRITE_TAC[p_521] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC);;

(* The equality test of the two reduced y values by an XOR/OR tree. *)

let P521_DMUL_XORTREE9_EQ_0 = prove
 (`!a0 a1 a2 a3 a4 a5 a6 a7 a8 b0 b1 b2 b3 b4 b5 b6 b7 b8:int64.
    val(word_or (word_or (word_or (word_or
         (word_or (word_xor a0 b0) (word_xor a1 b1))
         (word_or (word_xor a2 b2) (word_xor a3 b3)))
         (word_or (word_xor a4 b4) (word_xor a5 b5)))
         (word_or (word_xor a6 b6) (word_xor a7 b7)))
         (word_xor a8 b8)) = 0 <=>
    bignum_of_wordlist [a0;a1;a2;a3;a4;a5;a6;a7;a8] =
    bignum_of_wordlist [b0;b1;b2;b3;b4;b5;b6;b7;b8]`,
  REWRITE_TAC[VAL_EQ_0; WORD_OR_EQ_0; WORD_XOR_EQ_0;
              BIGNUM_OF_WORDLIST_EQ] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the proof of the checked addition: reads of 9-word values     *)
(* from the stack frame, their digitized words, and the branches on the      *)
(* tests of them.                                                            *)
(* ------------------------------------------------------------------------- *)

let p521_dm_rd off s =
  vsubst [mk_small_numeral off,`off:num`; mk_var(s,`:armstate`),`s:armstate`]
   `read (memory :> bytes(word_add stackpointer (word off),8 * 9)) s`;;

let p521_dm_wl v =
  mk_list(map (fun i -> mk_var(v^"_"^string_of_int i,`:int64`)) (0--8),
          `:int64`);;

let p521_dm_bwl v = mk_comb(`bignum_of_wordlist`,p521_dm_wl v);;

let P521_DMUL_PC_REWRITE_TAC n ths =
  let pat = vsubst [mk_var("s"^string_of_int n,`:armstate`),`s:armstate`]
    `read PC s = a` in
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE ths o
    check (can (term_match [] pat) o concl));;

let P521_DMUL_BRANCH_TAC n (tac1:tactic) (tac2:tactic) =
  let pat = vsubst [mk_var("s"^string_of_int n,`:armstate`),`s:armstate`]
    `read PC s = a` in
  FIRST_ASSUM(fun th ->
    let tm = concl th in
    if can (term_match [] pat) tm && is_cond (rand tm) then
      let c,_ = dest_cond(rand tm) in
      ASM_CASES_TAC c THENL
       [P521_DMUL_PC_REWRITE_TAC n [ASSUME c] THEN tac1;
        P521_DMUL_PC_REWRITE_TAC n [ASSUME (mk_neg c)] THEN tac2]
    else NO_TAC);;

(* Reestablish a whole 9-word read as the bignum of its digitized words.    *)

let P521_DMUL_REREAD_TAC off s v =
  SUBGOAL_THEN (mk_eq(p521_dm_rd off s,p521_dm_bwl v)) ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

let P521_DMUL_LOCAL_ADDCHK_CORRECT = prove
 (`!tab d idx tx ty x y z pc tables stackpointer returnaddress.
        aligned 16 stackpointer /\ idx < 32 /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
        nonoverlapping (stackpointer,1536) (word pc,0x6f60) /\
        nonoverlapping (stackpointer,1536)
                       (word_add tab (word(144 * idx)),144)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p521_jscalarmuldouble_VARIABLE_TIME_mc pc tables) /\
                  read PC s = word(pc + 0x710) /\
                  read SP s = word_add stackpointer (word 816) /\
                  read X30 s = returnaddress /\
                  read X0 s = tab /\ read X1 s = iword d /\
                  bignum_from_memory (word_add tab (word(144 * idx)),9) s =
                  tx /\
                  bignum_from_memory
                    (word_add tab (word(144 * idx + 72)),9) s = ty /\
                  bignum_triple_from_memory
                    (word_add stackpointer (word 816),9) s = (x,y,z))
             (\s. read PC s = returnaddress /\
                  !Q E. Q IN group_carrier p521_group /\
                        represents_p521 Q (x,y,z) /\
                        E IN group_carrier p521_group /\
                        represents2_p521 E (tx,ty)
                        ==> represents_p521
                              (group_mul p521_group Q
                                (if d < &0 then group_inv p521_group E
                                 else E))
                              (bignum_triple_from_memory
                                (word_add stackpointer (word 816),9) s))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
              MAYCHANGE [memory :> bytes(stackpointer,1536)])`,
  let exec = P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC in
  let rep = p521_dmul_plain_representation in
  let prelude = rep.p521_dmr_addchk_prelude_tac
  and eqtac = rep.p521_dmr_addchk_eq_tac
  and mulres = rep.p521_dmr_mul_step_tac in
  let rd = p521_dm_rd and bwl = p521_dm_bwl in
  let az0 = mk_eq(bwl "az",`0`)
  and vvy = mk_eq(bwl "vv",`y:num`) in

  (*** Initial normalization, SP preservation ***)

  REWRITE_TAC[NONOVERLAPPING_CLAUSES; bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP P521_DMUL_IWORD_SIGNED_ODD) THEN
  SPEC_TAC(`(d:int) < &0`,`neg:bool`) THEN GEN_TAC THEN
  REWRITE_TAC[WORD_RULE
   `word_add tab (word(144 * idx + 72)):int64 =
    word_add (word_add tab (word(144 * idx))) (word 72)`] THEN
  ABBREV_TAC `ent = word_add tab (word(144 * idx)):int64` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN

  (*** Push, pointer computation, copy of x, conditional negation of y ***)

  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "tx_" `read (memory :> bytes (ent,8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "ty_"
   `read (memory :> bytes (word_add ent (word 72),8 * 9)) s0` THEN
  ARM_STEPS_TAC exec (1--6) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[P521_DMUL_ADDCHK_ABS; P521_DMUL_ADDCHK_OFFSET;
              ASSUME `idx < 32`] o
    check (can (term_match [] `read X0 s6 = a`) o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `word_add tab (word (144 * idx)) = ent:int64`]) THEN
  ARM_STEPS_TAC exec (7--18) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[P521_DMUL_ADDCHK_MASK; ASSUME `idx < 32`] o
    check (can (term_match [] `read X4 s18 = a`) o concl)) THEN
  ARM_STEPS_TAC exec (19--36) THEN
  FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[P521_DMUL_ADDCHK_MASK_TOP] o
    check (can (term_match [] `read X4 s36 = a`) o concl)) THEN
  ARM_STEPS_TAC exec (37--42) THEN
  ABBREV_TAC `tyy = bignum_of_wordlist
   [if neg then word_not ty_0 else ty_0; if neg then word_not ty_1 else ty_1;
    if neg then word_not ty_2 else ty_2; if neg then word_not ty_3 else ty_3;
    if neg then word_not ty_4 else ty_4; if neg then word_not ty_5 else ty_5;
    if neg then word_not ty_6 else ty_6; if neg then word_not ty_7 else ty_7;
    if neg then word_xor ty_8 (word 511) else ty_8]` THEN
  SUBGOAL_THEN
   (mk_conj(mk_eq(rd 1248 "s42",`tx:num`),mk_eq(rd 1320 "s42",`tyy:num`)))
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "tyy" THEN
    BOOL_CASES_TAC `neg:bool` THEN
    REWRITE_TAC[WORD_XOR_0; P521_DMUL_XOR_ONES];
    ALL_TAC] THEN

  (*** The mixed addition and the test of its z coordinate ***)

  LOCAL_JMIXADD_STRONG_TAC 43 THEN
  BIGNUM_LDIGITIZE_TAC "ax_" (rd 1032 "s43") THEN
  BIGNUM_LDIGITIZE_TAC "ay_" (rd 1104 "s43") THEN
  BIGNUM_LDIGITIZE_TAC "az_" (rd 1176 "s43") THEN
  ARM_STEPS_TAC exec (44--57) THEN

  (*** Characterize the conditionally negated y coordinate ***)

  SUBGOAL_THEN `ty < p_521 ==> tyy = (if neg then p_521 - ty else ty)`
  ASSUME_TAC THENL
   [P521_DMUL_EXPAND_WL_TAC `tyy:num` THEN
    P521_DMUL_EXPAND_WL_TAC `ty:num` THEN
    DISCH_TAC THEN BOOL_CASES_TAC `neg:bool` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC P521_DMUL_NEG9 THEN ASM_SIMP_TAC[LT_IMP_LE];
    ALL_TAC] THEN

  (*** Case split on the z coordinate of the sum ***)

  P521_DMUL_PC_REWRITE_TAC 57 [P521_DMUL_ORTREE9_EQ_0] THEN
  ASM_CASES_TAC az0 THENL
   [P521_DMUL_PC_REWRITE_TAC 57 [ASSUME az0] THEN

    (*** Zero z: compute y' * z^3 and compare it with y ***)

    ARM_STEPS_TAC exec (58--61) THEN
    LOCAL_MUL_TAC 62 THEN BIGNUM_LDIGITIZE_TAC "zza_" (rd 1392 "s62") THEN
    mulres THEN
    ARM_STEPS_TAC exec (63--66) THEN
    P521_DMUL_REREAD_TAC 1392 "s66" "zza" THEN
    LOCAL_MUL_TAC 67 THEN BIGNUM_LDIGITIZE_TAC "zzb_" (rd 1464 "s67") THEN
    mulres THEN
    ARM_STEPS_TAC exec (68--71) THEN
    P521_DMUL_REREAD_TAC 1464 "s71" "zzb" THEN
    LOCAL_MUL_TAC 72 THEN BIGNUM_LDIGITIZE_TAC "vv_" (rd 1392 "s72") THEN
    mulres THEN
    BIGNUM_LDIGITIZE_TAC "y_" (rd 888 "s72") THEN
    ARM_STEPS_TAC exec (73--102) THEN
    P521_DMUL_PC_REWRITE_TAC 102 [P521_DMUL_XORTREE9_EQ_0;
      ASSUME (mk_eq(bwl "y",`y:num`))] THEN
    ASM_CASES_TAC vvy THENL
     [P521_DMUL_PC_REWRITE_TAC 102 [ASSUME vvy] THEN

      (*** Equal: the points coincide so double the accumulator ***)

      ARM_STEPS_TAC exec (103--105) THEN
      SUBGOAL_THEN (mk_eq(rd 888 "s105",`y:num`)) ASSUME_TAC THENL
       [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      LOCAL_JDOUBLE_TAC 106 THEN
      BIGNUM_LDIGITIZE_TAC "dqx_" (rd 816 "s106") THEN
      BIGNUM_LDIGITIZE_TAC "dqy_" (rd 888 "s106") THEN
      BIGNUM_LDIGITIZE_TAC "dqz_" (rd 960 "s106") THEN
      ARM_STEPS_TAC exec (107--109) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      prelude THEN eqtac THEN
      SUBGOAL_THEN `Q = (if neg then group_inv p521_group E else E)`
       (SUBST1_TAC o SYM) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o
        check (fun th -> is_forall (concl th) &&
                         length(fst(strip_forall(concl th))) = 1)) THEN
      ASM_REWRITE_TAC[];

      P521_DMUL_PC_REWRITE_TAC 102 [ASSUME (mk_neg vvy)] THEN

      (*** Not equal: the points are negatives, copy the zero sum ***)

      ARM_STEPS_TAC exec (103--132) THEN
      ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
      prelude THEN eqtac THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o
        check (fun th -> is_imp(concl th) && is_neg(lhand(concl th)))) THEN
      ASM_REWRITE_TAC[]];

    P521_DMUL_PC_REWRITE_TAC 57 [ASSUME (mk_neg az0)] THEN

    (*** Nonzero z: the points were distinct, copy the sum ***)

    ARM_STEPS_TAC exec (58--87) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN prelude THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_imp o concl)) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Calls of the checked addition from the main loop.                         *)
(* ------------------------------------------------------------------------- *)

let LOCAL_ADDCHK_TAC dtm idxtm txtm tytm =
  let th =
    REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]
     (CONV_RULE(ONCE_DEPTH_CONV NUM_MULT_CONV)
       (REWRITE_RULE[bignum_triple_from_memory; PAIR_EQ]
         P521_DMUL_LOCAL_ADDCHK_CORRECT)) in
  P521_DMUL_LOCAL_SIM_TAC (P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC,th)
   [`read X0 s`; dtm; idxtm; txtm; tytm;
    `read(memory :> bytes(read SP s,8 * 9)) s`;
    `read(memory :> bytes(word_add (read SP s) (word 72),8 * 9)) s`;
    `read(memory :> bytes(word_add (read SP s) (word 144),8 * 9)) s`;
    `pc:num`; `tables:num`; `stackpointer:int64`; `read X30 s`];;

(* ------------------------------------------------------------------------- *)
(* The main loop, from pc + 0x5e4 to pc + 0x61c: in the iteration for        *)
(* i = 521, ..., 0 the accumulator is doubled and then the signed table      *)
(* entries for digit i of the two scalars are added by the checked addition: *)
(* the P digit (w = 5) with the table at atab, the G digit (w = 7) with the  *)
(* static table.                                                             *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_ABBREV_ACC_TAC n names =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  EVERY (map2 (fun nm off ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      vsubst [s,`s:armstate`; mk_small_numeral off,`off:num`]
       `read (memory :> bytes(word_add stackpointer (word off),8 * 9)) s`)))
   names [816;888;960]);;

(* Digit i of the scalar k (window w) is read from the digit array at        *)
(* stackpointer + off: add x0,sp,#..; ldrsb x1,[x0,x20]; cbz x1, from state  *)
(* n. Afterwards the PC of state n + 3 tests p521_wnaf_digit w k i = &0.     *)

let P521_DMUL_DIGIT_TAC off w k n =
  let s j = mk_var("s"^string_of_int j,`:armstate`) in
  let a = vsubst [mk_small_numeral off,`off:num`]
           `word_add stackpointer (word off):int64` in
  let bth = prove(vsubst [w,`w:num`; k,`k:num`]
                    `abs(p521_wnaf_digit w k i) < &128`,
                  MATCH_MP_TAC P521_DMUL_DIGIT_SMALL THEN
                  CONV_TAC NUM_REDUCE_CONV) in
  let pat = vsubst [s(n+2),`s:armstate`] `read X1 s = a` in
  ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC [n+1] THEN
  MP_TAC(SPECL [a; w; k; `522`; `i:num`; s(n+1)]
         P521_DMUL_READ_WNAF_BYTE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
  ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC [n+2] THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[MATCH_MP P521_DMUL_SX_ZX_IWORD bth] o
    check (can (term_match [] pat) o concl)) THEN
  ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC [n+3] THEN
  P521_DMUL_PC_REWRITE_TAC (n+3) [MATCH_MP P521_DMUL_IWORD_EQ_0 bth];;

let P521_DMUL_DIGIT_CASES_TAC w k idx n tac0 tac1 =
  let dz = mk_eq(list_mk_comb(`p521_wnaf_digit`,[w; k; `i:num`]),`&0:int`) in
  ASM_CASES_TAC dz THENL
   [P521_DMUL_PC_REWRITE_TAC n [ASSUME dz] THEN tac0;
    P521_DMUL_PC_REWRITE_TAC n [ASSUME(mk_neg dz)] THEN
    MP_TAC(SPECL [w; k; `i:num`] P521_DMUL_DIGIT_ODD_CASES) THEN
    ASM_REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN idx (CONJUNCTS_THEN ASSUME_TAC)) THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC [n+1;n+2] THEN
    tac1];;

let P521_DMUL_TABLE_ENTRY_TAC a len v idx bnd n =
  MP_TAC(SPECL [a; len; v; idx; mk_var("s"^string_of_int n,`:armstate`)]
         P521_DMUL_READ_TABLE_ENTRY) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [UNDISCH_TAC bnd THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONV_RULE(ONCE_DEPTH_CONV
    NORMALIZE_RELATIVE_ADDRESS_CONV));;

let P521_DMUL_LOOP_GHOST_TAC =
  GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV o ONCE_DEPTH_CONV)
   [bignum_triple_from_memory] THEN
  CONV_TAC(RATOR_CONV(LAND_CONV(ONCE_DEPTH_CONV NUM_MULT_CONV))) THEN
  CONV_TAC(RATOR_CONV(LAND_CONV
   (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) THEN
  GHOST_INTRO_TAC `atv:num`
   `read (memory :> bytes(word_add stackpointer (word 1536),1152))` THEN
  GHOST_INTRO_TAC `Xa:num`
   `bignum_from_memory (word_add stackpointer (word 816),9)` THEN
  GHOST_INTRO_TAC `Ya:num`
   `bignum_from_memory (word_add stackpointer (word 888),9)` THEN
  GHOST_INTRO_TAC `Za:num`
   `bignum_from_memory (word_add stackpointer (word 960),9)` THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0";;

let P521_DMUL_GPART_TAC n =
  P521_DMUL_DIGIT_TAC 3210 `7` `m:num` n THEN
  P521_DMUL_DIGIT_CASES_TAC `7` `m:num` `idx2:num` (n+3)
   (ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC [n+4] THEN
    P521_DMUL_LOOP_FINAL_TAC THEN P521_DMUL_BODY_MATH_TAC)
   (P521_DMUL_TABLE_ENTRY_TAC `word tables:int64` `4608` `gtv:num`
      `idx2:num` `idx2 < 32` (n+5) THEN
    LOCAL_ADDCHK_TAC `p521_wnaf_digit 7 m i` `idx2:num`
      `(gtv DIV 2 EXP (1152 * idx2)) MOD 2 EXP 576`
      `(gtv DIV 2 EXP (1152 * idx2 + 576)) MOD 2 EXP 576` (n+6) THEN
    P521_DMUL_ABBREV_ACC_TAC (n+6) ["X4a";"Y4a";"Z4a"] THEN
    P521_DMUL_FOLD_ADD_TAC P521_DMUL_PLAIN_INV_ADDG
     [ASSUME `idx2 < 32`;
      ASSUME `p521_wnaf_digit 7 m i = &(2 * idx2 + 1) \/
              p521_wnaf_digit 7 m i = --(&(2 * idx2 + 1))`;
      ASSUME `p521_dmul_plain_tabok G_521 32 gtv`] THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC [n+7] THEN
    P521_DMUL_LOOP_FINAL_TAC THEN P521_DMUL_BODY_MATH_TAC);;

let p521_dmul_loopinv = `\i s.
  (read SP s = word_add stackpointer (word 816) /\
   read X19 s = word tables /\
   read X20 s = word_sub (word i) (word 1) /\
   read (memory :> bytes(word tables,4608)) s = gtv /\
   read (memory :> bytes(word_add stackpointer (word 2688),522)) s =
     p521_wnaf_bytes 5 nq 522 /\
   read (memory :> bytes(word_add stackpointer (word 3210),522)) s =
     p521_wnaf_bytes 7 m 522 /\
   !Q. R Q
       ==> Q IN group_carrier p521_group /\
           p521_dmul_plain_tabok Q 8
            (read (memory :>
                   bytes(word_add stackpointer (word 1536),1152)) s) /\
           represents_p521
            (group_mul p521_group
               (group_zpow p521_group Q (p521_wnaf_top 5 nq i))
               (group_zpow p521_group G_521 (p521_wnaf_top 7 m i)))
            (bignum_triple_from_memory
               (word_add stackpointer (word 816),9) s)) /\
  (read CF s <=> ~(i = 0))`;;

let P521_DMUL_MAINLOOP_CORRECT = prove
 (`!(R:(int#int)option->bool) nq m gtv tables pc stackpointer.
     aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4848) (word pc,0x6f60) /\
     nonoverlapping (stackpointer,4848) (word tables,4608) /\
     nq < 2 EXP 521 /\ m < 2 EXP 521 /\ p521_dmul_plain_tabok G_521 32 gtv
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p521_jscalarmuldouble_VARIABLE_TIME_mc pc tables) /\
               read PC s = word(pc + 0x5e4) /\
               read SP s = word_add stackpointer (word 816) /\
               read X19 s = word tables /\
               read X20 s = word 521 /\
               read (memory :> bytes(word tables,4608)) s = gtv /\
               read (memory :> bytes(word_add stackpointer (word 2688),522))
                 s = p521_wnaf_bytes 5 nq 522 /\
               read (memory :> bytes(word_add stackpointer (word 3210),522))
                 s = p521_wnaf_bytes 7 m 522 /\
               read (memory :> bytes(word_add stackpointer (word 816),216)) s =
                 0 /\
               !Q. R Q
                   ==> Q IN group_carrier p521_group /\
                       p521_dmul_plain_tabok Q 8
                        (read (memory :> bytes
                           (word_add stackpointer (word 1536),1152)) s))
          (\s. read PC s = word(pc + 0x620) /\
               !Q. R Q
                   ==> represents_p521
                        (group_mul p521_group (group_pow p521_group Q nq)
                                              (group_pow p521_group G_521 m))
                        (bignum_triple_from_memory
                           (word_add stackpointer (word 816),9) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X20; X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,4848)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_PDOWN_TAC `522` `pc + 0x5e4` `pc + 0x61c`
    p521_dmul_loopinv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[P521_WNAF_TOP_522; GROUP_ZPOW_0] THEN
    CONJ_TAC THENL [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
    X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:(int#int)option`) THEN
    ASM_SIMP_TAC[GROUP_MUL_LID; GROUP_ID; P521_DMUL_PLAIN_REPRESENTS_ZERO];

    (*** Loop body: double, then the P digit, then the G digit ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_RULE
     `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
    VAL_INT64_TAC `i:num` THEN
    P521_DMUL_LOOP_GHOST_TAC THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC (1--3) THEN
    LOCAL_JDOUBLE_TAC 4 THEN
    P521_DMUL_ABBREV_ACC_TAC 4 ["X2a";"Y2a";"Z2a"] THEN
    P521_DMUL_FOLD_DOUBLE_TAC P521_DMUL_PLAIN_INV_DOUBLE THEN
    P521_DMUL_DIGIT_TAC 2688 `5` `nq:num` 4 THEN
    P521_DMUL_DIGIT_CASES_TAC `5` `nq:num` `idx1:num` 7
     (P521_DMUL_GPART_TAC 7)
     (SUBGOAL_THEN `idx1 < 32` ASSUME_TAC THENL
       [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
      P521_DMUL_TABLE_ENTRY_TAC
        `word_add stackpointer (word 1536):int64`
        `1152` `atv:num` `idx1:num` `idx1 < 8` 9 THEN
      LOCAL_ADDCHK_TAC `p521_wnaf_digit 5 nq i` `idx1:num`
        `(atv DIV 2 EXP (1152 * idx1)) MOD 2 EXP 576`
        `(atv DIV 2 EXP (1152 * idx1 + 576)) MOD 2 EXP 576` 10 THEN
      P521_DMUL_ABBREV_ACC_TAC 10 ["X3a";"Y3a";"Z3a"] THEN
      P521_DMUL_FOLD_ADD_TAC P521_DMUL_PLAIN_INV_ADDQ
       [ASSUME `idx1 < 8`;
        ASSUME `p521_wnaf_digit 5 nq i = &(2 * idx1 + 1) \/
                p521_wnaf_digit 5 nq i = --(&(2 * idx1 + 1))`] THEN
      P521_DMUL_GPART_TAC 10);

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN P521_DMUL_LOOP_GHOST_TAC THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC [1] THEN
    P521_DMUL_LOOP_FINAL_TAC;

    (*** Exit ***)

    P521_DMUL_LOOP_GHOST_TAC THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC [1] THEN
    P521_DMUL_LOOP_FINAL_TAC THEN
    X_GEN_TAC `Q:(int#int)option` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `Q:(int#int)option`) THEN
    ASM_SIMP_TAC[P521_WNAF_TOP_0; ARITH; GROUP_ZPOW_POW]]);;

(* ------------------------------------------------------------------------- *)
(* The table of odd multiples of the input point, from pc + 0x1b0 to         *)
(* pc + 0x588: from the point (x,y,z) (the first entry of the jtab at        *)
(* stackpointer + 2688) its double (in tmp) and the odd multiples 3 Q, ...,  *)
(* 15 Q are computed in Jacobian form in the jtab, and then converted to     *)
(* affine form by a batch inversion (the atab at stackpointer + 1536).       *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_ABBREV_READS_TAC n names offs =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  EVERY (map2 (fun nm off ->
    ABBREV_TAC(mk_eq(mk_var(nm,`:num`),
      vsubst [s,`s:armstate`; mk_small_numeral off,`off:num`]
       `read (memory :> bytes(word_add stackpointer (word off),8 * 9)) s`)))
   names offs);;

(* The multiplications of the batch inversion and the conversion, after the  *)
(* inversion: (name, stackpointer offset) of each result.                    *)

let p521_dmul_ptable_muls =
  let blk k =
    let sk = string_of_int k and sk1 = string_of_int (k-1) in
    [("iz"^sk,1320); ("ip"^sk1,1248); ("iza"^sk,1392); ("izb"^sk,1464);
     ("ax"^sk,1536 + 144 * k); ("ay"^sk,1608 + 144 * k)] in
  List.concat (map blk [7;6;5;4;3;2;1]) @
  [("iza0",1392); ("izb0",1464); ("ax0",1536); ("ay0",1608)];;

let P521_DMUL_PTABLE_SIM_TAC =
  let exec = P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC in
  ARM_STEPS_TAC exec (1--3) THEN LOCAL_JDOUBLE_TAC 4 THEN
  P521_DMUL_ABBREV_READS_TAC 4 ["dqx";"dqy";"dqz"] [1032;1104;1176] THEN
  EVERY (map (fun k ->
    let sk = string_of_int k in
    ARM_STEPS_TAC exec ((5*k)--(5*k+3)) THEN LOCAL_JADD_TAC (5*k+4) THEN
    P521_DMUL_ABBREV_READS_TAC (5*k+4) ["jx"^sk;"jy"^sk;"jz"^sk]
      [2688+216*k;2760+216*k;2832+216*k]) (1--7)) THEN
  EVERY (map2 (fun j off ->
    let nm = "pz"^string_of_int j in
    ARM_STEPS_TAC exec ((40+5*j)--(43+5*j)) THEN
    LOCAL_MUL_TAC (44+5*j) THEN
    P521_DMUL_ABBREV_READS_TAC (44+5*j) [nm] [off] THEN
    P521_DMUL_PLAIN_MUL_RESULT_TAC nm)
   (0--6) [4416;4488;4560;4632;4704;4776;1320]) THEN
  ARM_STEPS_TAC exec (75--77) THEN LOCAL_INV_P521_TAC 78 THEN
  P521_DMUL_ABBREV_READS_TAC 78 ["ip7"] [1248] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o
    check (fun th -> is_eq(concl th) && lhs(concl th) = `ip7:num`)) THEN
  EVERY (map2 (fun i (nm,off) ->
    ARM_STEPS_TAC exec ((79+5*i)--(82+5*i)) THEN
    LOCAL_MUL_TAC (83+5*i) THEN
    P521_DMUL_ABBREV_READS_TAC (83+5*i) [nm] [off] THEN
    P521_DMUL_PLAIN_MUL_RESULT_TAC nm)
   (0--45) p521_dmul_ptable_muls);;

let P521_DMUL_PTABLE_FINAL_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `Q:(int#int)option` THEN STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[ARITH_RULE `144 * 8 = 1152`]
   (SPECL [`word_add stackpointer (word 1536):int64`; `8`]
     P521_DMUL_PLAIN_TABOK_MEMORY)) THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCARD_ASSUMPTIONS_TAC
   (fun th -> exists (fun v -> type_of v = `:armstate`) (frees(concl th)));;

let P521_DMUL_LOCAL_PTABLE_CORRECT = prove
 (`!x y z pc tables stackpointer.
     aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4848) (word pc,0x6f60)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p521_jscalarmuldouble_VARIABLE_TIME_mc pc tables) /\
               read PC s = word(pc + 0x1b0) /\
               read SP s = word_add stackpointer (word 816) /\
               read (memory :> bytes(word_add stackpointer (word 2688),8 * 9))
                 s = x /\
               read (memory :> bytes(word_add stackpointer (word 2760),8 * 9))
                 s = y /\
               read (memory :> bytes(word_add stackpointer (word 2832),8 * 9))
                 s = z)
          (\s. read PC s = word(pc + 0x588) /\
               !Q. Q IN group_carrier p521_group /\
                   ~(Q = group_id p521_group) /\
                   represents_p521 Q (x,y,z)
                   ==> p521_dmul_plain_tabok Q 8
                        (read (memory :> bytes
                           (word_add stackpointer (word 1536),1152)) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,816);
                      memory :> bytes(word_add stackpointer (word 1032),
                                      3816)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  P521_DMUL_PTABLE_SIM_TAC THEN P521_DMUL_PTABLE_FINAL_TAC THEN
  P521_DMUL_PLAIN_PTABLE_MATH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The static table and the main body.                                       *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_BYTES_LOADED_DATA =
  P521_DMUL_BYTES_LOADED_RULE
    p521_jscalarmuldouble_VARIABLE_TIME_table_data;;

let P521_DMUL_GTABLE_THM =
  P521_DMUL_GTABLE_RULE p521_dmul_plain_representation
    p521_jscalarmuldouble_VARIABLE_TIME_table_data;;

let P521_DMUL_GTABLE_TABOK =
  P521_DMUL_GTABLE_TABOK_RULE p521_dmul_plain_representation
    P521_DMUL_GTABLE_THM;;

let P521_DMUL_GTABLE_ENTRY0 =
  P521_DMUL_GTABLE_ENTRY0_RULE p521_dmul_plain_representation
    P521_DMUL_GTABLE_THM;;

let LOCAL_RECODE_TAC wtm ktm =
  P521_DMUL_LOCAL_SIM_TAC
   (P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC,
    REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] P521_DMUL_LOCAL_RECODE_CORRECT)
   [`read X0 s`; `read X1 s`; wtm; ktm; `pc:num`; `tables:num`;
    `read X30 s`];;

(* After the main loop (state s133): abbreviate the accumulator as           *)
(* (rx,ry,rz) and copy it to the output. Only the address offsets 8 * 9 and  *)
(* 16 * 9 are evaluated, not the lengths.                                    *)

let P521_DMUL_W72 = prove
 (`word(8 * 9):int64 = word 72`,
  CONV_TAC(LAND_CONV(RAND_CONV NUM_MULT_CONV)) THEN REFL_TAC);;

let P521_DMUL_W144 = prove
 (`word(16 * 9):int64 = word 144`,
  CONV_TAC(LAND_CONV(RAND_CONV NUM_MULT_CONV)) THEN REFL_TAC);;

let P521_DMUL_OUTPUT_TAC =
  let exec = P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC
  and rd off = vsubst [mk_small_numeral off,`off:num`]
   `read (memory :> bytes(word_add stackpointer (word off),8 * 9)) s133` in
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] o
    CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) o
    REWRITE_RULE[P521_DMUL_W72; P521_DMUL_W144] o
    REWRITE_RULE[bignum_triple_from_memory] o
    check (fun th -> is_forall(concl th) &&
                     free_in `s133:armstate` (concl th))) THEN
  P521_DMUL_ABBREV_ACC_TAC 133 ["rx";"ry";"rz"] THEN
  BIGNUM_LDIGITIZE_TAC "rx_" (rd 816) THEN
  BIGNUM_LDIGITIZE_TAC "ry_" (rd 888) THEN
  BIGNUM_LDIGITIZE_TAC "rz_" (rd 960) THEN
  ARM_STEPS_TAC exec (134--161) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[];;

(* The rest of the proof after the test of the z coordinate of the point
   (state s26), in the two cases. If z = 0 (zcase = true) the code uses the
   generator G_521 in place of the point, from the first G table entry with
   z coordinate 1, and scalar 0. The reduced scalars are nq = n MOD n_521
   (or 0) and m MOD n_521. *)

let P521_DMUL_MAIN_BRANCH_TAC zcase =
  let exec = P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC in
  let nq = if zcase then `0` else `n MOD n_521` in
  let jx,jy,jz =
    if zcase then `gx:num`,`gy:num`,`1`
    else `x:num`,`y:num`,`z:num` in
  let rd off = vsubst [mk_small_numeral off,`off:num`]
    `read (memory :> bytes(word_add stackpointer (word off),8 * 9)) s106` in
  let rtm =
    if zcase then `\Q:(int#int)option. Q = G_521`
    else `\Q:(int#int)option.
            Q IN group_carrier p521_group /\
            represents_p521 Q (x,y,z)` in
  let rlemma,rhyp =
    if zcase then P521_DMUL_PLAIN_R_ZERO,`represents2_p521 G_521 (gx,gy)`
    else P521_DMUL_PLAIN_R_NONZERO,`~(z = 0)` in
  ARM_STEPS_TAC exec (27--106) THEN
  SUBGOAL_THEN (mk_eq(rd 816,nq)) ASSUME_TAC THENL
   [CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   (list_mk_conj [mk_eq(rd 2688,jx); mk_eq(rd 2760,jy); mk_eq(rd 2832,jz)])
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
    ASM_REWRITE_TAC[P521_DMUL_PLAIN_ONE];
    ALL_TAC] THEN
  P521_DMUL_LOCAL_SIM_TAC (exec,P521_DMUL_LOCAL_PTABLE_CORRECT)
   [jx; jy; jz; `pc:num`; `tables:num`; `stackpointer:int64`] 107 THEN
  ABBREV_TAC
   `atv =
    read (memory :> bytes(word_add stackpointer (word 1536),1152)) s107` THEN
  ARM_STEPS_TAC exec (108--111) THEN
  LOCAL_RECODE_TAC `5` nq 112 THEN
  ARM_STEPS_TAC exec (113--116) THEN
  LOCAL_RECODE_TAC `7` `m MOD n_521` 117 THEN
  ARM_STEPS_TAC exec (118--132) THEN
  SUBGOAL_THEN
   `read (memory :> bytes(word_add stackpointer (word 816),216)) s132 = 0`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `216 = 8 * 27`] THEN
    CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[bignum_of_wordlist; VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th ->
      ASSUME_TAC(MATCH_MP rlemma (CONJ (ASSUME rhyp) th))) o
    check (fun th -> is_forall(concl th) && free_in `atv:num` (concl th))) THEN
  P521_DMUL_LOCAL_SIM_TAC (exec,P521_DMUL_MAINLOOP_CORRECT)
   [rtm; nq; `m MOD n_521`;
    `num_of_bytelist p521_jscalarmuldouble_VARIABLE_TIME_table_data`;
    `tables:num`; `pc:num`; `stackpointer:int64`] 133 THEN
  P521_DMUL_OUTPUT_TAC THEN
  (if zcase then
     MATCH_MP_TAC P521_DMUL_PLAIN_FINAL_ZERO THEN CONJ_TAC THENL
      [ASM_REWRITE_TAC[];
       FIRST_ASSUM(MATCH_ACCEPT_TAC o check (fun th ->
         is_forall(concl th) && free_in `rx:num` (concl th)))]
   else
     MATCH_MP_TAC P521_DMUL_PLAIN_FINAL_NONZERO THEN
     FIRST_ASSUM(MATCH_ACCEPT_TAC o check (fun th ->
       is_forall(concl th) && free_in `rx:num` (concl th))));;

(* ------------------------------------------------------------------------- *)
(* The main correctness theorem.                                             *)
(* ------------------------------------------------------------------------- *)

let P521_JSCALARMULDOUBLE_VARIABLE_TIME_CORRECT = time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer.
     aligned 16 stackpointer /\
     adrp_within_bounds (word tables) (word(pc + 0x1c)) /\
     ALL (nonoverlapping (stackpointer,4848))
         [(word pc,0x6f60); (word tables,4608); (res,216); (scalar,72);
          (point,216); (bscalar,72)] /\
     nonoverlapping (res,216) (word pc,0x6f60)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p521_jscalarmuldouble_VARIABLE_TIME_mc pc tables) /\
               read PC s = word(pc + 0x10) /\
               bytes_loaded s (word tables)
                 p521_jscalarmuldouble_VARIABLE_TIME_table_data /\
               read SP s = word_add stackpointer (word 816) /\
               C_ARGUMENTS [res; scalar; point; bscalar] s /\
               bignum_from_memory (scalar,9) s = n /\
               bignum_triple_from_memory (point,9) s = xyz /\
               bignum_from_memory (bscalar,9) s = m)
          (\s. read PC s = word(pc + 0x690) /\
               !P. P IN group_carrier p521_group /\ represents_p521 P xyz
                   ==> represents_p521
                        (group_mul p521_group (group_pow p521_group P n)
                                              (group_pow p521_group G_521 m))
                        (bignum_triple_from_memory(res,9) s))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X30] ,,
           MAYCHANGE [memory :> bytes(res,216);
                      memory :> bytes(stackpointer,4848)])`,
  let exec = P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC in
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`res:int64`; `scalar:int64`; `point:int64`; `bscalar:int64`;
    `n:num`; `x:num`; `y:num`; `z:num`; `m:num`; `tables:num`; `pc:num`;
    `stackpointer:int64`] THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; P521_DMUL_BYTES_LOADED_DATA] THEN
  MP_TAC(SPEC `n:num` P521_DMUL_MOD_N521_BOUND) THEN
  MP_TAC(SPEC `m:num` P521_DMUL_MOD_N521_BOUND) THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[bignum_triple_from_memory; PAIR_EQ] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_MULT_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** The G table facts and digitization of the inputs ***)

  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_DMUL_GTABLE_TABOK) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP P521_DMUL_GTABLE_ENTRY0) THEN
  ABBREV_TAC `gx = read (memory :> bytes(word tables,8 * 9)) s0` THEN
  ABBREV_TAC
   `gy =
    read (memory :> bytes(word_add (word tables) (word 72),8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes(point,8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "y_"
   `read (memory :> bytes(word_add point (word 72),8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "z_"
   `read (memory :> bytes(word_add point (word 144),8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gx_"
   `read (memory :> bytes(word tables,8 * 9)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "gy_"
   `read (memory :> bytes(word_add (word tables) (word 72),8 * 9)) s0` THEN

  (*** The table address and the reduction of the scalars modulo n_521 ***)

  ARM_STEPS_TAC exec (1--5) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC exec (6--7) THEN LOCAL_MOD_N521_TAC 8 THEN
  ARM_STEPS_TAC exec (9--11) THEN LOCAL_MOD_N521_TAC 12 THEN
  RULE_ASSUM_TAC(REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES]) THEN
  BIGNUM_LDIGITIZE_TAC "nq_"
   `read (memory :> bytes(word_add stackpointer (word 816),8 * 9)) s12` THEN

  (*** The test of the z coordinate ***)

  ARM_STEPS_TAC exec (13--26) THEN
  FIRST_X_ASSUM(MP_TAC o
    check (can (term_match [] `read ZF s26 <=> a`) o concl)) THEN
  REWRITE_TAC[WORD_SUB_0; P521_DMUL_ORTREE9_EQ_0; ASSUME
   `bignum_of_wordlist [z_0; z_1; z_2; z_3; z_4; z_5; z_6; z_7; z_8] = z`] THEN
  DISCH_TAC THEN ASM_CASES_TAC `z = 0` THEN
  FIRST_X_ASSUM(fun th ->
    FIRST_X_ASSUM(ASSUME_TAC o CONV_RULE(RAND_CONV(REWRITE_CONV[th])) o
      check (can (term_match [] `read ZF s26 <=> a`) o concl)) THEN
    ASSUME_TAC th) THENL
   [P521_DMUL_MAIN_BRANCH_TAC true; P521_DMUL_MAIN_BRANCH_TAC false]);;

(* ------------------------------------------------------------------------- *)
(* Correctness of the standard ABI version.                                  *)
(* ------------------------------------------------------------------------- *)

let P521_JSCALARMULDOUBLE_VARIABLE_TIME_SUBROUTINE_CORRECT = time prove
 (`!res scalar point bscalar n xyz m tables pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x1c)) /\
        ALL (nonoverlapping (word_sub stackpointer (word 4896),4896))
            [(word pc,0x6f60); (word tables,4608); (res,216); (scalar,72);
             (point,216); (bscalar,72)] /\
        nonoverlapping (res,216) (word pc,0x6f60)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p521_jscalarmuldouble_VARIABLE_TIME_mc pc tables) /\
                  read PC s = word pc /\
                  bytes_loaded s (word tables)
                    p521_jscalarmuldouble_VARIABLE_TIME_table_data /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res; scalar; point; bscalar] s /\
                  bignum_from_memory (scalar,9) s = n /\
                  bignum_triple_from_memory (point,9) s = xyz /\
                  bignum_from_memory (bscalar,9) s = m)
             (\s. read PC s = returnaddress /\
                  !P. P IN group_carrier p521_group /\ represents_p521 P xyz
                      ==> represents_p521
                           (group_mul p521_group (group_pow p521_group P n)
                              (group_pow p521_group G_521 m))
                           (bignum_triple_from_memory(res,9) s))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE
               [memory :> bytes(res,216);
                memory :> bytes(word_sub stackpointer (word 4896),4896)])`,
  let ths = [P521_DMUL_BYTES_LOADED_DATA;
             fst P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC] in
  REWRITE_TAC ths THEN
  ARM_ADD_RETURN_STACK_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC
   (REWRITE_RULE ths P521_JSCALARMULDOUBLE_VARIABLE_TIME_CORRECT)
   `[X19; X20; X21; X22; X23; X30]` 4896);;

(* ========================================================================= *)
(* Safety. The function is not constant-time, so only memory safety is       *)
(* proved, with postconditions exists e2. read events s = APPEND e2 e /\     *)
(* memaccess_inbounds e2 R W. The library point additions p521_jadd and      *)
(* p521_jmixadd have no safety theorems of their own, so their constant-time *)
(* and memory safety is proved first, as for p521_jdouble.                   *)
(* ========================================================================= *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety of the library point additions, for the   *)
(* memory safety of the double scalar multiplication. The local field        *)
(* operations of p521_jmixadd (the subtraction is also that of p521_jadd)    *)
(* are read from the object file; the multiplication and squaring of         *)
(* p521_jadd are bignum_mul_p521 and bignum_sqr_p521, for which              *)
(* p521_jdouble.ml has LOCAL_MUL_P521_SUBR_SAFE and                          *)
(* LOCAL_SQR_P521_SUBR_SAFE.                                                 *)
(* ------------------------------------------------------------------------- *)

let p521_jmixadd_local_mul_mc,
    p521_jmixadd_local_sqr_mc,
    p521_jmixadd_local_sub_mc =
  let text,_,_ = load_elf_arm (load_file "arm/p521/p521_jmixadd.o") in
  let sub name a n =
    define_word_list name (term_of_bytes (Bytes.sub text a n)) in
  sub "p521_jmixadd_local_mul_mc" 0x2a4 0x9c4,
  sub "p521_jmixadd_local_sqr_mc" 0xc68 0x674,
  sub "p521_jmixadd_local_sub_mc" 0x12dc 0x8c;;

let P521_JMIXADD_LOCAL_MUL_EXEC = ARM_MK_EXEC_RULE p521_jmixadd_local_mul_mc;;
let P521_JMIXADD_LOCAL_SQR_EXEC = ARM_MK_EXEC_RULE p521_jmixadd_local_sqr_mc;;
let P521_JMIXADD_LOCAL_SUB_EXEC = ARM_MK_EXEC_RULE p521_jmixadd_local_sub_mc;;

let P521_JMIXADD_LOCAL_MUL_SAFE = time prove
 (`exists f_events.
       forall e z x y pc stackpointer returnaddress.
           aligned 16 stackpointer /\
           nonoverlapping (word pc,0x9c4) (z,8 * 9) /\
           nonoverlapping (word_add stackpointer (word 432),8 * 9)
                          (word pc,0x9c4)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p521_jmixadd_local_mul_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc stackpointer returnaddress /\
                         memaccess_inbounds e2
                          [x,72; y,72; z,72;
                           word_add stackpointer (word 432),72]
                          [z,72; word_add stackpointer (word 432),72]))
               (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9;
                           X10; X11; X12; X13; X14; X15; X16; X17; X19;
                           X20; X21; X22; X23; X24; X25] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bignum(z,9);
                       memory :> bignum(word_add stackpointer (word 432),9)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       P521_JMIXADD_LOCAL_MUL_EXEC));;

let P521_JMIXADD_LOCAL_SQR_SAFE = time prove
 (`exists f_events.
       forall e z x pc returnaddress.
           nonoverlapping (word pc,0x674) (z,8 * 9)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p521_jmixadd_local_sqr_mc /\
                    read PC s = word pc /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc returnaddress /\
                         memaccess_inbounds e2 [x,72; z,72] [z,72]))
               (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                           X12; X13; X14; X15; X16; X17; X19; X20; X21;
                           X22; X23; X24] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bignum(z,9)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       P521_JMIXADD_LOCAL_SQR_EXEC));;

let P521_JMIXADD_LOCAL_SUB_SAFE = time prove
 (`exists f_events.
       forall e z x y pc returnaddress.
           nonoverlapping (word pc,0x8c) (z,8 * 9)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc)
                      p521_jmixadd_local_sub_mc /\
                    read PC s = word pc /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc returnaddress /\
                         memaccess_inbounds e2 [x,72; y,72; z,72] [z,72]))
               (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                           X13] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE [memory :> bignum(z,9)])`,
  W(fun (asl,w) ->
     let public_vars = fst(strip_forall(snd(dest_exists w))) in
     PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars
       P521_JMIXADD_LOCAL_SUB_EXEC));;

(* One local call in a body: k instructions (argument setup and the bl),     *)
(* then the subroutine at the byte offset off, by its safety theorem in the  *)
(* assumption asmname, with the arguments args after e.                      *)

let P521_PADD_SAFE_CALL_TAC (mc,execth) (off,submc) asmname args k =
  W(fun (asl,w) ->
    let sname = name_of(rand w) in
    let n = int_of_string (String.sub sname 1 (String.length sname - 1)) in
    ARM_STEPS_TAC execth ((n+1)--(n+k)) THEN
    REMOVE_THEN asmname (fun th ->
      ARM_SUBROUTINE_SIM_TAC ~is_safety_thm:true
        (mc,execth,off,submc,th)
        (`e:(uarch_event)list` :: args) (n+k+1) THENL
       [EXISTS_E2_TAC(ref
         [`p1:int64`; `p2:int64`; `p3:int64`; `pc:num`;
          `stackpointer:int64`]);
        LABEL_TAC asmname th]));;

let P521_JMIXADD_SQR_SAFE_TAC =
  P521_PADD_SAFE_CALL_TAC (p521_jmixadd_mc,P521_JMIXADD_EXEC)
   (0xc68,p521_jmixadd_local_sqr_mc) "H_SQR_SAFE"
   [`read X0 s`; `read X1 s`; `pc + 0xc68`; `read X30 s`];;

let P521_JMIXADD_MUL_SAFE_TAC =
  P521_PADD_SAFE_CALL_TAC (p521_jmixadd_mc,P521_JMIXADD_EXEC)
   (0x2a4,p521_jmixadd_local_mul_mc) "H_MUL_SAFE"
   [`read X0 s`; `read X1 s`; `read X2 s`; `pc + 0x2a4`; `read SP s`;
    `read X30 s`] 4;;

let P521_JMIXADD_SUB_SAFE_TAC =
  P521_PADD_SAFE_CALL_TAC (p521_jmixadd_mc,P521_JMIXADD_EXEC)
   (0x12dc,p521_jmixadd_local_sub_mc) "H_SUB_SAFE"
   [`read X0 s`; `read X1 s`; `read X2 s`; `pc + 0x12dc`; `read X30 s`] 4;;

let p521_jmixadd_full_spec,p521_jmixadd_public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "p521_jmixadd" subroutine_signatures)
    P521_JMIXADD_CORRECT
    P521_JMIXADD_EXEC;;

let P521_JMIXADD_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 p2 pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,512))
               [word pc,0x1368; p1,216; p2,144; p3,216] /\
           nonoverlapping (p3,216) (word pc,0x1368)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) p521_jmixadd_mc /\
                    read PC s = word (pc + 0x1c) /\
                    read SP s = stackpointer /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read events s = e)
               (\s. read PC s = word (pc + 0x284) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p2 p3 pc stackpointer /\
                         memaccess_inbounds e2
                          [p1,216; p2,144; p3,216; stackpointer,512]
                          [p3,216; stackpointer,512]))
               (MAYCHANGE
                 [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                  X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25;
                  X26; X27; X28; X30] ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE
                 [memory :> bytes(p3,216);
                  memory :> bytes(stackpointer,512)])`,
  ASSERT_CONCL_TAC p521_jmixadd_full_spec THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_JMIXADD_LOCAL_SQR_SAFE "H_SQR_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_JMIXADD_LOCAL_MUL_SAFE "H_MUL_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_JMIXADD_LOCAL_SUB_SAFE "H_SUB_SAFE" THEN
  META_EXISTS_TAC THEN GEN_TAC THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  P521_JMIXADD_SQR_SAFE_TAC 6 THEN
  P521_JMIXADD_MUL_SAFE_TAC THEN
  P521_JMIXADD_MUL_SAFE_TAC THEN
  P521_JMIXADD_MUL_SAFE_TAC THEN
  P521_JMIXADD_SUB_SAFE_TAC THEN
  P521_JMIXADD_SUB_SAFE_TAC THEN
  P521_JMIXADD_SQR_SAFE_TAC 3 THEN
  P521_JMIXADD_SQR_SAFE_TAC 3 THEN
  P521_JMIXADD_MUL_SAFE_TAC THEN
  P521_JMIXADD_MUL_SAFE_TAC THEN
  P521_JMIXADD_SUB_SAFE_TAC THEN
  P521_JMIXADD_SUB_SAFE_TAC THEN
  P521_JMIXADD_MUL_SAFE_TAC THEN
  P521_JMIXADD_SUB_SAFE_TAC THEN
  P521_JMIXADD_SUB_SAFE_TAC THEN
  P521_JMIXADD_MUL_SAFE_TAC THEN
  P521_JMIXADD_MUL_SAFE_TAC THEN
  P521_JMIXADD_SUB_SAFE_TAC THEN
  ARM_STEPS_TAC P521_JMIXADD_EXEC (91--172) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P521_JMIXADD_SAFE_SUBROUTINE_LEMMA = time prove
 (`exists f_events.
       forall e p3 p1 p2 pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 608),608))
              [(word pc,0x1368); (p1,216); (p2,144); (p3,216)] /\
          nonoverlapping (p3,216) (word pc,0x1368)
          ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) p521_jmixadd_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p2 p3 pc
                                (word_sub stackpointer (word 608))
                                returnaddress /\
                         memaccess_inbounds e2
                          [p1,216; p2,144; p3,216;
                           word_sub stackpointer (word 608),608]
                          [p3,216; word_sub stackpointer (word 608),608]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(p3,216);
                  memory :> bytes(word_sub stackpointer (word 608),608)])`,
  ARM_ADD_RETURN_STACK_TAC P521_JMIXADD_EXEC P521_JMIXADD_SAFE
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 608 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P521_JADD_SQR_SAFE_TAC =
  P521_PADD_SAFE_CALL_TAC (p521_jadd_mc,P521_JADD_EXEC)
   (0xe78,bignum_sqr_p521_mc) "H_SQR_SAFE"
   [`read X0 s`; `read X1 s`; `pc + 0xe78`; `read SP s`; `read X30 s`];;

let P521_JADD_MUL_SAFE_TAC =
  P521_PADD_SAFE_CALL_TAC (p521_jadd_mc,P521_JADD_EXEC)
   (0x3ec,bignum_mul_p521_mc) "H_MUL_SAFE"
   [`read X0 s`; `read X1 s`; `read X2 s`; `pc + 0x3ec`; `read SP s`;
    `read X30 s`] 4;;

let P521_JADD_SUB_SAFE_TAC =
  P521_PADD_SAFE_CALL_TAC (p521_jadd_mc,P521_JADD_EXEC)
   (0x16d0,p521_jmixadd_local_sub_mc) "H_SUB_SAFE"
   [`read X0 s`; `read X1 s`; `read X2 s`; `pc + 0x16d0`; `read X30 s`] 4;;

let p521_jadd_full_spec,p521_jadd_public_vars = mk_safety_spec
    ~keep_maychanges:true
    (assoc "p521_jadd" subroutine_signatures)
    P521_JADD_CORRECT
    P521_JADD_EXEC;;

let P521_JADD_SAFE = time prove
 (`exists f_events.
       forall e p3 p1 p2 pc stackpointer.
           aligned 16 stackpointer /\
           ALL (nonoverlapping (stackpointer,720))
               [word pc,LENGTH p521_jadd_mc; p1,216; p2,216; p3,216] /\
           nonoverlapping (p3,216) (word pc,LENGTH p521_jadd_mc)
           ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) p521_jadd_mc /\
                    read PC s = word (pc + 0x1c) /\
                    read SP s = word_add stackpointer (word 144) /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read events s = e)
               (\s. read PC s = word (pc + 0x3cc) /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p2 p3 pc stackpointer /\
                         memaccess_inbounds e2
                          [p1,216; p2,216; p3,216; stackpointer,720]
                          [p3,216; stackpointer,720]))
               (MAYCHANGE
                 [PC; X0; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                  X13; X14; X15; X16; X17; X19; X20; X21; X22; X23; X24; X25;
                  X26; X27; X28; X30] ,,
                MAYCHANGE MODIFIABLE_SIMD_REGS ,,
                MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
                MAYCHANGE
                 [memory :> bytes(p3,216);
                  memory :> bytes(stackpointer,720)])`,
  ASSERT_CONCL_TAC p521_jadd_full_spec THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC LOCAL_SQR_P521_SUBR_SAFE "H_SQR_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC LOCAL_MUL_P521_SUBR_SAFE "H_MUL_SAFE" THEN
  ASSUME_CALLEE_SAFETY_TAILED_TAC P521_JMIXADD_LOCAL_SUB_SAFE "H_SUB_SAFE" THEN
  META_EXISTS_TAC THEN GEN_TAC THEN
  REWRITE_TAC[fst P521_JADD_EXEC] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS] THEN
  ENSURES_INIT_TAC "s0" THEN
  P521_JADD_SQR_SAFE_TAC 6 THEN
  P521_JADD_SQR_SAFE_TAC 3 THEN
  P521_JADD_MUL_SAFE_TAC THEN
  P521_JADD_MUL_SAFE_TAC THEN
  P521_JADD_MUL_SAFE_TAC THEN
  P521_JADD_MUL_SAFE_TAC THEN
  P521_JADD_MUL_SAFE_TAC THEN
  P521_JADD_MUL_SAFE_TAC THEN
  P521_JADD_SUB_SAFE_TAC THEN
  P521_JADD_SUB_SAFE_TAC THEN
  P521_JADD_SQR_SAFE_TAC 3 THEN
  P521_JADD_SQR_SAFE_TAC 3 THEN
  P521_JADD_MUL_SAFE_TAC THEN
  P521_JADD_MUL_SAFE_TAC THEN
  P521_JADD_SUB_SAFE_TAC THEN
  P521_JADD_SUB_SAFE_TAC THEN
  P521_JADD_MUL_SAFE_TAC THEN
  P521_JADD_SUB_SAFE_TAC THEN
  P521_JADD_SUB_SAFE_TAC THEN
  P521_JADD_MUL_SAFE_TAC THEN
  P521_JADD_MUL_SAFE_TAC THEN
  P521_JADD_MUL_SAFE_TAC THEN
  P521_JADD_SUB_SAFE_TAC THEN
  ARM_STEPS_TAC P521_JADD_EXEC (115--259) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

let P521_JADD_SAFE_SUBROUTINE_LEMMA = time prove
 (`exists f_events.
       forall e p3 p1 p2 pc stackpointer returnaddress.
          aligned 16 stackpointer /\
          ALL (nonoverlapping (word_sub stackpointer (word 816),816))
              [(word pc,LENGTH p521_jadd_mc); (p1,216); (p2,216); (p3,216)] /\
          nonoverlapping (p3,216) (word pc,LENGTH p521_jadd_mc)
          ==> ensures arm
               (\s. aligned_bytes_loaded s (word pc) p521_jadd_mc /\
                    read PC s = word pc /\
                    read SP s = stackpointer /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [p3; p1; p2] s /\
                    read events s = e)
               (\s. read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events p1 p2 p3 pc
                                (word_sub stackpointer (word 816))
                                returnaddress /\
                         memaccess_inbounds e2
                          [p1,216; p2,216; p3,216;
                           word_sub stackpointer (word 816),816]
                          [p3,216; word_sub stackpointer (word 816),816]))
               (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
                MAYCHANGE
                 [memory :> bytes(p3,216);
                  memory :> bytes(word_sub stackpointer (word 816),816)])`,
  ARM_ADD_RETURN_STACK_TAC P521_JADD_EXEC P521_JADD_SAFE
   `[X19; X20; X21; X22; X23; X24; X25; X26; X27; X28; X29; X30]` 816 THEN
  DISCHARGE_SAFETY_PROPERTY_TAC);;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the double scalar multiplication, using the safety       *)
(* theorems of the callees with their f_events conjuncts dropped.            *)
(* ------------------------------------------------------------------------- *)

let LOCAL_JDOUBLE_MS = P521_DMUL_MEMSAFE_OF_SAFE P521_JDOUBLE_SUBROUTINE_SAFE;;
let LOCAL_JADD_MS = P521_DMUL_MEMSAFE_OF_SAFE P521_JADD_SAFE_SUBROUTINE_LEMMA;;
let LOCAL_JMIXADD_MS =
  P521_DMUL_MEMSAFE_OF_SAFE P521_JMIXADD_SAFE_SUBROUTINE_LEMMA;;
let LOCAL_MUL_MS = P521_DMUL_MEMSAFE_OF_SAFE BIGNUM_MUL_P521_SUBROUTINE_SAFE;;
let P521_DMUL_INV_MS =
  P521_DMUL_MEMSAFE_OF_SAFE BIGNUM_INV_P521_SUBROUTINE_SAFE;;
let P521_DMUL_MOD_N521_MS =
  P521_DMUL_MEMSAFE_OF_SAFE BIGNUM_MOD_N521_9_SUBROUTINE_SAFE;;

(* The calls, instantiating the initial trace of the callee theorem with the *)
(* current one.                                                              *)

let p521_dmul_ms_tac off mc th args =
  ARM_SUBROUTINE_SIM_TAC
   (dmul_mc',P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC,off,mc,th)
   (`read events s`::args);;

let LOCAL_JDOUBLE_MS_TAC =
  p521_dmul_ms_tac 0xa38 p521_jdouble_mc LOCAL_JDOUBLE_MS
   [`read X0 s`; `read X1 s`; `pc + 0xa38`; `read SP s`; `read X30 s`];;

let LOCAL_JADD_MS_TAC =
  p521_dmul_ms_tac 0x2464 p521_jadd_mc LOCAL_JADD_MS
   [`read X0 s`; `read X1 s`; `read X2 s`; `pc + 0x2464`; `read SP s`;
    `read X30 s`];;

let LOCAL_JMIXADD_MS_TAC =
  p521_dmul_ms_tac 0x3bc0 p521_jmixadd_mc LOCAL_JMIXADD_MS
   [`read X0 s`; `read X1 s`; `read X2 s`; `pc + 0x3bc0`; `read SP s`;
    `read X30 s`];;

let LOCAL_MUL_MS_TAC =
  p521_dmul_ms_tac 0x4f28 bignum_mul_p521_mc LOCAL_MUL_MS
   [`read X0 s`; `read X1 s`; `read X2 s`; `pc + 0x4f28`; `read SP s`;
    `read X30 s`];;

let LOCAL_INV_MS_TAC =
  p521_dmul_ms_tac 0x59b4 bignum_inv_p521_mc P521_DMUL_INV_MS
   [`read X0 s`; `read X1 s`; `pc + 0x59b4`; `read SP s`; `read X30 s`];;

let LOCAL_MOD_N521_MS_TAC =
  p521_dmul_ms_tac 0x920 bignum_mod_n521_9_mc P521_DMUL_MOD_N521_MS
   [`read X0 s`; `read X1 s`; `pc + 0x920`; `read X30 s`];;

(* The segment theorems stated on the whole code are instantiated with      *)
(* `read events s`, whose addresses must first be normalized in the same    *)
(* way as those of the instantiated precondition.                           *)

let P521_DMUL_NORMALIZE_EVENTS_TAC n =
  let s = mk_var("s"^string_of_int n,`:armstate`) in
  let pat = vsubst [s,`s:armstate`] `read events s = e` in
  FIRST_X_ASSUM(ASSUME_TAC o
    CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) o
    check (can (term_match [] pat) o concl));;

let P521_DMUL_LOCAL_MS_SIM_TAC (execth,subth) ilist0 n =
  P521_DMUL_NORMALIZE_EVENTS_TAC (n-1) THEN
  P521_DMUL_LOCAL_SIM_TAC (execth,subth) ilist0 n;;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the local checked mixed addition subroutine. The table   *)
(* index is |d| >> 1 without any masking, so this uses the oddness and bound *)
(* of the digit d. The values tested by the branches are digitized after     *)
(* the calls that produce them, so that the branch conditions do not depend  *)
(* on old states.                                                            *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_LOCAL_ADDCHK_MEMSAFE = prove
 (`!tab d idx pc tables stackpointer returnaddress e.
        aligned 16 stackpointer /\ idx < 32 /\
        (d = &(2 * idx + 1) \/ d = --(&(2 * idx + 1))) /\
        nonoverlapping (stackpointer,1536) (word pc,0x6f60) /\
        nonoverlapping (stackpointer,1536)
                       (word_add tab (word(144 * idx)),144)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p521_jscalarmuldouble_VARIABLE_TIME_mc pc tables) /\
                  read PC s = word(pc + 0x710) /\
                  read SP s = word_add stackpointer (word 816) /\
                  read X30 s = returnaddress /\
                  read X0 s = tab /\ read X1 s = iword d /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2
                      [word_add tab (word(144 * idx)),144; stackpointer,1536]
                      [stackpointer,1536])
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
              MAYCHANGE [memory :> bytes(stackpointer,1536)])`,
  let exec = P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC in
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP P521_DMUL_IWORD_SIGNED_ODD) THEN
  SPEC_TAC(`(d:int) < &0`,`neg:bool`) THEN GEN_TAC THEN
  ABBREV_TAC `ent = word_add tab (word(144 * idx)):int64` THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC exec (1--6) THEN
  FIRST_X_ASSUM(ASSUME_TAC o
    SIMP_RULE[P521_DMUL_ADDCHK_ABS; P521_DMUL_ADDCHK_OFFSET;
              ASSUME `idx < 32`] o
    check (can (term_match [] `read X0 s6 = a`) o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE
   [ASSUME `word_add tab (word (144 * idx)) = ent:int64`]) THEN
  ARM_STEPS_TAC exec (7--42) THEN
  LOCAL_JMIXADD_MS_TAC 43 THEN
  BIGNUM_LDIGITIZE_TAC "az_" (p521_dm_rd 1176 "s43") THEN
  ARM_STEPS_TAC exec (44--57) THEN
  P521_DMUL_BRANCH_TAC 57
   (ARM_STEPS_TAC exec (58--87) THEN P521_DMUL_MS_FINAL_TAC)
   (ARM_STEPS_TAC exec (58--61) THEN LOCAL_MUL_MS_TAC 62 THEN
    ARM_STEPS_TAC exec (63--66) THEN LOCAL_MUL_MS_TAC 67 THEN
    ARM_STEPS_TAC exec (68--71) THEN LOCAL_MUL_MS_TAC 72 THEN
    BIGNUM_LDIGITIZE_TAC "vv_" (p521_dm_rd 1392 "s72") THEN
    BIGNUM_LDIGITIZE_TAC "y_" (p521_dm_rd 888 "s72") THEN
    ARM_STEPS_TAC exec (73--102) THEN
    P521_DMUL_BRANCH_TAC 102
     (ARM_STEPS_TAC exec (103--132) THEN P521_DMUL_MS_FINAL_TAC)
     (ARM_STEPS_TAC exec (103--105) THEN LOCAL_JDOUBLE_MS_TAC 106 THEN
      ARM_STEPS_TAC exec (107--109) THEN P521_DMUL_MS_FINAL_TAC)));;

let LOCAL_ADDCHK_MS_TAC dtm idxtm =
  P521_DMUL_LOCAL_MS_SIM_TAC
   (P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC,
    P521_DMUL_LOCAL_ADDCHK_MEMSAFE)
   [`read X0 s`; dtm; idxtm; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read X30 s`; `read events s`];;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the table construction segment.                          *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_PTABLE_MS_SIM_TAC =
  let exec = P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC in
  ARM_STEPS_TAC exec (1--3) THEN LOCAL_JDOUBLE_MS_TAC 4 THEN
  EVERY (map (fun k ->
    ARM_STEPS_TAC exec ((5*k)--(5*k+3)) THEN LOCAL_JADD_MS_TAC (5*k+4))
   (1--7)) THEN
  EVERY (map (fun j ->
    ARM_STEPS_TAC exec ((40+5*j)--(43+5*j)) THEN LOCAL_MUL_MS_TAC (44+5*j))
   (0--6)) THEN
  ARM_STEPS_TAC exec (75--77) THEN LOCAL_INV_MS_TAC 78 THEN
  EVERY (map (fun i ->
    ARM_STEPS_TAC exec ((79+5*i)--(82+5*i)) THEN LOCAL_MUL_MS_TAC (83+5*i))
   (0--45));;

let P521_DMUL_PTABLE_MEMSAFE = time prove
 (`!pc tables stackpointer e.
     aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4848) (word pc,0x6f60)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p521_jscalarmuldouble_VARIABLE_TIME_mc pc tables) /\
               read PC s = word(pc + 0x1b0) /\
               read SP s = word_add stackpointer (word 816) /\
               read events s = e)
          (\s. read PC s = word(pc + 0x588) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2 [stackpointer,4848] [stackpointer,4848])
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,816);
                      memory :> bytes(word_add stackpointer (word 1032),
                                      3816)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  P521_DMUL_PTABLE_MS_SIM_TAC THEN
  P521_DMUL_MS_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the main loop. The digit bytes are known from the        *)
(* recoding, which bounds the table indices.                                 *)
(* ------------------------------------------------------------------------- *)

let P521_DMUL_MS_GPART_TAC n =
  P521_DMUL_DIGIT_TAC 3210 `7` `m:num` n THEN
  P521_DMUL_DIGIT_CASES_TAC `7` `m:num` `idx2:num` (n+3)
   (ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC [n+4] THEN
    P521_DMUL_MS_LOOP_FINAL_TAC)
   (LOCAL_ADDCHK_MS_TAC `p521_wnaf_digit 7 m i` `idx2:num` (n+6) THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC [n+7] THEN
    P521_DMUL_MS_LOOP_FINAL_TAC);;

let p521_dmul_ms_loopinv = `\i s.
  (read SP s = word_add stackpointer (word 816) /\
   read X19 s = word tables /\
   read X20 s = word_sub (word i) (word 1) /\
   read (memory :> bytes(word_add stackpointer (word 2688),522)) s =
     p521_wnaf_bytes 5 nq 522 /\
   read (memory :> bytes(word_add stackpointer (word 3210),522)) s =
     p521_wnaf_bytes 7 m 522 /\
   (exists ea. read events s = APPEND ea e /\
               memaccess_inbounds ea [word tables,4608; stackpointer,4848]
                                     [stackpointer,4848])) /\
  (read CF s <=> ~(i = 0))`;;

let P521_DMUL_MAINLOOP_MEMSAFE = time prove
 (`!nq m pc tables stackpointer e.
     aligned 16 stackpointer /\
     nonoverlapping (stackpointer,4848) (word pc,0x6f60) /\
     nonoverlapping (stackpointer,4848) (word tables,4608)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p521_jscalarmuldouble_VARIABLE_TIME_mc pc tables) /\
               read PC s = word(pc + 0x5e4) /\
               read SP s = word_add stackpointer (word 816) /\
               read X19 s = word tables /\
               read X20 s = word 521 /\
               read (memory :> bytes(word_add stackpointer (word 2688),522))
                 s = p521_wnaf_bytes 5 nq 522 /\
               read (memory :> bytes(word_add stackpointer (word 3210),522))
                 s = p521_wnaf_bytes 7 m 522 /\
               read events s = e)
          (\s. read PC s = word(pc + 0x620) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2 [word tables,4608; stackpointer,4848]
                                       [stackpointer,4848])
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X20; X30] ,,
           MAYCHANGE [memory :> bytes(stackpointer,4848)])`,
  REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM SEQ_ASSOC; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_WHILE_PDOWN_TAC `522` `pc + 0x5e4` `pc + 0x61c`
    p521_dmul_ms_loopinv THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC;

    (*** Initialization ***)

    ENSURES_INIT_TAC "s0" THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN P521_DMUL_MEMSAFE_CONJ_TAC THEN
    CONV_TAC WORD_REDUCE_CONV;

    (*** Loop body: double, then the P digit, then the G digit ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[WORD_RULE
     `word_sub (word (i + 1)) (word 1):int64 = word i`] THEN
    VAL_INT64_TAC `i:num` THEN
    ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC (1--3) THEN
    LOCAL_JDOUBLE_MS_TAC 4 THEN
    P521_DMUL_DIGIT_TAC 2688 `5` `nq:num` 4 THEN
    P521_DMUL_DIGIT_CASES_TAC `5` `nq:num` `idx1:num` 7
     (P521_DMUL_MS_GPART_TAC 7)
     (SUBGOAL_THEN `idx1 < 32` ASSUME_TAC THENL
       [UNDISCH_TAC `idx1 < 8` THEN ARITH_TAC; ALL_TAC] THEN
      LOCAL_ADDCHK_MS_TAC `p521_wnaf_digit 5 nq i` `idx1:num` 10 THEN
      P521_DMUL_MS_GPART_TAC 10);

    (*** Back edge ***)

    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P521_DMUL_MEMSAFE_CONJ_TAC;

    (*** Exit ***)

    ENSURES_INIT_TAC "s0" THEN P521_DMUL_STRIP_EVENTS_TAC THEN
    ARM_STEPS_TAC P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    P521_DMUL_MEMSAFE_CONJ_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The main memory safety theorem. The z test only selects values (by csel), *)
(* so there is no case split; the values of the reduced scalars do not       *)
(* matter either, they are abbreviated as kq and kg when they are recoded.   *)
(* ------------------------------------------------------------------------- *)

let LOCAL_MOD_N521_MS_SIM_TAC n =
  P521_DMUL_NORMALIZE_EVENTS_TAC (n-1) THEN LOCAL_MOD_N521_MS_TAC n;;

let LOCAL_RECODE_MS_TAC wtm ktm =
  let th =
    REWRITE_RULE[BIGNUM_FROM_MEMORY_BYTES] P521_DMUL_LOCAL_RECODE_MEMSAFE in
  P521_DMUL_LOCAL_MS_SIM_TAC (P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC,th)
   [`read X0 s`; `read X1 s`; wtm; ktm; `pc:num`; `tables:num`;
    `read X30 s`; `read events s`];;

let P521_JSCALARMULDOUBLE_VARIABLE_TIME_MEMSAFE = time prove
 (`!e res scalar point bscalar tables pc stackpointer.
     aligned 16 stackpointer /\
     adrp_within_bounds (word tables) (word(pc + 0x1c)) /\
     ALL (nonoverlapping (stackpointer,4848))
         [(word pc,0x6f60); (word tables,4608); (res,216); (scalar,72);
          (point,216); (bscalar,72)] /\
     nonoverlapping (res,216) (word pc,0x6f60)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc)
                 (p521_jscalarmuldouble_VARIABLE_TIME_mc pc tables) /\
               read PC s = word(pc + 0x10) /\
               bytes_loaded s (word tables)
                 p521_jscalarmuldouble_VARIABLE_TIME_table_data /\
               read SP s = word_add stackpointer (word 816) /\
               C_ARGUMENTS [res; scalar; point; bscalar] s /\
               read events s = e)
          (\s. read PC s = word(pc + 0x690) /\
               exists e2.
                 read events s = APPEND e2 e /\
                 memaccess_inbounds e2
                   [scalar,72; point,216; bscalar,72; res,216;
                    stackpointer,4848; word tables,4608]
                   [res,216; stackpointer,4848])
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [X19; X20; X21; X22; X23; X30] ,,
           MAYCHANGE [memory :> bytes(res,216);
                      memory :> bytes(stackpointer,4848)])`,
  let exec = P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC in
  REWRITE_TAC[ALLPAIRS; ALL; NONOVERLAPPING_CLAUSES] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[C_ARGUMENTS; SOME_FLAGS; P521_DMUL_BYTES_LOADED_DATA] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC exec (1--5) THEN
  FIRST_ASSUM(SUBST_ALL_TAC o MATCH_MP ADRP_ADD_FOLD) THEN
  ARM_STEPS_TAC exec (6--7) THEN LOCAL_MOD_N521_MS_SIM_TAC 8 THEN
  ARM_STEPS_TAC exec (9--11) THEN LOCAL_MOD_N521_MS_SIM_TAC 12 THEN
  ARM_STEPS_TAC exec (13--106) THEN
  P521_DMUL_LOCAL_MS_SIM_TAC (exec,P521_DMUL_PTABLE_MEMSAFE)
   [`pc:num`; `tables:num`; `stackpointer:int64`; `read events s`] 107 THEN
  ARM_STEPS_TAC exec (108--111) THEN
  ABBREV_TAC
   `kq = read (memory :> bytes(word_add stackpointer (word 816),8 * 9))
              s111` THEN
  LOCAL_RECODE_MS_TAC `5` `kq:num` 112 THEN
  ARM_STEPS_TAC exec (113--116) THEN
  ABBREV_TAC
   `kg = read (memory :> bytes(word_add stackpointer (word 888),8 * 9))
              s116` THEN
  LOCAL_RECODE_MS_TAC `7` `kg:num` 117 THEN
  ARM_STEPS_TAC exec (118--132) THEN
  P521_DMUL_LOCAL_MS_SIM_TAC (exec,P521_DMUL_MAINLOOP_MEMSAFE)
   [`kq:num`; `kg:num`; `pc:num`; `tables:num`; `stackpointer:int64`;
    `read events s`] 133 THEN
  ARM_STEPS_TAC exec (134--161) THEN
  P521_DMUL_MS_FINAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Memory safety of the standard ABI version. ARM_ADD_RETURN_STACK_TAC does  *)
(* not apply to a memory-safety core theorem, so the stack wrapper is        *)
(* simulated by hand, instantiating the core theorem with the trace after    *)
(* the register saves.                                                       *)
(* ------------------------------------------------------------------------- *)

let P521_JSCALARMULDOUBLE_VARIABLE_TIME_SUBROUTINE_SAFE = time prove
 (`forall e res scalar point bscalar tables pc stackpointer returnaddress.
        aligned 16 stackpointer /\
        adrp_within_bounds (word tables) (word(pc + 0x1c)) /\
        ALL (nonoverlapping (word_sub stackpointer (word 4896),4896))
            [(word pc,0x6f60); (word tables,4608); (res,216); (scalar,72);
             (point,216); (bscalar,72)] /\
        nonoverlapping (res,216) (word pc,0x6f60)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc)
                    (p521_jscalarmuldouble_VARIABLE_TIME_mc pc tables) /\
                  read PC s = word pc /\
                  bytes_loaded s (word tables)
                    p521_jscalarmuldouble_VARIABLE_TIME_table_data /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [res; scalar; point; bscalar] s /\
                  read events s = e)
             (\s. read PC s = returnaddress /\
                  exists e2.
                    read events s = APPEND e2 e /\
                    memaccess_inbounds e2
                      [scalar,72; point,216; bscalar,72; res,216;
                       word_sub stackpointer (word 4896),4896;
                       word tables,4608]
                      [res,216; word_sub stackpointer (word 4896),4896])
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE
            [memory :> bytes(res,216);
             memory :> bytes(word_sub stackpointer (word 4896),4896)])`,
  let execth = P521_JSCALARMULDOUBLE_VARIABLE_TIME_EXEC in
  let ths = [P521_DMUL_BYTES_LOADED_DATA; fst execth] in
  let th' =
    REWRITE_RULE ths P521_JSCALARMULDOUBLE_VARIABLE_TIME_MEMSAFE in
  let abi = [MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI; MODIFIABLE_SIMD_REGS;
             MODIFIABLE_GPRS; MODIFIABLE_UPPER_SIMD_REGS] in
  REWRITE_TAC ths THEN REWRITE_TAC abi THEN
  MAP_EVERY X_GEN_TAC
   [`e:(uarch_event)list`; `res:int64`; `scalar:int64`; `point:int64`;
    `bscalar:int64`; `tables:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4896 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; PAIRWISE; ALLPAIRS; ALL] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  MAP_EVERY (fun c -> ENSURES_PRESERVED_DREG_TAC ("init_"^fst(dest_const c)) c)
   [`X19`; `X20`; `X21`; `X22`; `X23`] THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN ENSURES_INIT_TAC "s0" THEN
  ARM_STEPS_TAC execth (1--4) THEN
  FIRST_ASSUM(fun ev ->
    if can (term_match [`s4:armstate`] `read events s4 = e:(uarch_event)list`)
           (concl ev)
    then MP_TAC(SPECL [rand(concl ev); `res:int64`; `scalar:int64`;
                       `point:int64`; `bscalar:int64`; `tables:num`;
                       `pc:num`; `stackpointer:int64`] th')
    else NO_TAC) THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  ASM_REWRITE_TAC[] THEN
  TRY(ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN ALIGNED_WORD_TAC THEN
    TRY DISJ2_TAC THEN NONOVERLAPPING_TAC;
    ALL_TAC]) THEN
  REWRITE_TAC abi THEN
  ARM_BIGSTEP_TAC execth "s5" THEN
  REWRITE_TAC(!simulation_precanon_thms) THEN
  ARM_STEPS_TAC execth (6--10) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  P521_DMUL_DISCHARGE_MEMSAFE_TAC);;
