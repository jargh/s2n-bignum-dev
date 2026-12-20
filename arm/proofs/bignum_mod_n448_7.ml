(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Reduction modulo n_448, the order of the edwards448 basepoint.            *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/curve448/bignum_mod_n448_7.o";;
 ****)

let bignum_mod_n448_7_mc =
  define_assert_from_elf "bignum_mod_n448_7_mc" "arm/curve448/bignum_mod_n448_7.o"
[
  0xa9400c22;       (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411424;       (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  0xa9421c26;       (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&32))) *)
  0xf9401828;       (* arm_LDR X8 X1 (Immediate_Offset (word 48)) *)
  0xd29761a9;       (* arm_MOV X9 (rvalue (word 47885)) *)
  0xf2aa94e9;       (* arm_MOVK X9 (word 21671) 16 *)
  0xf2c7ada9;       (* arm_MOVK X9 (word 15725) 32 *)
  0xf2fb90e9;       (* arm_MOVK X9 (word 56455) 48 *)
  0xd28e154a;       (* arm_MOV X10 (rvalue (word 28842)) *)
  0xf2ae474a;       (* arm_MOVK X10 (word 29242) 16 *)
  0xf2c7b1aa;       (* arm_MOVK X10 (word 15757) 32 *)
  0xf2fbd26a;       (* arm_MOVK X10 (word 56979) 48 *)
  0xd2992deb;       (* arm_MOV X11 (rvalue (word 51567)) *)
  0xf2aa252b;       (* arm_MOVK X11 (word 20777) 16 *)
  0xf2c496cb;       (* arm_MOVK X11 (word 9398) 32 *)
  0xf2e7762b;       (* arm_MOVK X11 (word 15281) 48 *)
  0xd29b82cc;       (* arm_MOV X12 (rvalue (word 56342)) *)
  0xf2b066ac;       (* arm_MOVK X12 (word 33589) 16 *)
  0xd37efd0d;       (* arm_LSR X13 X8 62 *)
  0x9240f508;       (* arm_AND X8 X8 (rvalue (word 4611686018427387903)) *)
  0x9b097dae;       (* arm_MUL X14 X13 X9 *)
  0x9bc97daf;       (* arm_UMULH X15 X13 X9 *)
  0x9b0a7da1;       (* arm_MUL X1 X13 X10 *)
  0x9bca7db0;       (* arm_UMULH X16 X13 X10 *)
  0xab0101ef;       (* arm_ADDS X15 X15 X1 *)
  0x9b0b7da1;       (* arm_MUL X1 X13 X11 *)
  0x9bcb7db1;       (* arm_UMULH X17 X13 X11 *)
  0xba010210;       (* arm_ADCS X16 X16 X1 *)
  0x9b0c7da1;       (* arm_MUL X1 X13 X12 *)
  0x9a010231;       (* arm_ADC X17 X17 X1 *)
  0xab0e0042;       (* arm_ADDS X2 X2 X14 *)
  0xba0f0063;       (* arm_ADCS X3 X3 X15 *)
  0xba100084;       (* arm_ADCS X4 X4 X16 *)
  0xba1100a5;       (* arm_ADCS X5 X5 X17 *)
  0xba1f00c6;       (* arm_ADCS X6 X6 XZR *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0x9a1f0108;       (* arm_ADC X8 X8 XZR *)
  0xd2f80001;       (* arm_MOVZ X1 (word 49152) 48 *)
  0xab090049;       (* arm_ADDS X9 X2 X9 *)
  0xba0a006a;       (* arm_ADCS X10 X3 X10 *)
  0xba0b008b;       (* arm_ADCS X11 X4 X11 *)
  0xba0c00ac;       (* arm_ADCS X12 X5 X12 *)
  0xba1f00ce;       (* arm_ADCS X14 X6 XZR *)
  0xba1f00ef;       (* arm_ADCS X15 X7 XZR *)
  0xba010110;       (* arm_ADCS X16 X8 X1 *)
  0x9a822122;       (* arm_CSEL X2 X9 X2 Condition_CS *)
  0x9a832143;       (* arm_CSEL X3 X10 X3 Condition_CS *)
  0x9a842164;       (* arm_CSEL X4 X11 X4 Condition_CS *)
  0x9a852185;       (* arm_CSEL X5 X12 X5 Condition_CS *)
  0x9a8621c6;       (* arm_CSEL X6 X14 X6 Condition_CS *)
  0x9a8721e7;       (* arm_CSEL X7 X15 X7 Condition_CS *)
  0x9a882208;       (* arm_CSEL X8 X16 X8 Condition_CS *)
  0xa9000c02;       (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&0))) *)
  0xa9011404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  0xa9021c06;       (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&32))) *)
  0xf9001808;       (* arm_STR X8 X0 (Immediate_Offset (word 48)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_MOD_N448_7_EXEC = ARM_MK_EXEC_RULE bignum_mod_n448_7_mc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let n_448 = new_definition `n_448 = 181709681073901722637330951972001133588410340171829515070372549795146003961539585716195755291692375963310293709091662304773755859649779`;;

let BIGNUM_MOD_N448_7_CORRECT = time prove
 (`!z x n pc.
      nonoverlapping (word pc,0xe4) (z,8 * 7)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_mod_n448_7_mc /\
                read PC s = word pc /\
                C_ARGUMENTS [z; x] s /\
                bignum_from_memory (x,7) s = n)
           (\s. read PC s = word (pc + 0xe0) /\
                bignum_from_memory (z,7) s = n MOD n_448)
          (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12;
                      X13; X14; X15; X16; X17] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "x_" `read (memory :> bytes (x,8 * 7)) s0` THEN

  (*** The quotient q = floor(x / 2^446) <= 3 and the product q * c ***)

  ARM_ACCSTEPS_TAC BIGNUM_MOD_N448_7_EXEC [21;23;25;26;28;29;30] (1--30) THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist[mullo_s21;sum_s25;sum_s28;sum_s30]):real =
    &(val(word_ushr (x_6:int64) 62)) *
    &13818066809895115352007386748515426880336692474882178609894547503885`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`256`; `&0:real`] THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; ALL_TAC] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** Solve the product equation for its lowest digit ***)

  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (REAL_ARITH
   `a + b * (c + d * (e + f * (g + h * &0))):real = x
    ==> a = x - b * c - b * d * e - b * d * f * g`) o
   REWRITE_RULE[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] o
   check (is_eq o concl)) THEN

  (*** v = (x mod 2^446) + q * c = x - q * n_448 < 2 * n_448 ***)

  ARM_ACCSTEPS_TAC BIGNUM_MOD_N448_7_EXEC [31;32;33;34;35;36;37] (31--37) THEN
  SUBGOAL_THEN
   `&(val(word_and (x_6:int64) (word 4611686018427387903))):real =
    &(val x_6) - &2 pow 62 * &(val(word_ushr x_6 62))`
  ASSUME_TAC THENL [CONV_TAC WORD_BLAST; ALL_TAC] THEN
  SUBGOAL_THEN
   `&(bignum_of_wordlist
      [sum_s31;sum_s32;sum_s33;sum_s34;sum_s35;sum_s36;sum_s37]):real =
    &n - &(val(word_ushr (x_6:int64) 62)) * &n_448`
  MP_TAC THENL
   [MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    SUBGOAL_THEN
     `&n:real = &(bignum_of_wordlist
       [x_0;x_1;x_2;x_3;x_4;x_5;word_and x_6 (word 4611686018427387903)]) +
       &2 pow 446 * &(val(word_ushr (x_6:int64) 62))`
    SUBST1_TAC THENL
     [EXPAND_TAC "n" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[n_448; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    REPEAT CONJ_TAC THENL
     [BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; BOUNDER_TAC[]; ALL_TAC] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `&(val(mullo_s21:int64)):real`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `&(val(mullo_s21:int64)):real`
      then ALL_TAC else NO_TAC)] THEN
  ABBREV_TAC
   `v = bignum_of_wordlist
         [sum_s31;sum_s32;sum_s33;sum_s34;sum_s35;sum_s36;sum_s37]` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `v < 2 * n_448` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_LT; GSYM REAL_OF_NUM_MUL] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `&n:real = &(bignum_of_wordlist
       [x_0;x_1;x_2;x_3;x_4;x_5;word_and x_6 (word 4611686018427387903)]) +
       &2 pow 446 * &(val(word_ushr (x_6:int64) 62))`
    SUBST1_TAC THENL
     [EXPAND_TAC "n" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[n_448; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[REAL_EQ_SUB_LADD; REAL_OF_NUM_CLAUSES] THEN
  DISCH_TAC THEN

  (*** The carry of v + (2^448 - n_448) is exactly [n_448 <= v] ***)

  ARM_ACCSTEPS_TAC BIGNUM_MOD_N448_7_EXEC [39;40;41;42;43;44;45] (38--45) THEN
  SUBGOAL_THEN `carry_s45 <=> n_448 <= v` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `n_448 <= v <=> 2 EXP 448 <= v + (2 EXP 448 - n_448)`
    SUBST1_TAC THENL [REWRITE_TAC[n_448] THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
    EXPAND_TAC "v" THEN
    REWRITE_TAC[n_448; bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** The selection and the final mathematics ***)

  ARM_STEPS_TAC BIGNUM_MOD_N448_7_EXEC (46--56) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s56" THEN

  UNDISCH_TAC `v + val (word_ushr (x_6:int64) 62) * n_448 = n` THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[MOD_MULT_ADD] THEN
  MP_TAC(SPECL [`v:num`; `n_448`] MOD_CASES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM NOT_LE] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_SUB] THEN
  EXPAND_TAC "v" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[n_448] THEN REAL_ARITH_TAC);;

let BIGNUM_MOD_N448_7_SUBROUTINE_CORRECT = time prove
 (`!z x n pc returnaddress.
      nonoverlapping (word pc,0xe4) (z,8 * 7)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_mod_n448_7_mc /\
                read PC s = word pc /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; x] s /\
                bignum_from_memory (x,7) s = n)
           (\s. read PC s = returnaddress /\
                bignum_from_memory (z,7) s = n MOD n_448)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  ARM_ADD_RETURN_NOSTACK_TAC
    BIGNUM_MOD_N448_7_EXEC BIGNUM_MOD_N448_7_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "bignum_mod_n448_7" subroutine_signatures)
    BIGNUM_MOD_N448_7_SUBROUTINE_CORRECT
    BIGNUM_MOD_N448_7_EXEC;;

let BIGNUM_MOD_N448_7_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc returnaddress.
           nonoverlapping (word pc,228) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_mod_n448_7_mc /\
                    read PC s = word pc /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc returnaddress /\
                         memaccess_inbounds e2 [x,56; z,56] [z,56]))
               (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_MOD_N448_7_EXEC);;
