(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Doubling modulo p_448, the field characteristic for curve448.             *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/curve448/bignum_double_p448.o";;
 ****)

let bignum_double_p448_mc = define_assert_from_elf "bignum_double_p448_mc" "arm/curve448/bignum_double_p448.o"
[
  0xa9400c22;       (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411424;       (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  0xa9421c26;       (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&32))) *)
  0xf9401828;       (* arm_LDR X8 X1 (Immediate_Offset (word 48)) *)
  0xd37ff849;       (* arm_LSL X9 X2 1 *)
  0x93c2fc6a;       (* arm_EXTR X10 X3 X2 63 *)
  0x93c3fc8b;       (* arm_EXTR X11 X4 X3 63 *)
  0x93c4fcac;       (* arm_EXTR X12 X5 X4 63 *)
  0x93c5fccd;       (* arm_EXTR X13 X6 X5 63 *)
  0x93c6fcee;       (* arm_EXTR X14 X7 X6 63 *)
  0x93c7fd0f;       (* arm_EXTR X15 X8 X7 63 *)
  0xd37ffd01;       (* arm_LSR X1 X8 63 *)
  0xd2c00022;       (* arm_MOVZ X2 (word 1) 32 *)
  0xab020185;       (* arm_ADDS X5 X12 X2 *)
  0xba1f01a6;       (* arm_ADCS X6 X13 XZR *)
  0xba1f01c7;       (* arm_ADCS X7 X14 XZR *)
  0xba1f01e8;       (* arm_ADCS X8 X15 XZR *)
  0xba1f003f;       (* arm_ADCS XZR X1 XZR *)
  0x9a890529;       (* arm_CINC X9 X9 Condition_NE *)
  0x9a8c10ac;       (* arm_CSEL X12 X5 X12 Condition_NE *)
  0x9a8d10cd;       (* arm_CSEL X13 X6 X13 Condition_NE *)
  0x9a8e10ee;       (* arm_CSEL X14 X7 X14 Condition_NE *)
  0x9a8f110f;       (* arm_CSEL X15 X8 X15 Condition_NE *)
  0xa9002809;       (* arm_STP X9 X10 X0 (Immediate_Offset (iword (&0))) *)
  0xa901300b;       (* arm_STP X11 X12 X0 (Immediate_Offset (iword (&16))) *)
  0xa902380d;       (* arm_STP X13 X14 X0 (Immediate_Offset (iword (&32))) *)
  0xf900180f;       (* arm_STR X15 X0 (Immediate_Offset (word 48)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_DOUBLE_P448_EXEC = ARM_MK_EXEC_RULE bignum_double_p448_mc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let BIGNUM_DOUBLE_P448_CORRECT = time prove
 (`!z x n pc.
        nonoverlapping (word pc,0x70) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_double_p448_mc /\
                  read PC s = word pc /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = word (pc + 0x6c) /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s = (2 * n) MOD p_448))
          (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                      X12; X13; X14; X15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the n < p_448 assumption ***)

  ASM_CASES_TAC `n < p_448` THENL
   [ASM_REWRITE_TAC[];
    ARM_SIM_TAC BIGNUM_DOUBLE_P448_EXEC (1--27)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 7)) s0` THEN

  (*** The shift giving 2 * n = 2^448 * topbit + l ***)

  ARM_STEPS_TAC BIGNUM_DOUBLE_P448_EXEC (1--13) THEN
  ABBREV_TAC `topbit <=> bit 63 (n_6:int64)` THEN
  SUBGOAL_THEN `word_ushr (n_6:int64) 63 = word(bitval topbit)`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_USHR; BIT_WORD_BITVAL] THEN
    ONCE_REWRITE_TAC[BIT_GUARD] THEN REWRITE_TAC[DIMINDEX_64] THEN
    EXPAND_TAC "topbit" THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ABBREV_TAC
   `l = bignum_of_wordlist
     [word_shl n_0 1;
      word_subword ((word_join:int64->int64->int128) n_1 n_0) (63,64);
      word_subword ((word_join:int64->int64->int128) n_2 n_1) (63,64);
      word_subword ((word_join:int64->int64->int128) n_3 n_2) (63,64);
      word_subword ((word_join:int64->int64->int128) n_4 n_3) (63,64);
      word_subword ((word_join:int64->int64->int128) n_5 n_4) (63,64);
      word_subword ((word_join:int64->int64->int128) n_6 n_5) (63,64)]` THEN
  SUBGOAL_THEN `2 EXP 448 * bitval topbit + l = 2 * n` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["l"; "n"; "topbit"] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN

  (*** The addition of 2^224 to l and the comparison 2 * n < p_448 ***)

  ARM_ACCSTEPS_TAC BIGNUM_DOUBLE_P448_EXEC (14--17) (14--17) THEN
  ARM_STEPS_TAC BIGNUM_DOUBLE_P448_EXEC [18] THEN
  SUBGOAL_THEN
   `val(word_add (word (bitval topbit)) (word (bitval carry_s17)):int64) = 0 <=>
    2 * n < p_448`
  (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [REWRITE_TAC[VAL_WORD_ADD_CASES; VAL_WORD_BITVAL; DIMINDEX_64] THEN
    SIMP_TAC[ADD_EQ_0; BITVAL_EQ_0; BITVAL_BOUND; ARITH_RULE
     `a <= 1 /\ b <= 1 ==> a + b < 2 EXP 64`] THEN
    SUBGOAL_THEN `carry_s17 <=> 2 EXP 448 <= l + 2 EXP 224` SUBST1_TAC THENL
     [MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
      EXPAND_TAC "l" THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `2 EXP 448 * bitval topbit + l = 2 * n` THEN
    ASM_CASES_TAC `topbit:bool` THEN
    ASM_REWRITE_TAC[BITVAL_CLAUSES; MULT_CLAUSES; ADD_CLAUSES] THENL
     [REWRITE_TAC[p_448] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[ARITH_RULE
       `2 EXP 448 <= 2 * n + 2 EXP 224 <=> 2 EXP 447 <= n + 2 EXP 223`] THEN
      REWRITE_TAC[p_448] THEN ARITH_TAC];
    ALL_TAC] THEN

  (*** The increment of the even bottom word cannot wrap ***)

  SUBGOAL_THEN
   `val(word_add (word_shl (n_0:int64) 1) (word 1)) = val(word_shl n_0 1) + 1`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_1; VAL_WORD_SHL; DIMINDEX_64] THEN
    MATCH_MP_TAC MOD_LT THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 1 * 2 EXP 63`; MOD_MULT2] THEN
    REWRITE_TAC[MOD_MOD_REFL] THEN
    MP_TAC(SPECL [`val(n_0:int64)`; `2 EXP 63`] MOD_LT_EQ) THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** The final selection and the proof of the result ***)

  ARM_STEPS_TAC BIGNUM_DOUBLE_P448_EXEC (19--27) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s27" THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`64 * 7`;
    `if 2 * n < p_448 then &(2 * n) else &(2 * n) - &p_448:real`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    ALL_TAC;
    ASM_SIMP_TAC[MULT_2; MOD_ADD_CASES] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; GSYM NOT_LT]] THEN
  REWRITE_TAC[GSYM NOT_LT] THEN
  ABBREV_TAC `q <=> 2 * n < p_448` THEN
  UNDISCH_THEN `2 EXP 448 * bitval topbit + l = 2 * n`
   (SUBST1_TAC o SYM) THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  EXPAND_TAC "l" THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; bignum_of_wordlist] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[BITVAL_CLAUSES] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES; p_448] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REAL_INTEGER_TAC);;

let BIGNUM_DOUBLE_P448_SUBROUTINE_CORRECT = time prove
 (`!z x n pc returnaddress.
        nonoverlapping (word pc,0x70) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_double_p448_mc /\
                  read PC s = word pc /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = returnaddress /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s = (2 * n) MOD p_448))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  ARM_ADD_RETURN_NOSTACK_TAC BIGNUM_DOUBLE_P448_EXEC
    BIGNUM_DOUBLE_P448_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "bignum_double_p448" subroutine_signatures)
    BIGNUM_DOUBLE_P448_SUBROUTINE_CORRECT
    BIGNUM_DOUBLE_P448_EXEC;;

let BIGNUM_DOUBLE_P448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc returnaddress.
           nonoverlapping (word pc,112) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_double_p448_mc /\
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
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_DOUBLE_P448_EXEC);;
