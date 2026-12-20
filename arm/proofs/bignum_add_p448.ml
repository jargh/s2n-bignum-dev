(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Addition modulo p_448, the field characteristic for curve448.             *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/curve448/bignum_add_p448.o";;
 ****)

let bignum_add_p448_mc = define_assert_from_elf "bignum_add_p448_mc" "arm/curve448/bignum_add_p448.o"
[
  0xa9419c26;       (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&24))) *)
  0xa942a428;       (* arm_LDP X8 X9 X1 (Immediate_Offset (iword (&40))) *)
  0xd2c0002c;       (* arm_MOVZ X12 (word 1) 32 *)
  0xab0c00c6;       (* arm_ADDS X6 X6 X12 *)
  0xba1f00e7;       (* arm_ADCS X7 X7 XZR *)
  0xba1f0108;       (* arm_ADCS X8 X8 XZR *)
  0x9a1f0129;       (* arm_ADC X9 X9 XZR *)
  0xa9401023;       (* arm_LDP X3 X4 X1 (Immediate_Offset (iword (&0))) *)
  0xf9400825;       (* arm_LDR X5 X1 (Immediate_Offset (word 16)) *)
  0xa9402c4a;       (* arm_LDP X10 X11 X2 (Immediate_Offset (iword (&0))) *)
  0xeb1f03ff;       (* arm_CMP XZR XZR *)
  0xba0a0063;       (* arm_ADCS X3 X3 X10 *)
  0xba0b0084;       (* arm_ADCS X4 X4 X11 *)
  0xa9412c4a;       (* arm_LDP X10 X11 X2 (Immediate_Offset (iword (&16))) *)
  0xba0a00a5;       (* arm_ADCS X5 X5 X10 *)
  0xba0b00c6;       (* arm_ADCS X6 X6 X11 *)
  0xa9422c4a;       (* arm_LDP X10 X11 X2 (Immediate_Offset (iword (&32))) *)
  0xba0a00e7;       (* arm_ADCS X7 X7 X10 *)
  0xba0b0108;       (* arm_ADCS X8 X8 X11 *)
  0xf940184a;       (* arm_LDR X10 X2 (Immediate_Offset (word 48)) *)
  0xba0a0129;       (* arm_ADCS X9 X9 X10 *)
  0x9a9f318c;       (* arm_CSEL X12 X12 XZR Condition_CC *)
  0xfa1f0063;       (* arm_SBCS X3 X3 XZR *)
  0xfa1f0084;       (* arm_SBCS X4 X4 XZR *)
  0xfa1f00a5;       (* arm_SBCS X5 X5 XZR *)
  0xfa0c00c6;       (* arm_SBCS X6 X6 X12 *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xfa1f0108;       (* arm_SBCS X8 X8 XZR *)
  0xda1f0129;       (* arm_SBC X9 X9 XZR *)
  0xa9001003;       (* arm_STP X3 X4 X0 (Immediate_Offset (iword (&0))) *)
  0xa9011805;       (* arm_STP X5 X6 X0 (Immediate_Offset (iword (&16))) *)
  0xa9022007;       (* arm_STP X7 X8 X0 (Immediate_Offset (iword (&32))) *)
  0xf9001809;       (* arm_STR X9 X0 (Immediate_Offset (word 48)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_ADD_P448_EXEC = ARM_MK_EXEC_RULE bignum_add_p448_mc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let BIGNUM_ADD_P448_CORRECT = time prove
 (`!z x y m n pc.
        nonoverlapping (word pc,0x88) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_add_p448_mc /\
                  read PC s = word pc /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,7) s = m /\
                  bignum_from_memory (y,7) s = n)
             (\s. read PC s = word (pc + 0x84) /\
                  (m < p_448 /\ n < p_448
                   ==> bignum_from_memory (z,7) s = (m + n) MOD p_448))
          (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10; X11; X12] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `x:int64`; `y:int64`; `m:num`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN

  (*** Globalize the m < p_448 /\ n < p_448 assumption ***)

  ASM_CASES_TAC `m < p_448 /\ n < p_448` THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC);
    ARM_SIM_TAC BIGNUM_ADD_P448_EXEC (1--33)] THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "m_" `read (memory :> bytes (x,8 * 7)) s0` THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (y,8 * 7)) s0` THEN

  (*** The initial addition of 2^224 to x, which does not overflow ***)

  ARM_ACCSTEPS_TAC BIGNUM_ADD_P448_EXEC [4;5;6;7] (1--7) THEN
  SUBGOAL_THEN
   `bignum_of_wordlist[m_0;m_1;m_2;sum_s4;sum_s5;sum_s6;sum_s7] =
    m + 2 EXP 224`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      BOUNDER_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0] THEN
      UNDISCH_TAC `m < p_448` THEN REWRITE_TAC[p_448] THEN ARITH_TAC;
      REWRITE_TAC[INTEGER_CLOSED]] THEN
    EXPAND_TAC "m" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ALL_TAC] THEN

  (*** The main addition of y + 1, with carry <=> x + y >= p_448 ***)

  ARM_ACCSTEPS_TAC BIGNUM_ADD_P448_EXEC [12;13;15;16;18;19;21] (8--21) THEN
  SUBGOAL_THEN `carry_s21 <=> p_448 <= m + n` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN
     `p_448 <= m + n <=>
      2 EXP 448 <=
      bignum_of_wordlist[m_0;m_1;m_2;sum_s4;sum_s5;sum_s6;sum_s7] + n + 1`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[p_448] THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** The final optional subtraction of 2^224 + 1 ***)

  ARM_ACCSTEPS_TAC BIGNUM_ADD_P448_EXEC (23--29) (22--33) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s33" THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`64 * 7`;
    `if p_448 <= m + n then &(m + n) - &p_448 else &(m + n):real`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    ALL_TAC;
    ASM_SIMP_TAC[MOD_ADD_CASES; GSYM NOT_LE; COND_SWAP] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB]] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_CASES_TAC `p_448 <= m + n` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; GSYM NOT_LE] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  MAP_EVERY EXPAND_TAC ["m"; "n"] THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
  REAL_INTEGER_TAC);;

let BIGNUM_ADD_P448_SUBROUTINE_CORRECT = time prove
 (`!z x y m n pc returnaddress.
        nonoverlapping (word pc,0x88) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_add_p448_mc /\
                  read PC s = word pc /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [z; x; y] s /\
                  bignum_from_memory (x,7) s = m /\
                  bignum_from_memory (y,7) s = n)
             (\s. read PC s = returnaddress /\
                  (m < p_448 /\ n < p_448
                   ==> bignum_from_memory (z,7) s = (m + n) MOD p_448))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  ARM_ADD_RETURN_NOSTACK_TAC BIGNUM_ADD_P448_EXEC BIGNUM_ADD_P448_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "bignum_add_p448" subroutine_signatures)
    BIGNUM_ADD_P448_SUBROUTINE_CORRECT
    BIGNUM_ADD_P448_EXEC;;

let BIGNUM_ADD_P448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x y pc returnaddress.
           nonoverlapping (word pc,136) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_add_p448_mc /\
                    read PC s = word pc /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; x; y] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x y z pc returnaddress /\
                         memaccess_inbounds e2 [x,56; y,56; z,56] [z,56]))
               (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_ADD_P448_EXEC);;
