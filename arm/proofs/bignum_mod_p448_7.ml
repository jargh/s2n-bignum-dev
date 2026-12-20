(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Reduction modulo p_448, the field characteristic for curve448.            *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/curve448/bignum_mod_p448_7.o";;
 ****)

let bignum_mod_p448_7_mc = define_assert_from_elf "bignum_mod_p448_7_mc" "arm/curve448/bignum_mod_p448_7.o"
[
  0xa9400c22;       (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411424;       (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  0xa9421c26;       (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&32))) *)
  0xf9401828;       (* arm_LDR X8 X1 (Immediate_Offset (word 48)) *)
  0xd2c00021;       (* arm_MOVZ X1 (word 1) 32 *)
  0xb1000449;       (* arm_ADDS X9 X2 (rvalue (word 1)) *)
  0xba1f006a;       (* arm_ADCS X10 X3 XZR *)
  0xba1f008b;       (* arm_ADCS X11 X4 XZR *)
  0xba0100ac;       (* arm_ADCS X12 X5 X1 *)
  0xba1f00cd;       (* arm_ADCS X13 X6 XZR *)
  0xba1f00ee;       (* arm_ADCS X14 X7 XZR *)
  0xba1f010f;       (* arm_ADCS X15 X8 XZR *)
  0x9a822122;       (* arm_CSEL X2 X9 X2 Condition_CS *)
  0x9a832143;       (* arm_CSEL X3 X10 X3 Condition_CS *)
  0x9a842164;       (* arm_CSEL X4 X11 X4 Condition_CS *)
  0x9a852185;       (* arm_CSEL X5 X12 X5 Condition_CS *)
  0x9a8621a6;       (* arm_CSEL X6 X13 X6 Condition_CS *)
  0x9a8721c7;       (* arm_CSEL X7 X14 X7 Condition_CS *)
  0x9a8821e8;       (* arm_CSEL X8 X15 X8 Condition_CS *)
  0xa9000c02;       (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&0))) *)
  0xa9011404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  0xa9021c06;       (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&32))) *)
  0xf9001808;       (* arm_STR X8 X0 (Immediate_Offset (word 48)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_MOD_P448_7_EXEC = ARM_MK_EXEC_RULE bignum_mod_p448_7_mc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let BIGNUM_MOD_P448_7_CORRECT = time prove
 (`!z x n pc.
      nonoverlapping (word pc,0x60) (z,8 * 7)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_mod_p448_7_mc /\
                read PC s = word pc /\
                C_ARGUMENTS [z; x] s /\
                bignum_from_memory (x,7) s = n)
           (\s. read PC s = word (pc + 0x5c) /\
                bignum_from_memory (z,7) s = n MOD p_448)
          (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                      X12; X13; X14; X15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 7)) s0` THEN

  (*** The addition of 2^224 + 1, with carry <=> x >= p_448 ***)

  ARM_ACCSTEPS_TAC BIGNUM_MOD_P448_7_EXEC (6--12) (1--12) THEN
  SUBGOAL_THEN `carry_s12 <=> p_448 <= n` SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `p_448 <= n <=> 2 EXP 448 <= n + 2 EXP 224 + 1`
    SUBST1_TAC THENL [REWRITE_TAC[p_448] THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
    EXPAND_TAC "n" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN

  (*** The final selection of the result ***)

  ARM_STEPS_TAC BIGNUM_MOD_P448_7_EXEC (13--23) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s23" THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`64 * 7`; `if p_448 <= n then &n - &p_448 else &n:real`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    ALL_TAC;
    MP_TAC(SPECL [`n:num`; `p_448`] MOD_CASES) THEN ANTS_TAC THENL
     [EXPAND_TAC "n" THEN TRANS_TAC LTE_TRANS `2 EXP (64 * 7)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN REWRITE_TAC[LENGTH] THEN
        ARITH_TAC;
        REWRITE_TAC[p_448] THEN ARITH_TAC];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB]] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  ASM_CASES_TAC `p_448 <= n` THEN
  ASM_REWRITE_TAC[BITVAL_CLAUSES; GSYM NOT_LE] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  EXPAND_TAC "n" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
  REAL_INTEGER_TAC);;

let BIGNUM_MOD_P448_7_SUBROUTINE_CORRECT = time prove
 (`!z x n pc returnaddress.
      nonoverlapping (word pc,0x60) (z,8 * 7)
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) bignum_mod_p448_7_mc /\
                read PC s = word pc /\
                read X30 s = returnaddress /\
                C_ARGUMENTS [z; x] s /\
                bignum_from_memory (x,7) s = n)
           (\s. read PC s = returnaddress /\
                bignum_from_memory (z,7) s = n MOD p_448)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  ARM_ADD_RETURN_NOSTACK_TAC BIGNUM_MOD_P448_7_EXEC
    BIGNUM_MOD_P448_7_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "bignum_mod_p448_7" subroutine_signatures)
    BIGNUM_MOD_P448_7_SUBROUTINE_CORRECT
    BIGNUM_MOD_P448_7_EXEC;;

let BIGNUM_MOD_P448_7_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc returnaddress.
           nonoverlapping (word pc,96) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_mod_p448_7_mc /\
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
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_MOD_P448_7_EXEC);;
