(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Multiplication modulo p_448 of a single word and a 7-word bignum.         *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/curve448/bignum_cmul_p448.o";;
 ****)

let bignum_cmul_p448_mc = define_assert_from_elf "bignum_cmul_p448_mc" "arm/curve448/bignum_cmul_p448.o"
[
  0xa9401043;       (* arm_LDP X3 X4 X2 (Immediate_Offset (iword (&0))) *)
  0xa9411845;       (* arm_LDP X5 X6 X2 (Immediate_Offset (iword (&16))) *)
  0xa9422047;       (* arm_LDP X7 X8 X2 (Immediate_Offset (iword (&32))) *)
  0xf9401849;       (* arm_LDR X9 X2 (Immediate_Offset (word 48)) *)
  0x9b037c2a;       (* arm_MUL X10 X1 X3 *)
  0x9b047c2b;       (* arm_MUL X11 X1 X4 *)
  0x9b057c2c;       (* arm_MUL X12 X1 X5 *)
  0x9b067c2d;       (* arm_MUL X13 X1 X6 *)
  0x9b077c2e;       (* arm_MUL X14 X1 X7 *)
  0x9b087c2f;       (* arm_MUL X15 X1 X8 *)
  0x9b097c22;       (* arm_MUL X2 X1 X9 *)
  0x9bc37c23;       (* arm_UMULH X3 X1 X3 *)
  0x9bc47c24;       (* arm_UMULH X4 X1 X4 *)
  0x9bc57c25;       (* arm_UMULH X5 X1 X5 *)
  0x9bc67c26;       (* arm_UMULH X6 X1 X6 *)
  0x9bc77c27;       (* arm_UMULH X7 X1 X7 *)
  0x9bc87c28;       (* arm_UMULH X8 X1 X8 *)
  0x9bc97c21;       (* arm_UMULH X1 X1 X9 *)
  0x91000421;       (* arm_ADD X1 X1 (rvalue (word 1)) *)
  0xab03016b;       (* arm_ADDS X11 X11 X3 *)
  0xba04018c;       (* arm_ADCS X12 X12 X4 *)
  0xba0501ad;       (* arm_ADCS X13 X13 X5 *)
  0xba0601ce;       (* arm_ADCS X14 X14 X6 *)
  0xba0701ef;       (* arm_ADCS X15 X15 X7 *)
  0xba080042;       (* arm_ADCS X2 X2 X8 *)
  0x9a1f0021;       (* arm_ADC X1 X1 XZR *)
  0xd3607c23;       (* arm_LSL X3 X1 32 *)
  0xd360fc24;       (* arm_LSR X4 X1 32 *)
  0xd2c00025;       (* arm_MOVZ X5 (word 1) 32 *)
  0xab01014a;       (* arm_ADDS X10 X10 X1 *)
  0xba1f016b;       (* arm_ADCS X11 X11 XZR *)
  0xba1f018c;       (* arm_ADCS X12 X12 XZR *)
  0xba0301ad;       (* arm_ADCS X13 X13 X3 *)
  0xba0401ce;       (* arm_ADCS X14 X14 X4 *)
  0xba1f01ef;       (* arm_ADCS X15 X15 XZR *)
  0xba1f0042;       (* arm_ADCS X2 X2 XZR *)
  0x9a9f30a5;       (* arm_CSEL X5 X5 XZR Condition_CC *)
  0xfa1f014a;       (* arm_SBCS X10 X10 XZR *)
  0xfa1f016b;       (* arm_SBCS X11 X11 XZR *)
  0xfa1f018c;       (* arm_SBCS X12 X12 XZR *)
  0xfa0501ad;       (* arm_SBCS X13 X13 X5 *)
  0xfa1f01ce;       (* arm_SBCS X14 X14 XZR *)
  0xfa1f01ef;       (* arm_SBCS X15 X15 XZR *)
  0xda1f0042;       (* arm_SBC X2 X2 XZR *)
  0xa9002c0a;       (* arm_STP X10 X11 X0 (Immediate_Offset (iword (&0))) *)
  0xa901340c;       (* arm_STP X12 X13 X0 (Immediate_Offset (iword (&16))) *)
  0xa9023c0e;       (* arm_STP X14 X15 X0 (Immediate_Offset (iword (&32))) *)
  0xf9001802;       (* arm_STR X2 X0 (Immediate_Offset (word 48)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_CMUL_P448_EXEC = ARM_MK_EXEC_RULE bignum_cmul_p448_mc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let VAL_WORD_SHL_USHR_32 = prove
 (`!x:int64.
        &(val(word_shl x 32)):real =
        &2 pow 32 * &(val x) - &2 pow 64 * &(val(word_ushr x 32))`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_SHL; VAL_WORD_USHR; DIMINDEX_64] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP 32 * 2 EXP 32`; MOD_MULT2] THEN
  MP_TAC(SPECL [`val(x:int64)`; `2 EXP 32`] DIVISION) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

let BIGNUM_CMUL_P448_CORRECT = time prove
 (`!z c x a pc.
        nonoverlapping (word pc,0xc4) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_cmul_p448_mc /\
                  read PC s = word pc /\
                  C_ARGUMENTS [z; c; x] s /\
                  bignum_from_memory (x,7) s = a)
             (\s. read PC s = word (pc + 0xc0) /\
                  bignum_from_memory (z,7) s = (val c * a) MOD p_448)
             (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                         X12; X13; X14; X15] ,,
              MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
              MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `c:int64`; `x:int64`; `a:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  BIGNUM_DIGITIZE_TAC "x_" `bignum_from_memory (x,7) s0` THEN

  (*** The initial multiply c * a = l + 2^448 * h, and h + 1 for the fold ***)

  ARM_ACCSTEPS_TAC BIGNUM_CMUL_P448_EXEC (5--26) (1--26) THEN
  ABBREV_TAC `h = val(mulhi_s11:int64) + bitval carry_s25` THEN
  ABBREV_TAC
   `l = bignum_of_wordlist
         [mullo_s5; sum_s20; sum_s21; sum_s22; sum_s23; sum_s24; sum_s25]` THEN
  SUBGOAL_THEN `l + 2 EXP 448 * h = val(c:int64) * a` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["h"; "l"; "a"] THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `l < 2 EXP 448 /\ h + 1 < 2 EXP 64` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [EXPAND_TAC "l" THEN MATCH_MP_TAC(ARITH_RULE
       `n < 2 EXP (64 * 7) ==> n < 2 EXP 448`) THEN
      MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
      REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      DISCH_TAC] THEN
    SUBGOAL_THEN `a < 2 EXP 448` ASSUME_TAC THENL
     [EXPAND_TAC "a" THEN MP_TAC(SPEC `x_6:int64` VAL_BOUND_64) THEN
      MAP_EVERY (fun t -> MP_TAC(SPEC t VAL_BOUND_64))
       [`x_0:int64`; `x_1:int64`; `x_2:int64`; `x_3:int64`;
        `x_4:int64`; `x_5:int64`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `val(c:int64) * a <= (2 EXP 64 - 1) * (2 EXP 448 - 1)`
    MP_TAC THENL
     [MATCH_MP_TAC LE_MULT2 THEN MP_TAC(SPEC `c:int64` VAL_BOUND_64) THEN
      UNDISCH_TAC `a < 2 EXP 448` THEN ARITH_TAC;
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check
       (can (term_match [] `l + 2 EXP 448 * h = n`) o concl)) THEN
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `h + 1 = val(sum_s26:int64)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`64`; `&0:real`] THEN
    REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      UNDISCH_TAC `h + 1 < 2 EXP 64` THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      BOUNDER_TAC[];
      REWRITE_TAC[INTEGER_CLOSED];
      ALL_TAC] THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The fold, adding (2^224 + 1) * (h + 1) to l ***)

  ARM_ACCSTEPS_TAC BIGNUM_CMUL_P448_EXEC [30;31;32;33;34;35;36] (27--36) THEN
  SUBGOAL_THEN
   `2 EXP 448 <=
    l + val(sum_s26:int64) +
    2 EXP 192 * val(word_shl (sum_s26:int64) 32) +
    2 EXP 256 * val(word_ushr (sum_s26:int64) 32) <=>
    carry_s36`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
    EXPAND_TAC "l" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p_448 <= l + h * (2 EXP 224 + 1) <=> carry_s36`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_ADD;
                GSYM REAL_OF_NUM_MUL; GSYM REAL_OF_NUM_POW] THEN
    REWRITE_TAC[VAL_WORD_SHL_USHR_32] THEN
    REWRITE_TAC[SYM(ASSUME `h + 1 = val(sum_s26:int64)`)] THEN
    REWRITE_TAC[p_448; GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN

  (*** The final optional subtraction of 2^224 + 1 ***)

  ARM_ACCSTEPS_TAC BIGNUM_CMUL_P448_EXEC [38;39;40;41;42;43;44] (37--48) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s48" THEN

  SUBGOAL_THEN
   `(val(c:int64) * a) MOD p_448 = (l + h * (2 EXP 224 + 1)) MOD p_448`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
       [SYM(check (can (term_match [] `l + 2 EXP 448 * h = n`) o concl) th)]) THEN
    REWRITE_TAC[GSYM CONG] THEN MATCH_MP_TAC(NUMBER_RULE
     `(a == b) (mod p) ==> (l + a * h == l + h * b) (mod p)`) THEN
    REWRITE_TAC[CONG; p_448] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQUAL_FROM_CONGRUENT_MOD_MOD THEN
  MAP_EVERY EXISTS_TAC
   [`64 * 7`;
    `if p_448 <= l + h * (2 EXP 224 + 1)
     then &(l + h * (2 EXP 224 + 1)) - &p_448
     else &(l + h * (2 EXP 224 + 1)):real`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    ALL_TAC;
    MP_TAC(SPECL [`l + h * (2 EXP 224 + 1)`; `p_448`] MOD_CASES) THEN
    ANTS_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`l < 2 EXP 448`; `h + 1 < 2 EXP 64`] THEN
      REWRITE_TAC[p_448] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    FIRST_ASSUM ACCEPT_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  REWRITE_TAC[VAL_WORD_SHL_USHR_32] THEN
  REWRITE_TAC[SYM(ASSUME `h + 1 = val(sum_s26:int64)`)] THEN
  REWRITE_TAC[ASSUME `p_448 <= l + h * (2 EXP 224 + 1) <=> carry_s36`] THEN
  BOOL_CASES_TAC `carry_s36:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  EXPAND_TAC "l" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
  REAL_INTEGER_TAC);;

let BIGNUM_CMUL_P448_SUBROUTINE_CORRECT = time prove
 (`!z c x a pc returnaddress.
        nonoverlapping (word pc,0xc4) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_cmul_p448_mc /\
                  read PC s = word pc /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [z; c; x] s /\
                  bignum_from_memory (x,7) s = a)
             (\s. read PC s = returnaddress /\
                  bignum_from_memory (z,7) s = (val c * a) MOD p_448)
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [memory :> bignum(z,7)])`,
  ARM_ADD_RETURN_NOSTACK_TAC BIGNUM_CMUL_P448_EXEC BIGNUM_CMUL_P448_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "bignum_cmul_p448" subroutine_signatures)
    BIGNUM_CMUL_P448_SUBROUTINE_CORRECT
    BIGNUM_CMUL_P448_EXEC;;

let BIGNUM_CMUL_P448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z c x pc returnaddress.
           nonoverlapping (word pc,196) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_cmul_p448_mc /\
                    read PC s = word pc /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; c; x] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc returnaddress /\
                         memaccess_inbounds e2 [x,56; z,56] [z,56]))
               (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_CMUL_P448_EXEC);;
