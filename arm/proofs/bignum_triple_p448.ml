(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Tripling modulo p_448, the field characteristic for curve448.             *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/curve448/bignum_triple_p448.o";;
 ****)

let bignum_triple_p448_mc = define_assert_from_elf "bignum_triple_p448_mc" "arm/curve448/bignum_triple_p448.o"
[
  0xa9400c22;       (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411424;       (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  0xa9421c26;       (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&32))) *)
  0xf9401828;       (* arm_LDR X8 X1 (Immediate_Offset (word 48)) *)
  0xd37ffd01;       (* arm_LSR X1 X8 63 *)
  0x91000421;       (* arm_ADD X1 X1 (rvalue (word 1)) *)
  0xab020449;       (* arm_ADDS X9 X2 (Shiftedreg X2 LSL 1) *)
  0x93c2fc6a;       (* arm_EXTR X10 X3 X2 63 *)
  0xba03014a;       (* arm_ADCS X10 X10 X3 *)
  0x93c3fc8b;       (* arm_EXTR X11 X4 X3 63 *)
  0xba04016b;       (* arm_ADCS X11 X11 X4 *)
  0x93c4fcac;       (* arm_EXTR X12 X5 X4 63 *)
  0xba05018c;       (* arm_ADCS X12 X12 X5 *)
  0x93c5fccd;       (* arm_EXTR X13 X6 X5 63 *)
  0xba0601ad;       (* arm_ADCS X13 X13 X6 *)
  0x93c6fcee;       (* arm_EXTR X14 X7 X6 63 *)
  0xba0701ce;       (* arm_ADCS X14 X14 X7 *)
  0x93c7fd0f;       (* arm_EXTR X15 X8 X7 63 *)
  0xba0801ef;       (* arm_ADCS X15 X15 X8 *)
  0x9a1f0021;       (* arm_ADC X1 X1 XZR *)
  0xd3607c22;       (* arm_LSL X2 X1 32 *)
  0xd2c00023;       (* arm_MOVZ X3 (word 1) 32 *)
  0xab010129;       (* arm_ADDS X9 X9 X1 *)
  0xba1f014a;       (* arm_ADCS X10 X10 XZR *)
  0xba1f016b;       (* arm_ADCS X11 X11 XZR *)
  0xba02018c;       (* arm_ADCS X12 X12 X2 *)
  0xba1f01ad;       (* arm_ADCS X13 X13 XZR *)
  0xba1f01ce;       (* arm_ADCS X14 X14 XZR *)
  0xba1f01ef;       (* arm_ADCS X15 X15 XZR *)
  0x9a9f3062;       (* arm_CSEL X2 X3 XZR Condition_CC *)
  0xfa1f0129;       (* arm_SBCS X9 X9 XZR *)
  0xfa1f014a;       (* arm_SBCS X10 X10 XZR *)
  0xfa1f016b;       (* arm_SBCS X11 X11 XZR *)
  0xfa02018c;       (* arm_SBCS X12 X12 X2 *)
  0xfa1f01ad;       (* arm_SBCS X13 X13 XZR *)
  0xfa1f01ce;       (* arm_SBCS X14 X14 XZR *)
  0xda1f01ef;       (* arm_SBC X15 X15 XZR *)
  0xa9002809;       (* arm_STP X9 X10 X0 (Immediate_Offset (iword (&0))) *)
  0xa901300b;       (* arm_STP X11 X12 X0 (Immediate_Offset (iword (&16))) *)
  0xa902380d;       (* arm_STP X13 X14 X0 (Immediate_Offset (iword (&32))) *)
  0xf900180f;       (* arm_STR X15 X0 (Immediate_Offset (word 48)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_TRIPLE_P448_EXEC = ARM_MK_EXEC_RULE bignum_triple_p448_mc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let BIGNUM_TRIPLE_P448_CORRECT = time prove
 (`!z x n pc.
        nonoverlapping (word pc,0xa8) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_triple_p448_mc /\
                  read PC s = word pc /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = word (pc + 0xa4) /\
                  bignum_from_memory (z,7) s = (3 * n) MOD p_448)
          (MAYCHANGE [PC; X1; X2; X3; X4; X5; X6; X7; X8; X9; X10; X11;
                      X12; X13; X14; X15] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 7)) s0` THEN

  (*** The doubling 2 * n = 2^448 * topbit + d by shifting ***)

  ARM_STEPS_TAC BIGNUM_TRIPLE_P448_EXEC (1--6) THEN
  ABBREV_TAC `topbit <=> bit 63 (n_6:int64)` THEN
  SUBGOAL_THEN `word_ushr (n_6:int64) 63 = word(bitval topbit)`
  SUBST_ALL_TAC THENL
   [REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_USHR; BIT_WORD_BITVAL] THEN
    ONCE_REWRITE_TAC[BIT_GUARD] THEN REWRITE_TAC[DIMINDEX_64] THEN
    EXPAND_TAC "topbit" THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ABBREV_TAC
   `d = bignum_of_wordlist
     [word_shl n_0 1;
      word_subword ((word_join:int64->int64->int128) n_1 n_0) (63,64);
      word_subword ((word_join:int64->int64->int128) n_2 n_1) (63,64);
      word_subword ((word_join:int64->int64->int128) n_3 n_2) (63,64);
      word_subword ((word_join:int64->int64->int128) n_4 n_3) (63,64);
      word_subword ((word_join:int64->int64->int128) n_5 n_4) (63,64);
      word_subword ((word_join:int64->int64->int128) n_6 n_5) (63,64)]` THEN
  SUBGOAL_THEN `2 EXP 448 * bitval topbit + d = 2 * n` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["d"; "n"; "topbit"] THEN
    REWRITE_TAC[bignum_of_wordlist] THEN CONV_TAC WORD_BLAST;
    ALL_TAC] THEN

  (*** The tripling 3 * n = l + 2^448 * h, and h + 1 for the fold ***)

  ARM_ACCSTEPS_TAC BIGNUM_TRIPLE_P448_EXEC [7;9;11;13;15;17;19;20] (7--20) THEN
  ABBREV_TAC `h = bitval topbit + bitval carry_s19` THEN
  ABBREV_TAC
   `l = bignum_of_wordlist
         [sum_s7; sum_s9; sum_s11; sum_s13; sum_s15; sum_s17; sum_s19]` THEN
  SUBGOAL_THEN
   `l + 2 EXP 448 * h = 3 * n /\ l < 2 EXP 448 /\ h <= 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `2 EXP 448 * bitval topbit + d = 2 * n` THEN
      MAP_EVERY EXPAND_TAC ["d"; "h"; "l"; "n"] THEN
      REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
      ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_ARITH_TAC;
      EXPAND_TAC "l" THEN MATCH_MP_TAC(ARITH_RULE
       `n < 2 EXP (64 * 7) ==> n < 2 EXP 448`) THEN
      MATCH_MP_TAC BIGNUM_OF_WORDLIST_BOUND THEN
      REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      EXPAND_TAC "h" THEN
      MP_TAC(SPEC `topbit:bool` BITVAL_BOUND) THEN
      MP_TAC(SPEC `carry_s19:bool` BITVAL_BOUND) THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `h + 1 = val(sum_s20:int64)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
    MAP_EVERY EXISTS_TAC [`64`; `&0:real`] THEN
    EXPAND_TAC "h" THEN REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN
    REPEAT CONJ_TAC THEN TRY(BOUNDER_TAC[]) THEN
    REWRITE_TAC[INTEGER_CLOSED] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
    REWRITE_TAC[VAL_WORD_BITVAL] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REAL_INTEGER_TAC;
    ACCUMULATOR_POP_ASSUM_LIST(K ALL_TAC)] THEN

  (*** The fold, adding (2^224 + 1) * (h + 1) to l ***)

  ARM_ACCSTEPS_TAC BIGNUM_TRIPLE_P448_EXEC [23;24;25;26;27;28;29] (21--29) THEN
  SUBGOAL_THEN
   `2 EXP 448 <= l + val(sum_s20:int64) +
                 2 EXP 192 * val(word_shl (sum_s20:int64) 32) <=> carry_s29`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC FLAG_FROM_CARRY_LE THEN EXISTS_TAC `448` THEN
    EXPAND_TAC "l" THEN
    REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    ACCUMULATOR_ASSUM_LIST(MP_TAC o end_itlist CONJ o DECARRY_RULE) THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN BOUNDER_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_shl (sum_s20:int64) 32) = 2 EXP 32 * (h + 1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SHL; DIMINDEX_64] THEN
    SUBST1_TAC(SYM(ASSUME `h + 1 = val(sum_s20:int64)`)) THEN
    MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `h <= 2` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p_448 <= l + h * (2 EXP 224 + 1) <=> carry_s29`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC RAND_CONV [SYM th]) THEN
    REWRITE_TAC[ASSUME
     `val(word_shl (sum_s20:int64) 32) = 2 EXP 32 * (h + 1)`] THEN
    REWRITE_TAC[SYM(ASSUME `h + 1 = val(sum_s20:int64)`)] THEN
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    ALL_TAC] THEN

  (*** The final optional subtraction of 2^224 + 1 ***)

  ARM_ACCSTEPS_TAC BIGNUM_TRIPLE_P448_EXEC [31;32;33;34;35;36;37] (30--41) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCARD_STATE_TAC "s41" THEN

  SUBGOAL_THEN `(3 * n) MOD p_448 = (l + h * (2 EXP 224 + 1)) MOD p_448`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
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
     [MAP_EVERY UNDISCH_TAC [`l < 2 EXP 448`; `h <= 2`] THEN
      REWRITE_TAC[p_448] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM NOT_LE; COND_SWAP] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_OF_NUM_SUB THEN
    FIRST_ASSUM ACCEPT_TAC] THEN
  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  REWRITE_TAC[ASSUME
   `val(word_shl (sum_s20:int64) 32) = 2 EXP 32 * (h + 1)`] THEN
  REWRITE_TAC[SYM(ASSUME `h + 1 = val(sum_s20:int64)`)] THEN
  REWRITE_TAC[ASSUME `p_448 <= l + h * (2 EXP 224 + 1) <=> carry_s29`] THEN
  BOOL_CASES_TAC `carry_s29:bool` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  EXPAND_TAC "l" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
  REAL_INTEGER_TAC);;

let BIGNUM_TRIPLE_P448_SUBROUTINE_CORRECT = time prove
 (`!z x n pc returnaddress.
        nonoverlapping (word pc,0xa8) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_triple_p448_mc /\
                  read PC s = word pc /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = returnaddress /\
                  bignum_from_memory (z,7) s = (3 * n) MOD p_448)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  ARM_ADD_RETURN_NOSTACK_TAC BIGNUM_TRIPLE_P448_EXEC
    BIGNUM_TRIPLE_P448_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "bignum_triple_p448" subroutine_signatures)
    BIGNUM_TRIPLE_P448_SUBROUTINE_CORRECT
    BIGNUM_TRIPLE_P448_EXEC;;

let BIGNUM_TRIPLE_P448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc returnaddress.
           nonoverlapping (word pc,168) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_triple_p448_mc /\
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
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_TRIPLE_P448_EXEC);;
