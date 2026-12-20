(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Halving modulo p_448, the field characteristic for curve448.              *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/curve448/bignum_half_p448.o";;
 ****)

let bignum_half_p448_mc = define_assert_from_elf "bignum_half_p448_mc" "arm/curve448/bignum_half_p448.o"
[
  0xa9400c22;       (* arm_LDP X2 X3 X1 (Immediate_Offset (iword (&0))) *)
  0xa9411424;       (* arm_LDP X4 X5 X1 (Immediate_Offset (iword (&16))) *)
  0xa9421c26;       (* arm_LDP X6 X7 X1 (Immediate_Offset (iword (&32))) *)
  0xf9401828;       (* arm_LDR X8 X1 (Immediate_Offset (word 48)) *)
  0xd341004a;       (* arm_LSL X10 X2 63 *)
  0x93c80449;       (* arm_EXTR X9 X2 X8 1 *)
  0x93c20462;       (* arm_EXTR X2 X3 X2 1 *)
  0x93c30483;       (* arm_EXTR X3 X4 X3 1 *)
  0x93c404a4;       (* arm_EXTR X4 X5 X4 1 *)
  0x93c504c5;       (* arm_EXTR X5 X6 X5 1 *)
  0x93c604e6;       (* arm_EXTR X6 X7 X6 1 *)
  0x93c70507;       (* arm_EXTR X7 X8 X7 1 *)
  0xeb4a80a5;       (* arm_SUBS X5 X5 (Shiftedreg X10 LSR 32) *)
  0xfa1f00c6;       (* arm_SBCS X6 X6 XZR *)
  0xfa1f00e7;       (* arm_SBCS X7 X7 XZR *)
  0xda1f0128;       (* arm_SBC X8 X9 XZR *)
  0xa9000c02;       (* arm_STP X2 X3 X0 (Immediate_Offset (iword (&0))) *)
  0xa9011404;       (* arm_STP X4 X5 X0 (Immediate_Offset (iword (&16))) *)
  0xa9021c06;       (* arm_STP X6 X7 X0 (Immediate_Offset (iword (&32))) *)
  0xf9001808;       (* arm_STR X8 X0 (Immediate_Offset (word 48)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_HALF_P448_EXEC = ARM_MK_EXEC_RULE bignum_half_p448_mc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let VAL_WORD_SUBWORD_JOIN_1 = prove
 (`!(h:int64) (l:int64).
        &(val(word_subword (word_join h l:int128) (1,64):int64)):real =
        (&(val l) - &(bitval(bit 0 l)) + &2 pow 64 * &(bitval(bit 0 h))) / &2`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[VAL_WORD_SUBWORD_JOIN; DIMINDEX_64; ARITH_LE; ARITH_LT] THEN
  REWRITE_TAC[GSYM VAL_MOD_2] THEN
  MP_TAC(SPEC `h:int64` VAL_BOUND_64) THEN MP_TAC(SPEC `l:int64` VAL_BOUND_64) THEN
  SPEC_TAC(`val(h:int64)`,`h:num`) THEN SPEC_TAC(`val(l:int64)`,`l:num`) THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:num`; `2`] DIVISION) THEN
  MP_TAC(SPECL [`l:num`; `2`] DIVISION) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  ABBREV_TAC `a = h DIV 2` THEN ABBREV_TAC `b = h MOD 2` THEN
  ABBREV_TAC `c = l DIV 2` THEN ABBREV_TAC `d = l MOD 2` THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(2 EXP 64 * h + l) DIV 2 EXP 1 = 2 EXP 64 * a + 2 EXP 63 * b + c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `d:num` THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(2 EXP 64 * a + 2 EXP 63 * b + c) MOD 2 EXP 64 = 2 EXP 63 * b + c`
  SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `a:num` THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `l = c * 2 + d` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_CLAUSES] THEN REAL_ARITH_TAC);;

let BIGNUM_HALF_P448_LEMMA = prove
 (`!n r b. n < p_448 /\ b <= 1 /\ 2 * r = n + b * p_448
           ==> r = (inverse_mod p_448 2 * n) MOD p_448`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[MOD_UNIQUE] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`n < p_448`; `b <= 1`; `2 * r = n + b * p_448`] THEN
    REWRITE_TAC[p_448] THEN ARITH_TAC;
    MATCH_MP_TAC(NUMBER_RULE
     `(2 * i == 1) (mod p) /\ (2 * r == n) (mod p) ==> (i * n == r) (mod p)`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[INVERSE_MOD_RMUL_EQ; COPRIME_2; p_448] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ASM_REWRITE_TAC[] THEN CONV_TAC NUMBER_RULE]]);;

let BIGNUM_HALF_P448_CORRECT = time prove
 (`!z x n pc.
        nonoverlapping (word pc,0x54) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_half_p448_mc /\
                  read PC s = word pc /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = word (pc + 0x50) /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s =
                       (inverse_mod p_448 2 * n) MOD p_448))
          (MAYCHANGE [PC; X2; X3; X4; X5; X6; X7; X8; X9; X10] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC [`z:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 7)) s0` THEN
  ARM_ACCSTEPS_TAC BIGNUM_HALF_P448_EXEC [13;14;15;16] (1--20) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s20" THEN

  (*** It suffices to show twice the result is n + p_448 * (n mod 2) ***)

  MATCH_MP_TAC BIGNUM_HALF_P448_LEMMA THEN
  EXISTS_TAC `bitval(bit 0 (n_0:int64))` THEN
  ASM_REWRITE_TAC[BITVAL_BOUND] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_EQ; GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`449`; `&0:real`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_CLAUSES; LE_0] THEN
    MP_TAC(SPEC `bit 0 (n_0:int64)` BITVAL_BOUND) THEN
    UNDISCH_TAC `n < p_448` THEN REWRITE_TAC[p_448] THEN ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN

  (*** The congruence, using the values of the double-length shifts ***)

  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  REWRITE_TAC[WORD_BLAST
   `word_ushr (word_shl (x:int64) 63) 32 = word_shl (word_and x (word 1)) 31`] THEN
  REWRITE_TAC[WORD_AND_1_BITVAL] THEN
  EXPAND_TAC "n" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  REWRITE_TAC[VAL_WORD_SUBWORD_JOIN_1] THEN
  BOOL_CASES_TAC `bit 0 (n_0:int64)` THEN
  REWRITE_TAC[BITVAL_CLAUSES] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
  REAL_INTEGER_TAC);;

let BIGNUM_HALF_P448_SUBROUTINE_CORRECT = time prove
 (`!z x n pc returnaddress.
        nonoverlapping (word pc,0x54) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_half_p448_mc /\
                  read PC s = word pc /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [z; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = returnaddress /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s =
                       (inverse_mod p_448 2 * n) MOD p_448))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  ARM_ADD_RETURN_NOSTACK_TAC BIGNUM_HALF_P448_EXEC BIGNUM_HALF_P448_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "bignum_half_p448" subroutine_signatures)
    BIGNUM_HALF_P448_SUBROUTINE_CORRECT
    BIGNUM_HALF_P448_EXEC;;

let BIGNUM_HALF_P448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z x pc returnaddress.
           nonoverlapping (word pc,84) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_half_p448_mc /\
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
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_HALF_P448_EXEC);;
