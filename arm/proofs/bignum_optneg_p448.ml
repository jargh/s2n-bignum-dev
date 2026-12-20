(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Optional negation modulo p_448, field characteristic for curve448.        *)
(* ========================================================================= *)

needs "arm/proofs/base.ml";;

(**** print_literal_from_elf "arm/curve448/bignum_optneg_p448.o";;
 ****)

let bignum_optneg_p448_mc = define_assert_from_elf "bignum_optneg_p448_mc" "arm/curve448/bignum_optneg_p448.o"
[
  0xa9401845;       (* arm_LDP X5 X6 X2 (Immediate_Offset (iword (&0))) *)
  0xa9412047;       (* arm_LDP X7 X8 X2 (Immediate_Offset (iword (&16))) *)
  0xa9422849;       (* arm_LDP X9 X10 X2 (Immediate_Offset (iword (&32))) *)
  0xf940184b;       (* arm_LDR X11 X2 (Immediate_Offset (word 48)) *)
  0xaa0600a3;       (* arm_ORR X3 X5 X6 *)
  0xaa0800e4;       (* arm_ORR X4 X7 X8 *)
  0xaa040063;       (* arm_ORR X3 X3 X4 *)
  0xaa0a0124;       (* arm_ORR X4 X9 X10 *)
  0xaa0b0084;       (* arm_ORR X4 X4 X11 *)
  0xaa040063;       (* arm_ORR X3 X3 X4 *)
  0xeb1f003f;       (* arm_CMP X1 XZR *)
  0xfa5f1064;       (* arm_CCMP X3 XZR (word 4) Condition_NE *)
  0xda9f03e3;       (* arm_CSETM X3 Condition_NE *)
  0xca0300a5;       (* arm_EOR X5 X5 X3 *)
  0xca0300c6;       (* arm_EOR X6 X6 X3 *)
  0xca0300e7;       (* arm_EOR X7 X7 X3 *)
  0xca030108;       (* arm_EOR X8 X8 X3 *)
  0xca030129;       (* arm_EOR X9 X9 X3 *)
  0xca03014a;       (* arm_EOR X10 X10 X3 *)
  0xca03016b;       (* arm_EOR X11 X11 X3 *)
  0x92600064;       (* arm_AND X4 X3 (rvalue (word 4294967296)) *)
  0xeb040108;       (* arm_SUBS X8 X8 X4 *)
  0xfa1f0129;       (* arm_SBCS X9 X9 XZR *)
  0xfa1f014a;       (* arm_SBCS X10 X10 XZR *)
  0xda1f016b;       (* arm_SBC X11 X11 XZR *)
  0xa9001805;       (* arm_STP X5 X6 X0 (Immediate_Offset (iword (&0))) *)
  0xa9012007;       (* arm_STP X7 X8 X0 (Immediate_Offset (iword (&16))) *)
  0xa9022809;       (* arm_STP X9 X10 X0 (Immediate_Offset (iword (&32))) *)
  0xf900180b;       (* arm_STR X11 X0 (Immediate_Offset (word 48)) *)
  0xd65f03c0        (* arm_RET X30 *)
];;

let BIGNUM_OPTNEG_P448_EXEC = ARM_MK_EXEC_RULE bignum_optneg_p448_mc;;

(* ------------------------------------------------------------------------- *)
(* Proof.                                                                    *)
(* ------------------------------------------------------------------------- *)

let p_448 = new_definition `p_448 = 726838724295606890549323807888004534353641360687318060281490199180612328166730772686396383698676545930088884461843637361053498018365439`;;

let BIGNUM_OPTNEG_P448_CORRECT = time prove
 (`!z q x n pc.
        nonoverlapping (word pc,0x78) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_optneg_p448_mc /\
                  read PC s = word pc /\
                  C_ARGUMENTS [z; q; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = word (pc + 0x74) /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s =
                       if ~(q = word 0) then (p_448 - n) MOD p_448 else n))
          (MAYCHANGE [PC; X3; X4; X5; X6; X7; X8; X9; X10; X11] ,,
           MAYCHANGE SOME_FLAGS ,, MAYCHANGE [events] ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  MAP_EVERY X_GEN_TAC
   [`z:int64`; `q:int64`; `x:int64`; `n:num`; `pc:num`] THEN
  REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS; NONOVERLAPPING_CLAUSES] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REWRITE_TAC[BIGNUM_FROM_MEMORY_BYTES] THEN ENSURES_INIT_TAC "s0" THEN
  BIGNUM_LDIGITIZE_TAC "n_" `read (memory :> bytes (x,8 * 7)) s0` THEN

  (*** The mask condition, from the comparison and conditional comparison ***)

  ARM_STEPS_TAC BIGNUM_OPTNEG_P448_EXEC (1--12) THEN
  FIRST_X_ASSUM(MP_TAC o
    SPEC `q:int64 = word 0 \/ n = 0` o
    MATCH_MP (MESON[] `read ZF s = z ==> !a. z = a ==> read ZF s = a`)) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; WORD_OR_EQ_0] THEN
    EXPAND_TAC "n" THEN REWRITE_TAC[BIGNUM_OF_WORDLIST_EQ_0; ALL] THEN
    ASM_CASES_TAC `q:int64 = word 0` THEN ASM_REWRITE_TAC[CONJ_ACI];
    DISCH_TAC] THEN

  (*** The masked negation ***)

  ARM_ACCSTEPS_TAC BIGNUM_OPTNEG_P448_EXEC (22--25) (13--29) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONV_TAC(LAND_CONV BIGNUM_LEXPAND_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCARD_STATE_TAC "s29" THEN

  (*** Reformulate the answer without MOD, as a real number ***)

  SUBGOAL_THEN
   `(if ~(q:int64 = word 0) then (p_448 - n) MOD p_448 else n) =
    (if q:int64 = word 0 \/ n = 0 then n else p_448 - n)`
  SUBST1_TAC THENL
   [ASM_CASES_TAC `q:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[SUB_0; MOD_REFL] THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC I [GSYM REAL_OF_NUM_EQ] THEN
  GEN_REWRITE_TAC RAND_CONV [COND_RAND] THEN
  ASM_SIMP_TAC[GSYM REAL_OF_NUM_SUB; LT_IMP_LE] THEN
  MATCH_MP_TAC EQUAL_FROM_CONGRUENT_REAL THEN
  MAP_EVERY EXISTS_TAC [`448`; `&0:real`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
    BOUNDER_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [COND_CASES_TAC THEN
    ASM_SIMP_TAC[REAL_OF_NUM_SUB; REAL_OF_NUM_CLAUSES; LE_0; LT_IMP_LE] THEN
    UNDISCH_TAC `n < p_448` THEN REWRITE_TAC[p_448] THEN ARITH_TAC;
    REWRITE_TAC[INTEGER_CLOSED]] THEN

  (*** The main congruence, splitting on the mask ***)

  ACCUMULATOR_POP_ASSUM_LIST(MP_TAC o end_itlist CONJ o DESUM_RULE) THEN
  EXPAND_TAC "n" THEN
  REWRITE_TAC[bignum_of_wordlist; GSYM REAL_OF_NUM_CLAUSES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[WORD_XOR_0; BITVAL_CLAUSES] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[WORD_BLAST
   `word_xor x (word 18446744073709551615:int64) = word_not x`] THEN
  REWRITE_TAC[REAL_VAL_WORD_NOT; DIMINDEX_64] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[p_448] THEN
  REAL_INTEGER_TAC);;

let BIGNUM_OPTNEG_P448_SUBROUTINE_CORRECT = time prove
 (`!z q x n pc returnaddress.
        nonoverlapping (word pc,0x78) (z,8 * 7)
        ==> ensures arm
             (\s. aligned_bytes_loaded s (word pc) bignum_optneg_p448_mc /\
                  read PC s = word pc /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [z; q; x] s /\
                  bignum_from_memory (x,7) s = n)
             (\s. read PC s = returnaddress /\
                  (n < p_448
                   ==> bignum_from_memory (z,7) s =
                       if ~(q = word 0) then (p_448 - n) MOD p_448 else n))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bignum(z,7)])`,
  ARM_ADD_RETURN_NOSTACK_TAC BIGNUM_OPTNEG_P448_EXEC
    BIGNUM_OPTNEG_P448_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* Constant-time and memory safety proof.                                    *)
(* ------------------------------------------------------------------------- *)

needs "arm/proofs/consttime.ml";;
needs "arm/proofs/subroutine_signatures.ml";;

let full_spec,public_vars = mk_safety_spec
    ~keep_maychanges:false
    (assoc "bignum_optneg_p448" subroutine_signatures)
    BIGNUM_OPTNEG_P448_SUBROUTINE_CORRECT
    BIGNUM_OPTNEG_P448_EXEC;;

let BIGNUM_OPTNEG_P448_SUBROUTINE_SAFE = time prove
 (`exists f_events.
       forall e z q x pc returnaddress.
           nonoverlapping (word pc,120) (z,8 * 7)
           ==> ensures arm
               (\s.
                    aligned_bytes_loaded s (word pc) bignum_optneg_p448_mc /\
                    read PC s = word pc /\
                    read X30 s = returnaddress /\
                    C_ARGUMENTS [z; q; x] s /\
                    read events s = e)
               (\s.
                    read PC s = returnaddress /\
                    (exists e2.
                         read events s = APPEND e2 e /\
                         e2 = f_events x z pc returnaddress /\
                         memaccess_inbounds e2 [x,56; z,56] [z,56]))
               (\s s'. true)`,
  ASSERT_CONCL_TAC full_spec THEN
  PROVE_SAFETY_SPEC_TAC ~public_vars:public_vars BIGNUM_OPTNEG_P448_EXEC);;
