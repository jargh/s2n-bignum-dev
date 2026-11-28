(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_max_fragment_length_should_send_spec.ml: the  *)
(* byte of the code from the bytes of the connection, its load, and CMP and  *)
(* CSET.                                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_max_fragment_length_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_MAX_FRAGMENT_LENGTH_SHOULD_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_max_fragment_length_should_send"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a byte of a region of memory with known contents, and the zero    *)
(* extension of a byte compared with 0.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_MFLSS_READ = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 1 <= n
     ==> read (memory :> bytes8(word_add a (word k))) s =
         word(d DIV 2 EXP (8 * k))`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES8_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_8; READ_BYTES_DIV] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_DIV_CONV) THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`;
              READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) 1 = MIN 1 1` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let S2N_MFLSS_ZX_EQ_0 = prove
 (`!m:byte. (word_zx m:int32) = word 0 <=> m = word 0`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]);;

let S2N_MAX_FRAGMENT_LENGTH_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_MAX_FRAGMENT_LENGTH_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_MAX_FRAGMENT_LENGTH_SHOULD_SEND_GCC13_O2_EXEC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_should_send_contract_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ABBREV_TAC
   `m:byte =
    word(cc DIV 2 EXP (8 * s2n_connection__negotiated_mfl_code))` THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`conn:int64`; `s2n_connection_size:num`; `cc:num`;
                `s2n_connection__negotiated_mfl_code:num`; `s0:armstate`]
         S2N_MFLSS_READ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  DISCH_TAC THEN ARM_STEPS_TAC ex (1--5) THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_SUB_0; VAL_EQ_0] THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[S2N_MFLSS_ZX_EQ_0] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV);;
