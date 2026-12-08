(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_is_complete_x67_spec.ml: the proof  *)
(* of the committed theorem (s2n_handshake_is_complete_proof.ml, whose       *)
(* lemmas it uses) with the two variables more: the function does not write  *)
(* X6 and X7, so that their values at the return are those at the entry.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_complete_x67_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_complete_proof.ml";;

let S2N_HANDSHAKE_IS_COMPLETE_X67_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HANDSHAKE_IS_COMPLETE_X67_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_EXEC in
  (* The load of the writer w at the state 19, the branch on w = 66 and the  *)
  (* two returns, for the postcondition stated with w = 66                   *)
  let writer_tac =
    ARM_STEPS_TAC ex (20--21) THEN S2N_HIC_ZF_TAC 21 THEN
    ASM_CASES_TAC `w = 66` THEN ASM_REWRITE_TAC[] THENL
     [ARM_STEPS_TAC ex (22--23) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[];
      ARM_STEPS_TAC ex (22--25) THEN ENSURES_FINAL_STATE_TAC THEN
      ASM_REWRITE_TAC[S2N_HIC_FLAG]] in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `fl:int32`; `sm:int32`; `htype:int32`;
    `mn:int32`; `hs12:num`; `sm12:num`; `pc:num`; `returnaddress:int64`;
    `x6:int64`; `x7:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [(* A NULL conn: the result 0 *)
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--4) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `sm:int32 = word 2` THEN
  ASM_REWRITE_TAC[s2n_handshake_is_complete_gcc13_O2] THENL
   [(* TLS 1.3: tls13_handshakes and tls13_state_machine *)
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--5) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (6--8) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (9--16) THEN
    SUBGOAL_THEN
     `read (memory :> bytes32
       (word_add (word_add (word_add (word pc) (word data_tls13_handshakes))
                           (word_shl (word_sx (mn:int32)) 2))
                 (word_shl (word_zx (htype:int32)) 7))) s16 =
      word(EL (val mn) (tls13_handshake_row_gcc13_O2 (val htype)))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[S2N_HIC_ADDR] THEN
      MATCH_MP_TAC TLS13_HANDSHAKES_READ_GCC13_O2 THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `EL (val(mn:int32)) (tls13_handshake_row_gcc13_O2 (val(htype:int32)))
      < 21`
    MP_TAC THENL
     [MP_TAC(SPEC `val(htype:int32)` TLS13_HANDSHAKE_ROW_BOUND_GCC13_O2) THEN
      REWRITE_TAC[GSYM ALL_EL; TLS13_HANDSHAKE_ROW_LENGTH_GCC13_O2] THEN
      DISCH_THEN(MP_TAC o SPEC `val(mn:int32)`) THEN ASM_REWRITE_TAC[] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC
     `e = EL (val(mn:int32)) (tls13_handshake_row_gcc13_O2 (val(htype:int32)))`
    THEN DISCH_TAC THEN
    ARM_STEPS_TAC ex (17--19) THEN
    SUBGOAL_THEN
     `read (memory :> bytes8
       (word_add
         (word_add (word_add (word pc) (word data_tls13_state_machine))
           (word_shl (word_add (word_zx (word e:int32))
                               (word_shl (word_zx (word e:int32)) 1)) 3))
         (word 2))) s19 =
      word(tls13_sm_writer_gcc13_O2 e)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `e < 2 EXP 32` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[S2N_HIC_SM_ADDR]] THEN
      MP_TAC(ISPECL
       [`memory`; `s19:armstate`;
        `word_add (word pc) (word data_tls13_state_machine):int64`;
        `pc:num`; `e:num`] TLS13_STATE_MACHINE_READ_GCC13_O2) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPEC `e:num` TLS13_SM_BOUNDS_GCC13_O2) THEN
    ABBREV_TAC `w = tls13_sm_writer_gcc13_O2 e` THEN STRIP_TAC THEN
    (* APPLICATION_DATA, e = 20, is the writer 'B', w = 66 *)
    MP_TAC(SPEC `e:num` S2N_HIC_TLS13_WRITER) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
    writer_tac;
    (* TLS 1.2: handshakes and state_machine *)
    SUBGOAL_THEN
     `~(val(word_sub (word_zx (word_zx (sm:int32):int64):int32) (word 2)) =
        0)`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--5) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (6--9) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (10--16) THEN
    SUBGOAL_THEN
     `read (memory :> bytes32
       (word_add (word_add (word_add (word pc) (word data_handshakes))
                           (word_shl (word_sx (mn:int32)) 2))
                 (word_shl (word_zx (htype:int32)) 7))) s16 =
      word(s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
            (val mn))`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[S2N_HIC_ADDR] THEN
      MATCH_MP_TAC S2N_HIC_TLS12_READ THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val(htype:int32))
        (val(mn:int32)) < 21`
    MP_TAC THENL
     [MATCH_MP_TAC(ARITH_RULE `x <= 20 ==> x < 21`) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    ABBREV_TAC `e = s2n_conn_tls12_handshake_entry_gcc13_O2 hs12
                      (val(htype:int32)) (val(mn:int32))` THEN
    DISCH_TAC THEN
    ARM_STEPS_TAC ex (17--19) THEN
    SUBGOAL_THEN
     `read (memory :> bytes8
       (word_add
         (word_add (word_add (word pc) (word data_state_machine))
           (word_shl (word_add (word_zx (word e:int32))
                               (word_shl (word_zx (word e:int32)) 1)) 3))
         (word 2))) s19 =
      word(s2n_handshake_is_complete_tls12_writer_gcc13_O2 sm12 e)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `e < 2 EXP 32` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[S2N_HIC_SM_ADDR]] THEN
      MATCH_MP_TAC S2N_HIC_TLS12_SM_READ THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `s2n_handshake_is_complete_tls12_writer_gcc13_O2 sm12 e < 256`
    MP_TAC THENL
     [REWRITE_TAC[s2n_handshake_is_complete_tls12_writer_gcc13_O2] THEN
      MATCH_MP_TAC(ARITH_RULE `x < 2 EXP 8 ==> x < 256`) THEN
      REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
      ALL_TAC] THEN
    ABBREV_TAC
     `w = s2n_handshake_is_complete_tls12_writer_gcc13_O2 sm12 e` THEN
    DISCH_TAC THEN writer_tac]);;
