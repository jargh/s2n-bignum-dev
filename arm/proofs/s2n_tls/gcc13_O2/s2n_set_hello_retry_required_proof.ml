(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_set_hello_retry_required_spec.ml: the error   *)
(* reports for a NULL connection and for a version at most TLS 1.2, and the  *)
(* calls of s2n_handshake_type_set_tls13_flag (with the protocol version     *)
(* equal to the actual one, which is not 0) and, for requested early data,   *)
(* s2n_connection_set_early_data_state, whose change 1 -> 4 is allowed.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_hello_retry_required_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SET_HELLO_RETRY_REQUIRED_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_set_hello_retry_required"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The version test (cmp w1, #0x21 on the zero-extended byte), the change of *)
(* the state of early data, and 32-bit arguments.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRR_HI33 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA));;

let S2N_SHRR_ZX8 = prove
 (`!x:byte. val(word_zx(word_zx(word_zx x:int32):int64):int32) = val x`,
  GEN_TAC THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MP_TAC(ISPEC `x:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(x:byte) MOD 2 EXP 32 = val x /\
                val(x:byte) MOD 2 EXP 64 = val x`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  UNDISCH_TAC `val(x:byte) < 2 EXP 8` THEN ARITH_TAC);;

let S2N_SHRR_TRANSITION = prove
 (`s2n_early_data_transition_gcc13_O2 (word 1) (word 4)`,
  REWRITE_TAC[s2n_early_data_transition_gcc13_O2;
              s2n_early_data_previous_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[EL; HD; TL; num_CONV `4`; num_CONV `3`; num_CONV `2`;
              num_CONV `1`]);;

let S2N_SHRR_WREG_TAC sname reg v =
  let s = mk_var(sname,`:armstate`) in
  SUBGOAL_THEN
   (mk_eq(list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
                       [reg; s]), v)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_SET_HELLO_RETRY_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SET_HELLO_RETRY_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SET_HELLO_RETRY_REQUIRED_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let csub = (layout "s2n_calculate_stacktrace",
              (fun k -> cs [`pc:num`; `read X30 s`] k)) in
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let flag_tac =
    sim S2N_HANDSHAKE_TYPE_SET_TLS13_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    [`conn:int64`; `word 16:int32`; `actual:byte`; `mode:int32`; `cv:byte`;
     `sv:byte`; `htype:int32`; `sm:int32`; `pc:num`; `read X30 s`;
     `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  and eds_tac =
    sim S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    [`conn:int64`; `word 4:int32`; `eds:int32`; `pc:num`; `read X30 s`;
     `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
  in
  let to_flag =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--8) THEN
    S2N_PC_TAC[S2N_SHRR_HI33; S2N_SHRR_ZX8] THEN
    ARM_STEPS_TAC ex (9--10) THEN
    S2N_SHRR_WREG_TAC "s10" `W1` `word 16:int32` THEN
    flag_tac 11 in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`;
    `sv:byte`; `htype:int32`; `sm:int32`; `eds:int32`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL connection *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_RUN_TAC (ex, [csub]) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `val(actual:byte) <= 33` THEN ASM_REWRITE_TAC[] THENL
   [(* A version at most TLS 1.2 *)
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--8) THEN
    SUBGOAL_THEN `~(33 < val(actual:byte))` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    S2N_PC_TAC[S2N_SHRR_HI33; S2N_SHRR_ZX8] THEN
    S2N_RUN_TAC (ex, [csub]) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  (* TLS 1.3: the version of s2n_handshake_type_set_tls13_flag is actual *)
  SUBGOAL_THEN `33 < val(actual:byte) /\ ~(actual = word 0) /\
                s2n_connection_protocol_version_gcc13_O2 actual mode cv sv =
                actual`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) /\ (q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC;
      DISCH_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_ARITH_TAC;
      SIMP_TAC[s2n_connection_protocol_version_gcc13_O2]];
    ALL_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ASM_CASES_TAC `sm:int32 = word 1` THEN ASM_REWRITE_TAC[] THENL
   [(* The TLS 1.2 state machine: the error of the callee *)
    to_flag THEN S2N_RUN_TAC (ex, []) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `eds:int32 = word 1` THEN ASM_REWRITE_TAC[] THENL
   [(* Early data requested, then rejected *)
    to_flag THEN ASSUME_TAC S2N_SHRR_TRANSITION THEN
    ARM_STEPS_TAC ex (12--18) THEN
    S2N_SHRR_WREG_TAC "s18" `W1` `word 4:int32` THEN
    eds_tac 19 THEN ARM_STEPS_TAC ex (20--24) THEN S2N_FINAL_TAC;
    (* No early data requested *)
    to_flag THEN ARM_STEPS_TAC ex (12--15) THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
    ARM_STEPS_TAC ex (16--18) THEN S2N_FINAL_TAC]);;
