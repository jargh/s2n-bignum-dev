(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_end_of_early_data_recv_spec.ml: the paths for *)
(* QUIC (an error report), and otherwise the call of                         *)
(* s2n_connection_set_early_data_state with 5, for a NULL conn or not and    *)
(* the change of state allowed or not, the cases split before the            *)
(* simulation.                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_end_of_early_data_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_END_OF_EARLY_DATA_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_end_of_early_data_recv"; "plt_tls_get_addr"];;

let S2N_EEDR_RUN_TAC =
  let ex = S2N_END_OF_EARLY_DATA_RECV_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and qe = sim S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and se = sim
    S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_is_quic_enabled",
    (fun k -> qe [`conn:int64`; `cflags:byte`; `config:int64`;
                  `fflags:byte`; `pc:num`; `read X30 s`] k);
    layout "s2n_connection_set_early_data_state",
    (fun k ->
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      SUBGOAL_THEN (subst [s,`s:armstate`] `read W1 s = word 5`)
      ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
        ALL_TAC] THEN
      se [`conn:int64`; `word 5:int32`; `cur:int32`; `pc:num`;
          `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
          `ea:int64`; `el:num`; `ev:num`] k)]);;

let S2N_END_OF_EARLY_DATA_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_END_OF_EARLY_DATA_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let run = S2N_EEDR_RUN_TAC in
  let finish =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    TRY(S2N_PC_TAC[] THEN run) THEN S2N_FINAL_TAC THEN
    TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `cflags:byte`; `config:int64`;
    `fflags:byte`; `cur:int32`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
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
  let preserved =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` in
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn: not QUIC, and the error of the state change *)
    STRIP_TAC THEN preserved THEN finish;
    ALL_TAC] THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN preserved THEN
  ASM_CASES_TAC `bit 2 (cflags:byte)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `bit 1 (fflags:byte)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `s2n_early_data_transition_gcc13_O2 cur (word 5)` THEN
  ASM_REWRITE_TAC[] THEN finish);;
