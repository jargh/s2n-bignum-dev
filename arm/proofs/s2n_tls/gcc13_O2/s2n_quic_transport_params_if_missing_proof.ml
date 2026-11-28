(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_quic_transport_params_if_missing_spec.ml: the *)
(* two reports of S2N_ERR_NULL (that for a NULL conn joins the code of the   *)
(* other), the call of s2n_connection_is_quic_enabled and the report of      *)
(* S2N_ERR_MISSING_EXTENSION, with the cases of the frame split before the   *)
(* simulation.                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_transport_params_if_missing_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_QUIC_TRANSPORT_PARAMS_IF_MISSING_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_quic_transport_params_if_missing"; "plt_tls_get_addr"];;

let S2N_QTPIM_RUN_TAC =
  let ex = S2N_QUIC_TRANSPORT_PARAMS_IF_MISSING_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and qe = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_is_quic_enabled",
    (fun k -> qe [`conn:int64`; `cflags:byte`; `config:int64`;
                  `fflags:byte`; `pc:num`; `read X30 s`] k)]);;

let S2N_QUIC_TRANSPORT_PARAMS_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_QUIC_TRANSPORT_PARAMS_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let preserved =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` in
  let finish =
    preserved THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_QTPIM_RUN_TAC THEN S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `cflags:byte`; `config:int64`;
    `fflags:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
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
   [STRIP_TAC THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(config:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `bit 2 (cflags:byte)` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `bit 1 (fflags:byte)` THEN ASM_REWRITE_TAC[] THEN
  finish);;
