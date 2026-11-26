(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of                                                   *)
(* s2n_queue_reader_unsupported_protocol_version_alert_spec.ml: the error    *)
(* report for a NULL conn, and the test and store of the alert otherwise.    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_queue_reader_unsupported_protocol_version_alert_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_QUEUE_READER_UNSUPPORTED_PROTOCOL_VERSION_ALERT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_queue_reader_unsupported_protocol_version_alert";
    "plt_tls_get_addr"];;

(* The test of the byte loaded by LDRB into W1.                              *)

let S2N_QUEUE_READER_UNSUPPORTED_PROTOCOL_VERSION_ALERT_ZX = prove
 (`!x:byte. word_zx x:int32 = word 0 <=> x = word 0`,
  CONV_TAC WORD_BLAST);;

let S2N_QUEUE_READER_UNSUPPORTED_PROTOCOL_VERSION_ALERT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_QUEUE_READER_UNSUPPORTED_PROTOCOL_VERSION_ALERT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_QUEUE_READER_UNSUPPORTED_PROTOCOL_VERSION_ALERT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `alert:byte`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THENL
   [ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `alert:byte = word 0` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
  TRY(S2N_PC_TAC[VAL_EQ_0; WORD_ZX_ZX_32_64;
                 S2N_QUEUE_READER_UNSUPPORTED_PROTOCOL_VERSION_ALERT_ZX] THEN
      run) THEN
  S2N_FINAL_TAC);;
