(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_socket_was_corked_spec.ml: split on the tests *)
(* of the code (a NULL conn, bit 7 of the flags, a NULL send callback and a  *)
(* NULL context), which are also those of the conditional frame, before the  *)
(* preservation of the registers; each path is simulated with S2N_RUN_TAC    *)
(* (the error report for a NULL context joins the other one's code).         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_was_corked_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SOCKET_WAS_CORKED_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_socket_was_corked"; "plt_tls_get_addr"];;

let S2N_SOCKET_WAS_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SOCKET_WAS_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SOCKET_WAS_CORKED_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)])
  and branch = S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0] in
  let path =
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN TRY(branch THEN run) THEN TRY(branch THEN run) THEN
    TRY(branch THEN run) THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `fl:int32`; `sendf:int64`;
    `sctx:int64`; `cv:int32`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `bit 7 (fl:int32)` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; path] THEN
  ASM_CASES_TAC `sendf:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path; ALL_TAC] THEN
  ASM_CASES_TAC `sctx:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN path);;
