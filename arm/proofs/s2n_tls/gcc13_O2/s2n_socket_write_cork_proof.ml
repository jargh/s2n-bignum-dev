(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_socket_write_cork_spec.ml: split on a NULL    *)
(* conn and a NULL context (the conditions of the conditional frame) before  *)
(* the preservation of the registers; each path is simulated with            *)
(* S2N_RUN_TAC, extended with the call of setsockopt through the PLT and its *)
(* contract.                                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_socket_write_cork_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SOCKET_WRITE_CORK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_socket_write_cork"; "plt_tls_get_addr"; "plt_setsockopt"];;

(* The PLT stub of setsockopt from the step k and the contract, labelled     *)
(* "setsockopt", with the arguments in X0, ..., X4.                          *)

let S2N_SWC_SETSOCKOPT_TAC ex k =
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
  S2N_CALL_TAC "setsockopt" ex
   [`read X0 s`; `read X1 s`; `read X2 s`; `read X3 s`; `read X4 s`;
    `read X30 s`] (k + 4);;

let S2N_SOCKET_WRITE_CORK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SOCKET_WRITE_CORK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SOCKET_WRITE_CORK_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "plt_setsockopt", S2N_SWC_SETSOCKOPT_TAC ex]) in
  let path =
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    run THEN TRY(S2N_PC_TAC[VAL_EQ_0] THEN run) THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `sctx:int64`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `sof:int64`;
    `eloc:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let soc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "setsockopt"
     (REWRITE_RULE[s2n_socket_write_cork_setsockopt_contract] soc) THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [path; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `sctx:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN path);;
