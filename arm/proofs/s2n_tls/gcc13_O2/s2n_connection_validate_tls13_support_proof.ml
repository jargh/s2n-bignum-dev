(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_validate_tls13_support_spec.ml:    *)
(* the error report for a NULL conn, and otherwise the two calls of          *)
(* s2n_is_rsa_pss_signing_supported and s2n_is_rsa_pss_certs_supported,     *)
(* whose results (1) decide the branches, up to the return of 0. The paths   *)
(* are simulated with S2N_RUN_TAC of common.ml.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_validate_tls13_support_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_VALIDATE_TLS13_SUPPORT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_validate_tls13_support"; "plt_tls_get_addr"];;

let S2N_CONNECTION_VALIDATE_TLS13_SUPPORT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CONNECTION_VALIDATE_TLS13_SUPPORT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_VALIDATE_TLS13_SUPPORT_GCC13_O2_EXEC in
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> S2N_CALCULATE_STACKTRACE_TAC ex [`pc:num`; `read X30 s`] k);
    layout "s2n_is_rsa_pss_signing_supported",
    (fun k ->
       sim S2N_IS_RSA_PSS_SIGNING_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
        [`pc:num`; `read X30 s`] k);
    layout "s2n_is_rsa_pss_certs_supported",
    (fun k ->
       sim S2N_IS_RSA_PSS_CERTS_SUPPORTED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
        [`pc:num`; `read X30 s`] k)]) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THENL
   [(* A NULL conn *)
    run THEN S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  run THEN S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE));;
