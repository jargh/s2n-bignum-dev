(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_supports_tls13_spec.ml: the call   *)
(* of s2n_connection_validate_tls13_support, for a NULL and a non-NULL conn, *)
(* and the comparison of its result with 0.                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_supports_tls13_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_SUPPORTS_TLS13_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_connection_supports_tls13"];;

let S2N_CONNECTION_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CONNECTION_SUPPORTS_TLS13_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_SUPPORTS_TLS13_GCC13_O2_EXEC in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_connection_validate_tls13_support",
    (fun k -> S2N_SUBROUTINE_SIM_TAC
      (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
       S2N_CONNECTION_VALIDATE_TLS13_SUPPORT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
      [`conn:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
       `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)]) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN run THEN
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV));;
