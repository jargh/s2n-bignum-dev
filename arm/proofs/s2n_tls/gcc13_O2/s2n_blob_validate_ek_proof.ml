(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_blob_validate_ek_spec.ml: the proof of the    *)
(* committed theorem, with the error code carried (a fact of the             *)
(* precondition that the success path does not touch).                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_BLOB_VALIDATE_EK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_blob_validate"; "plt_tls_get_addr"];;

let S2N_BLOB_VALIDATE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_BLOB_VALIDATE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_BLOB_VALIDATE_EK_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`b:int64`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `e0:int32`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `b:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THENL
   [ARM_STEPS_TAC ex (1--3) THEN
    S2N_ERROR_REPORT_TAC (ex, S2N_CALCULATE_STACKTRACE_TAC ex) 4 THEN
    ARM_STEPS_TAC ex (32--34) THEN
    SUBGOAL_THEN `~(word 4294967295:int64 = word 0)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
      CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    SUBGOAL_THEN `~(val(b:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--3) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
