(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_early_data_get_server_max_size_spec.ml: the   *)
(* conditions of the conditional frame (NULL conn or out, the flag, a NULL   *)
(* configuration) are split first, and each path is simulated by S2N_RUN_TAC *)
(* (the branch on the flag, a TBNZ of the zero-extended word, with           *)
(* WORD_ZX_ZX_32_64).                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_get_server_max_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EARLY_DATA_GET_SERVER_MAX_SIZE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_early_data_get_server_max_size"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* A path to an error report for a NULL pointer.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_EDGSMS_NULL_TAC run =
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  run THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_EARLY_DATA_GET_SERVER_MAX_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_EARLY_DATA_GET_SERVER_MAX_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EARLY_DATA_GET_SERVER_MAX_SIZE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
                              (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `out:int64`; `fl:int32`; `smax:int32`;
    `cfg:int64`; `cmax:int32`; `pc:num`; `returnaddress:int64`;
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
   [(* A NULL conn *)
    S2N_EDGSMS_NULL_TAC run;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL out *)
    S2N_EDGSMS_NULL_TAC run;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `bit 10 (fl:int32)` THEN ASM_REWRITE_TAC[] THENL
   [(* The connection's own maximum *)
    STRIP_TAC THEN init THEN run THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN
    run THEN S2N_FINAL_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  ASM_CASES_TAC `cfg:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [(* A NULL configuration *)
    init THEN run THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN run THEN
    S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
    (* The configuration's maximum *)
    SUBGOAL_THEN `~(val(cfg:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    init THEN run THEN S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN run THEN
    S2N_FINAL_TAC THEN REWRITE_TAC[WORD_ZX_ZX_32_64] THEN
    CONV_TAC WORD_RULE]);;
