(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_reread_spec.ml: the error report for  *)
(* a NULL stuffer, and otherwise the call of s2n_blob_validate (whose error  *)
(* cannot happen) and the 32-bit store of zero into the read cursor (as in   *)
(* s2n_stuffer_rewrite_proof.ml).                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reread_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_REREAD_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_reread"; "plt_tls_get_addr"];;

let S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_REREAD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_REREAD_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`;
                  `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k)]) in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  run THEN S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE);;
