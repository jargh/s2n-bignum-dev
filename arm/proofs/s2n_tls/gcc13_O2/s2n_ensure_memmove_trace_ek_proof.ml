(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_ensure_memmove_trace_spec.ml: the two error   *)
(* reports (the one for a NULL dst joins the other one's code after its own  *)
(* debug strings) and the tail call of memmove through the PLT.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ENSURE_MEMMOVE_TRACE_EK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_ensure_memmove_trace"; "plt_tls_get_addr"; "plt_memmove"];;

let S2N_ENSURE_MEMMOVE_TRACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ENSURE_MEMMOVE_TRACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_ENSURE_MEMMOVE_TRACE_EK_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  MAP_EVERY X_GEN_TAC [`dst:int64`; `src:int64`; `len:int64`; `x:num`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `e0:int32`] THEN
  REWRITE_TAC[ALL; C_ARGUMENTS; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "memmove" (REWRITE_RULE[memmove_contract] mmc) THEN
    STRIP_ASSUME_TAC rest) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ASM_CASES_TAC `dst:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL dst *)
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--4) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (5--6) THEN S2N_PLT_TAC ex 6 THEN
    S2N_CALL_TAC "tls_dbg" ex [`read X30 s`] 11 THEN
    ARM_STEPS_TAC ex (12--14) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (15--19) THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (20--21) THEN S2N_PLT_TAC ex 21 THEN
    S2N_CALL_TAC "tls_errno" ex [`read X30 s`] 26 THEN
    ARM_STEPS_TAC ex (27--31) THEN
    cs [`pc:num`; `read X30 s`] 32 THEN
    ARM_STEPS_TAC ex (33--35) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(dst:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `src:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL src *)
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--4) THEN
    S2N_ERROR_REPORT_TAC (ex,cs) 5 THEN
    ARM_STEPS_TAC ex (33--35) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  (* The tail call of memmove *)
  SUBGOAL_THEN `~(val(src:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC
   `nonoverlapping (dst:int64,val(len:int64)) (tlsb:int64,libs2n_tls_size)`
  THEN ASM_REWRITE_TAC[] THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--6) THEN S2N_PLT_TAC ex 6 THEN
  S2N_CALL_TAC "memmove" ex
   [`dst:int64`; `src:int64`; `len:int64`; `x:num`;
    `returnaddress:int64`] 11 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE);;
