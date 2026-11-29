(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_set_blocked_error_from_errno_spec.ml: the     *)
(* error reports for NULL arguments, the read of s2n_errno through           *)
(* __tls_get_addr, and the two comparisons with the blocking errors, on      *)
(* paths split as the conditional frame is.                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_blocked_error_from_errno_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SET_BLOCKED_ERROR_FROM_ERRNO_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_set_blocked_error_from_errno";
                         "plt_tls_get_addr"];;

let S2N_SET_BLOCKED_ERROR_FROM_ERRNO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_SET_BLOCKED_ERROR_FROM_ERRNO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SET_BLOCKED_ERROR_FROM_ERRNO_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let pcres = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] in
  (* Simulate up to the return, resolving at most n branches *)
  let rec go n =
    if n = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else pcres THEN go (n - 1)) in
  let start =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC
  and final =
    S2N_FINAL_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    TRY(CONV_TAC WORD_BLAST) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `blocked:int64`; `err:int32`;
    `hp:byte`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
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
   [REPEAT STRIP_TAC THEN start THEN go 3 THEN final; ALL_TAC] THEN
  ASM_CASES_TAC `blocked:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [REPEAT STRIP_TAC THEN start THEN go 3 THEN final; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `err:int32 = word S2N_ERR_ASYNC_BLOCKED` THEN
  ASM_REWRITE_TAC[] THENL
   [start THEN go 4 THEN final; ALL_TAC] THEN
  ASM_CASES_TAC `err:int32 = word S2N_ERR_EARLY_DATA_BLOCKED` THEN
  ASM_REWRITE_TAC[] THEN
  start THEN go 5 THEN final);;
