(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_signature_algorithm_get_pkey_type_spec.ml:    *)
(* the paths by out and by the algorithm (the values 1, 224, 3, 225 and 226, *)
(* and the others, above 225 or not, for the test HI), with the key type     *)
(* given at the ensures level, the 32-bit algorithm as the low half of X0,   *)
(* and S2N_RUN_TAC through the two error reports.                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_algorithm_get_pkey_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SIGNATURE_ALGORITHM_GET_PKEY_TYPE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_signature_algorithm_get_pkey_type"; "plt_tls_get_addr"];;

(* The condition HI after CMP w0, #225                                       *)

let S2N_SAGPT_HI225 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 225:int32`] S2N_WORD_HI_LEMMA));;

let S2N_SIGNATURE_ALGORITHM_GET_PKEY_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_SIGNATURE_ALGORITHM_GET_PKEY_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SIGNATURE_ALGORITHM_GET_PKEY_TYPE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let branch =
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_SUB_0; S2N_SAGPT_HI225] in
  let path =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    GHOST_INTRO_TAC `x0:int64` `read X0` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `alg:int32` `x0:int64` THEN
    run THEN REPEAT_N 6 (TRY(branch THEN run)) THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  let typed v =
    SUBGOAL_THEN (mk_eq(`s2n_sig_alg_pkey_type_gcc13_O2 alg`,
                        mk_small_numeral v)) SUBST1_TAC THENL
     [ASM_REWRITE_TAC[s2n_sig_alg_pkey_type_gcc13_O2] THEN
      CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[];
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN path] in
  let case t v = ASM_CASES_TAC t THENL [typed v; ALL_TAC] in
  MAP_EVERY X_GEN_TAC [`alg:int32`; `out:int64`; `pc:num`;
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
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL [path; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  case `alg = word 1:int32` 0 THEN case `alg = word 224:int32` 0 THEN
  case `alg = word 3:int32` 1 THEN case `alg = word 225:int32` 2 THEN
  case `alg = word 226:int32` 3 THEN
  ASM_CASES_TAC `225 < val(alg:int32)` THEN typed 4);;
