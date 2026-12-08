(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_blob_init_ek_spec.ml: the proof of the        *)
(* committed theorem, with the error code carried (a fact of the             *)
(* precondition) across the stores of the fields of the blob, which the      *)
(* statement keeps apart from the thread-local block.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_BLOB_INIT_EK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_blob_init"; "plt_tls_get_addr"];;

(* The result -1 is not 0 (the success clause of the variant is vacuous on   *)
(* the error paths)                                                          *)

let S2N_BLOB_INIT_EK_NEG1 = prove
 (`~(word 4294967295:int64 = word 0)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* An error report from the step k to the return of the function *)

let S2N_BLOB_INIT_EK_ERROR_TAC k =
  let ex = S2N_BLOB_INIT_EK_GCC13_O2_EXEC in
  S2N_ERROR_REPORT_TAC (ex, S2N_CALCULATE_STACKTRACE_TAC ex) k THEN
  ARM_STEPS_TAC ex ((k + 28)--(k + 31)) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[S2N_BLOB_INIT_EK_NEG1] THEN
  CONV_TAC WORD_RULE;;

let S2N_BLOB_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_BLOB_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`b:int64`; `data:int64`; `size:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `e0:int32`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `b:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x2:int64` `read X2` THEN
  GHOST_INTRO_TAC `g16:byte`
   `read (memory :> bytes8(word_add b (word 16)))` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THENL
   [(* A NULL b *)
    ARM_STEPS_TAC S2N_BLOB_INIT_EK_GCC13_O2_EXEC (1--3) THEN
    S2N_BLOB_INIT_EK_ERROR_TAC 4;
    ALL_TAC] THEN
  (* b is not NULL; the size is the low half of X2 *)
  SUBGOAL_THEN `~(val(b:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `size:int32 = word_zx(x2:int64)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `read W2 s0`)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  ARM_STEPS_TAC S2N_BLOB_INIT_EK_GCC13_O2_EXEC (1--6) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0; VAL_EQ_0]) THEN
  ASM_CASES_TAC `word_zx (x2:int64):int32 = word 0` THEN
  ASM_CASES_TAC `data:int64 = word 0` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `read PC s6`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [ALL_TAC; ALL_TAC; S2N_BLOB_INIT_EK_ERROR_TAC 7; ALL_TAC] THEN
  (* The stores of the fields *)
  ARM_STEPS_TAC S2N_BLOB_INIT_EK_GCC13_O2_EXEC (7--15) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
  CONV_TAC WORD_BLAST);;
