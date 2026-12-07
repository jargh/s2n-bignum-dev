(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_sct_list_should_send_spec.ml: the      *)
(* four paths of the code, by the cases on the mode (the result 0), the      *)
(* level of certificate transparency (the result 0), the pointer to the      *)
(* chain and key (the result 0), and the load of the size, CMP and CSET.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_sct_list_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SERVER_SCT_LIST_SHOULD_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_sct_list_should_send"];;

let S2N_SERVER_SCT_LIST_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_SERVER_SCT_LIST_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SERVER_SCT_LIST_SHOULD_SEND_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `mode:int32`; `ctl:int32`; `ck:int64`;
    `sz:int32`; `pc:num`; `returnaddress:int64`] THEN
  REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `mode:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    (* Not a server: the result 0 *)
    SUBGOAL_THEN `~(val(mode:int32) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--3) THEN
    S2N_PC_TAC [WORD_ZX_ZX_32_64] THEN ARM_STEPS_TAC ex (4--5) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `ctl:int32 = word 1` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    (* The client did not request the timestamps: the result 0 *)
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--6) THEN
    S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
    ARM_STEPS_TAC ex (7--7) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `ck:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--9) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~(val(ck:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--12) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; WORD_ZX_ZX_32_64] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV]);;
