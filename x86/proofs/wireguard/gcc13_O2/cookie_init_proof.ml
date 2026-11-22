(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of cookie_init_spec.ml: the zeroing (stores and REP  *)
(* STOSQ, with MEMSET_PREP_TAC, MEMSET_STEP_TAC and MEMSET_DONE_TAC) and the *)
(* tail call of __init_rwsem through the PLT with its contract.              *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/cookie_init_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_COOKIE_INIT_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_cookie_init"; layout_range "plt_init_rwsem"];;

let KI_EXEC = WIREGUARD_COOKIE_INIT_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_COOKIE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_COOKIE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`cookie:int64`; `irw:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`]
  THEN
  WORD_FORALL_OFFSET_TAC 4096 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  WG_LABEL_CONTRACTS_TAC
   [`init_rwsem_contract irw ea el ev`,"init_rwsem"] THEN
  ENSURES_INIT_TAC "s0" THEN
  WG_STEPS_TAC KI_EXEC (1--11) THEN
  MEMSET_PREP_TAC THEN MEMSET_STEP_TAC KI_EXEC 12 THEN
  MEMSET_DONE_TAC `cookie:int64` 152 "s12" THEN
  MP_TAC(ISPECL [`cookie:int64`; `152`; `0`; `0`; `112`; `s12:x86state`]
    WG_READ_BYTES_OF_NUM) THEN
  ASM_REWRITE_TAC[DIV_0; MOD_0; WORD_ADD_0] THEN
  CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN REWRITE_TAC[] THEN DISCH_TAC THEN
  WG_STEPS_TAC KI_EXEC (13--15) THEN WG_PLT_TAC KI_EXEC 15 THEN
  WG_CALL_TAC "init_rwsem" KI_EXEC
   [`read RDI s`; `read RSI s`; `read RDX s`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 17 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
