(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of curve25519_fn_spec.ml, as for AArch64: the call   *)
(* of curve25519_generic through the PLT with its contract, and of           *)
(* __crypto_memneq with its theorem.                                         *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/curve25519_fn_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/rodata.ml";;

let WIREGUARD_CURVE25519_FN_GCC13_O2_EXEC = X86_MK_EXEC_RANGES_RULE
  wireguard_gcc13_O2_mc
  [layout_range "curve25519_fn"; layout_range "plt_curve25519_generic"];;

let CURVE25519_FN_MEMNEQ_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,WIREGUARD_CURVE25519_FN_GCC13_O2_EXEC,0,
   wireguard_gcc13_O2_mc,
   WIREGUARD_CRYPTO_MEMNEQ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let WIREGUARD_CURVE25519_FN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_CURVE25519_FN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let EXEC = WIREGUARD_CURVE25519_FN_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `scalar:int64`; `point:int64`; `sb:byte list`;
    `pb:byte list`; `cfn:int64`; `ea3:int64`; `el3:num`; `ev3:num`;
    `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 1648 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS; C_RETURN;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (LABEL_TAC "curve25519" o REWRITE_RULE[curve25519_generic_contract])
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  ENSURES_PRESERVED_TAC "rbx_init" `RBX` THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WG_CURVE25519_NULL_POINT_LOADED) THEN

  (*** X25519 by curve25519_generic ***)

  WG_STEPS_TAC EXEC (1--3) THEN WG_PLT_TAC EXEC 3 THEN
  WG_CALL_TAC "curve25519" EXEC
   [`read RDI s`; `read RSI s`; `read RDX s`; `sb:byte list`; `pb:byte list`;
    `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 5 THEN

  (*** The comparison with the zero point ***)

  WG_STEPS_TAC EXEC (6--8) THEN WG_ABS_ADDR_TAC THEN
  WG_STEPS_TAC EXEC [9] THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 32:int64)`) THEN
  CURVE25519_FN_MEMNEQ_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `num_of_bytelist(wg_dh sb pb)`;
    `0`; `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
   10 THEN
  ABBREV_TAC `res = read RAX s10` THEN
  WG_STEPS_TAC EXEC (11--14) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WG_WORD_ZX_JOIN_BYTE] THEN
  REWRITE_TAC[VAL_EQ_0] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WG_NUM_OF_BYTELIST_EQ_0; LENGTH_WG_DH; wg_zero32] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
