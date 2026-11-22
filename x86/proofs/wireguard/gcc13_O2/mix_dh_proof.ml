(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorems of mix_dh_spec.ml, as for AArch64: curve25519_fn    *)
(* and kdf simulated with their theorems (kdf with its last two arguments,   *)
(* the data length 32 and the chaining key, pushed on the stack).            *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/mix_dh_spec.ml";;

let WIREGUARD_MIX_DH_GCC13_O2_EXEC = X86_MK_EXEC_RANGES_RULE
  wireguard_gcc13_O2_mc [layout_range "mix_dh"];;

let MIX_DH_CURVE25519_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,WIREGUARD_MIX_DH_GCC13_O2_EXEC,0,
   wireguard_gcc13_O2_mc,
   WIREGUARD_CURVE25519_FN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* kdf with the outputs d1 and d2 (of 32 bytes) only, and with d1 only.      *)

let MIX_DH_KDF_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,WIREGUARD_MIX_DH_GCC13_O2_EXEC,0,
   wireguard_gcc13_O2_mc,
   KDF_SPECIALIZE_RULE WIREGUARD_KDF_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    [`d1:int64`; `d2:int64`; `word 0:int64`; `data:int64`; `word 32:int64`;
     `word 0:int64`; `datalen:int64`]);;

let MIX_DH_KDF_D1_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,WIREGUARD_MIX_DH_GCC13_O2_EXEC,0,
   wireguard_gcc13_O2_mc,
   KDF_SPECIALIZE_RULE WIREGUARD_KDF_D1_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
    [`d1:int64`; `word 0:int64`; `data:int64`; `word 32:int64`;
     `word 0:int64`; `datalen:int64`]);;

(* The common part of the two proofs, up to the call of kdf at step 29.     *)

let MIX_DH_START_TAC vars =
  let EXEC = WIREGUARD_MIX_DH_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC vars THEN
  WORD_FORALL_OFFSET_TAC 1720 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS; C_RETURN;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`);
    ("r13_init",`R13`)] THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** The DH by curve25519 into the buffer at stackpointer + 1656, and the ***)
  (*** test of its result, the low byte of RAX (named r)                   ***)

  WG_STEPS_TAC EXEC (1--16) THEN
  MIX_DH_CURVE25519_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `privb:byte list`;
    `pubb:byte list`; `cfn:int64`; `ea3:int64`; `el3:num`; `ev3:num`;
    `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 17 THEN
  ABBREV_TAC `r = read RAX s17` THEN
  WG_STEPS_TAC EXEC (18--20) THEN
  WG_RIP_REWRITE_TAC[WG_BYTE_OF_REG; VAL_EQ_0] THEN
  FIRST_ASSUM(fun th ->
    if (try lhand(concl th) = `word_zx (r:int64):byte` with Failure _ -> false)
    then WG_RIP_REWRITE_TAC[th] else failwith "") THEN
  ASM_CASES_TAC `wg_dh privb pubb = wg_zero32` THENL
   [WG_RIP_REWRITE_TAC[ASSUME `wg_dh privb pubb = wg_zero32`] THEN
    WG_STEPS_TAC EXEC (21--27) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WG_BYTE_OF_REG];
    WG_RIP_REWRITE_TAC[ASSUME `~(wg_dh privb pubb = wg_zero32)`;
                       WORD_REDUCE_CONV `word 1:byte = word 0`]] THEN

  (*** The KDF into the chaining key and the key ***)

  WG_STEPS_TAC EXEC (21--29) THEN
  ASSUME_TAC(ISPECL [`privb:byte list`; `pubb:byte list`] LENGTH_WG_DH) THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 32:int64)`) THEN
  ASSUME_TAC(ARITH_RULE `64 + 32 < 2 EXP 64`);;

let WIREGUARD_MIX_DH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_MIX_DH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let EXEC = WIREGUARD_MIX_DH_GCC13_O2_EXEC in
  MIX_DH_START_TAC
   [`ck:int64`; `key:int64`; `priv:int64`; `pub:int64`; `ckb:byte list`;
    `privb:byte list`; `pubb:byte list`; `mset:int64`; `ea1:int64`;
    `el1:num`; `ev1:num`; `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`;
    `cfn:int64`; `ea3:int64`; `el3:num`; `ev3:num`; `pc:num`] THEN
  MIX_DH_KDF_TAC
   [`read RDI s`; `read RSI s`; `read RCX s`;
    `word 32:int64`; `ck:int64`;
    `wg_dh privb pubb`; `ckb:byte list`; `mset:int64`; `ea1:int64`;
    `el1:num`; `ev1:num`; `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`;
    `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 30 THEN
  WG_IMP_ASSUM_REWRITE_TAC[ASSUME `~(ck:int64 = word 0)`;
                           ASSUME `~(key:int64 = word 0)`] THEN

  (*** Zero the buffer and return ***)

  WG_STEPS_TAC EXEC (31--42) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WG_BYTE_OF_REG] THEN
  REWRITE_TAC[wg_kdf2] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* With a NULL key: the same, with the theorem for kdf with no second output.*)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_MIX_DH_NOKEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_MIX_DH_NOKEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let EXEC = WIREGUARD_MIX_DH_GCC13_O2_EXEC in
  MIX_DH_START_TAC
   [`ck:int64`; `priv:int64`; `pub:int64`; `ckb:byte list`;
    `privb:byte list`; `pubb:byte list`; `mset:int64`; `ea1:int64`;
    `el1:num`; `ev1:num`; `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`;
    `cfn:int64`; `ea3:int64`; `el3:num`; `ev3:num`; `pc:num`] THEN
  MIX_DH_KDF_D1_TAC
   [`read RDI s`; `read RCX s`;
    `word 32:int64`; `ck:int64`;
    `wg_dh privb pubb`; `ckb:byte list`; `mset:int64`; `ea1:int64`;
    `el1:num`; `ev1:num`; `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`;
    `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 30 THEN
  WG_IMP_ASSUM_REWRITE_TAC[ASSUME `~(ck:int64 = word 0)`] THEN
  WG_STEPS_TAC EXEC (31--42) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[WG_BYTE_OF_REG] THEN
  REWRITE_TAC[wg_kdf1] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[]);;
