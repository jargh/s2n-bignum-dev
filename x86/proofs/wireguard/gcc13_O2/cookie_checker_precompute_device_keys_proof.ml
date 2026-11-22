(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of cookie_checker_precompute_device_keys_spec.ml, as *)
(* for AArch64: the two cases of has_identity, with precompute_key (the      *)
(* second one called as a tail call) simulated with its theorem.             *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/cookie_checker_precompute_device_keys_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_COOKIE_CHECKER_PRECOMPUTE_DEVICE_KEYS_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_cookie_checker_precompute_device_keys"];;

let PD_EXEC = WIREGUARD_COOKIE_CHECKER_PRECOMPUTE_DEVICE_KEYS_GCC13_O2_EXEC;;

let PD_PK_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,PD_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_PRECOMPUTE_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let pd_pk_args lb =
  [`read RDI s`; `read RSI s`; `read RDX s`; `spub:byte list`; lb;
   `mset:int64`; `ea1:int64`; `el1:num`; `ev1:num`;
   `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`; `pc:num`;
   `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_COOKIE_CHECKER_PRECOMPUTE_DEVICE_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (WIREGUARD_COOKIE_CHECKER_PRECOMPUTE_DEVICE_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`checker:int64`; `wg:int64`; `spub:byte list`; `hid:bool`;
    `mset:int64`; `ea1:int64`; `el1:num`; `ev1:num`; `mcpy:int64`;
    `ea2:int64`; `el2:num`; `ev2:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 512 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_PRESERVED_TAC "rbx_init" `RBX` THEN
  ENSURES_INIT_TAC "s0" THEN
  MAP_EVERY (fun th ->
    MP_TAC(SPECL [`s0:x86state`; `pc:num`] th) THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC)
   [WG_COOKIE_KEY_LABEL_LOADED; WG_MAC1_KEY_LABEL_LOADED] THEN
  WG_STEPS_TAC PD_EXEC (1--5) THEN
  ASM_CASES_TAC `hid:bool` THENL
   [WG_RIP_REWRITE_TAC [ASSUME `hid:bool`] THEN
    WG_RIP_CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC
                    REWRITE_CONV[]) THEN
    WG_STEPS_TAC PD_EXEC (6--8) THEN WG_ABS_ADDR_TAC THEN
    WG_STEPS_TAC PD_EXEC [9] THEN
    ASSUME_TAC LENGTH_WG_LABEL_COOKIE THEN ASSUME_TAC LENGTH_WG_LABEL_MAC1 THEN
    PD_PK_TAC (pd_pk_args `wg_label_cookie`) 10 THEN
    WG_STEPS_TAC PD_EXEC (11--13) THEN WG_ABS_ADDR_TAC THEN
    WG_STEPS_TAC PD_EXEC (14--16) THEN
    PD_PK_TAC (pd_pk_args `wg_label_mac1`) 17 THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[wg_cookie_key; wg_mac1_key];
    WG_RIP_REWRITE_TAC [ASSUME `~hid`] THEN
    WG_RIP_CONV_TAC(WORD_REDUCE_CONV THENC NUM_REDUCE_CONV THENC
                    REWRITE_CONV[]) THEN
    WG_STEPS_TAC PD_EXEC (6--15) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN WG_ZERO_BYTES_TAC]);;
