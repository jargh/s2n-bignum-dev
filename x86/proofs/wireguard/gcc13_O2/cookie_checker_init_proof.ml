(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of cookie_checker_init_spec.ml, as for AArch64: the  *)
(* kernel functions through the PLT with their contracts.                    *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/cookie_checker_init_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_COOKIE_CHECKER_INIT_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_cookie_checker_init"; layout_range "plt_init_rwsem";
    layout_range "plt_ktime_get_coarse_with_offset";
    layout_range "plt_get_random_bytes"];;

let KC_EXEC = WIREGUARD_COOKIE_CHECKER_INIT_GCC13_O2_EXEC;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_COOKIE_CHECKER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_COOKIE_CHECKER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`checker:int64`; `wg:int64`; `irw:int64`; `ktc:int64`; `grb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4120 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  WG_LABEL_CONTRACTS_TAC
   [`init_rwsem_contract irw ea el ev`,"init_rwsem";
    `ktime_get_coarse_with_offset_contract ktc ea el ev`,"ktime";
    `get_random_bytes_contract grb ea el ev`,"get_random_bytes"] THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`)] THEN
  ENSURES_INIT_TAC "s0" THEN
  WG_STEPS_TAC KC_EXEC (1--8) THEN WG_PLT_TAC KC_EXEC 8 THEN
  WG_CALL_TAC "init_rwsem" KC_EXEC
   [`read RDI s`; `read RSI s`; `read RDX s`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 10 THEN
  WG_STEPS_TAC KC_EXEC (11--12) THEN WG_PLT_TAC KC_EXEC 12 THEN
  WG_CALL_TAC "ktime" KC_EXEC
   [`read RDI s`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
   14 THEN
  WG_STEPS_TAC KC_EXEC (15--18) THEN WG_PLT_TAC KC_EXEC 18 THEN
  WG_CALL_TAC "get_random_bytes" KC_EXEC
   [`read RDI s`; `read RSI s`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 20 THEN
  WG_STEPS_TAC KC_EXEC (21--24) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
