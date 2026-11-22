(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of noise_handshake_clear_spec.ml, as for AArch64:    *)
(* down_write and the tail call of up_write through the PLT with their       *)
(* contracts, and wg_index_hashtable_remove and handshake_zero simulated     *)
(* with their theorems.                                                      *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/noise_handshake_clear_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_NOISE_HANDSHAKE_CLEAR_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_noise_handshake_clear"; layout_range "plt_down_write";
    layout_range "plt_up_write"];;

let HC_EXEC = WIREGUARD_NOISE_HANDSHAKE_CLEAR_GCC13_O2_EXEC;;

let HC_REMOVE_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,HC_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_INDEX_HASHTABLE_REMOVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let HC_ZERO_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,HC_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_HANDSHAKE_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_NOISE_HANDSHAKE_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_NOISE_HANDSHAKE_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`hs:int64`; `peer:int64`; `dev:int64`; `table:int64`; `nx:int64`;
    `pp:int64`; `dwr:int64`; `uwr:int64`; `lk:int64`; `ulk:int64`;
    `ea:int64`; `el:num`; `ev:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4144 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  WG_LABEL_CONTRACTS_TAC
   [`rwsem_contract dwr ea el ev`,"down_write";
    `rwsem_contract uwr ea el ev`,"up_write"] THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`)] THEN
  ENSURES_INIT_TAC "s0" THEN
  WG_STEPS_TAC HC_EXEC (1--6) THEN WG_PLT_TAC HC_EXEC 6 THEN
  WG_CALL_TAC "down_write" HC_EXEC
   [`read RDI s`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
   8 THEN
  WG_STEPS_TAC HC_EXEC (9--13) THEN
  HC_REMOVE_TAC
   [`read RDI s`; `read RSI s`; `nx:int64`; `pp:int64`; `lk:int64`;
    `ulk:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`;
    `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 14 THEN
  WG_STEPS_TAC HC_EXEC (15--16) THEN
  HC_ZERO_TAC
   [`read RDI s`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 17 THEN
  WG_STEPS_TAC HC_EXEC (18--21) THEN WG_PLT_TAC HC_EXEC 21 THEN
  WG_CALL_TAC "up_write" HC_EXEC
   [`read RDI s`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
   23 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]);;
