(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of noise_expire_current_peer_keypairs_spec.ml, as    *)
(* for AArch64: the kernel functions through the PLT with their contracts    *)
(* (the last, _raw_spin_unlock_bh, as a tail call), wg_index_hashtable_remove *)
(* and handshake_zero simulated with their theorems, and the cases of the    *)
(* keypairs.                                                                 *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/noise_expire_current_peer_keypairs_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_NOISE_EXPIRE_CURRENT_PEER_KEYPAIRS_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_noise_expire_current_peer_keypairs";
    layout_range "plt_down_write"; layout_range "plt_up_write";
    layout_range "plt_ktime_get_coarse_with_offset";
    layout_range "plt_raw_spin_lock_bh";
    layout_range "plt_raw_spin_unlock_bh"];;

let EX_EXEC = WIREGUARD_NOISE_EXPIRE_CURRENT_PEER_KEYPAIRS_GCC13_O2_EXEC;;

let EX_REMOVE_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,EX_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_INDEX_HASHTABLE_REMOVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let EX_ZERO_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,EX_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_HANDSHAKE_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let ex_call k = [`read RDI s`; `read RSP s`;
                 `read (memory :> bytes64 (read RSP s)) s`];;

(* The tail call of the unlock (the jump to its PLT stub at step k), which   *)
(* returns to the caller; the test of the current keypair at step m, after   *)
(* the next one if nkz (it is NULL) is false.                                *)

let EX_UNLOCK_TAC k =
  WG_PLT_TAC EX_EXEC k THEN
  WG_CALL_TAC "spin_unlock" EX_EXEC (ex_call k) (k+2) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

let EX_CK_TAC m nkz =
  ASM_CASES_TAC `ck:int64 = word 0` THENL
   [WG_RIP_REWRITE_TAC [VAL_EQ_0; ASSUME `ck:int64 = word 0`] THEN
    WG_STEPS_TAC EX_EXEC ((m+1)--(m+5)) THEN EX_UNLOCK_TAC (m+5);
    WG_RIP_REWRITE_TAC [VAL_EQ_0; ASSUME `~(ck:int64 = word 0)`] THEN
    (if nkz then ALL_TAC else
     ASM_CASES_TAC `nk:int64 = ck` THENL
      [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
         concl th = `nk:int64 = ck`));
       ASSUME_TAC(MP (SPECL [`nk:int64`; `ck:int64`; `72`]
                       WG_NONOVERLAPPING_BYTE_OFFSET)
                     (ASSUME `~(nk:int64 = ck)`))]) THEN
    WG_STEPS_TAC EX_EXEC ((m+1)--(m+6)) THEN EX_UNLOCK_TAC (m+6)];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_NOISE_EXPIRE_CURRENT_PEER_KEYPAIRS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (WIREGUARD_NOISE_EXPIRE_CURRENT_PEER_KEYPAIRS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`peer:int64`; `dev:int64`; `table:int64`; `nx:int64`; `pp:int64`;
    `nk:int64`; `ck:int64`; `dwr:int64`; `uwr:int64`; `ktc:int64`;
    `lk:int64`; `ulk:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4152 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  WG_LABEL_CONTRACTS_TAC
   [`rwsem_contract dwr ea el ev`,"down_write";
    `rwsem_contract uwr ea el ev`,"up_write";
    `ktime_get_coarse_with_offset_contract ktc ea el ev`,"ktime";
    `spinlock_bh_contract lk ea el ev`,"spin_lock";
    `spinlock_bh_contract ulk ea el ev`,"spin_unlock"] THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`)] THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** The handshake ***)

  WG_STEPS_TAC EX_EXEC (1--8) THEN WG_PLT_TAC EX_EXEC 8 THEN
  WG_CALL_TAC "down_write" EX_EXEC (ex_call 8) 10 THEN
  WG_STEPS_TAC EX_EXEC (11--15) THEN
  EX_REMOVE_TAC
   [`read RDI s`; `read RSI s`; `nx:int64`; `pp:int64`; `lk:int64`;
    `ulk:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`;
    `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 16 THEN
  WG_STEPS_TAC EX_EXEC (17--18) THEN
  EX_ZERO_TAC
   [`read RDI s`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 19 THEN
  WG_STEPS_TAC EX_EXEC (20--22) THEN WG_PLT_TAC EX_EXEC 22 THEN
  WG_CALL_TAC "up_write" EX_EXEC (ex_call 22) 24 THEN

  (*** The time and the keypairs ***)

  WG_STEPS_TAC EX_EXEC (25--26) THEN WG_PLT_TAC EX_EXEC 26 THEN
  WG_CALL_TAC "ktime" EX_EXEC (ex_call 26) 28 THEN
  WG_STEPS_TAC EX_EXEC (29--33) THEN WG_PLT_TAC EX_EXEC 33 THEN
  WG_CALL_TAC "spin_lock" EX_EXEC (ex_call 33) 35 THEN
  WG_STEPS_TAC EX_EXEC (36--38) THEN
  ASM_CASES_TAC `nk:int64 = word 0` THENL
   [WG_RIP_REWRITE_TAC [VAL_EQ_0; ASSUME `nk:int64 = word 0`] THEN
    WG_STEPS_TAC EX_EXEC (39--41) THEN EX_CK_TAC 41 true;
    WG_RIP_REWRITE_TAC [VAL_EQ_0; ASSUME `~(nk:int64 = word 0)`] THEN
    WG_STEPS_TAC EX_EXEC (39--42) THEN EX_CK_TAC 42 false]);;
