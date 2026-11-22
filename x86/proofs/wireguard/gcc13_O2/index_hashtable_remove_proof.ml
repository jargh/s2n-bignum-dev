(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of index_hashtable_remove_spec.ml, as for AArch64:   *)
(* the lock and the tail call of the unlock through the PLT with their       *)
(* contracts, and the cases of the unlinking.                                *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/index_hashtable_remove_spec.ml";;

let WIREGUARD_INDEX_HASHTABLE_REMOVE_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_index_hashtable_remove";
    layout_range "plt_raw_spin_lock_bh";
    layout_range "plt_raw_spin_unlock_bh"];;

let IR_EXEC = WIREGUARD_INDEX_HASHTABLE_REMOVE_GCC13_O2_EXEC;;

(* The tail call of the unlock (the jump to its PLT stub at step k), which   *)
(* returns to the caller.                                                    *)

let IR_UNLOCK_TAC k =
  WG_PLT_TAC IR_EXEC k THEN
  WG_CALL_TAC "spin_unlock" IR_EXEC
   [`read RDI s`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
   (k+2) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_INDEX_HASHTABLE_REMOVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (WIREGUARD_INDEX_HASHTABLE_REMOVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`table:int64`; `ent:int64`; `nx:int64`; `pp:int64`; `lk:int64`;
    `ulk:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 4120 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun (c,l) ->
    FIRST_ASSUM(fun th ->
      if concl th = c
      then LABEL_TAC l (REWRITE_RULE[spinlock_bh_contract] th)
      else NO_TAC))
   [`spinlock_bh_contract lk ea el ev`,"spin_lock";
    `spinlock_bh_contract ulk ea el ev`,"spin_unlock"] THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`)] THEN
  ENSURES_INIT_TAC "s0" THEN
  WG_STEPS_TAC IR_EXEC (1--6) THEN WG_PLT_TAC IR_EXEC 6 THEN
  WG_CALL_TAC "spin_lock" IR_EXEC
   [`read RDI s`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`]
   8 THEN
  WG_STEPS_TAC IR_EXEC (9--11) THEN
  ASM_CASES_TAC `pp:int64 = word 0` THENL
   [WG_RIP_REWRITE_TAC [VAL_EQ_0; ASSUME `pp:int64 = word 0`] THEN
    WG_STEPS_TAC IR_EXEC (12--15) THEN IR_UNLOCK_TAC 15;
    WG_RIP_REWRITE_TAC [VAL_EQ_0; ASSUME `~(pp:int64 = word 0)`] THEN
    WG_STEPS_TAC IR_EXEC (12--15) THEN
    ASM_CASES_TAC `nx:int64 = word 0` THENL
     [WG_RIP_REWRITE_TAC [VAL_EQ_0; ASSUME `nx:int64 = word 0`] THEN
      WG_STEPS_TAC IR_EXEC (16--20) THEN IR_UNLOCK_TAC 20;
      WG_RIP_REWRITE_TAC [VAL_EQ_0; ASSUME `~(nx:int64 = word 0)`] THEN
      WG_STEPS_TAC IR_EXEC (16--21) THEN IR_UNLOCK_TAC 21]]);;
