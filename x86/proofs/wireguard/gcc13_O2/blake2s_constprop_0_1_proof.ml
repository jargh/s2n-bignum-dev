(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of blake2s_constprop_0_1_spec.ml, as for AArch64:    *)
(* the zeroing of the state on the stack (REP STOSQ) and the stores of       *)
(* blake2s_init for an unkeyed 32-byte hash, then blake2s_update with        *)
(* handshake_name and blake2s_final into handshake_init_chaining_key,        *)
(* simulated with their theorems, and WG_HASH_STREAM.                        *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/blake2s_constprop_0_1_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/rodata.ml";;

let WIREGUARD_BLAKE2S_CONSTPROP_0_1_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "blake2s_constprop_0_1"];;

let B1_EXEC = WIREGUARD_BLAKE2S_CONSTPROP_0_1_GCC13_O2_EXEC;;

let B1_UPDATE_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,B1_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let B1_FINAL_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,B1_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_BLAKE2S_FINAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* The state (at stackpointer + 352) after the data, the construction.       *)

let b1_d = `APPEND [] wg_construction`;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_BLAKE2S_CONSTPROP_0_1_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_BLAKE2S_CONSTPROP_0_1_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`mset:int64`; `ea1:int64`; `el1:num`; `ev1:num`; `mcpy:int64`;
    `ea2:int64`; `el2:num`; `ev2:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 480 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_PRESERVED_TAC "rbx_init" `RBX` THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`s0:x86state`; `pc:num`] WG_HANDSHAKE_NAME_LOADED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN

  (*** blake2s_init: the zeroing and the initial words ***)

  WG_STEPS_TAC B1_EXEC (1--5) THEN WG_ABS_ADDR_TAC THEN
  WG_STEPS_TAC B1_EXEC (6--8) THEN MEMSET_STEP_TAC B1_EXEC 9 THEN
  MEMSET_ZERO_WORDS64_TAC `word_add stackpointer (word 352):int64` 120
    [32; 40] `s9:x86state` THEN
  WG_STEPS_TAC B1_EXEC (10--21) THEN
  BLAKE2S_STATE_INIT_TAC `word_add stackpointer (word 352):int64`
    `s21:x86state` THEN

  (*** The update with the construction, and the final ***)

  ASSUME_TAC(INST_TYPE [`:byte`,`:A`] (CONJUNCT1 LENGTH)) THEN
  ASSUME_TAC LENGTH_WG_CONSTRUCTION THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 37:int64)`) THEN
  B1_UPDATE_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `blake2s_h0 0 32`;
    `[]:byte list`; `wg_construction`; `32`; `mcpy:int64`; `ea2:int64`;
    `el2:num`; `ev2:num`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 22 THEN
  BLAKE2S_STATE_EXPAND_TAC `s22:x86state` THEN
  WG_STEPS_TAC B1_EXEC (23--24) THEN WG_ABS_ADDR_TAC THEN
  WG_STEPS_TAC B1_EXEC [25] THEN
  BLAKE2S_STATE_COLLECT_TAC
   (list_mk_comb(`blake2s_state_at`,
      [`word_add stackpointer (word 352):int64`; `blake2s_h0 0 32`; b1_d;
       `32`; `s25:x86state`])) THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool`
    (mk_comb(`LENGTH:byte list->num`,b1_d)) `2 EXP 64`)
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  B1_FINAL_TAC
   [`read RDI s`; `read RSI s`; `blake2s_h0 0 32`; b1_d; `32`;
    `mset:int64`; `ea1:int64`; `el1:num`; `ev1:num`;
    `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`;
    `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 26 THEN
  WG_STEPS_TAC B1_EXEC (27--29) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN REWRITE_TAC[APPEND; wg_ck0] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC WG_HASH_STREAM THEN
  REWRITE_TAC[LENGTH_WG_CONSTRUCTION] THEN CONV_TAC NUM_REDUCE_CONV);;
