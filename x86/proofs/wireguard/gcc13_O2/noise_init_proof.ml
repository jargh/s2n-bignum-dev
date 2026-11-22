(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of noise_init_spec.ml, as for AArch64: the chaining  *)
(* key by blake2s_constprop_0_1, then the hash of it and the identifier with *)
(* blake2s_update and blake2s_final, simulated with their theorems.          *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/relative.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_init_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;
needs "x86/proofs/wireguard/gcc13_O2/rodata.ml";;

let WIREGUARD_NOISE_INIT_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "wg_noise_init"];;

let NI_EXEC = WIREGUARD_NOISE_INIT_GCC13_O2_EXEC;;

let NI_CK_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,NI_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_BLAKE2S_CONSTPROP_0_1_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let NI_UPDATE_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,NI_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let NI_FINAL_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,NI_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_BLAKE2S_FINAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* The state (at stackpointer + 488) after the data d in s.                  *)

let ni_state_at d s =
  list_mk_comb(`blake2s_state_at`,
    [`word_add stackpointer (word 488):int64`; `blake2s_h0 0 32`; d; `32`;
     s]);;

let ni_d1 = `APPEND [] wg_ck0`;;

let ni_d2 = `APPEND (APPEND [] wg_ck0) wg_identifier`;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_NOISE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_NOISE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`mset:int64`; `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`; `pc:num`]
  THEN
  WORD_FORALL_OFFSET_TAC 616 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; PAIRWISE; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_PRESERVED_TAC "rbx_init" `RBX` THEN
  ENSURES_INIT_TAC "s0" THEN
  MP_TAC(SPECL [`s0:x86state`; `pc:num`] WG_IDENTIFIER_NAME_LOADED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN

  (*** The zeroing of the state and the chaining key ***)

  WG_STEPS_TAC NI_EXEC (1--6) THEN MEMSET_STEP_TAC NI_EXEC 7 THEN
  WG_STEPS_TAC NI_EXEC [8] THEN
  NI_CK_TAC
   [`mset:int64`; `ea:int64`; `el:num`; `ev:num`; `mcpy:int64`; `ea:int64`;
    `el:num`; `ev:num`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 9 THEN

  (*** blake2s_init, the updates with the chaining key and the identifier, ***)
  (*** and the final                                                       ***)

  WG_STEPS_TAC NI_EXEC (10--14) THEN WG_ABS_ADDR_TAC THEN
  WG_STEPS_TAC NI_EXEC (15--25) THEN
  BLAKE2S_STATE_INIT_TAC `word_add stackpointer (word 488):int64`
    `s25:x86state` THEN
  ASSUME_TAC(INST_TYPE [`:byte`,`:A`] (CONJUNCT1 LENGTH)) THEN
  ASSUME_TAC LENGTH_WG_CK0_H0 THEN ASSUME_TAC LENGTH_WG_IDENTIFIER THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 32:int64)`) THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 34:int64)`) THEN
  NI_UPDATE_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `blake2s_h0 0 32`;
    `[]:byte list`; `wg_ck0`; `32`; `mcpy:int64`; `ea:int64`;
    `el:num`; `ev:num`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 26 THEN
  BLAKE2S_STATE_EXPAND_TAC `s26:x86state` THEN
  WG_STEPS_TAC NI_EXEC (27--29) THEN WG_ABS_ADDR_TAC THEN
  WG_STEPS_TAC NI_EXEC [30] THEN
  BLAKE2S_STATE_COLLECT_TAC (ni_state_at ni_d1 `s30:x86state`) THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool`
    (mk_binop `(+):num->num->num` (mk_comb(`LENGTH:byte list->num`,ni_d1))
              `34`) `2 EXP 64`)
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  NI_UPDATE_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `blake2s_h0 0 32`;
    ni_d1; `wg_identifier`; `32`; `mcpy:int64`; `ea:int64`;
    `el:num`; `ev:num`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 31 THEN
  BLAKE2S_STATE_EXPAND_TAC `s31:x86state` THEN
  WG_STEPS_TAC NI_EXEC (32--33) THEN WG_ABS_ADDR_TAC THEN
  WG_STEPS_TAC NI_EXEC [34] THEN
  BLAKE2S_STATE_COLLECT_TAC (ni_state_at ni_d2 `s34:x86state`) THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool`
    (mk_comb(`LENGTH:byte list->num`,ni_d2)) `2 EXP 64`)
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  NI_FINAL_TAC
   [`read RDI s`; `read RSI s`; `blake2s_h0 0 32`; ni_d2; `32`;
    `mset:int64`; `ea:int64`; `el:num`; `ev:num`;
    `mcpy:int64`; `ea:int64`; `el:num`; `ev:num`;
    `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 35 THEN
  WG_STEPS_TAC NI_EXEC (36--38) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN REWRITE_TAC[APPEND; wg_h0] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC WG_HASH_STREAM THEN
  ASM_REWRITE_TAC[LENGTH_APPEND] THEN CONV_TAC NUM_REDUCE_CONV);;
