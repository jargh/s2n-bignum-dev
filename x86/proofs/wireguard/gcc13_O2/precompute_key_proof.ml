(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of precompute_key_spec.ml, as for AArch64 (and as    *)
(* for mix_hash): the state on the stack initialized for an unkeyed 32-byte  *)
(* hash, the updates with the label and the public key and the final         *)
(* simulated with their theorems, and WG_HASH_STREAM.                        *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/precompute_key_spec.ml";;

let WIREGUARD_PRECOMPUTE_KEY_GCC13_O2_EXEC =
  X86_MK_EXEC_RANGES_RULE wireguard_gcc13_O2_mc
   [layout_range "precompute_key"];;

let PK_EXEC = WIREGUARD_PRECOMPUTE_KEY_GCC13_O2_EXEC;;

let PK_UPDATE_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,PK_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let PK_FINAL_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,PK_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_BLAKE2S_FINAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* The state (at stackpointer + 352) after the data d in s.                  *)

let pk_state_at d s =
  list_mk_comb(`blake2s_state_at`,
    [`word_add stackpointer (word 352):int64`; `blake2s_h0 0 32`; d; `32`;
     s]);;

let pk_d1 = `APPEND [] (lb:byte list)`;;

let pk_d2 = `APPEND (APPEND [] (lb:byte list)) pb`;;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_PRECOMPUTE_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_PRECOMPUTE_KEY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`key:int64`; `pub:int64`; `label:int64`; `pb:byte list`; `lb:byte list`;
    `mset:int64`; `ea1:int64`; `el1:num`; `ev1:num`; `mcpy:int64`;
    `ea2:int64`; `el2:num`; `ev2:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 496 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`)] THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** blake2s_init: the zeroing and the initial words ***)

  WG_STEPS_TAC PK_EXEC (1--12) THEN MEMSET_STEP_TAC PK_EXEC 13 THEN
  MEMSET_ZERO_WORDS64_TAC `word_add stackpointer (word 352):int64` 120
    [32; 40] `s13:x86state` THEN
  WG_STEPS_TAC PK_EXEC (14--25) THEN
  BLAKE2S_STATE_INIT_TAC `word_add stackpointer (word 352):int64`
    `s25:x86state` THEN

  (*** The updates with the label and the public key, and the final ***)

  ASSUME_TAC(INST_TYPE [`:byte`,`:A`] (CONJUNCT1 LENGTH)) THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 8:int64)`) THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 32:int64)`) THEN
  PK_UPDATE_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `blake2s_h0 0 32`;
    `[]:byte list`; `lb:byte list`; `32`; `mcpy:int64`; `ea2:int64`;
    `el2:num`; `ev2:num`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 26 THEN
  BLAKE2S_STATE_EXPAND_TAC `s26:x86state` THEN
  WG_STEPS_TAC PK_EXEC (27--30) THEN
  BLAKE2S_STATE_COLLECT_TAC (pk_state_at pk_d1 `s30:x86state`) THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool`
    (mk_binop `(+):num->num->num` (mk_comb(`LENGTH:byte list->num`,pk_d1))
              `32`) `2 EXP 64`)
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  PK_UPDATE_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `blake2s_h0 0 32`;
    pk_d1; `pb:byte list`; `32`; `mcpy:int64`; `ea2:int64`; `el2:num`;
    `ev2:num`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 31 THEN
  BLAKE2S_STATE_EXPAND_TAC `s31:x86state` THEN
  WG_STEPS_TAC PK_EXEC (32--34) THEN
  BLAKE2S_STATE_COLLECT_TAC (pk_state_at pk_d2 `s34:x86state`) THEN
  SUBGOAL_THEN (mk_binop `(<):num->num->bool`
    (mk_comb(`LENGTH:byte list->num`,pk_d2)) `2 EXP 64`)
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  PK_FINAL_TAC
   [`read RDI s`; `read RSI s`; `blake2s_h0 0 32`; pk_d2; `32`;
    `mset:int64`; `ea1:int64`; `el1:num`; `ev1:num`;
    `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`;
    `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 35 THEN
  WG_STEPS_TAC PK_EXEC (36--40) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN REWRITE_TAC[APPEND] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC WG_HASH_STREAM THEN
  ASM_REWRITE_TAC[LENGTH_APPEND] THEN CONV_TAC NUM_REDUCE_CONV);;
