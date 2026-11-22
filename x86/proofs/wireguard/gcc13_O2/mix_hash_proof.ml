(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of mix_hash_spec.ml, as for AArch64: the state on    *)
(* the stack initialized for an unkeyed 32-byte hash, the two updates and    *)
(* the final simulated with their theorems, and WG_HASH_STREAM.              *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/mix_hash_spec.ml";;

let WIREGUARD_MIX_HASH_GCC13_O2_EXEC = X86_MK_EXEC_RANGES_RULE
  wireguard_gcc13_O2_mc [layout_range "mix_hash"];;

let MIX_HASH_UPDATE_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,WIREGUARD_MIX_HASH_GCC13_O2_EXEC,0,
   wireguard_gcc13_O2_mc,
   WIREGUARD_BLAKE2S_UPDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let MIX_HASH_FINAL_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,WIREGUARD_MIX_HASH_GCC13_O2_EXEC,0,
   wireguard_gcc13_O2_mc,
   WIREGUARD_BLAKE2S_FINAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let WIREGUARD_MIX_HASH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_MIX_HASH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let EXEC = WIREGUARD_MIX_HASH_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC
   [`hash:int64`; `src:int64`; `srclen:int64`; `hb:byte list`; `sb:byte list`;
    `mset:int64`; `ea1:int64`; `el1:num`; `ev1:num`;
    `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 504 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MAP_EVERY (fun (n,c) -> ENSURES_PRESERVED_TAC n c)
   [("rbx_init",`RBX`); ("rbp_init",`RBP`); ("r12_init",`R12`);
    ("r13_init",`R13`)] THEN
  ENSURES_INIT_TAC "s0" THEN

  (*** Zero the state, at stackpointer + 352, and initialize it ***)

  WG_STEPS_TAC EXEC (1--14) THEN MEMSET_STEP_TAC EXEC 15 THEN
  MEMSET_ZERO_WORDS64_TAC `word_add stackpointer (word 352):int64` 120
    [32; 40] `s15:x86state` THEN
  WG_STEPS_TAC EXEC (16--27) THEN
  BLAKE2S_STATE_INIT_TAC `word_add stackpointer (word 352):int64`
    `s27:x86state` THEN

  (*** blake2s_update of the hash ***)

  ASSUME_TAC(INST_TYPE [`:byte`,`:A`] (CONJUNCT1 LENGTH)) THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 32:int64)`) THEN
  MIX_HASH_UPDATE_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `blake2s_h0 0 32`;
    `[]:byte list`; `hb:byte list`; `32`; `mcpy:int64`; `ea2:int64`;
    `el2:num`; `ev2:num`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 28 THEN

  (*** blake2s_update of src ***)

  BLAKE2S_STATE_EXPAND_TAC `s28:x86state` THEN
  WG_STEPS_TAC EXEC (29--32) THEN
  BLAKE2S_STATE_COLLECT_TAC
   `blake2s_state_at (word_add stackpointer (word 352)) (blake2s_h0 0 32)
      (APPEND [] hb) 32 s32` THEN
  SUBGOAL_THEN `LENGTH(APPEND [] (hb:byte list)) + val(srclen:int64) < 2 EXP 64`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_CLAUSES]; ALL_TAC] THEN
  MIX_HASH_UPDATE_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `blake2s_h0 0 32`;
    `APPEND [] hb:byte list`; `sb:byte list`; `32`; `mcpy:int64`;
    `ea2:int64`; `el2:num`; `ev2:num`; `pc:num`; `read RSP s`;
    `read (memory :> bytes64 (read RSP s)) s`] 33 THEN

  (*** blake2s_final to the hash ***)

  BLAKE2S_STATE_EXPAND_TAC `s33:x86state` THEN
  WG_STEPS_TAC EXEC (34--36) THEN
  BLAKE2S_STATE_COLLECT_TAC
   `blake2s_state_at (word_add stackpointer (word 352)) (blake2s_h0 0 32)
      (APPEND (APPEND [] hb) sb) 32 s36` THEN
  SUBGOAL_THEN `LENGTH(APPEND (APPEND [] hb) (sb:byte list)) < 2 EXP 64`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ADD_CLAUSES]; ALL_TAC] THEN
  MIX_HASH_FINAL_TAC
   [`read RDI s`; `read RSI s`; `blake2s_h0 0 32`;
    `APPEND (APPEND [] hb) sb:byte list`; `32`;
    `mset:int64`; `ea1:int64`; `el1:num`; `ev1:num`;
    `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`;
    `pc:num`; `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 37 THEN
  WG_STEPS_TAC EXEC (38--43) THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[wg_mix_hash; WG_HASH_STREAM; LENGTH_APPEND] THEN
  REWRITE_TAC[APPEND] THEN ASM_REWRITE_TAC[]);;
