(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of handshake_init_spec.ml: the copies of the 64-bit  *)
(* words of wg_h0 and wg_ck0 from the data, then mix_hash, called as a tail  *)
(* call, simulated with its theorem.                                         *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/handshake_init_spec.ml";;
needs "x86/proofs/wireguard/gcc13_O2/noise_common.ml";;

let WIREGUARD_HANDSHAKE_INIT_GCC13_O2_EXEC = X86_MK_EXEC_RANGES_RULE
  wireguard_gcc13_O2_mc [layout_range "handshake_init"];;

let HI_EXEC = WIREGUARD_HANDSHAKE_INIT_GCC13_O2_EXEC;;

let HI_MIX_HASH_TAC = X86_SUBROUTINE_SIM_TAC
  (wireguard_gcc13_O2_mc,HI_EXEC,0,wireguard_gcc13_O2_mc,
   WIREGUARD_MIX_HASH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* The 64-bit words of the 32 bytes at word(pc + k) in s0, at the addresses  *)
(* word(pc + k + 8 * j) of the code's reads relative to the instruction      *)
(* pointer.                                                                  *)

let HI_DATA_WORDS_TAC k =
  let a = mk_comb(`word:num->int64`,
                  mk_binop `(+):num->num->num` `pc:num` (mk_small_numeral k)) in
  WG_BYTES32_WORDS_TAC a `s0:x86state` THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV WG_WORD_ADD_NUMERALS_CONV));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let WIREGUARD_HANDSHAKE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_HANDSHAKE_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC
   [`ck:int64`; `hash:int64`; `rs:int64`; `rsb:byte list`;
    `mset:int64`; `ea1:int64`; `el1:num`; `ev1:num`;
    `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`; `pc:num`] THEN
  WORD_FORALL_OFFSET_TAC 504 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `returnaddress:int64`] THEN
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; C_ARGUMENTS;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ENSURES_INIT_TAC "s0" THEN
  HI_DATA_WORDS_TAC (layout "data_handshake_init_hash") THEN
  HI_DATA_WORDS_TAC (layout "data_handshake_init_chaining_key") THEN
  WG_STEPS_TAC HI_EXEC (1--21) THEN
  ASSUME_TAC LENGTH_WG_CK0_H0 THEN
  SUBGOAL_THEN `read (memory :> bytes(hash,32)) s21 = num_of_bytelist wg_h0`
  ASSUME_TAC THENL [WG_BYTES32_OF_WORDS_TAC[LENGTH_WG_CK0_H0]; ALL_TAC] THEN
  ASSUME_TAC(WORD_REDUCE_CONV `val(word 32:int64)`) THEN
  ASSUME_TAC(ARITH_RULE `32 + 32 < 2 EXP 64`) THEN
  HI_MIX_HASH_TAC
   [`read RDI s`; `read RSI s`; `read RDX s`; `wg_h0`; `rsb:byte list`;
    `mset:int64`; `ea1:int64`; `el1:num`; `ev1:num`;
    `mcpy:int64`; `ea2:int64`; `el2:num`; `ev2:num`; `pc:num`;
    `read RSP s`; `read (memory :> bytes64 (read RSP s)) s`] 22 THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  WG_BYTES32_OF_WORDS_TAC[LENGTH_WG_CK0_H0]);;
