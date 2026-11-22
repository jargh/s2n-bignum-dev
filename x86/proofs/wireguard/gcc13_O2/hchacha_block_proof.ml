(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of hchacha_block_spec.ml: the jump to                *)
(* hchacha_block_generic, then its theorem, whose precondition is that of    *)
(* hchacha_block at the other address and whose postcondition and frame are  *)
(* the same.                                                                 *)
(* ========================================================================= *)

needs "x86/proofs/wireguard/gcc13_O2/hchacha_block_spec.ml";;

let WIREGUARD_HCHACHA_BLOCK_GCC13_O2_EXEC = X86_MK_EXEC_RANGES_RULE
  wireguard_gcc13_O2_mc [layout_range "hchacha_block"];;

let WIREGUARD_HCHACHA_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (WIREGUARD_HCHACHA_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let EXEC = WIREGUARD_HCHACHA_BLOCK_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `out:int64`; `xs:num->int32`; `pc:num`;
    `stackpointer:int64`; `returnaddress:int64`] THEN
  DISCH_TAC THEN REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  ENSURES_SEQUENCE_TAC `pc + hchacha_block_generic`
   `\s. read RSP s = stackpointer /\
        read (memory :> bytes64 stackpointer) s = returnaddress /\
        C_ARGUMENTS [st; out; word 20] s /\ (read DF s <=> F) /\
        (!i. i < 16
             ==> read (memory :> bytes32(word_add st (word(4 * i)))) s =
                 xs i)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[C_ARGUMENTS] THEN ENSURES_INIT_TAC "s0" THEN
    FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
    CONV_TAC(LAND_CONV(EXPAND_CASES_CONV THENC NUM_REDUCE_CONV)) THEN
    REWRITE_TAC[WORD_ADD_0] THEN STRIP_TAC THEN
    X86_STEPS_TAC EXEC [1] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[WORD_ADD_0];
    REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
     (SPECL [`st:int64`; `out:int64`; `xs:num->int32`; `pc:num`;
             `stackpointer:int64`; `returnaddress:int64`]
      WIREGUARD_HCHACHA_BLOCK_GENERIC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) THEN
    ASM_REWRITE_TAC[]]);;
