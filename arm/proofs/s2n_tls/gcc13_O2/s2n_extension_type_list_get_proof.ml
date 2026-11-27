(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extension_type_list_get_spec.ml: the two      *)
(* error reports and the store of the address of the entry, computed by an   *)
(* ADD with the zero-extended list_type shifted by 4.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_type_list_get_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_EXTENSION_TYPE_LIST_GET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extension_type_list_get"; "plt_tls_get_addr"];;

(* The condition HI after a CMP with 9, and the address of the entry         *)

let S2N_EXTENSION_TYPE_LIST_GET_HI9 = prove
 (`!a:int32.
     (&(val a) - &9:int = &(val(word_sub a (word 9))) /\
      ~(val(word_sub a (word 9)) = 0)) <=> 10 <= val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 9:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN DISCH_THEN SUBST1_TAC THEN
  ARITH_TAC);;

let S2N_EXTENSION_TYPE_LIST_GET_ADDR = prove
 (`!pc (x:int32).
     word_add (word_add (word pc) (word data_extension_lists))
              (word_shl (word_zx x:int64) 4) =
     word(pc + data_extension_lists + 16 * val x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[word_shl; word_zx] THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
  REWRITE_TAC[WORD_EQ; DIMINDEX_64] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; CONG] THEN
  CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[EXP; MULT_SYM] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_EXTENSION_TYPE_LIST_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTENSION_TYPE_LIST_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_EXTENSION_TYPE_LIST_GET_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  MAP_EVERY X_GEN_TAC [`list_type:int32`; `out:int64`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `10 <= val(list_type:int32)` THEN ASM_REWRITE_TAC[] THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x0:int64` `read X0` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `list_type:int32` `x0:int64` THEN
  run THEN
  S2N_PC_TAC[S2N_EXTENSION_TYPE_LIST_GET_HI9] THEN run THEN
  S2N_FINAL_TAC THEN
  REWRITE_TAC[GSYM S2N_EXTENSION_TYPE_LIST_GET_ADDR] THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_RULE);;
