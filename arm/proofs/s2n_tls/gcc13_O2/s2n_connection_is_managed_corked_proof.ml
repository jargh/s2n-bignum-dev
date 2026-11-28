(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_is_managed_corked_spec.ml: two     *)
(* paths, by the test of conn (the error report, and the 64-bit load with    *)
(* AND, CMP and CSET, whose low half is the 32-bit word of the statement).   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_managed_corked_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CONNECTION_IS_MANAGED_CORKED_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_is_managed_corked"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the 32-bit word at an address is the low half of the 64-bit word  *)
(* there, and the test of the two bits with the mask 0x81.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CIMC_BYTES32 = prove
 (`!(a:int64) s. read (memory :> bytes32 a) s =
                 word_zx (read (memory :> bytes64 a) s)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; READ_COMPONENT_COMPOSE; BYTES32_WBYTES;
              BYTES64_WBYTES; VAL_READ_WBYTES; DIMINDEX_32; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `4294967296 = 2 EXP (8 * 4)`; READ_BYTES_MOD] THEN
  REWRITE_TAC[ARITH_RULE `MIN 8 4 = 4`]);;

let S2N_CIMC_BITS = prove
 (`!w:int64. (val(word_sub (word_and w (word 129)) (word 129)) = 0 <=>
             bit 0 (word_zx w:int32) /\ bit 7 (word_zx w:int32))`,
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; BIT_WORD_ZX; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN GEN_TAC THEN BITBLAST_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_IS_MANAGED_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CONNECTION_IS_MANAGED_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_IS_MANAGED_CORKED_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `fl:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  GHOST_INTRO_TAC `w64:int64` `read (memory :> bytes64 conn)` THEN
  ENSURES_INIT_TAC "s0" THEN
  SUBGOAL_THEN `fl:int32 = word_zx(w64:int64)` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[S2N_CIMC_BYTES32]; ALL_TAC] THEN
  run THEN S2N_FINAL_TAC THEN
  REWRITE_TAC[S2N_CIMC_BITS] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC WORD_REDUCE_CONV);;
