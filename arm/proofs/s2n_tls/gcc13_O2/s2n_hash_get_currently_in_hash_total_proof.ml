(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_hash_get_currently_in_hash_total_spec.ml: the *)
(* three error reports and the store of the number of bytes absorbed. The    *)
(* cases are split before the simulation, for the conditional frame.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_get_currently_in_hash_total_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HASH_GET_CURRENTLY_IN_HASH_TOTAL_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_hash_get_currently_in_hash_total"; "plt_tls_get_addr"];;

(* The byte of the flag, zero-extended                                       *)

let S2N_HASH_GET_CURRENTLY_IN_HASH_TOTAL_ZX = prove
 (`!b:byte. word_zx b:int32 = word 0 <=> b = word 0`,
  GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ZX_GEN; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(b:byte) MOD 2 EXP 32 = val b` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(b:byte) < 2 EXP 8` THEN
    ARITH_TAC;
    REFL_TAC]);;

let S2N_HASH_GET_CURRENTLY_IN_HASH_TOTAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_HASH_GET_CURRENTLY_IN_HASH_TOTAL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HASH_GET_CURRENTLY_IN_HASH_TOTAL_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let prep =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_PC_TAC[VAL_EQ_0] in
  let final =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC
   [`st:int64`; `out:int64`; `rdy:byte`; `cih:int64`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  (* A NULL state *)
  ASM_CASES_TAC `st:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [prep THEN S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN final;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(st:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* A NULL output *)
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [prep THEN ARM_STEPS_TAC ex [4] THEN S2N_PC_TAC[VAL_EQ_0] THEN
    S2N_ERROR_REPORT_TAC (ex,cs) 5 THEN
    ARM_STEPS_TAC ex (33--36) THEN final;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(out:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* Not ready, or the store *)
  ASM_CASES_TAC `rdy:byte = word 0` THEN ASM_REWRITE_TAC[] THEN
  prep THEN ARM_STEPS_TAC ex [4] THEN S2N_PC_TAC[VAL_EQ_0] THEN
  ARM_STEPS_TAC ex (5--6) THEN
  S2N_PC_TAC[VAL_EQ_0; WORD_ZX_ZX_32_64;
             S2N_HASH_GET_CURRENTLY_IN_HASH_TOTAL_ZX] THENL
   [S2N_ERROR_REPORT_TAC (ex,cs) 7 THEN
    ARM_STEPS_TAC ex (35--38) THEN final;
    ARM_STEPS_TAC ex (7--11) THEN final]);;
