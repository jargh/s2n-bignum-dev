(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_raw_read_ek_spec.ml: the proof of the *)
(* committed theorem, with the call of s2n_blob_validate made by its EK      *)
(* variant and the error code carried (a fact of the precondition) across    *)
(* the call and the stores of the read cursor and the flags.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_RAW_READ_EK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_raw_read"; "plt_tls_get_addr"];;

(* A 32-bit value zero-extended to 64 bits and truncated again               *)

let S2N_STUFFER_RAW_READ_EK_ZX_ZX = prove
 (`!x:int32. word_zx(word_zx x:int64):int32 = x`,
  GEN_TAC THEN MATCH_MP_TAC WORD_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

(* The condition of the "b.hi" after a 32-bit CMP a, b                       *)

let S2N_STUFFER_RAW_READ_EK_HI = prove
 (`!a b:int32.
     (&(val a) - &(val b):int = &(val(word_sub a b)) /\
      ~(val(word_sub a b) = 0)) <=> val b < val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

(* The old read cursor, as the code computes it from the new one             *)

let S2N_STUFFER_RAW_READ_EK_CURSOR = prove
 (`!rc n:int32.
     val rc + val n < 2 EXP 32
     ==> word_sub (word_zx (word_add n rc):int64) (word_zx n) =
         word(val rc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD_ADD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `a + b < n ==> b + a < n`] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

(* The error code after the call of s2n_blob_validate that returned 0: the   *)
(* implication of its postcondition, resolved by the result                  *)

let S2N_STUFFER_RAW_READ_EK_KEEP_TAC : tactic =
  FIRST_X_ASSUM(fun th ->
    let a,c = dest_imp(concl th) in
    if not(is_eq c && rand c = `e0:int32`) then failwith "KEEP_TAC" else
    FIRST_ASSUM(fun th2 ->
      if concl th2 = a then ASSUME_TAC(MP th th2) else failwith "KEEP_TAC"));;

(* The conditional branch at the current state, resolved by rewriting its   *)
(* condition with ths and the assumptions                                    *)

let S2N_STUFFER_RAW_READ_EK_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

let S2N_STUFFER_RAW_READ_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_RAW_READ_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_RAW_READ_EK_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let bv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_VALIDATE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let branch = S2N_STUFFER_RAW_READ_EK_PC_TAC in
  (* For a stuffer that is not NULL, the path up to the comparison of n   *)
  (* with the bytes left (resolved by the assumptions), with n the low    *)
  (* half of X1                                                          *)
  let prefix =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN `n:int32 = word_zx(x1:int64)` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `read W1 s0`)) THEN
      ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--7) THEN
    bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `e0:int32`] 8 THEN
    S2N_STUFFER_RAW_READ_EK_KEEP_TAC THEN
    ARM_STEPS_TAC ex (9--13) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_STUFFER_RAW_READ_EK_ZX_ZX]) THEN
    branch[S2N_STUFFER_RAW_READ_EK_HI] in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `n:int32`; `data:int64`;
    `rc:int32`; `wc:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `e0:int32`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL stuffer *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + val(n:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* Fewer than n bytes left *)
    SUBGOAL_THEN `val(word_sub wc rc:int32) < val(n:int32)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    prefix THEN
    S2N_ERROR_REPORT_TAC (ex,cs) 14 THEN ARM_STEPS_TAC ex (42--46) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The stores of the read cursor and the flags, and the two returns *)
  SUBGOAL_THEN
   `~(val(word_sub wc rc:int32) < val(n:int32)) /\
    val rc + val n < 2 EXP 32`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
    MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  prefix THEN ARM_STEPS_TAC ex (14--20) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_STUFFER_RAW_READ_EK_ZX_ZX]) THEN
  ASM_CASES_TAC `data:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  branch[VAL_EQ_0] THENL
   [ARM_STEPS_TAC ex (21--24); ARM_STEPS_TAC ex (21--25)] THEN
  ENSURES_FINAL_STATE_TAC THEN
  ASM_SIMP_TAC[S2N_STUFFER_RAW_READ_EK_ZX_ZX;
               S2N_STUFFER_RAW_READ_EK_CURSOR] THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN CONV_TAC WORD_BLAST);;
