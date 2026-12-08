(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_skip_write_ek_spec.ml: the proof of   *)
(* the committed theorem, with the calls of s2n_blob_validate and            *)
(* s2n_stuffer_reserve_space made by their EK variants and the error code    *)
(* carried (a fact of the precondition) across the calls and the stores of   *)
(* the write cursor and of the high water mark.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_space_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_SKIP_WRITE_EK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_skip_write"; "plt_tls_get_addr"];;

(* The result -1 is not 0 (the success clause of the variant is vacuous on   *)
(* the error paths)                                                          *)

let S2N_STUFFER_SKIP_WRITE_EK_NEG1 = prove
 (`~(word 4294967295:int64 = word 0)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* The error code after a call whose result is 0: the implication of the     *)
(* postcondition of the EK variant of the callee, resolved by the result     *)

let S2N_STUFFER_SKIP_WRITE_EK_KEEP_TAC : tactic =
  TRY(FIRST_X_ASSUM(fun th ->
    let a,c = dest_imp(concl th) in
    if not(is_eq c && rand c = `e0:int32`) then failwith "KEEP_TAC" else
    FIRST_ASSUM(fun th2 ->
      if concl th2 = a then ASSUME_TAC(MP th th2) else failwith "KEEP_TAC")));;

(* A 32-bit value zero-extended to 64 bits and truncated again               *)

let S2N_STUFFER_SKIP_WRITE_EK_ZX_ZX = prove
 (`!x:int32. word_zx(word_zx x:int64):int32 = x`,
  GEN_TAC THEN MATCH_MP_TAC WORD_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

(* The condition CS after a 32-bit CMP a, b                                  *)

let S2N_STUFFER_SKIP_WRITE_EK_CS = prove
 (`!a b:int32.
     &(val a) - &(val b):int = &(val(word_sub a b)) <=> val b <= val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

(* The new high water mark selected by the CSEL                              *)

let S2N_STUFFER_SKIP_WRITE_EK_MAX = prove
 (`!hwm wc n:int32.
     val wc + val n < 2 EXP 32
     ==> (if val(word_add n wc) <= val hwm then hwm else word_add n wc) =
         word(MAX (val hwm) (val wc + val n))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `val(word_add n wc:int32) = val wc + val n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `a + b < n ==> b + a < n`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[MAX; GSYM VAL_EQ] THEN
  MP_TAC(ISPEC `hwm:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT] THEN ASM_ARITH_TAC);;

(* An error report as S2N_ERROR_REPORT_TAC (ex,cstac) k simulates it, with   *)
(* b more instructions between the two calls of __tls_get_addr and d more    *)
(* before the call of s2n_calculate_stacktrace (here the move of -1 into     *)
(* w21 after the first call): the 28 + b + d steps from the ADRP at step k   *)
(* up to the return of s2n_calculate_stacktrace.                             *)

let S2N_STUFFER_SKIP_WRITE_EK_ERROR_TAC (ex,cstac) b d k =
  ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 1)--(k + 2)) THEN S2N_PLT_TAC ex (k + 2) THEN
  S2N_CALL_TAC "tls_dbg" ex [`read X30 s`] (k + 7) THEN
  ARM_STEPS_TAC ex ((k + 8)--(k + 13 + b)) THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex [k + 14 + b] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex ((k + 15 + b)--(k + 16 + b)) THEN
  S2N_PLT_TAC ex (k + 16 + b) THEN
  S2N_CALL_TAC "tls_errno" ex [`read X30 s`] (k + 21 + b) THEN
  ARM_STEPS_TAC ex ((k + 22 + b)--(k + 26 + b + d)) THEN
  cstac [`pc:num`; `read X30 s`] (k + 27 + b + d);;

let S2N_STUFFER_SKIP_WRITE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_SKIP_WRITE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_SKIP_WRITE_EK_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bv = sim S2N_BLOB_VALIDATE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rs =
    sim S2N_STUFFER_RESERVE_SPACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  (* For a stuffer that is not NULL, the path up to the return of         *)
  (* s2n_stuffer_reserve_space, with n the low half of X1                 *)
  let prefix =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN `n:int32 = word_zx(x1:int64)` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `read W1 s0`)) THEN
      ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--8) THEN
    bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `e0:int32`] 9 THEN
    S2N_STUFFER_SKIP_WRITE_EK_KEEP_TAC THEN
    ARM_STEPS_TAC ex (10--14) THEN
    SUBGOAL_THEN `read W1 s14 = word_zx(x1:int64)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; S2N_STUFFER_SKIP_WRITE_EK_ZX_ZX];
      ALL_TAC] THEN
    rs [`stuffer:int64`; `word_zx(x1:int64):int32`; `size:int32`;
        `wc:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
        `e0:int32`] 15 THEN
    S2N_STUFFER_SKIP_WRITE_EK_KEEP_TAC in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `n:int32`; `size:int32`;
    `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 128 THEN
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
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--4) THEN
    S2N_STUFFER_SKIP_WRITE_EK_ERROR_TAC (ex,cs) 1 0 5 THEN
    ARM_STEPS_TAC ex (34--38) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[S2N_STUFFER_SKIP_WRITE_EK_NEG1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `val(size:int32) < val(wc:int32) + val(n:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The error of s2n_stuffer_reserve_space *)
    prefix THEN ARM_STEPS_TAC ex (16--22) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[S2N_STUFFER_SKIP_WRITE_EK_NEG1];
    (* The stores of the write cursor and of the high water mark *)
    SUBGOAL_THEN `val(wc:int32) + val(n:int32) < 2 EXP 32` ASSUME_TAC THENL
     [MP_TAC(ISPEC `size:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    prefix THEN ARM_STEPS_TAC ex (16--26) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[S2N_STUFFER_SKIP_WRITE_EK_ZX_ZX;
                S2N_STUFFER_SKIP_WRITE_EK_CS] THEN
    ASM_SIMP_TAC[S2N_STUFFER_SKIP_WRITE_EK_MAX] THEN CONV_TAC WORD_RULE]);;
