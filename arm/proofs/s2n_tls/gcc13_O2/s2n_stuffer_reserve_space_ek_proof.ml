(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_reserve_space_spec.ml: the error      *)
(* report for a NULL stuffer, the call of s2n_blob_validate (whose error     *)
(* cannot happen), the comparison of n with the space left after the write   *)
(* cursor and the return of 0 when the bytes fit, or the test of the         *)
(* growable flag and the error report when it is clear. The path that makes  *)
(* the stuffer grow is excluded by the precondition. The stack pointer is    *)
(* rebased so that the frames of the function and of s2n_blob_validate are   *)
(* at offsets from one variable.                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_space_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_RESERVE_SPACE_EK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_reserve_space"; "plt_tls_get_addr"];;

(* The result -1 is not 0 (the success clause of the variant is vacuous on   *)
(* the error paths)                                                          *)

let S2N_STUFFER_RESERVE_SPACE_EK_NEG1 = prove
 (`~(word 4294967295:int64 = word 0)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* A 32-bit value zero-extended to 64 bits and truncated again               *)

let S2N_STUFFER_RESERVE_SPACE_EK_ZX_ZX = prove
 (`!x:int32. word_zx(word_zx x:int64):int32 = x`,
  GEN_TAC THEN MATCH_MP_TAC WORD_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

(* The condition of the "b.cs" after a 32-bit CMP a, b                       *)

let S2N_STUFFER_RESERVE_SPACE_EK_CS = prove
 (`!a b:int32.
     &(val a) - &(val b):int = &(val(word_sub a b)) <=> val b <= val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

(* The error code after the call of s2n_blob_validate that returned 0: the   *)
(* implication of its postcondition, resolved by the result                  *)

let S2N_STUFFER_RESERVE_SPACE_EK_KEEP_TAC : tactic =
  FIRST_X_ASSUM(fun th ->
    let a,c = dest_imp(concl th) in
    if not(is_eq c && rand c = `e0:int32`) then failwith "KEEP_TAC" else
    FIRST_ASSUM(fun th2 ->
      if concl th2 = a then ASSUME_TAC(MP th th2) else failwith "KEEP_TAC"));;

(* The conditional branch at the current state, resolved by rewriting its   *)
(* condition with ths and the assumptions                                    *)

let S2N_STUFFER_RESERVE_SPACE_EK_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

(* An error report as S2N_ERROR_REPORT_TAC (ex,cstac) k simulates it, with   *)
(* b more instructions between the two calls of __tls_get_addr and d more    *)
(* before the call of s2n_calculate_stacktrace (here the move of -1 into     *)
(* w21 after the first call): the 28 + b + d steps from the ADRP at step k   *)
(* up to the return of s2n_calculate_stacktrace.                             *)

let S2N_STUFFER_RESERVE_SPACE_EK_ERROR_TAC (ex,cstac) b d k =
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

let S2N_STUFFER_RESERVE_SPACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_RESERVE_SPACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_RESERVE_SPACE_EK_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let bv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_VALIDATE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let branch = S2N_STUFFER_RESERVE_SPACE_EK_PC_TAC
  and report = S2N_STUFFER_RESERVE_SPACE_EK_ERROR_TAC (ex,cs) 1 0 in
  (* For a stuffer that is not NULL, the path up to the comparison of n   *)
  (* with the space left (resolved by the assumptions), with n the low    *)
  (* half of X1                                                          *)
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
    S2N_STUFFER_RESERVE_SPACE_EK_KEEP_TAC THEN
    ARM_STEPS_TAC ex (10--16) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_STUFFER_RESERVE_SPACE_EK_ZX_ZX]) THEN
    branch[S2N_STUFFER_RESERVE_SPACE_EK_CS] in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `n:int32`; `size:int32`;
    `wc:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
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
    ARM_STEPS_TAC ex (1--4) THEN report 5 THEN ARM_STEPS_TAC ex (34--38) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[S2N_STUFFER_RESERVE_SPACE_EK_NEG1];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `val(size:int32) < val(wc:int32) + val(n:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The bytes do not fit, and the stuffer is not growable *)
    SUBGOAL_THEN
     `~(val(n:int32) <= val(word_sub size wc:int32)) /\ ~bit 1 (fl:byte)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]];
      ALL_TAC] THEN
    prefix THEN ARM_STEPS_TAC ex (17--18) THEN
    branch[BIT_WORD_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
    report 19 THEN ARM_STEPS_TAC ex (48--53) THEN
    ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[S2N_STUFFER_RESERVE_SPACE_EK_NEG1];
    (* The bytes fit *)
    SUBGOAL_THEN `val(n:int32) <= val(word_sub size wc:int32)` ASSUME_TAC
    THENL [ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_ARITH_TAC;
           ALL_TAC] THEN
    prefix THEN ARM_STEPS_TAC ex (17--21) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[]]);;
