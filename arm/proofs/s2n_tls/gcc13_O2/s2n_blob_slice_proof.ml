(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_blob_slice_spec.ml: the error reports for a   *)
(* NULL b and a NULL slice, the call of s2n_add_overflow (which writes the   *)
(* sum into a local variable of the frame) and the return of its error, the  *)
(* comparison with the size of b and its error report, or the stores of the  *)
(* fields of slice. The stack pointer is rebased so that the frames of the   *)
(* function and of s2n_add_overflow are at offsets from one variable.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_slice_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_BLOB_SLICE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_blob_slice"; "plt_tls_get_addr"];;

(* The address of the local variable for the sum, 4 bytes below the stack    *)
(* pointer at the entry (word_add sp (word 80) after the rebasing), is not   *)
(* NULL.                                                                     *)

let S2N_BLOB_SLICE_SUM_NONZERO = prove
 (`!sp:int64. aligned 16 (word_add sp (word 80))
              ==> ~(word_add sp (word 76) = word 0)`,
  GEN_TAC THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[WORD_RULE
   `word_add (x:int64) (word 80) = word_add (word_add x (word 76)) (word 4)`]
  THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[WORD_ADD_0; aligned; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC(NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV DIVIDES_CONV) THEN
  REWRITE_TAC[]);;

(* The 32-bit argument w, given by an assumption read Wn s0 = w, is the low  *)
(* half of the ghost x of read Xn: substitute word_zx x for w.               *)

let S2N_BLOB_SLICE_WARG_TAC w x =
  SUBGOAL_THEN (mk_eq(w,mk_comb(`word_zx:int64->int32`,x)))
   SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rand(concl th) = w &&
      (match lhand(concl th) with
         Comb(Comb(Const("read",_),_),Var("s0",_)) -> true
       | _ -> false))) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
    MESON_TAC[];
    ALL_TAC];;

let S2N_BLOB_SLICE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_BLOB_SLICE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_BLOB_SLICE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let ao = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_ADD_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  MAP_EVERY X_GEN_TAC [`b:int64`; `slice:int64`; `offset:int32`;
    `size:int32`; `data:int64`; `len:int32`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `b:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL b *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(b:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `slice:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
  GHOST_INTRO_TAC `x2:int64` `read X2` THEN
  GHOST_INTRO_TAC `x3:int64` `read X3` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THENL
   [(* A NULL slice *)
    ARM_STEPS_TAC ex (1--7) THEN S2N_ERROR_REPORT_TAC (ex,cs) 8 THEN
    ARM_STEPS_TAC ex (36--39) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The call of s2n_add_overflow, for both of its results *)
  SUBGOAL_THEN `~(val(slice:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  S2N_BLOB_SLICE_WARG_TAC `offset:int32` `x2:int64` THEN
  S2N_BLOB_SLICE_WARG_TAC `size:int32` `x3:int64` THEN
  ARM_STEPS_TAC ex (1--15) THEN
  SUBGOAL_THEN `read W0 s15 = word_zx (x2:int64) /\
                read W1 s15 = word_zx (x3:int64)` STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
    SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_BLOB_SLICE_SUM_NONZERO) THEN
  ASM_CASES_TAC
   `2 EXP 32 <= val(word_zx (x2:int64):int32) + val(word_zx (x3:int64):int32)`
  THEN ASM_REWRITE_TAC[] THEN
  ao [`word_zx (x2:int64):int32`; `word_zx (x3:int64):int32`;
      `word_add stackpointer (word 76):int64`; `pc:num`; `read X30 s`;
      `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] 16 THENL
   [(* The error of s2n_add_overflow *)
    ARM_STEPS_TAC ex (17--23) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The comparison of the sum with the size of b *)
  ARM_STEPS_TAC ex (17--21) THEN
  SUBGOAL_THEN
   `val(word_add (word_zx (x2:int64)) (word_zx (x3:int64)):int32) =
    val(word_zx x2:int32) + val(word_zx x3:int32)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_REWRITE_TAC[GSYM NOT_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `read PC s21`)) THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH; NOCARRY_WORD_SUB] THEN
  ASM_REWRITE_TAC[NOT_LE] THEN
  ASM_CASES_TAC
   `val(len:int32) <
    val(word_zx (x2:int64):int32) + val(word_zx (x3:int64):int32)`
  THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
   [(* The sum is larger than the size of b *)
    S2N_ERROR_REPORT_TAC (ex,cs) 22 THEN ARM_STEPS_TAC ex (50--55) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The stores, the byte of the growable flag loaded and stored back *)
  ARM_STEPS_TAC ex (22--23) THEN
  ABBREV_TAC
   `g16 = read (memory :> bytes8(word_add slice (word 16))) s23` THEN
  ARM_STEPS_TAC ex (24--35) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[WORD_SUB_0; VAL_EQ_0; BIT_WORD_ZX; BIT_WORD_AND] THEN
  SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIT_WORD_CONV) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;
