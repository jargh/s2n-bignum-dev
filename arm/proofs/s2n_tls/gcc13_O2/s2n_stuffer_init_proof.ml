(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_init_spec.ml: the error report for a  *)
(* NULL stuffer, the call of s2n_blob_validate and the return of its error,  *)
(* or the copy of the blob as three 64-bit words and the stores of the       *)
(* cursors and the flags. The stack pointer is rebased so that the frames of *)
(* the function and of s2n_blob_validate are at offsets from one variable.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_INIT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_init"; "plt_tls_get_addr"];;

(* The 24 bytes of a blob as the three 64-bit words that the code copies     *)

let S2N_STUFFER_INIT_BYTES24 = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,24)) s =
     val(read (memory :> bytes64 a) s) +
     2 EXP 64 * val(read (memory :> bytes64 (word_add a (word 8))) s) +
     2 EXP 128 * val(read (memory :> bytes64 (word_add a (word 16))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64;
              ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`] THEN
  SIMP_TAC[READ_BYTES_BOUND; MOD_LT] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `24 = 8 + 16`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
   [ARITH_RULE `16 = 8 + 8`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_INIT_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let bv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `b:int64`; `blob:num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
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
  (* The call of s2n_blob_validate, with the blob as three 64-bit words *)
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `b:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  GHOST_INTRO_TAC `d0:int64` `read (memory :> bytes64 b)` THEN
  GHOST_INTRO_TAC `d1:int64`
   `read (memory :> bytes64 (word_add b (word 8)))` THEN
  GHOST_INTRO_TAC `d2:int64`
   `read (memory :> bytes64 (word_add b (word 16)))` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--8) THEN
  bv [`b:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 9 THENL
   [(* A NULL b: the error of s2n_blob_validate *)
    ARM_STEPS_TAC ex (10--15) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `blob = val(d0:int64) + 2 EXP 64 * val(d1:int64) +
           2 EXP 128 * val(d2:int64)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      is_eq(concl th) && rand(concl th) = `blob:num`)) THEN
    ASM_REWRITE_TAC[S2N_STUFFER_INIT_BYTES24];
    ALL_TAC] THEN
  (* The copy and the stores, the byte of the flags loaded and stored back *)
  ARM_STEPS_TAC ex (10--12) THEN
  ABBREV_TAC
   `g36 = read (memory :> bytes8(word_add stuffer (word 36))) s12` THEN
  ARM_STEPS_TAC ex (13--22) THEN ENSURES_FINAL_STATE_TAC THEN
  ASM_REWRITE_TAC[] THEN
  (* The two cursors stored as one 64-bit zero *)
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(BINOP_CONV(BINOP2_CONV
      (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) WORD_REDUCE_CONV)) o
    GEN_REWRITE_RULE I [el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] o
    check (fun th -> is_eq(concl th) && lhand(concl th) =
      `read (memory :> bytes64 (word_add stuffer (word 24))) s22`)) THEN
  ASM_REWRITE_TAC[S2N_STUFFER_INIT_BYTES24; BIT_WORD_ZX; BIT_WORD_AND] THEN
  SIMP_TAC[DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIT_WORD_CONV) THEN REWRITE_TAC[]);;
