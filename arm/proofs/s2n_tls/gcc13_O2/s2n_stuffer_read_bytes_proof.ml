(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_read_bytes_spec.ml. Of the five error *)
(* reports in the code, four can happen: for NULL data, a NULL stuffer, too  *)
(* few bytes and a NULL data pointer of the blob (after the store of the     *)
(* read cursor); the fifth, after a failed s2n_ensure_memmove_trace, cannot, *)
(* and neither can the returns after a failed s2n_blob_validate. The         *)
(* function returns 0 without calling s2n_ensure_memmove_trace for a size of *)
(* zero.                                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_READ_BYTES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_read_bytes"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the address of the bytes read (computed from the advanced read    *)
(* cursor) and its being non-NULL.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_CURSOR_LEMMA = prove
 (`!rc size:int32.
     val rc + val size < 2 EXP 32
     ==> word_sub (word_zx (word_add size rc):int64) (word_zx size) =
         word(val rc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD_ADD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `a + b < n ==> b + a < n`] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_NONNULL_LEMMA = prove
 (`!(bdata:int64) (bsize:int32) (rc:int32).
     ~(bdata = word 0) /\ val bdata + val bsize <= 2 EXP 64 /\
     val rc < val bsize
     ==> ~(word_add bdata (word(val rc)) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `val(rc:int32) < 2 EXP 64 /\ val(bdata:int64) + val rc < 2 EXP 64`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `rc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_READ_BYTES_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and mt = sim S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`;
                  `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k);
    layout "s2n_ensure_memmove_trace",
    (fun k -> mt [`data:int64`;
                  `word_add (bdata:int64) (word(val(rc:int32))):int64`;
                  `word_zx(word_zx (x2:int64):int32):int64`; `x:num`;
                  `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                  `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k)]) in
  (* The start of a path, with the size as the low half of X2 *)
  let init =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN `size:int32 = word_zx(x2:int64)` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `read W2 s0`)) THEN
      ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] THEN
      MESON_TAC[];
      ALL_TAC]
  and preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_PRESERVED_TAC "x22_init" `X22` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2`
  and hi = S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_WORD_HI_LEMMA]
  and finish =
    S2N_FINAL_TAC THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64; READ_MEMORY_BYTES_TRIVIAL] THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `data:int64`; `size:int32`;
    `bdata:int64`; `bsize:int32`; `rc:int32`; `wc:int32`; `x:num`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC mmc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN STRIP_ASSUME_TAC rest) THEN
  (* NULL data or a NULL stuffer *)
  ASM_CASES_TAC `data:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN init THEN run THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(data:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN init THEN run THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  preserve THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* Too few bytes before the write cursor *)
  ASM_CASES_TAC `val(wc:int32) < val(rc:int32) + val(size:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `val(word_sub wc rc:int32) < val(size:int32)`
    ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_REWRITE_TAC[] THEN
      S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    init THEN run THEN hi THEN run THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(val(word_sub wc rc:int32) < val(size:int32)) /\
    val rc + val size <= val wc`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_REWRITE_TAC[] THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  (* A NULL data pointer of the blob, after the store of the read cursor *)
  ASM_CASES_TAC `bdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [init THEN run THEN hi THEN run THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(bdata:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN
   `word_sub (word_zx (word_add size rc):int64) (word_zx size) =
    word(val(rc:int32))`
  (LABEL_TAC "cursor") THENL
   [MATCH_MP_TAC S2N_CURSOR_LEMMA THEN MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  (* The paths of success, up to the test of the size *)
  init THEN run THEN hi THEN run THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  ASM_CASES_TAC `val(word_zx (x2:int64):int32) = 0` THEN
  S2N_PC_TAC[] THENL
   [(* Nothing to copy *)
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && rhs(concl th) = `x:num`)) THEN
    ASM_REWRITE_TAC[READ_MEMORY_BYTES_TRIVIAL] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    run THEN finish;
    (* The copy by s2n_ensure_memmove_trace *)
    USE_THEN "cursor" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    SUBGOAL_THEN `~(word_add (bdata:int64) (word(val(rc:int32))) = word 0)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_NONNULL_LEMMA THEN EXISTS_TAC `bsize:int32` THEN
      ASM_REWRITE_TAC[] THEN S2N_VAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `val(word_zx(word_zx (x2:int64):int32):int64) = val(word_zx x2:int32)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC VAL_WORD_ZX THEN REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    run THEN finish]);;
