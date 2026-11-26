(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_write_bytes_spec.ml. Of the four      *)
(* error reports in the code, three can happen: for NULL data, a NULL        *)
(* stuffer and a NULL address of the bytes to write (after the stores of the *)
(* cursors; it shares code with the second); the fourth, after a failed      *)
(* s2n_ensure_memmove_trace, cannot, and neither can the returns after a     *)
(* failed s2n_blob_validate. The function returns 0 at once for a size of    *)
(* zero, and without calling s2n_ensure_memmove_trace if data is the address *)
(* of the bytes to write.                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_WRITE_BYTES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_write_bytes"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the old write cursor, as the code computes it from the new one;   *)
(* the condition CS after a 32-bit CMP a, b; the new high water mark that    *)
(* the CSEL selects; and the address of the bytes to write is NULL only if   *)
(* the data pointer of the blob and the write cursor are both zero.          *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITE_BYTES_CURSOR = prove
 (`!wc size:int32.
     val wc + val size < 2 EXP 32
     ==> word_sub (word_zx (word_add size wc):int64) (word_zx size) =
         word(val wc)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD_ADD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT; ARITH_RULE `a + b < n ==> b + a < n`] THEN
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_STUFFER_WRITE_BYTES_CS = prove
 (`!a b:int32.
     &(val a) - &(val b):int = &(val(word_sub a b)) <=> val b <= val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

let S2N_STUFFER_WRITE_BYTES_MAX = prove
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

let S2N_STUFFER_WRITE_BYTES_NULL = prove
 (`!(bdata:int64) (bsize:int32) (wc:int32).
     val bdata + val bsize <= 2 EXP 64 /\ val wc < val bsize
     ==> (val(word_add bdata (word(val wc))) = 0 <=>
          bdata = word 0 /\ wc = word 0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(wc:int32) MOD 2 EXP 64 = val wc /\
                (val(bdata:int64) + val wc) MOD 2 EXP 64 = val bdata + val wc`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The proof. The size is the low half of the ghost x2 of X2. Before the     *)
(* call of s2n_stuffer_reserve_space the simulation derives its 32-bit       *)
(* argument in W1 from X1.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_WRITE_BYTES_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rs = sim S2N_STUFFER_RESERVE_SPACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and mt = sim S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let wtac k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`]
                   `read W1 s = word_zx (x2:int64):int32`)
     ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; WORD_ZX_ZX_32_64];
      ALL_TAC] in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`;
                  `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k);
    layout "s2n_stuffer_reserve_space",
    (fun k -> wtac k THEN
              rs [`stuffer:int64`; `word_zx (x2:int64):int32`;
                  `bsize:int32`; `wc:int32`; `fl:byte`; `pc:num`;
                  `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
                  `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_ensure_memmove_trace",
    (fun k -> mt [`word_add (bdata:int64) (word(val(wc:int32))):int64`;
                  `data:int64`;
                  `word_zx(word_zx (x2:int64):int32):int64`; `x:num`;
                  `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                  `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k)]) in
  (* The start of a path, with the size as the low half of X2 *)
  let init =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `size:int32` `x2:int64`
  and preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2`
  and finish =
    S2N_FINAL_TAC THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64; READ_MEMORY_BYTES_TRIVIAL; VAL_WORD_0] THEN
    REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `data:int64`; `size:int32`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `x:num`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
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
  (* A size of zero: the return of 0 at once *)
  ASM_CASES_TAC `size:int32 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN
    SUBGOAL_THEN `val(word_zx (x2:int64):int32) = 0` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && lhand(concl th) = `read W2 s0`)) THEN
      ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32] THEN
      SIMP_TAC[VAL_WORD_0];
      ALL_TAC] THEN
    run THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(size:int32) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* NULL data or a NULL stuffer: the error reports *)
  ASM_CASES_TAC `data:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN init THEN run THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(data:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN init THEN run THEN finish; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The bytes do not fit: the error of s2n_stuffer_reserve_space *)
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + val(size:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [preserve THEN init THEN run THEN finish; ALL_TAC] THEN
  (* The stores of the cursors, up to the test of the address *)
  preserve THEN init THEN
  SUBGOAL_THEN `val(wc:int32) + val(word_zx (x2:int64):int32) < 2 EXP 32 /\
                val wc < val(bsize:int32)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`bdata:int64`; `bsize:int32`; `wc:int32`]
    S2N_STUFFER_WRITE_BYTES_NULL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  run THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
  FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE
   [MATCH_MP S2N_STUFFER_WRITE_BYTES_CURSOR th])) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_STUFFER_WRITE_BYTES_CS]) THEN
  FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[MATCH_MP
   (ISPECL [`hwm:int32`; `wc:int32`; `word_zx (x2:int64):int32`]
     S2N_STUFFER_WRITE_BYTES_MAX) th])) THEN
  ASM_CASES_TAC `bdata:int64 = word 0 /\ wc:int32 = word 0` THENL
   [(* A NULL address of the bytes: the error report *)
    S2N_PC_TAC[] THEN run THEN finish;
    ALL_TAC] THEN
  (* Up to the comparison of data with the address of the bytes *)
  S2N_PC_TAC[] THEN run THEN
  SUBGOAL_THEN
   `~(val(word_add (bdata:int64) (word(val(wc:int32)))) = 0) /\
    ~(word_add (bdata:int64) (word(val(wc:int32))) = word 0) /\
    val(word_zx(word_zx (x2:int64):int32):int64) = val(word_zx x2:int32)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM VAL_EQ_0] THEN MATCH_MP_TAC VAL_WORD_ZX THEN
    REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `data = word_add (bdata:int64) (word(val(wc:int32)))` THENL
   [(* data is the address of the bytes: nothing to copy *)
    FIRST_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `data:int64`)) THEN
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_REFL] THEN run THEN finish;
    (* The copy by s2n_ensure_memmove_trace *)
    S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN run THEN finish]);;
