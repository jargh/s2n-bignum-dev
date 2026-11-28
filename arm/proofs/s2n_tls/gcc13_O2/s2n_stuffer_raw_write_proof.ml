(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_raw_write_spec.ml: the error report   *)
(* for a NULL stuffer, the call of s2n_blob_validate (whose error cannot     *)
(* happen), the call of s2n_stuffer_reserve_space and the return of NULL for *)
(* its error, or the stores of the write cursor, the high water mark (CMP    *)
(* and CSEL) and the flags, and the pointer returned. As for                 *)
(* s2n_stuffer_skip_write, the stack pointer is rebased so that the frames   *)
(* of the function and of its callees are at offsets from one variable.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_RAW_WRITE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_raw_write"; "plt_tls_get_addr"];;

(* The condition CS after a 32-bit CMP a, b                                  *)

let S2N_STUFFER_RAW_WRITE_CS = prove
 (`!a b:int32.
     &(val a) - &(val b):int = &(val(word_sub a b)) <=> val b <= val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD_SUB_CASES; DIMINDEX_32] THEN
  MP_TAC(ISPEC `b:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD; LT_IMP_LE] THEN
  ASM_ARITH_TAC);;

(* The new high water mark selected by the CSEL                              *)

let S2N_STUFFER_RAW_WRITE_MAX = prove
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

(* The pointer returned: the new write cursor minus n, in 64 bits            *)

let S2N_STUFFER_RAW_WRITE_PTR = prove
 (`!(bdata:int64) wc n:int32.
     val wc + val n < 2 EXP 32
     ==> word_add bdata
          (word_sub (word_zx(word_add n wc)) (word_zx n)) =
         word_add bdata (word(val wc))`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  SUBGOAL_THEN `val(word_add n wc:int32) = val wc + val n` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ADD; DIMINDEX_32] THEN
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE `a + b < n ==> b + a < n`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD_ZX_GEN; DIMINDEX_32;
              DIMINDEX_64] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `n:int32` VAL_BOUND) THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(val(wc:int32) + val(n:int32)) MOD 2 EXP 64 =
                val wc + val n /\ val n MOD 2 EXP 64 = val n /\
                val wc MOD 2 EXP 64 = val wc`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `val(wc:int32) MOD 2 EXP 64 = val wc` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `n <= w + n`] THEN ARITH_TAC);;

(* An error report as S2N_ERROR_REPORT_TAC (ex,cstac) k simulates it         *)

let S2N_STUFFER_RAW_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_RAW_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_RAW_WRITE_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rs = sim S2N_STUFFER_RESERVE_SPACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  (* For a stuffer that is not NULL, the path up to the return of         *)
  (* s2n_stuffer_reserve_space, with n the low half of X1                 *)
  let prefix =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `n:int32` `x1:int64` THEN
    ARM_STEPS_TAC ex (1--7) THEN
    bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 8 THEN
    ARM_STEPS_TAC ex (9--12) THEN
    SUBGOAL_THEN `read W1 s12 = word_zx(x1:int64)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; WORD_ZX_ZX_32_64];
      ALL_TAC] THEN
    rs [`stuffer:int64`; `word_zx(x1:int64):int32`; `size:int32`;
        `wc:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 13 in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `n:int32`; `bdata:int64`;
    `size:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 112 THEN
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
    ARM_STEPS_TAC ex (1--3) THEN
    S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `val(size:int32) < val(wc:int32) + val(n:int32)` THEN
  ASM_REWRITE_TAC[] THENL
   [(* The error of s2n_stuffer_reserve_space *)
    prefix THEN ARM_STEPS_TAC ex (14--18) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    (* The stores of the cursor, the high water mark and the flags, and   *)
    (* the pointer, or NULL for a NULL data pointer                        *)
    SUBGOAL_THEN `val(wc:int32) + val(n:int32) < 2 EXP 32` ASSUME_TAC THENL
     [MP_TAC(ISPEC `size:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    prefix THEN ARM_STEPS_TAC ex (14--23) THEN
    ASM_CASES_TAC `bdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [ARM_STEPS_TAC ex (24--28);
      SUBGOAL_THEN `~(val(bdata:int64) = 0)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
      ARM_STEPS_TAC ex (24--29)] THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_STUFFER_RAW_WRITE_CS] THEN
    ASM_SIMP_TAC[S2N_STUFFER_RAW_WRITE_MAX; S2N_STUFFER_RAW_WRITE_PTR] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN CONV_TAC WORD_BLAST]);;
