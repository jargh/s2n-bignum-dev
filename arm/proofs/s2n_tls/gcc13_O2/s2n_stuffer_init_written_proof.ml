(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_init_written_spec.ml: the error       *)
(* reports for a NULL b and a NULL stuffer, the call of s2n_blob_validate    *)
(* for b, the copy of the blob as three 64-bit words and the stores of the   *)
(* cursors and the flags, the call of s2n_blob_validate for the stuffer, the *)
(* call of s2n_stuffer_reserve_space (the errors of the callees cannot       *)
(* happen) and the stores of the write cursor and of the high water mark.    *)
(* The stack pointer is rebased so that the frames of the function and of    *)
(* its callees are at offsets from one variable.                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_written_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_INIT_WRITTEN_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_init_written"; "plt_tls_get_addr"];;

(* A 32-bit value zero-extended to 64 bits and truncated again               *)

let S2N_STUFFER_INIT_WRITTEN_ZX_ZX = prove
 (`!x:int32. word_zx(word_zx x:int64):int32 = x`,
  GEN_TAC THEN MATCH_MP_TAC WORD_ZX_ZX THEN
  REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

(* The 24 bytes of a blob as the three 64-bit words that the code copies     *)

let S2N_STUFFER_INIT_WRITTEN_BYTES24 = prove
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

(* The low half of a 64-bit word in memory, from another copy of the word    *)

let S2N_STUFFER_INIT_WRITTEN_LOW32 = prove
 (`!(a:int64) (a':int64) (d:int64) (w:int32) s.
     read (memory :> bytes64 a) s = d /\
     read (memory :> bytes64 a') s = d /\
     read (memory :> bytes32 a') s = w
     ==> read (memory :> bytes32 a) s = w`,
  REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] THEN
  MESON_TAC[]);;

(* The high water mark selected by the CSEL after the comparison of the old  *)
(* one, 0, with the new write cursor x                                       *)

let S2N_STUFFER_INIT_WRITTEN_HWM = prove
 (`!x:int32.
     (if &0 - &(val x):int = &(val(word_sub (word 0) x)) then word 0 else x) =
     x`,
  GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM VAL_EQ_0; GSYM INT_OF_NUM_EQ] THEN
  POP_ASSUM MP_TAC THEN INT_ARITH_TAC);;

(* Replace the assumption lt = t by lt = rt, with t = rt by WORD_BLAST       *)

let S2N_STUFFER_INIT_WRITTEN_SIMP_TAC lt rt =
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = lt
    then ASSUME_TAC(TRANS th (WORD_BLAST(mk_eq(rand(concl th),rt))))
    else failwith "S2N_STUFFER_INIT_WRITTEN_SIMP_TAC");;

(* An error report as S2N_ERROR_REPORT_TAC (ex,cstac) k simulates it, with   *)
(* b more instructions between the two calls of __tls_get_addr and d more    *)
(* before the call of s2n_calculate_stacktrace (here the move of -1 into     *)
(* w21 after the first call): the 28 + b + d steps from the ADRP at step k   *)
(* up to the return of s2n_calculate_stacktrace.                             *)

let S2N_STUFFER_INIT_WRITTEN_ERROR_TAC (ex,cstac) b d k =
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

let S2N_STUFFER_INIT_WRITTEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_INIT_WRITTEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_INIT_WRITTEN_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and bv = sim S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rs = sim S2N_STUFFER_RESERVE_SPACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let report = S2N_STUFFER_INIT_WRITTEN_ERROR_TAC (ex,cs) 1 0 in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `b:int64`; `blob:num`;
    `size:int32`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 128 THEN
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
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--4) THEN report 5 THEN ARM_STEPS_TAC ex (34--38) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(b:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL stuffer *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--7) THEN report 8 THEN ARM_STEPS_TAC ex (37--42) THEN
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* The call of s2n_blob_validate for b, with b as three 64-bit words and  *)
  (* the byte of the flags loaded and stored back                          *)
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
  ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
  GHOST_INTRO_TAC `d0:int64` `read (memory :> bytes64 b)` THEN
  GHOST_INTRO_TAC `d1:int64`
   `read (memory :> bytes64 (word_add b (word 8)))` THEN
  GHOST_INTRO_TAC `d2:int64`
   `read (memory :> bytes64 (word_add b (word 16)))` THEN
  GHOST_INTRO_TAC `g36:byte`
   `read (memory :> bytes8 (word_add stuffer (word 36)))` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--10) THEN
  bv [`b:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 11 THEN
  (* The copy and the stores, and the call of s2n_blob_validate for the    *)
  (* stuffer                                                               *)
  ARM_STEPS_TAC ex (12--24) THEN
  bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 25 THEN
  (* The call of s2n_stuffer_reserve_space, with the size of the blob and  *)
  (* the cursors as 32-bit words                                           *)
  ARM_STEPS_TAC ex (26--30) THEN
  SUBGOAL_THEN `read W1 s30 = size` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; S2N_STUFFER_INIT_WRITTEN_ZX_ZX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `read (memory :> bytes32 (word_add stuffer (word 8))) s30 = size`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_STUFFER_INIT_WRITTEN_LOW32 THEN
    MAP_EVERY EXISTS_TAC [`word_add b (word 8):int64`; `d1:int64`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(BINOP_CONV(BINOP2_CONV
      (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) WORD_REDUCE_CONV)) o
    GEN_REWRITE_RULE I [el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_UNSPLIT)] o
    check (fun th -> is_eq(concl th) && lhand(concl th) =
      `read (memory :> bytes64 (word_add stuffer (word 24))) s30`)) THEN
  S2N_STUFFER_INIT_WRITTEN_SIMP_TAC
   `read (memory :> bytes8 (word_add stuffer (word 36))) s30`
   `word_and (g36:byte) (word 248)` THEN
  SUBGOAL_THEN
   `val(word 0:int32) <= val(size:int32) /\
    ~(val size < val(word 0:int32) + val size)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC; ALL_TAC] THEN
  rs [`stuffer:int64`; `size:int32`; `size:int32`; `word 0:int32`;
      `word_and (g36:byte) (word 248)`; `pc:num`; `read X30 s`;
      `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] 31 THEN
  (* The stores of the write cursor and of the high water mark *)
  ARM_STEPS_TAC ex (32--42) THEN
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[S2N_STUFFER_INIT_WRITTEN_ZX_ZX; S2N_STUFFER_INIT_WRITTEN_HWM;
              BIT_WORD_AND] THEN
  CONV_TAC(ONCE_DEPTH_CONV BIT_WORD_CONV) THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `blob:num`)) THEN
  ASM_REWRITE_TAC[S2N_STUFFER_INIT_WRITTEN_BYTES24]);;
