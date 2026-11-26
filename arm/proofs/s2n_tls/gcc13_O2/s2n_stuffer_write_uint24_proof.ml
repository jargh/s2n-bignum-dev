(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_write_uint24_spec.ml: the error       *)
(* reports for a value of 2 EXP 24 or more, for a NULL stuffer (which joins  *)
(* the code of the next one) and for a NULL data pointer of the blob, the    *)
(* call of s2n_stuffer_skip_write and the return of its error, or the stores *)
(* of the three bytes.                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint24_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_STUFFER_WRITE_UINT24_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_stuffer_write_uint24"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the condition HI after the CMP with 0xffffff; the address of the  *)
(* end of the bytes written, in a form whose offsets the stores then fold to *)
(* val wc, val wc + 1 and val wc + 2 (which the nonoverlapping reasoning can *)
(* bound); three bytes in memory as a list; and the bytes of a uint24.       *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITE_UINT24_HI = prove
 (`!a:int32.
     (&(val a) - &16777215:int = &(val(word_sub a (word 16777215))) /\
      ~(val(word_sub a (word 16777215)) = 0)) <=> 16777215 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 16777215:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_STUFFER_WRITE_UINT24_ADDR = prove
 (`!(bdata:int64) (wc:int32) k.
     val wc + k < 2 EXP 32
     ==> word_add bdata (word_zx (word_add wc (word k))) =
         word_add (word_add bdata (word(val wc))) (word k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx; VAL_WORD_ADD; DIMINDEX_32] THEN
  SUBGOAL_THEN `k < 2 EXP 32` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]);;

let S2N_STUFFER_WRITE_UINT24_BYTELIST3 = prove
 (`!(a:int64) s.
     read (memory :> bytelist(a,3)) s =
     [read (memory :> bytes8 a) s;
      read (memory :> bytes8 (word_add a (word 1))) s;
      read (memory :> bytes8 (word_add a (word 2))) s]`,
  REWRITE_TAC[ARITH_RULE `3 = SUC(SUC(SUC 0))`; READ_COMPONENT_COMPOSE;
              bytelist_clauses; BYTES8_ELEMENT; READ_ELEMENT] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_STUFFER_WRITE_UINT24_TLS_UINT3 = prove
 (`!n:int32. tls_uint 3 (val n) =
             [word_subword n (16,8); word_subword n (8,8);
              word_subword n (0,8)]`,
  GEN_TAC THEN
  REWRITE_TAC[tls_uint; ARITH_RULE `3 = SUC(SUC(SUC 0))`;
              bytelist_of_num; REVERSE; APPEND; CONS_11; word_subword;
              DIV_DIV] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1]);;

(* ------------------------------------------------------------------------- *)
(* The proof. The value n is the low half of the ghost x1 of X1. Before the  *)
(* call of s2n_stuffer_skip_write, its argument in W1 is derived from X1.    *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_WRITE_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_WRITE_UINT24_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_STUFFER_WRITE_UINT24_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and sw = sim S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let w1tac k =
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`] `read W1 s = word 3`)
     ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC] in
  let skip k =
    w1tac k THEN
    sw [`stuffer:int64`; `word 3:int32`; `bsize:int32`; `wc:int32`;
        `hwm:int32`; `fl:byte`; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_skip_write", skip]) in
  let preserve =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    ENSURES_PRESERVED_TAC "x21_init" `X21` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1`
  and init =
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `n:int32` `x1:int64`
  and branch = S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_STUFFER_WRITE_UINT24_HI]
  and finish = S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `n:int32`;
    `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `val(word 3:int32) = 3` ASSUME_TAC THENL
   [CONV_TAC WORD_REDUCE_CONV; ALL_TAC] THEN
  (* A value of 2 EXP 24 or more: the error report *)
  ASM_CASES_TAC `2 EXP 24 <= val(n:int32)` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `16777215 < val(n:int32)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    preserve THEN init THEN run THEN branch THEN run THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(16777215 < val(n:int32)) /\ val n < 2 EXP 24`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  (* A NULL stuffer: the error report *)
  ASM_CASES_TAC `stuffer:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN init THEN run THEN branch THEN run THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(stuffer:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* The bytes do not fit: the error of s2n_stuffer_skip_write *)
  ASM_CASES_TAC `val(bsize:int32) < val(wc:int32) + 3` THEN
  ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~bit 1 (fl:byte)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    preserve THEN init THEN run THEN branch THEN run THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(wc:int32) + 3 < 2 EXP 32` ASSUME_TAC THENL
   [MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  (* A NULL data pointer of the blob: the error report *)
  ASM_CASES_TAC `bdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [preserve THEN init THEN run THEN branch THEN run THEN finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(bdata:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* The stores of the three bytes *)
  preserve THEN init THEN ARM_STEPS_TAC ex (1--7) THEN branch THEN
  ARM_STEPS_TAC ex (8--13) THEN skip 14 THEN
  ARM_STEPS_TAC ex (15--22) THEN
  FIRST_ASSUM(fun th -> RULE_ASSUM_TAC(REWRITE_RULE
   [MATCH_MP S2N_STUFFER_WRITE_UINT24_ADDR th])) THEN
  ARM_STEPS_TAC ex (23--29) THEN S2N_FINAL_TAC THEN
  REWRITE_TAC[S2N_STUFFER_WRITE_UINT24_BYTELIST3;
              S2N_STUFFER_WRITE_UINT24_TLS_UINT3] THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[CONS_11] THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_BLAST) THEN CONV_TAC WORD_RULE);;
