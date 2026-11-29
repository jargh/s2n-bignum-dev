(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_align_to_spec.ml: the error reports for a     *)
(* NULL out and an alignment of 0, the store of 0 for an initial value of 0, *)
(* and otherwise the 64-bit computation (UDIV, MADD) of the rounded value,   *)
(* its comparison with 2^32 - 1, and the error report or the store.          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_align_to_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_ALIGN_TO_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_align_to"; "plt_tls_get_addr"];;

(* The rounded value for an initial value of 0                               *)

let S2N_ALIGN_TO_ZERO = prove
 (`!a:int32. ~(a = word 0)
             ==> (val(word 0:int32) + val a - 1) DIV val a * val a = 0`,
  REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES; GSYM VAL_EQ_0] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[DIV_LT; ARITH_RULE `~(a = 0) ==> a - 1 < a`; MULT_CLAUSES]);;

(* The value that the code computes in 64 bits, a + ((i - 1) DIV a) * a,    *)
(* its bound, the condition of the "b.hi" after its comparison with         *)
(* 2^32 - 1, and its low 32 bits                                             *)

let S2N_ALIGN_TO_VALUE = prove
 (`!(i:int32) (a:int32).
     ~(i = word 0) /\ ~(a = word 0)
     ==> val(word_zx a:int64) +
         val(word_udiv (word_sub (word_zx i:int64) (word 1)) (word_zx a)) *
         val(word_zx a:int64) =
         ((val i + val a - 1) DIV val a) * val a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_UDIV; VAL_WORD_SUB_CASES; VAL_WORD_1] THEN
  SUBGOAL_THEN `val(word_zx (a:int32):int64) = val a /\
                val(word_zx (i:int32):int64) = val i`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC VAL_WORD_ZX THEN
    REWRITE_TAC[DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(i = 0) ==> 1 <= i`] THEN
  SUBGOAL_THEN `val(i:int32) + val(a:int32) - 1 = 1 * val a + (val i - 1)`
   SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT_ADD] THEN ARITH_TAC);;

let S2N_ALIGN_TO_BOUND = prove
 (`!(i:int32) (a:int32).
     ~(a = word 0)
     ==> ((val i + val a - 1) DIV val a) * val a < 2 EXP 33`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `i:int32` VAL_BOUND) THEN
  MP_TAC(ISPEC `a:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`val(i:int32) + val(a:int32) - 1`; `val(a:int32)`]
    DIVISION) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_ALIGN_TO_HI = prove
 (`!r. r < 2 EXP 64
       ==> (4294967295 <= val(word r:int64) /\
            ~(val(word_sub (word r:int64) (word 4294967295)) = 0) <=>
            2 EXP 32 <= r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  REWRITE_TAC[GSYM VAL_EQ] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_64; MOD_LT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_ALIGN_TO_ZX_WORD = prove
 (`!r. word_zx(word r:int64):int32 = word r`,
  GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
              DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_ALIGN_TO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ALIGN_TO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_ALIGN_TO_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let ia = [`word_zx (x0:int64):int32`; `word_zx (x1:int64):int32`] in
  let rtm =
    `((val(word_zx (x0:int64):int32) + val(word_zx (x1:int64):int32) - 1)
      DIV val(word_zx (x1:int64):int32)) * val(word_zx (x1:int64):int32)` in
  let branch n =
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) &&
      lhand(concl th) = mk_comb(`read PC:armstate->int64`,
                                mk_var("s"^string_of_int n,`:armstate`))))
    THEN ASM_REWRITE_TAC[] THEN DISCH_TAC
  and finish =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE in
  MAP_EVERY X_GEN_TAC [`initial:int32`; `alignment:int32`; `out:int64`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `out:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x0:int64` `read X0` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THENL
   [(* A NULL out *)
    ARM_STEPS_TAC ex (1--3) THEN S2N_ERROR_REPORT_TAC (ex,cs) 4 THEN
    ARM_STEPS_TAC ex (32--35) THEN finish;
    ALL_TAC] THEN
  (* out is not NULL; initial and alignment are the low halves of X0, X1 *)
  SUBGOAL_THEN `~(val(out:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  S2N_WARG_TAC `initial:int32` `x0:int64` THEN
  S2N_WARG_TAC `alignment:int32` `x1:int64` THEN
  ARM_STEPS_TAC ex (1--4) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0; VAL_EQ_0]) THEN
  ASM_CASES_TAC `word_zx (x1:int64):int32 = word 0` THEN
  ASM_REWRITE_TAC[] THEN branch 4 THENL
   [(* An alignment of 0 *)
    S2N_ERROR_REPORT_TAC (ex,cs) 5 THEN ARM_STEPS_TAC ex (33--36) THEN
    finish;
    ALL_TAC] THEN
  ARM_STEPS_TAC ex [5] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[WORD_SUB_0; VAL_EQ_0]) THEN
  ASM_CASES_TAC `word_zx (x0:int64):int32 = word 0` THEN
  ASM_REWRITE_TAC[] THEN branch 5 THENL
   [(* An initial value of 0: the store of 0 *)
    ARM_STEPS_TAC ex (6--10) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_SIMP_TAC[S2N_ALIGN_TO_ZERO] THEN CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  (* The rounded value and its comparison with 2^32 - 1 *)
  ARM_STEPS_TAC ex (6--13) THEN
  MP_TAC(SPECL ia S2N_ALIGN_TO_VALUE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  MP_TAC(SPECL ia S2N_ALIGN_TO_BOUND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let th' = MATCH_MP S2N_ALIGN_TO_HI
      (MATCH_MP (ARITH_RULE `r < 2 EXP 33 ==> r < 2 EXP 64`) th) in
    RULE_ASSUM_TAC(REWRITE_RULE[th'])) THEN
  ASM_CASES_TAC (mk_comb(`(<=) (2 EXP 32)`,rtm)) THEN
  ASM_REWRITE_TAC[] THEN branch 13 THENL
   [(* The rounded value does not fit in 32 bits *)
    S2N_ERROR_REPORT_TAC (ex,cs) 14 THEN ARM_STEPS_TAC ex (42--45) THEN
    finish;
    (* The store of the rounded value *)
    ARM_STEPS_TAC ex (14--17) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[S2N_ALIGN_TO_ZX_WORD] THEN CONV_TAC WORD_RULE]);;
