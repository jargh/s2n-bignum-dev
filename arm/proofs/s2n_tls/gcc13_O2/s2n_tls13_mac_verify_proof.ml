(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_mac_verify_spec.ml: split on the NULL   *)
(* test of the received data, the comparison of the sizes and the result of  *)
(* s2n_constant_time_equals before the run.                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_mac_verify_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_TLS13_MAC_VERIFY_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_mac_verify"; "plt_tls_get_addr"];;

(* The size of the received blob as the 32-bit argument of the call          *)

let S2N_TMV_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_TMV_RUN_TAC =
  let ex = S2N_TLS13_MAC_VERIFY_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k);
     layout "s2n_constant_time_equals",
     (fun k -> S2N_TMV_WREG_TAC `read W2` `wsize:int32` THEN
               S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
                 S2N_CONSTANT_TIME_EQUALS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
                [`fdata:int64`; `wdata:int64`; `wsize:int32`; `lf:byte list`;
                 `lw:byte list`; `pc:num`; `read X30 s`] k)]);;

let S2N_TMV_PREP_TAC =
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC;;

let S2N_TMV_END_TAC =
  S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* The condition of the comparison of the sizes                              *)

let S2N_TMV_SIZE = prove
 (`!(w:int32) (k:byte). word_zx k = w <=> val w = val k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN] THEN
  REWRITE_TAC[DIMINDEX_32] THEN
  MP_TAC(ISPEC `k:byte` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_8] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(k:byte) MOD 2 EXP 32 = val k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `val(k:byte) < 2 EXP 8` THEN ARITH_TAC;
    MESON_TAC[]]);;

(* The flag of the comparison of the sizes, which the simulation computes    *)
(* through the zero extensions of the loads                                  *)

let S2N_TMV_CMP = prove
 (`!(w:int32) (k:byte).
     val(word_sub (word_zx (word_zx w:int64):int32)
                  (word_zx (word_zx (word_zx k:int32):int64):int32)) = 0 <=>
     val w = val k`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
  GEN_REWRITE_TAC LAND_CONV [EQ_SYM_EQ] THEN REWRITE_TAC[S2N_TMV_SIZE]);;

let S2N_TLS13_MAC_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_MAC_VERIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  MAP_EVERY X_GEN_TAC [`keys:int64`; `fv:int64`; `wire:int64`; `kz:byte`;
    `fdata:int64`; `wdata:int64`; `wsize:int32`; `lf:byte list`;
    `lw:byte list`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MAP_EVERY ASSUME_TAC (CONJUNCTS rest))
  THEN
  ASM_CASES_TAC `wdata:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [S2N_TMV_PREP_TAC THEN S2N_TMV_RUN_TAC THEN S2N_TMV_END_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(wdata:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `val(wsize:int32) = val(kz:byte)` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `word_zx(kz:byte) = wsize:int32` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[S2N_TMV_SIZE]; ALL_TAC] THEN
    ASM_CASES_TAC
     `wsize:int32 = word 0 \/ ~(fdata:int64 = word 0) /\ lf:byte list = lw`
    THEN ASM_REWRITE_TAC[] THEN
    S2N_TMV_PREP_TAC THEN S2N_TMV_RUN_TAC THEN S2N_TMV_END_TAC;
    SUBGOAL_THEN `~(word_zx(kz:byte) = wsize:int32)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[S2N_TMV_SIZE]; ALL_TAC] THEN
    S2N_TMV_PREP_TAC THEN S2N_TMV_RUN_TAC THEN
    S2N_PC_TAC[S2N_TMV_CMP] THEN S2N_TMV_RUN_TAC THEN S2N_TMV_END_TAC]);;
