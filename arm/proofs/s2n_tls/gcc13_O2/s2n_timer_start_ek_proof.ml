(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_timer_start_ek_spec.ml: the proof of the      *)
(* committed theorem (s2n_timer_start_proof.ml: the call of the clock        *)
(* callback through its contract (labelled "clock"), its result named r, and *)
(* the two paths by the sign of its low half, one through the error report), *)
(* with the error code carried as a fact of the precondition: the callback   *)
(* writes only the timer, its own region and its stack, which the statement  *)
(* keeps apart from the thread-local block.                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_timer_start_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_TIMER_START_EK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_timer_start"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The result -1 of a failure is not 0: the clause of the EK variant (result *)
(* 0 ==> the code is kept) is vacuous on the error path.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_TSK_M1_NZ = prove
 (`~(word 4294967295:int64 = word 0)`,
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The call of a callback through the contract labelled name, from the state *)
(* s(n-1) at its entry, as S2N_EXTENSION_SEND_CALLBACK_TAC of                *)
(* s2n_extension_send_proof.ml.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_TSK_CALLBACK_TAC name ilist0 n =
  let svar = mk_var("s"^string_of_int(n-1),`:armstate`)
  and svar0 = mk_var("s",`:armstate`)
  and ex = S2N_TIMER_START_EK_GCC13_O2_EXEC in
  let ilist = map (vsubst[svar,svar0]) ilist0 in
  REMOVE_THEN name (fun th ->
    MP_TAC(SPECL ilist th) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst ex] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      NONOVERLAPPING_TAC;
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC ex ("s"^string_of_int n) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN NO_TAC) THEN
    LABEL_TAC name th);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TIMER_START_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TIMER_START_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_TIMER_START_EK_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  MAP_EVERY X_GEN_TAC [`config:int64`; `timer:int64`; `clk:int64`;
    `ctx:int64`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `fr:int64`; `frl:num`; `cgf:int64`; `e0:int32`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let clock,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "clock" (REWRITE_RULE[s2n_timer_clock_contract_gcc13_O2] clock)
    THEN STRIP_ASSUME_TAC rest) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ASSUME_TAC S2N_TSK_M1_NZ THEN
  ARM_STEPS_TAC ex (1--5) THEN
  S2N_TSK_CALLBACK_TAC "clock"
   [`timer:int64`; `read X30 s`; `read SP s`] 6 THEN
  ABBREV_TAC `r = read X0 s6` THEN
  ARM_STEPS_TAC ex [7] THEN
  ASM_CASES_TAC `bit 31 (word_zx(r:int64):int32)` THEN
  S2N_PC_TAC[] THEN run THEN S2N_FINAL_TAC THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE));;
