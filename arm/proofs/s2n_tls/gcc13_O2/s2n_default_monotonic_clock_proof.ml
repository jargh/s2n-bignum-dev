(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_default_monotonic_clock_spec.ml: the call of  *)
(* clock_gettime through its PLT stub and its contract (labelled             *)
(* "clock_gettime"), whose two outcomes give two paths: the result 0, after  *)
(* which the two words of the time are named sec and nsec and the result is  *)
(* computed with MADD, and the result -1.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_default_monotonic_clock_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_DEFAULT_MONOTONIC_CLOCK_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_default_monotonic_clock"; "plt_clock_gettime"];;

(* ------------------------------------------------------------------------- *)
(* The result of clock_gettime: its W0 fact at the state sk as a fact about  *)
(* the low half of the ghost r of X0, and the branch on its sign (TBNZ).     *)
(* ------------------------------------------------------------------------- *)

let S2N_DMC_RESULT_TAC k =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  ABBREV_TAC (mk_eq(`r:int64`, mk_comb(`read X0:armstate->int64`, s))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = mk_comb(`read W0`, s))) THEN
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
              READ_ZEROTOP_32] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ARM_STEPS_TAC S2N_DEFAULT_MONOTONIC_CLOCK_GCC13_O2_EXEC [k + 1] THEN
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV) THEN
    REWRITE_TAC[] THEN DISCH_TAC);;

(* The result of MADD, as the simulation gives it                           *)

let S2N_DMC_MADD = prove
 (`!sec nsec:int64.
     word (val nsec + val sec * 1000000000) =
     word_add (word_mul sec (word 1000000000)) nsec`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_ADD; WORD_MUL; WORD_VAL] THEN
  CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_DEFAULT_MONOTONIC_CLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_DEFAULT_MONOTONIC_CLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_DEFAULT_MONOTONIC_CLOCK_GCC13_O2_EXEC in
  MAP_EVERY X_GEN_TAC [`nanoseconds:int64`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `cgf:int64`; `eloc:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let cgc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    LABEL_TAC "clock_gettime"
     (REWRITE_RULE[s2n_default_monotonic_clock_clock_gettime_contract] cgc)
    THEN STRIP_ASSUME_TAC rest) THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--8) THEN S2N_PLT_TAC ex 8 THEN
  S2N_CALL_TAC "clock_gettime" ex
   [`word 4:int64`;
    `word_add (word_sub stackpointer (word 48)) (word 32):int64`;
    `read X30 s`] 13 THEN
  S2N_DMC_RESULT_TAC 13 THENL
   [(* The result 0: the time in nanoseconds *)
    ABBREV_TAC `sec = read (memory :> bytes64
      (word_add (word_sub stackpointer (word 48)) (word 32))) s14` THEN
    ABBREV_TAC `nsec = read (memory :> bytes64
      (word_add (word_sub stackpointer (word 48)) (word 40))) s14` THEN
    ARM_STEPS_TAC ex (15--23) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`sec:int64`; `nsec:int64`] THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN
    ASM_REWRITE_TAC[S2N_DMC_MADD];
    (* The result -1 *)
    ARM_STEPS_TAC ex (15--19) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE)]);;
