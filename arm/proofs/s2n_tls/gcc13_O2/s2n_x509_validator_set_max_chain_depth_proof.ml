(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_x509_validator_set_max_chain_depth_spec.ml:   *)
(* splits on the validator and on the 16-bit depth being 0 (the two error    *)
(* reports), and the store of the depth.                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_set_max_chain_depth_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_X509_VALIDATOR_SET_MAX_CHAIN_DEPTH_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_x509_validator_set_max_chain_depth"; "plt_tls_get_addr"];;

(* The test of the depth, the low half of W1, and its store                  *)

let S2N_XVSD_ZX = prove
 (`!x:int64. (word_and (word_zx x:int32) (word 65535) = word 0 <=>
              word_zx x:int16 = word 0) /\
             (word_zx(word_zx(word_and (word_zx x:int32) (word 65535)):int64)
              :int32 = word 0 <=>
              word_zx x:int16 = word 0) /\
             word_zx(word_zx(word_and (word_zx x:int32) (word 65535)):int64)
             :int16 = word_zx x`,
  CONV_TAC WORD_BLAST);;

let S2N_X509_VALIDATOR_SET_MAX_CHAIN_DEPTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_X509_VALIDATOR_SET_MAX_CHAIN_DEPTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_X509_VALIDATOR_SET_MAX_CHAIN_DEPTH_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let run = S2N_RUN_TAC (ex,
    [layout "s2n_calculate_stacktrace",
     (fun k -> cs [`pc:num`; `read X30 s`] k)]) in
  let pre =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` in
  let arg =
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    SUBGOAL_THEN `depth:int16 = word_zx(x1:int64)` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) &&
        lhand(concl th) = `read (W1 :> bottom_16) s0`)) THEN
      ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; bottom_16; bottomhalf;
                      READ_SUBWORD; DIMINDEX_16] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_BLAST;
      ALL_TAC] in
  let finish =
    ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[S2N_XVSD_ZX] THEN
    REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE THEN NO_TAC) THEN
    CONV_TAC WORD_BLAST in
  MAP_EVERY X_GEN_TAC
   [`validator:int64`; `depth:int16`; `pc:num`; `returnaddress:int64`;
    `stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  ASM_CASES_TAC `validator:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [(* A NULL validator *)
    pre THEN ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    finish;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(validator:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `depth:int16 = word 0` THEN ASM_REWRITE_TAC[] THEN
  pre THEN arg THEN ARM_STEPS_TAC ex (1--5) THEN
  S2N_PC_TAC[S2N_XVSD_ZX; VAL_EQ_0] THENL
   [(* A depth of 0 *)
    run THEN finish;
    (* The store of the depth *)
    ARM_STEPS_TAC ex (6--10) THEN finish]);;
