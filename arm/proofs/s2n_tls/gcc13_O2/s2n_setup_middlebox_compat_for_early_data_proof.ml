(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_setup_middlebox_compat_for_early_data_spec.ml *)
(* and the property of the flags that the function adds. The proof splits on *)
(* a NULL connection (error report), then on a NULL configuration (which is  *)
(* substituted everywhere, since the nonoverlapping facts and the result of  *)
(* s2n_is_middlebox_compat_enabled depend on it), and for both on the        *)
(* conditions of the frame: whether the middlebox compatibility mode is      *)
(* enabled (the definition, expanded, decides the result of                  *)
(* s2n_is_middlebox_compat_enabled) and whether the state machine is the     *)
(* TLS 1.2 one (the error of the first s2n_handshake_type_set_tls13_flag).   *)
(* The version test of the two calls of s2n_handshake_type_set_tls13_flag    *)
(* passes since the version is above TLS 1.2.                                *)
(*                                                                           *)
(* S2N_SETUP_MIDDLEBOX_COMPAT_FOR_EARLY_DATA_CCS_GCC13_O2: the types that    *)
(* the function produces (htype unchanged, htype OR 32 after the error, and  *)
(* htype OR 32 OR 128) keep the invariant that EARLY_CLIENT_CCS (bit 7)      *)
(* implies MIDDLEBOX_COMPAT (bit 5), and the last has both: the condition    *)
(* (b) of s2n_conn_set_handshake_type_proof.ml.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_setup_middlebox_compat_for_early_data_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SETUP_MIDDLEBOX_COMPAT_FOR_EARLY_DATA_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_setup_middlebox_compat_for_early_data"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* A 32-bit argument register with a constant value (as in                   *)
(* s2n_set_hello_retry_required_proof.ml), the predicate of the mode for the *)
(* configuration cfgt, and the state machine of the second call.             *)
(* ------------------------------------------------------------------------- *)

let S2N_SMCFED_WREG_TAC sname reg v =
  let s = mk_var(sname,`:armstate`) in
  SUBGOAL_THEN
   (mk_eq(list_mk_comb(`read:(armstate,int32)component->armstate->int32`,
                       [reg; s]), v)) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
    THEN ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC];;

let S2N_SMCFED_COMPAT_TM cfgt =
  list_mk_comb(`s2n_setup_middlebox_compat_enabled_gcc13_O2`,
   [`actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`; `cflags:byte`; cfgt;
    `fflags:byte`]);;

let S2N_SMCFED_NOT21 = prove
 (`~(word 2:int32 = word 1)`, CONV_TAC WORD_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The paths for a connection that is not NULL, with the configuration cfgt  *)
(* (word 0 or config): the mode not enabled, the error of the first call,    *)
(* and the two flags added.                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_SMCFED_PATHS_TAC cfgt =
  let ex = S2N_SETUP_MIDDLEBOX_COMPAT_FOR_EARLY_DATA_GCC13_O2_EXEC in
  let sim th =
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let compat =
    sim S2N_IS_MIDDLEBOX_COMPAT_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
      `cflags:byte`; cfgt; `fflags:byte`; `pc:num`; `read X30 s`;
      `read SP s`]
  and flag f h sm =
    sim S2N_HANDSHAKE_TYPE_SET_TLS13_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     [`conn:int64`; f; `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`;
      h; sm; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] in
  let init =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    ARM_STEPS_TAC ex (1--6) THEN compat 7 in
  let ctm = S2N_SMCFED_COMPAT_TM cfgt in
  ASM_CASES_TAC ctm THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(fun th ->
    if concl th = ctm || concl th = mk_neg ctm
    then STRIP_ASSUME_TAC(REWRITE_RULE[] (REWRITE_RULE
          [s2n_setup_middlebox_compat_enabled_gcc13_O2] th))
    else NO_TAC) THENL
   [ALL_TAC;
    (* Not enabled: nothing done *)
    init THEN ARM_STEPS_TAC ex (8--12) THEN S2N_FINAL_TAC THEN
    CONV_TAC WORD_RULE] THEN
  SUBGOAL_THEN
   `~(val(s2n_connection_protocol_version_gcc13_O2 actual mode cv sv) <=
      33)`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `sm:int32 = word 1` THEN ASM_REWRITE_TAC[] THENL
   [(* The TLS 1.2 state machine: the error of the first call *)
    init THEN ARM_STEPS_TAC ex (8--11) THEN
    S2N_SMCFED_WREG_TAC "s11" `W1` `word 32:int32` THEN
    flag `word 32:int32` `htype:int32` `sm:int32` 12 THEN
    ARM_STEPS_TAC ex (13--17) THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE;
    (* The two flags *)
    init THEN ARM_STEPS_TAC ex (8--11) THEN
    S2N_SMCFED_WREG_TAC "s11" `W1` `word 32:int32` THEN
    flag `word 32:int32` `htype:int32` `sm:int32` 12 THEN
    ARM_STEPS_TAC ex (13--16) THEN
    S2N_SMCFED_WREG_TAC "s16" `W1` `word 128:int32` THEN
    ASSUME_TAC S2N_SMCFED_NOT21 THEN
    flag `word 128:int32` `word_or (htype:int32) (word 32)` `word 2:int32`
     17 THEN
    ARM_STEPS_TAC ex (18--22) THEN S2N_FINAL_TAC THEN CONV_TAC WORD_RULE];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_SETUP_MIDDLEBOX_COMPAT_FOR_EARLY_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_SETUP_MIDDLEBOX_COMPAT_FOR_EARLY_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SETUP_MIDDLEBOX_COMPAT_FOR_EARLY_DATA_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let csub = (layout "s2n_calculate_stacktrace",
              (fun k -> cs [`pc:num`; `read X30 s`] k)) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`;
    `sv:byte`; `cflags:byte`; `config:int64`; `fflags:byte`; `htype:int32`;
    `sm:int32`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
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
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL connection *)
    STRIP_TAC THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_RUN_TAC (ex, [csub]) THEN S2N_FINAL_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* The configuration, NULL (substituted everywhere) or not *)
  ASM_CASES_TAC `config:int64 = word 0` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      concl th = `config:int64 = word 0`)) THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN S2N_SMCFED_PATHS_TAC `word 0:int64`;
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    S2N_SMCFED_PATHS_TAC `config:int64`]);;

(* ------------------------------------------------------------------------- *)
(* The flags: EARLY_CLIENT_CCS (bit 7) comes with MIDDLEBOX_COMPAT (bit 5).  *)
(* ------------------------------------------------------------------------- *)

let S2N_SETUP_MIDDLEBOX_COMPAT_FOR_EARLY_DATA_CCS_GCC13_O2 = prove
 (`!htype:int32.
     (bit 7 htype ==> bit 5 htype)
     ==> (bit 7 (word_or htype (word MIDDLEBOX_COMPAT))
          ==> bit 5 (word_or htype (word MIDDLEBOX_COMPAT))) /\
         bit 5 (word_or (word_or htype (word MIDDLEBOX_COMPAT))
                        (word EARLY_CLIENT_CCS)) /\
         bit 7 (word_or (word_or htype (word MIDDLEBOX_COMPAT))
                        (word EARLY_CLIENT_CCS))`,
  GEN_TAC THEN REWRITE_TAC[BIT_WORD_OR] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC TAUT);;
