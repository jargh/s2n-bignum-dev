(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_early_data_indiction_recv_spec.ml: the *)
(* error report for a message number that is not 0, and the calls of         *)
(* s2n_setup_middlebox_compat_for_early_data and of                          *)
(* s2n_connection_set_early_data_state (with the state 1 in W1), each        *)
(* followed by the test of its result. The paths are split before the        *)
(* simulation, so that the branches after the calls resolve: by the message  *)
(* number, by whether the middlebox compatibility mode is enabled (and the   *)
(* state machine is the TLS 1.2 one), and by whether the change of the state *)
(* of early data is allowed.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_early_data_indiction_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_EARLY_DATA_INDICTION_RECV_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_client_early_data_indiction_recv"; "plt_tls_get_addr"];;

let S2N_EDIR_MB =
  S2N_SETUP_MIDDLEBOX_COMPAT_FOR_EARLY_DATA_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_EDIR_SD =
  S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CLIENT_EARLY_DATA_INDICTION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CLIENT_EARLY_DATA_INDICTION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CLIENT_EARLY_DATA_INDICTION_RECV_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let mb = sim S2N_EDIR_MB and sd = sim S2N_EDIR_SD in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_setup_middlebox_compat_for_early_data",
    (fun k -> mb [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`;
                  `sv:byte`; `cflags:byte`; `config:int64`; `fflags:byte`;
                  `htype:int32`; `sm:int32`; `pc:num`; `read X30 s`;
                  `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                  `el:num`; `ev:num`] k);
    layout "s2n_connection_set_early_data_state",
    (fun k ->
       let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
       SUBGOAL_THEN (mk_eq(mk_comb(`read W1:armstate->int32`,s),
                           `word 1:int32`)) ASSUME_TAC THENL
        [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                     READ_ZEROTOP_32] THEN
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC;
         ALL_TAC] THEN
       sd [`conn:int64`; `word 1:int32`; `cur:int32`; `pc:num`;
           `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
           `ea:int64`; `el:num`; `ev:num`] k)]) in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let branch =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0] in
  let vals =
    ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) &&
         (rand(dest_neg c) = `word 0:int64` ||
          rand(dest_neg c) = `word 0:int32`)
      then ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0] th) else ALL_TAC) ths) in
  let appl =
    ASSUM_LIST(fun ths ->
      let cases = filter (fun th -> let c = concl th in
                            is_eq c || is_neg c) ths in
      MAP_EVERY (fun th ->
        if is_imp(concl th) then
          let th' = REWRITE_RULE cases th in
          if is_imp(concl th') then ALL_TAC
          else MAP_EVERY ASSUME_TAC (CONJUNCTS th')
        else ALL_TAC) ths) in
  let path =
    vals THEN appl THEN
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN run THEN
    REPEAT_N 3 (TRY(branch THEN run)) THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE) THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV in
  let enabled =
    `s2n_setup_middlebox_compat_enabled_gcc13_O2
       actual mode cv sv cflags config fflags`
  and enabled0 =
    `s2n_setup_middlebox_compat_enabled_gcc13_O2
       actual mode cv sv cflags (word 0) fflags`
  and trans = `s2n_early_data_transition_gcc13_O2 cur (word 1:int32)` in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `extension:int64`; `mn:int32`;
    `actual:byte`; `mode:int32`; `cv:byte`; `sv:byte`; `cflags:byte`;
    `config:int64`; `fflags:byte`; `htype:int32`; `sm:int32`; `cur:int32`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN
    S2N_TLS_CONTRACTS_TAC contract THEN MP_TAC rest) THEN
  STRIP_TAC THEN
  let rest en =
    split en THENL
     [split `sm:int32 = word 1` THENL
       [path; split trans THEN path];
      split trans THEN path] in
  split `mn:int32 = word 0` THENL
   [split `config:int64 = word 0` THENL [rest enabled0; rest enabled]; path]);;
