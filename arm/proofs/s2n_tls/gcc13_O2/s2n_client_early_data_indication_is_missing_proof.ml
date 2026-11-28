(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_client_early_data_indication_is_missing_spec  *)
(* .ml: the test of the state 4, and otherwise the call of                   *)
(* s2n_connection_set_early_data_state with 2, for the change allowed or     *)
(* not, the cases split before the simulation. The changes to 2 that the     *)
(* callee allows are those from the states 0 and 2.                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_early_data_indication_is_missing_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_CLIENT_EARLY_DATA_INDICATION_IS_MISSING_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_client_early_data_indication_is_missing"];;

(* The changes of the state of early data to 2 that are allowed             *)

let S2N_CEDIIM_TRANSITION = prove
 (`!cur. s2n_early_data_transition_gcc13_O2 cur (word 2) <=>
         cur = word 0 \/ cur = word 2`,
  GEN_TAC THEN
  REWRITE_TAC[s2n_early_data_transition_gcc13_O2;
              s2n_early_data_previous_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[VAL_EQ_0; ARITH] THEN CONV_TAC TAUT);;

let S2N_CEDIIM_RUN_TAC =
  let ex = S2N_CLIENT_EARLY_DATA_INDICATION_IS_MISSING_GCC13_O2_EXEC in
  let se = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_CONNECTION_SET_EARLY_DATA_STATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  S2N_RUN_TAC (ex,
   [layout "s2n_connection_set_early_data_state",
    (fun k ->
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      SUBGOAL_THEN (subst [s,`s:armstate`] `read W1 s = word 2`)
      ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
        ALL_TAC] THEN
      se [`conn:int64`; `word 2:int32`; `cur:int32`; `pc:num`;
          `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
          `ea:int64`; `el:num`; `ev:num`] k)]);;

let S2N_CLIENT_EARLY_DATA_INDICATION_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CLIENT_EARLY_DATA_INDICATION_IS_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let finish =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_CEDIIM_RUN_TAC THEN
    S2N_FINAL_TAC THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `cur:int32`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 32 THEN
  MAP_EVERY X_GEN_TAC [`stackpointer:int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
              GSYM S2N_CEDIIM_TRANSITION] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    STRIP_ASSUME_TAC rest) THEN
  ASM_CASES_TAC `cur:int32 = word 4` THEN ASM_REWRITE_TAC[] THENL
   [finish; ALL_TAC] THEN
  (* The flag Z of the comparison of the loaded state with 4 *)
  SUBGOAL_THEN
   `~(val(word_sub (word_zx(word_zx(cur:int32):int64):int32) (word 4)) = 0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC `s2n_early_data_transition_gcc13_O2 cur (word 2)` THEN
  ASM_REWRITE_TAC[] THEN finish);;
