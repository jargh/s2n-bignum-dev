(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_type_set_tls13_flag_spec.ml: split  *)
(* on the conditions of the conditional frame (a NULL conn, the version at   *)
(* most 33, the TLS 1.2 state machine) before the preservation of the        *)
(* registers; each path is simulated with S2N_RUN_TAC, with the calls of     *)
(* s2n_connection_get_protocol_version and (with the byte 34 in W1)          *)
(* s2n_conn_choose_state_machine.                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_set_tls13_flag_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_HANDSHAKE_TYPE_SET_TLS13_FLAG_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_handshake_type_set_tls13_flag"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the byte of the version through X0 and the AND with 0xff, the     *)
(* condition HI after a CMP with 33, and the statement of                    *)
(* s2n_conn_choose_state_machine for the version 34.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_HTSTF_ZX = prove
 (`(!x:byte. word_and (word_zx (word_zx x:int64):int32) (word 255) =
             word_zx x) /\
   (!x:byte. val(word_zx x:int32) = val x)`,
  CONJ_TAC THENL
   [CONV_TAC WORD_BLAST;
    SIMP_TAC[VAL_WORD_ZX; DIMINDEX_8; DIMINDEX_32; ARITH]]);;

let S2N_HTSTF_HI = prove
 (`!a:int32.
     (&(val a) - &33:int = &(val(word_sub a (word 33))) /\
      ~(val(word_sub a (word 33)) = 0)) <=> 33 < val a`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word 33:int32`] S2N_WORD_HI_LEMMA) THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_HTSTF_CHOOSE =
  let th = SPECL [`conn:int64`; `word 34:byte`]
    S2N_CONN_CHOOSE_STATE_MACHINE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ne = prove(`~(word 34:byte = word 0)`, CONV_TAC WORD_REDUCE_CONV) in
  GEN_ALL(REWRITE_RULE[ne] th);;

(* The byte 34 in W1 at the call of s2n_conn_choose_state_machine, from the  *)
(* value of X1, in the state before the step k.                              *)

let S2N_HTSTF_W1_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`]
    `read (W1 :> bottom_16 :> bottom_8) s = word 34`) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_TYPE_SET_TLS13_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_HANDSHAKE_TYPE_SET_TLS13_FLAG_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HANDSHAKE_TYPE_SET_TLS13_FLAG_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let gpv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and csm = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_HTSTF_CHOOSE) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_get_protocol_version",
    (fun k -> gpv [`conn:int64`; `actual:byte`; `mode:int32`; `cv:byte`;
                   `sv:byte`; `pc:num`; `read X30 s`] k);
    layout "s2n_conn_choose_state_machine",
    (fun k -> S2N_HTSTF_W1_TAC k THEN
              csm [`conn:int64`; `sm:int32`; `pc:num`; `read X30 s`;
                   `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                   `el:num`; `ev:num`] k)])
  and branch =
    S2N_PC_TAC[WORD_ZX_ZX_32_64; S2N_HTSTF_ZX; S2N_HTSTF_HI; NOT_LT] in
  let path =
    ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
    ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
    ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_PRESERVED_TAC "x19_init" `X19` THEN
    ENSURES_PRESERVED_TAC "x20_init" `X20` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_WARG_TAC `flag:int32` `x1:int64` THEN
    run THEN TRY(branch THEN run) THEN S2N_FINAL_TAC THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64] THEN TRY(CONV_TAC WORD_RULE) in
  MAP_EVERY X_GEN_TAC [`conn:int64`; `flag:int32`; `actual:byte`;
    `mode:int32`; `cv:byte`; `sv:byte`; `htype:int32`; `sm:int32`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MP_TAC rest) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL [path; ALL_TAC] THEN
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  ASM_CASES_TAC
   `val(s2n_connection_protocol_version_gcc13_O2 actual mode cv sv) <= 33`
  THEN ASM_REWRITE_TAC[] THENL [path; ALL_TAC] THEN
  ASM_CASES_TAC `sm:int32 = word 1` THEN ASM_REWRITE_TAC[] THEN path);;
