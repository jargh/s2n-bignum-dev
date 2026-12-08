(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE REPORT OF THE CLOSED CONNECTION, AND THE RETURN -1, IN THE WRITE      *)
(* ITERATION OF s2n_negotiate_impl (offsets 1360 to 1432: the label lemma    *)
(* S2N_IMW_L1360 of s2n_negotiate_impl_write_spec.ml).                       *)
(*                                                                           *)
(* The code is reached when s2n_connection_check_io_status says that the     *)
(* connection is closed: it reports the error S2N_ERR_CLOSED (the two calls  *)
(* of __tls_get_addr for the error code and the debug information, the call  *)
(* of s2n_calculate_stacktrace), restores the registers and returns -1. The  *)
(* failure is the outcome "failed" of the drivers (a step that fails and     *)
(* changes nothing: TLS_STEP_FAILED_REFL), with the invariant of the state   *)
(* before it, since the report writes only the thread-local block.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_lib.ml";;

let S2N_IMW_L1360_TAC =
  S2N_IMW_LAB_START_TAC THEN S2N_IMW_ENV_GOT_TAC THEN
  ARM_STEPS_TAC ex [1] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (2--3) THEN
  S2N_PLT_TAC ex 3 THEN S2N_CALL_TAC "tls_dbg" ex [`read X30 s`] 8 THEN
  ARM_STEPS_TAC ex [9;10] THEN S2N_ADRP_TAC THEN ARM_STEPS_TAC ex [11] THEN
  S2N_ADRP_TAC THEN ARM_STEPS_TAC ex (12--17) THEN
  S2N_CALCULATE_STACKTRACE_TAC ex [`pc:num`; `read X30 s`] 18 THEN
  ARM_STEPS_TAC ex (19--28) THEN
  ENSURES_FINAL_STATE_TAC THEN CONJ_TAC THENL [ALL_TAC; S2N_IMW_FRAME_TAC] THEN
  REWRITE_TAC[s2n_imw_post] THEN DISJ2_TAC THEN DISJ1_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h:H`; `gF:tls_ghost`; `OcFailed`] THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
  REWRITE_TAC[s2n_drv_post; distinctness "tls_oc"] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [imwP; `cfg:tls_cfg`; `fair_r:bool`; `fair_w:bool`;
                  `g:tls_ghost`; `gF:tls_ghost`; `gF:tls_ghost`; `OcFailed`]
                 S2N_IMW_REL_STEP) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC TLS_STEP_FAILED_REFL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    S2N_IMW_HR_TAC `[(tlsb:int64),libs2n_tls_size]`;
    CONV_TAC WORD_REDUCE_CONV];;

let S2N_IMW_L1360 = prove(S2N_IMW_L1360_STMT, S2N_IMW_L1360_TAC);;
