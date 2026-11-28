(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_server_early_data_indication_send_spec.ml:    *)
(* the two steps of the code (MOV and RET) for the contract of success,      *)
(* whose cursors are those of the stuffer (the high water mark is at least   *)
(* the write cursor), and the contradiction of the cursors for that of the   *)
(* error.                                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_early_data_indication_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;

let S2N_SERVER_EARLY_DATA_INDICATION_SEND_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_early_data_indication_send"];;

let S2N_SERVER_EARLY_DATA_INDICATION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_SERVER_EARLY_DATA_INDICATION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_SERVER_EARLY_DATA_INDICATION_SEND_GCC13_O2_EXEC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_send_send_contract_gcc13_O2;
              s2n_extension_send_send_error_contract_gcc13_O2;
              LENGTH; ADD_CLAUSES; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI]
  THEN CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ENSURES_INIT_TAC "s0" THEN ARM_STEPS_TAC ex (1--2) THEN
    S2N_FINAL_TAC THEN
    REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bytelist_clauses] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
    ASM_SIMP_TAC[ARITH_RULE `a <= b ==> MAX b a = b`; WORD_VAL];
    MATCH_MP_TAC(TAUT `F ==> p`) THEN S2N_VAL_ARITH_TAC]);;
