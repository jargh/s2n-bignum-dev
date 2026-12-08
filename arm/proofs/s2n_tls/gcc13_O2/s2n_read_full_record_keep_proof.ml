(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_read_full_record_keep_spec.ml: the theorem of *)
(* s2n_read_full_record_spec.ml with the configuration pointer and the       *)
(* length of the session id of the connection kept when the result is -1.    *)
(*                                                                           *)
(* The proof is that of s2n_read_full_record_proof.ml (its lemmas, its       *)
(* theorems of the three parts of the function, its tactics and its          *)
(* introduction of the hypotheses are used as they are: the hypotheses of    *)
(* the statement are those of the committed one, with the contract of the    *)
(* error blinding s2n_blinding_contract_gcc13_O2 in the same place). The     *)
(* length of the session id is among the facts of the precondition: the      *)
(* simulation keeps it, as it keeps the configuration pointer, because the   *)
(* frames of the callees, of the parts of the function and of the contract   *)
(* of the error blinding do not contain them (the regions that these frames  *)
(* contain outside the connection are disjoint from it by the hypotheses),   *)
(* and at the end of each path the rewriting with the assumptions of         *)
(* S2N_FINAL_TAC removes the new conjunct of the postcondition (which says   *)
(* that the two fields are still there when the result is -1), so that the   *)
(* tactics of the committed proof for the rest of the postcondition apply as *)
(* they are.                                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_keep_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The proof: the paths by in_status, by the bytes of the header already in  *)
(* header_in (hwc = 5) or in buffer_in, and by the outcome of the receive of *)
(* the missing header bytes, as in the committed proof.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_RFR_MAIN_INTRO_TAC THEN
  ASM_CASES_TAC `isv:int32 = word 1` THEN ASM_REWRITE_TAC[] THENL
   [S2N_RFR_MAIN_PRESERVE_TAC THEN ENSURES_INIT_TAC "s0" THEN
    S2N_PCREL_MEMORY_TAC THEN S2N_RFR_MAIN_RUN_TAC THEN
    S2N_PC_TAC[WORD_ZX_ZX_32_64] THEN S2N_RFR_MAIN_RUN_TAC THEN
    S2N_FINAL_TAC THEN REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);
    ALL_TAC] THEN
  ASM_CASES_TAC `val(hwc:int32) = 5` THENL
   [S2N_RFR_HWC5_TAC THEN S2N_RFR_B_END_TAC; ALL_TAC] THEN
  S2N_RFR_HWCLT5_FACTS_TAC THEN S2N_RFR_HWCLT5_START_TAC THEN
  ASM_CASES_TAC `5 - val(hwc:int32) <= val(bwc:int32) - val(brc:int32)`
  THENL
   [S2N_RFR_ENOUGH_TAC THEN S2N_RFR_C_END_TAC;
    ARM_STEPS_TAC S2N_READ_FULL_RECORD_GCC13_O2_EXEC (24--29) THEN
    S2N_RFR_HRECV_TAC 30 THENL
     [S2N_RFR_RECV_OK_TAC THEN S2N_RFR_D_END_TAC;
      S2N_RFR_RECV_FAIL_TAC; S2N_RFR_RECV_FAIL_TAC]]);;
