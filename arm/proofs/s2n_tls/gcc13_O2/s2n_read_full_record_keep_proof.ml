(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_read_full_record_keep_spec.ml: the theorem of *)
(* s2n_read_full_record_spec.ml with the configuration pointer and the       *)
(* length of the session id of the connection kept when the result is -1,    *)
(* and the contract of the error blinding with a frame that leaves them out. *)
(*                                                                           *)
(* The proof is that of s2n_read_full_record_proof.ml (its lemmas, its       *)
(* theorems of the three parts of the function and its tactics are used as   *)
(* they are), with the contract of the error blinding of the new statement   *)
(* in place of the old one. The two fields are among the facts of the        *)
(* precondition: the simulation keeps them, because the frames of the        *)
(* callees and of the parts of the function do not contain them (the frame   *)
(* of the contract does not either, and the regions (sa,sl) and (idata,      *)
(* isize) that the contract does contain avoid them by the hypotheses of     *)
(* the statement), and at the end of each path the rewriting with the        *)
(* assumptions of S2N_FINAL_TAC removes the new conjunct of the              *)
(* postcondition (which says that the fields are still there when the        *)
(* result is -1), so that the tactics of the committed proof for the rest    *)
(* of the postcondition apply as they are.                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_keep_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The start of the committed proof, with the new contract (the 9th          *)
(* hypothesis) in the place of the old one under the label "bl", used by     *)
(* S2N_RFR_MAIN_BLIND_TAC.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_RFRK_INTRO_TAC =
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; ALLPAIRS; PAIRWISE] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let errc,rest = CONJ_PAIR rest in
    let mm,rest = CONJ_PAIR rest in
    let ms,rest = CONJ_PAIR rest in
    let rc,rest = CONJ_PAIR rest in
    let bl,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN ASSUME_TAC errc THEN ASSUME_TAC mm THEN
    ASSUME_TAC ms THEN ASSUME_TAC rc THEN
    S2N_TLS_CONTRACTS_TAC contract THEN
    LABEL_TAC "bl"
     (REWRITE_RULE
       [s2n_read_full_record_blinding_keep_contract_gcc13_O2] bl) THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `~(word_add conn (word 1632):int64 = word 0) /\
                ~(val(conn:int64) = 0)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0] THEN
    REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val(conn:int64) + 1632 < 18446744073709551616`
    ASSUME_TAC THENL
     [UNDISCH_TAC `val(conn:int64) + 4280 <= 2 EXP 64` THEN ARITH_TAC;
      ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC];
    ALL_TAC] THEN
  S2N_RFR_GUARD_NONZERO_TAC THEN S2N_RFR_PEER_FACTS_TAC THEN
  ASSUME_TAC(SPEC `len:int16` S2N_RFR_VAL_ZX16);;

(* ------------------------------------------------------------------------- *)
(* The proof: the paths by in_status, by the bytes of the header already in  *)
(* header_in (hwc = 5) or in buffer_in, and by the outcome of the receive of *)
(* the missing header bytes, as in the committed proof.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_RFRK_INTRO_TAC THEN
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
