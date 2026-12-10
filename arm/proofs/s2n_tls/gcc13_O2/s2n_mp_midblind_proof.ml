(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The lemma S2N_MP_MIDBLIND of s2n_mp_parts_spec.ml: the invariant inside   *)
(* s2n_handshake_message_process (s2n_drv_inv_mid, with the position of the  *)
(* state machine, s2n_srv_pos_ok) holds at every state whose memory agrees   *)
(* with that of a state of the invariant outside the stack window of the     *)
(* call and the thread-local block: the prologue writes only its own frame   *)
(* (the window is below the frame of the caller), so that the invariant at   *)
(* the label of the loop is that of the entry.                               *)
(*                                                                           *)
(* The argument is the one of S2N_MP_SENDBLIND (s2n_mp_sendblind_proof.ml)   *)
(* and of the blindness lemmas of the write pass: the window is a part of    *)
(* the window of S2N_NEGW_ZONE_APART2, which makes it apart from the zone    *)
(* (the part of memory that the invariant reads) and gives the agreement of  *)
(* the two states on the zone; every part of the invariant has a transfer    *)
(* lemma (s2n_inv_xfer.ml). The record in `in` (s2n_drv_in_rec) and the      *)
(* cursors of buffer_in (s2n_drv_buf_in), which the invariant inside the     *)
(* call has in place of the pending input and the status of the record, have *)
(* theirs in s2n_rio_blind_proof.ml.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_parts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_env_blind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_blind_proof.ml";;

(* ======== S2N_MP_MIDBLIND: the invariant inside the function is blind to
   the stack window of the call and the TLS block ======== *)

let S2N_MP_MIDBLIND_ZONE =
  INST [`w:num`,`n:num`] (SPEC_ALL S2N_NEGW_ZONE_APART2);;

(* the parts of the invariant: by the table of the transfer lemmas of the  *)
(* write pass, then by the one of the lemmas of the read of the record      *)
let S2N_MP_MIDBLIND_GOAL_TAC : tactic =
  FIRST [blind_goal_tac; S2N_RBL_XFER_TAC];;

let S2N_MP_MIDBLIND_PROVED = prove(S2N_MP_MIDBLIND_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  negw_fl_unfold "s2n_drv_inv_mid" [s2n_drv_inv_mid] THEN
  negw_fl_unfold "s2n_drv_mem_mid" [s2n_drv_mem_mid] THEN
  negw_fl_unfold "s2n_drv_int_core" [s2n_drv_int_core] THEN
  REWRITE_TAC[s2n_hsl_blind] THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `s2n_negw_agree [word_sub (stackpointer:int64) (word(sk + w)),sk + w;
                    tlsb:int64,libs2n_tls_size; blocked:int64,4;
                    eloc:int64,4] (s:armstate) (s':armstate)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_negw_agree] THEN X_GEN_TAC `a:int64` THEN
    REWRITE_TAC[ALL] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:int64`) THEN REWRITE_TAC[ALL] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  blind_mem_tac THEN
  MP_TAC S2N_MP_MIDBLIND_ZONE THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  REWRITE_TAC[s2n_drv_inv_mid; s2n_drv_mem_mid; s2n_drv_int_core] THEN
  REPEAT CONJ_TAC THEN S2N_MP_MIDBLIND_GOAL_TAC);;
