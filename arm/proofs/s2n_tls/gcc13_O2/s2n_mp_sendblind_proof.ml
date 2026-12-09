(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The lemma S2N_MP_SENDBLIND of s2n_mp_sendblind_spec.ml: the invariant of  *)
(* a call of a receive handler that has returned (the message in flight:     *)
(* s2n_srv_inv_send_in) holds at every state whose memory agrees with that   *)
(* of a state of the invariant outside the stack window of the caller and    *)
(* the thread-local block. By the transfer lemmas of the parts of the        *)
(* invariant; the window is a part of the window of the blindness lemmas of  *)
(* the write pass (S2N_NEGW_ZONE_APART2), whose agreement it implies.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_sendblind_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_env_blind_proof.ml";;

(* ======== S2N_MP_SENDBLIND: the invariant inside a call of a receive
   handler (the message in flight) is blind to the stack window and the TLS
   block ======== *)

let S2N_MP_SENDBLIND_ZONE =
  INST [`w:num`,`n:num`] (SPEC_ALL S2N_NEGW_ZONE_APART2);;

let S2N_MP_SENDBLIND_PROVED = prove(S2N_MP_SENDBLIND_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  negw_fl_unfold "s2n_srv_inv_send_in" [s2n_srv_inv_send_in] THEN
  negw_fl_unfold "s2n_srv_mem_in" [s2n_srv_mem_in] THEN
  negw_fl_unfold "s2n_srv_int_core" [s2n_srv_int_core] THEN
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
  MP_TAC S2N_MP_SENDBLIND_ZONE THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  REWRITE_TAC[s2n_srv_inv_send_in; s2n_srv_mem_in; s2n_srv_int_core] THEN
  REPEAT CONJ_TAC THEN blind_goal_tac);;
