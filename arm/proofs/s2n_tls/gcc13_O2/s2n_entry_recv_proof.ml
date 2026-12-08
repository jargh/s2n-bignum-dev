(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_ENT_RECV_PS (s2n_entry_recv_spec.ml): at the positions of    *)
(* the rows 35 and 51 whose entry is a handshake record that the client      *)
(* writes (the ClientHello at 0 of both and 4 of the row 51, the Finished at *)
(* 8 and 10) the entry has the event of its message type, and the events of  *)
(* the first mn + 1 entries are those of the first mn and that event         *)
(* (s2n_ent_rel_th): the equation for the trace with e appended follows from *)
(* the equation for the trace, as the client's change_cipher_spec records    *)
(* are not among the events compared. The other positions contradict the     *)
(* antecedent.                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib.ml";;

let s2n_ent_recvps_case t mn : tactic =
  CONV_TAC S2N_ENT_CONV THEN
  REWRITE_TAC[s2n_ent_rel_th t mn; s2n_ent_rel_th t (mn + 1)] THEN
  REWRITE_TAC S2N_ENT_RECV_REWS THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_REWRITE_TAC[MAP_APPEND; MAP; S2N_ENT_NO_RCCS_APPEND;
                  S2N_ENT_NO_RCCS_SING; TLS_SERVER_RECORD_EVENT_DISTINCT;
                  COND_CLAUSES; APPEND; CONS_11];;

let S2N_ENT_RECV_PS = prove(S2N_ENT_RECV_PS_STMT,
  S2N_ENT_TYPES_TAC s2n_ent_recvps_case);;
