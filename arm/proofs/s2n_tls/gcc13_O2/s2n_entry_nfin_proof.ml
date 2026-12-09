(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_IMW_NFIN_SW (s2n_negotiate_impl_write_spec.ml): at an entry  *)
(* of the rows 35 and 51 of the table that the server writes (the writer is  *)
(* 83), the trace of the invariant has not both Finished messages.           *)
(*                                                                           *)
(* The message in flight is not in the trace, so the state of the machine    *)
(* after the trace is not at hand (the invariant gives the trace with the    *)
(* message in flight appended). The proof does not use the state: the events *)
(* of the trace with the events in flight are those of a trace of the        *)
(* machine, so the events of the trace itself are some list rs (the part of  *)
(* it before the events in flight, S2N_ENT_NFIN_MAP_OF_INV); the number of   *)
(* Finished messages of the trace is the number of Finished events of rs     *)
(* (TLS_NFIN_OF_EVENTS); the relation of the table says that rs, without the *)
(* client's change_cipher_spec records (which are no handshake events), is   *)
(* the list of the events of the first mn entries of the row, an explicit    *)
(* list at each of the 22 positions (S2N_ENT_NFIN_OF_REL). For an entry that *)
(* is written the first mn entries have no Finished event: the server's      *)
(* Finished is the last entry that it writes.                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib.ml";;
needs "common/tls13_server_nfin.ml";;

(* The events of the trace of an invariant with its events in flight.        *)

let S2N_ENT_NFIN_MAP_OF_INV = prove
 (`!P cfg (g:tls_ghost).
     tls_inv_abs P cfg g
     ==> ?rs. MAP tls_ev_event (APPEND (tls_g_tr g) (tls_g_fl g)) =
              MAP SOME rs`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `g:tls_ghost` TLS_GHOST_EX) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              tls_srv_view; tls_srv_trace] THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;

(* The number of Finished messages of the trace, from the relation of the    *)
(* table (the list es of the events of the entries before the position).    *)

let S2N_ENT_NFIN_OF_REL = prove
 (`!P cfg (g:tls_ghost) es.
     tls_inv_abs P cfg g /\
     tls_no_rccs (MAP tls_ev_event (tls_g_tr g)) = MAP SOME es
     ==> tls_nfin (tls_ev_msgs (tls_g_tr g)) =
         tls_nfin_ev (tls_server_handshake_events es)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `rs0:tls_server_record_event list` o
     MATCH_MP S2N_ENT_NFIN_MAP_OF_INV) THEN
  UNDISCH_TAC `MAP tls_ev_event (APPEND (tls_g_tr g) (tls_g_fl g)) =
               MAP SOME (rs0:tls_server_record_event list)` THEN
  REWRITE_TAC[MAP_APPEND] THEN
  DISCH_THEN(MP_TAC o SYM) THEN
  DISCH_THEN(MP_TAC o MATCH_MP TLS_MAP_SPLIT) THEN
  DISCH_THEN(X_CHOOSE_THEN `ra:tls_server_record_event list`
    (X_CHOOSE_THEN `rc:tls_server_record_event list` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SYM o check (fun th ->
     try lhs(concl th) = `MAP SOME (ra:tls_server_record_event list)`
     with Failure _ -> false)) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_g_tr g`; `ra:tls_server_record_event list`]
     TLS_NFIN_OF_EVENTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
     try lhs(concl th) = `tls_no_rccs (MAP tls_ev_event (tls_g_tr g))`
     with Failure _ -> false)) THEN
  ASM_REWRITE_TAC[S2N_ENT_NO_RCCS_SOME] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_ENT_MAP_SOME_INJ) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[S2N_ENT_EVENTS_FILTER]);;

(* The evaluation at a position, and the 22 positions of the rows.           *)

let S2N_ENT_NFIN_EV_NIL = prove
 (`tls_nfin_ev [] = 0`,
  REWRITE_TAC[tls_nfin_ev; FILTER; LENGTH]);;

let S2N_ENT_NFIN_EVAL_CONV =
  REWRITE_CONV[TLS_HEVS_CONS; tls_server_record_handshake; APPEND;
               S2N_ENT_EVENTS_NIL; TLS_NFIN_EV_CONS; S2N_ENT_NFIN_EV_NIL;
               TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE;
               COND_CLAUSES; ADD_CLAUSES] THENC
  NUM_REDUCE_CONV;;

let s2n_ent_nfin_case t mn : tactic =
  CONV_TAC S2N_ENT_CONV THEN
  REWRITE_TAC[s2n_ent_rel_th t mn] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP S2N_ENT_NFIN_OF_REL th]) THEN
  CONV_TAC(RAND_CONV(LAND_CONV S2N_ENT_NFIN_EVAL_CONV)) THEN
  REWRITE_TAC[ARITH];;

let S2N_IMW_NFIN_SW = prove(S2N_IMW_NFIN_SW_STMT,
  S2N_ENT_TYPES_TAC s2n_ent_nfin_case);;
