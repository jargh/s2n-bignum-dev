(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The order part of the legality of a trace, for the lifts of the handlers  *)
(* of the handshake to their contracts (s2n_contracts_discharged_hsfin.ml):  *)
(*                                                                           *)
(*  - tls_srv_order tr st: the events of the trace tr are a run of the       *)
(*    state machine of RFC 8446, A.2 that ends in st, a Finished is sent     *)
(*    only after a Certificate and a CertificateVerify, and the              *)
(*    change_cipher_spec records are in the windows of RFC 8446, 5 and D.4:  *)
(*    tls_srv_trace without the legality of the contents of the messages     *)
(*    (TLS_SRV_TRACE_ORDER);                                                 *)
(*  - tls_srv_next_event tr r: every event of the kind r (a record event of  *)
(*    the machine: HandshakeEvent SendFinished, SendChangeCipherSpec, ...)   *)
(*    may follow the trace tr as far as the order is concerned. It is the    *)
(*    abstract fact that the table position gives the driver (the row of the *)
(*    handshake type has an entry of that kind at the position), and the     *)
(*    precondition of a handler's contract asks for it, so that the lift of  *)
(*    the handler has to prove only the legality of the content.             *)
(*                                                                           *)
(* The lemmas are for the change_cipher_spec record of the server: appended  *)
(* to the trace as the event in flight it keeps the view of the bytes read   *)
(* and written (TLS_INV_ABS_CCS_FLIGHT), and it is not the first event       *)
(* (TLS_NEXT_CCS_NONNIL: the window of RFC 8446, 5 starts at the first       *)
(* ClientHello). To move to common/tls13_server_trace.ml.                    *)
(* ========================================================================= *)

needs "common/tls13_server_machine.ml";;

let has_const_named name tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = name)) tm;;

let LIST_CASES_NAMED_TAC lt h t =
  DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN h (X_CHOOSE_THEN t SUBST_ALL_TAC))
    (ISPEC lt list_CASES);;

let TLS_GHOST_EX = prove
 (`!g. ?ss tr fl ri ro R rest S inp.
        g = TlsGhost ss tr fl ri ro R rest S inp`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `g:tls_ghost` (cases "tls_ghost")) THEN
  MESON_TAC[]);;

let tls_srv_order = new_definition
 `tls_srv_order (tr:tls_ev list) (st:tls_server_state) <=>
    ?rs. MAP tls_ev_event tr = MAP SOME rs /\
         tls_server_run S_START (tls_server_handshake_events rs) st /\
         tls_srv_ccs_ok F F F rs /\ tls_srv_auth_ok F F rs /\
         (tls_opt_all (\ch. ~(tls_ch_sid ch = []))
            (tls_ms_ch1 (tls_ev_msgs tr))
          ==> tls_srv_ccs_first rs)`;;

let TLS_SRV_TRACE_ORDER = prove
 (`!P cfg ss tr st.
     tls_srv_trace P cfg ss tr st <=>
     tls_srv_legal P cfg ss [] tr /\ tls_srv_order tr st`,
  REWRITE_TAC[tls_srv_trace; tls_srv_order]);;

let tls_srv_next_event = new_definition
 `tls_srv_next_event (tr:tls_ev list) (r:tls_server_record_event) <=>
    !e. tls_ev_event e = SOME r
        ==> ?st'. tls_srv_order (APPEND tr [e]) st'`;;

(* ------------------------------------------------------------------------- *)
(* A change_cipher_spec record of the server cannot be the first event.      *)
(* ------------------------------------------------------------------------- *)

let CCS_FIRST_LEMMA = prove
 (`!rs:tls_server_record_event list.
     [SOME SendChangeCipherSpec] = MAP SOME rs
     ==> ~tls_srv_ccs_ok F F F rs`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL] THEN
  STRUCT_CASES_TAC(ISPEC `t:tls_server_record_event list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11; injectivity "option"] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[tls_srv_ccs_ok]);;

let TLS_CCS_FIRST_ILLEGAL = prove
 (`!P cfg ss inp.
     ~tls_inv_abs P cfg (TlsGhost ss [] [EvCcs F] [] [] [] [] [] inp)`,
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              APPEND; tls_srv_view; tls_srv_trace; tls_ev_event; MAP] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` MP_TAC) THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM;
              LEFT_IMP_EXISTS_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP CCS_FIRST_LEMMA th)) THEN
  ASM_REWRITE_TAC[]);;

let TLS_NEXT_CCS_NONNIL = prove
 (`!tr. tls_srv_next_event tr SendChangeCipherSpec ==> ~(tr = [])`,
  GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `EvCcs F` o
                REWRITE_RULE[tls_srv_next_event]) THEN
  REWRITE_TAC[tls_ev_event; APPEND; tls_srv_order; MAP; NOT_EXISTS_THM] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state`
    (X_CHOOSE_THEN `rs:tls_server_record_event list` MP_TAC)) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `tr:tls_ev list = []`)) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CCS_FIRST_LEMMA o
    REWRITE_RULE[APPEND; MAP; tls_ev_event] o
    check (fun th -> is_eq(concl th) &&
                     has_const_named "MAP" (lhs(concl th)))) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The change_cipher_spec record of the server in flight.                    *)
(* ------------------------------------------------------------------------- *)

let TLS_EV_MSGS_APPEND_CCS = prove
 (`!tr r. tls_ev_msgs (APPEND tr [EvCcs r]) = tls_ev_msgs tr`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ev_msgs] THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[APPEND; tls_ev_msgs]);;

let TLS_EV_RECV_MSGS_APPEND_CCS = prove
 (`!tr r. tls_ev_recv_msgs (APPEND tr [EvCcs r]) = tls_ev_recv_msgs tr`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ev_recv_msgs] THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[APPEND; tls_ev_recv_msgs]);;

let TLS_EV_CCS_OFF_APPEND_CCS_F = prove
 (`!tr n. tls_ev_ccs_off n (APPEND tr [EvCcs F]) = tls_ev_ccs_off n tr`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ev_ccs_off] THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[APPEND; tls_ev_ccs_off] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let TLS_ITEMS_APPEND_CCS_F = prove
 (`!tr b d. tls_items b d (APPEND tr [EvCcs F]) =
            APPEND (tls_items b d tr) [ItCcs]`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; tls_items; APPEND_NIL; tls_flush] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THENL
   [REWRITE_TAC[APPEND; tls_items] THEN
    ASM_CASES_TAC `a0:bool` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `d:byte list = []` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `tls_msg_prot a1 <=> b` THEN
    ASM_REWRITE_TAC[APPEND_ASSOC];
    REWRITE_TAC[APPEND; tls_items] THEN
    ASM_CASES_TAC `a:bool` THEN
    ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]]);;

let TLS_RO_OK_APPEND_CCS = prove
 (`!ro its. tls_ro_ok F its ro ==> tls_ro_ok T (APPEND its [ItCcs]) ro`,
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN
    LIST_CASES_NAMED_TAC `its:tls_item list` `i:tls_item`
                         `its0:tls_item list` THENL
     [REWRITE_TAC[APPEND; tls_ro_ok];
      STRUCT_CASES_TAC(ISPEC `i:tls_item` (cases "tls_item")) THEN
      REWRITE_TAC[tls_ro_ok; APPEND]];
    GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
    LIST_CASES_NAMED_TAC `its:tls_item list` `i:tls_item`
                         `its0:tls_item list` THENL
     [REWRITE_TAC[tls_ro_ok];
      STRUCT_CASES_TAC(ISPEC `i:tls_item` (cases "tls_item")) THENL
       [REWRITE_TAC[APPEND; tls_ro_ok] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[APPEND; tls_ro_ok] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          has_const_named "tls_opt_all" (concl th))) THEN
        STRUCT_CASES_TAC(ISPEC `tls_strip (a1:byte list) (a1':byte list)`
                               (cases "option")) THEN
        ASM_REWRITE_TAC[tls_opt_all] THEN
        COND_CASES_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SPEC `its0:tls_item list`) THEN
          REWRITE_TAC[];
          FIRST_X_ASSUM(MP_TAC o
            SPEC `CONS (ItRun (a0':bool) (a:byte list)) its0`) THEN
          REWRITE_TAC[APPEND]]]]]);;

let TLS_SRV_LEGAL_APPEND_CCS = prove
 (`!tr P cfg ss ms r.
     tls_srv_legal P cfg ss ms (APPEND tr [EvCcs r]) <=>
     tls_srv_legal P cfg ss ms tr`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_srv_legal] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[APPEND; tls_srv_legal]);;

let TLS_VIEW_CCS_FLIGHT = prove
 (`!P cfg ss tr ri ro R rest S st.
     tls_srv_view P cfg ss tr ri ro R rest S [] st F /\
     tls_srv_next_event tr SendChangeCipherSpec
     ==> ?st'. tls_srv_view P cfg ss (APPEND tr [EvCcs F]) ri ro R rest S []
                 st' T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `R0:byte list`
     (X_CHOOSE_THEN `hb:byte list` STRIP_ASSUME_TAC))
   ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `EvCcs F` o
                REWRITE_RULE[tls_srv_next_event]) THEN
  REWRITE_TAC[tls_ev_event] THEN
  DISCH_THEN(X_CHOOSE_TAC `st':tls_server_state`) THEN
  EXISTS_TAC `st':tls_server_state` THEN
  MAP_EVERY EXISTS_TAC [`R0:byte list`; `hb:byte list`] THEN
  REWRITE_TAC[TLS_EV_MSGS_APPEND_CCS; TLS_EV_RECV_MSGS_APPEND_CCS;
              TLS_EV_CCS_OFF_APPEND_CCS_F; TLS_ITEMS_APPEND_CCS_F;
              tls_srv_wire] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[TLS_SRV_TRACE_ORDER; TLS_SRV_LEGAL_APPEND_CCS] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        has_const_named "tls_srv_trace" (concl th))) THEN
      REWRITE_TAC[TLS_SRV_TRACE_ORDER] THEN MESON_TAC[];
      ASM_REWRITE_TAC[]];
    CONJ_TAC THENL
     [MATCH_MP_TAC TLS_RO_OK_APPEND_CCS THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        has_const_named "tls_is_prefix" (concl th))) THEN
      REWRITE_TAC[tls_srv_wire]]]);;

let TLS_INV_ABS_CCS_FLIGHT = prove
 (`!P cfg ss tr ri ro R rest S inp.
     tls_inv_abs P cfg (TlsGhost ss tr [] ri ro R rest S inp) /\
     tls_srv_next_event tr SendChangeCipherSpec
     ==> tls_inv_abs P cfg (TlsGhost ss tr [EvCcs F] ri ro R rest S inp)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              APPEND_NIL; NOT_CONS_NIL] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                `R:byte list`; `rest:byte list`; `S:byte list`;
                `st:tls_server_state`] TLS_VIEW_CCS_FLIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A message in an exit class of the machine, pending at the call of its     *)
(* handler, puts the bytes read and sent in the exit class tls_srv_exit      *)
(* (the last disjunct of its definition: the view with the pending message   *)
(* of a state in which the server waits and has sent the bytes of the        *)
(* trace), and the exit stays at any longer bytes read and sent. A driver    *)
(* that has ~tls_srv_exit at a call of a receive handler has                 *)
(* ~tls_exit_msg: the antecedent of s2n_hs_recv_contract_rep.                *)
(* ------------------------------------------------------------------------- *)

let TLS_EXIT_MSG_SRV_EXIT = prove
 (`!P cfg ss tr ri ro R rest S pend st R2 S2.
     tls_srv_view P cfg ss tr ri ro R rest S pend st F /\
     ~(pend = []) /\ tls_exit_msg P cfg (tls_ev_msgs tr) pend /\
     tls_srv_waits st /\ S = tls_srv_wire P tr ss ro /\
     tls_is_prefix R R2 /\ tls_is_prefix S S2
     ==> tls_srv_exit P cfg R2 S2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TLS_SRV_EXIT_MONO_PREFIX THEN
  MAP_EVERY EXISTS_TAC [`R:byte list`; `S:byte list`] THEN
  ASM_REWRITE_TAC[tls_srv_exit] THEN
  REPEAT DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`ss:byte list`; `tr:tls_ev list`; `ri:tls_rec list`;
                        `ro:tls_rec list`; `rest:byte list`;
                        `pend:byte list`; `st:tls_server_state`;
                        `S:byte list`] THEN
  ASM_REWRITE_TAC[tls_is_prefix] THEN
  EXISTS_TAC `[]:byte list` THEN REWRITE_TAC[APPEND_NIL]);;
