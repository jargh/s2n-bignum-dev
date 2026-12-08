(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The machinery of the entry-event lemmas (s2n_mp_entry_proof.ml,           *)
(* s2n_entry_event_proof.ml): pure lemmas about the tables of the state      *)
(* machine of TLS 1.3 of the image and the abstract machine of RFC 8446, no  *)
(* code is run.                                                              *)
(*                                                                           *)
(* THE CORE (S2N_ENT_NEXT). A trace tr that is legal (tls_srv_trace) and     *)
(* whose events without the change_cipher_spec records of the client are an  *)
(* explicit list es (the form that s2n_rel_progress takes at a position of   *)
(* the table) can be followed by the event r (tls_srv_next_event tr r) if    *)
(* s2n_ent_ok es r: the machine of A.2 has a step for r after the events of  *)
(* es, the windows of the change_cipher_spec records of the server and the   *)
(* client (RFC 8446, 5 and D.4: a ClientHello seen and the Finished of the   *)
(* peer not yet), a Finished of the server only after a Certificate and a    *)
(* CertificateVerify, and, if the first ClientHello has a session id, the    *)
(* change_cipher_spec record of the server right after the first ServerHello *)
(* or HelloRetryRequest (s2n_ent_open es: es ends there, so that only the    *)
(* server's record can follow). The change_cipher_spec records of the client *)
(* that the trace has between the events of es do not change the events of   *)
(* the machine, and the other conditions are those of es because they speak  *)
(* of events that are not such records. The legality of the messages is used *)
(* once: a trace with a ClientHello received has a first ClientHello that    *)
(* decodes, so that the session id condition of the new trace is that of the *)
(* old one.                                                                  *)
(*                                                                           *)
(* THE POSITIONS. For the handshake types 35 and 51 (the two rows of the     *)
(* scope of the statements) s2n_ent_rel_th t mn is the theorem that          *)
(* s2n_rel_progress 2 t mn tr is the equation of the events of tr without    *)
(* the client's change_cipher_spec records to an explicit list;              *)
(* S2N_ENT_CONV evaluates the entries of the tables (their record type,      *)
(* message type, writer and handler) and S2N_ENT_OK_CONV the condition of    *)
(* the core; the tactics s2n_ent_*_case run one position, and               *)
(* s2n_ent_all_cases the positions of a row.                                 *)
(* ========================================================================= *)

needs "common/tls13_server_iter.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables_rfc.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_mem.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_abs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

(* ------------------------------------------------------------------------- *)
(* Definitions: the first ServerHello or HelloRetryRequest is the last event *)
(* (so that the change_cipher_spec record of the compatibility mode is the   *)
(* only one that can follow), and the condition of the core.                 *)
(* ------------------------------------------------------------------------- *)

let s2n_ent_open = define
 `(s2n_ent_open ([]:tls_server_record_event list) <=> F) /\
  (s2n_ent_open (CONS x l) <=>
     if x = HandshakeEvent SendServerHello \/
        x = HandshakeEvent SendHelloRetryRequest
     then l = [] else s2n_ent_open l)`;;

let s2n_ent_ok = new_definition
 `s2n_ent_ok (es:tls_server_record_event list)
             (r:tls_server_record_event) <=>
    (?st'. tls_server_run S_START
             (tls_server_handshake_events (APPEND es [r])) st') /\
    (r = SendChangeCipherSpec
     ==> MEM (HandshakeEvent RecvClientHello) es /\
         ~MEM (HandshakeEvent SendFinished) es) /\
    (r = RecvChangeCipherSpec
     ==> MEM (HandshakeEvent RecvClientHello) es /\
         ~MEM (HandshakeEvent RecvFinished) es) /\
    (r = HandshakeEvent SendFinished
     ==> MEM (HandshakeEvent SendCertificate) es /\
         MEM (HandshakeEvent SendCertificateVerify) es) /\
    (~(s2n_ent_open es) \/ r = SendChangeCipherSpec)`;;

(* ------------------------------------------------------------------------- *)
(* The events without the change_cipher_spec records of the client.          *)
(* ------------------------------------------------------------------------- *)

let S2N_ENT_MAP_SOME_INJ = prove
 (`!(a:A list) b. MAP SOME a = MAP SOME b ==> a = b`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `b:A list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11; option_INJ] THEN
  ASM_MESON_TAC[]);;

let S2N_ENT_NO_RCCS_SOME = prove
 (`!rs. tls_no_rccs (MAP SOME rs) =
        MAP SOME (FILTER (\r. ~(r = RecvChangeCipherSpec)) rs)`,
  REWRITE_TAC[tls_no_rccs] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; FILTER; option_INJ] THEN
  ASM_CASES_TAC `h = RecvChangeCipherSpec` THEN
  ASM_REWRITE_TAC[MAP]);;

let S2N_ENT_NO_RCCS_APPEND = prove
 (`!a b. tls_no_rccs (APPEND a b) = APPEND (tls_no_rccs a) (tls_no_rccs b)`,
  REWRITE_TAC[tls_no_rccs; FILTER_APPEND]);;

let S2N_ENT_NO_RCCS_SING = prove
 (`!x. tls_no_rccs [SOME x] =
       if x = RecvChangeCipherSpec then [] else [SOME x]`,
  REWRITE_TAC[tls_no_rccs; FILTER; option_INJ] THEN
  GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_ENT_EVENTS_FILTER = prove
 (`!rs. tls_server_handshake_events
          (FILTER (\r. ~(r = RecvChangeCipherSpec)) rs) =
        tls_server_handshake_events rs`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[FILTER] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_server_record_event`
    (cases "tls_server_record_event")) THEN
  REWRITE_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT] THEN
  REWRITE_TAC[TLS_HEVS_CONS; tls_server_record_handshake; APPEND] THEN
  ASM_REWRITE_TAC[]);;

let S2N_ENT_EVENTS_NIL = prove
 (`tls_server_handshake_events [] = []`,
  REWRITE_TAC[tls_server_handshake_events; MAP; ITLIST]);;

(* ------------------------------------------------------------------------- *)
(* The windows and the order of the events, one event appended.              *)
(* ------------------------------------------------------------------------- *)

let S2N_ENT_CCS_OK_APPEND = prove
 (`!l s sf cf r.
     tls_srv_ccs_ok s sf cf (APPEND l [r]) <=>
     tls_srv_ccs_ok s sf cf l /\
     (r = SendChangeCipherSpec
      ==> (s \/ MEM (HandshakeEvent RecvClientHello) l) /\
          ~(sf \/ MEM (HandshakeEvent SendFinished) l)) /\
     (r = RecvChangeCipherSpec
      ==> (s \/ MEM (HandshakeEvent RecvClientHello) l) /\
          ~(cf \/ MEM (HandshakeEvent RecvFinished) l))`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[APPEND; tls_srv_ccs_ok; MEM] THEN
  ASM_REWRITE_TAC[
    ISPECL [`HandshakeEvent RecvClientHello`; `h:tls_server_record_event`]
      EQ_SYM_EQ;
    ISPECL [`HandshakeEvent SendFinished`; `h:tls_server_record_event`]
      EQ_SYM_EQ;
    ISPECL [`HandshakeEvent RecvFinished`; `h:tls_server_record_event`]
      EQ_SYM_EQ] THEN
  CONV_TAC TAUT);;

let S2N_ENT_AUTH_OK_APPEND = prove
 (`!l c v r.
     tls_srv_auth_ok c v (APPEND l [r]) <=>
     tls_srv_auth_ok c v l /\
     (r = HandshakeEvent SendFinished
      ==> (c \/ MEM (HandshakeEvent SendCertificate) l) /\
          (v \/ MEM (HandshakeEvent SendCertificateVerify) l))`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[APPEND; tls_srv_auth_ok; MEM] THEN
  ASM_REWRITE_TAC[
    ISPECL [`HandshakeEvent SendCertificate`; `h:tls_server_record_event`]
      EQ_SYM_EQ;
    ISPECL [`HandshakeEvent SendCertificateVerify`;
            `h:tls_server_record_event`] EQ_SYM_EQ] THEN
  CONV_TAC TAUT);;

let S2N_ENT_FIRST_APPEND = prove
 (`!l r. tls_srv_ccs_first l /\
         (~(s2n_ent_open l) \/ r = SendChangeCipherSpec)
         ==> tls_srv_ccs_first (APPEND l [r])`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[APPEND; tls_srv_ccs_first; s2n_ent_open] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[HD; NOT_CONS_NIL];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[NOT_CONS_NIL; APPEND_EQ_NIL] THEN
    STRUCT_CASES_TAC(ISPEC `t:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[APPEND; HD; NOT_CONS_NIL] THEN MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `r:tls_server_record_event`) THEN
    MESON_TAC[]]);;

let S2N_ENT_OPEN_FILTER = prove
 (`!l. s2n_ent_open l
       ==> s2n_ent_open (FILTER (\r. ~(r = RecvChangeCipherSpec)) l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_ent_open; FILTER] THEN
  COND_CASES_TAC THENL
   [DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `~(h = RecvChangeCipherSpec)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
      REWRITE_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT];
      ASM_REWRITE_TAC[FILTER; s2n_ent_open]];
    DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[s2n_ent_open] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The first ClientHello of a legal trace that has a ClientHello received:   *)
(* its message decodes (the legality of a received ClientHello asks for it), *)
(* so that appending a message does not change the first ClientHello and the *)
(* condition on its session id.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_ENT_SH_EVENT_NOT_CH = prove
 (`!x. ~(tls_server_hello_event x = SOME RecvClientHello)`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_server_hello_event; option_DISTINCT] THEN
  MATCH_MP_TAC tls_server_hello_INDUCT THEN
  REWRITE_TAC[tls_server_hello_event] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_INJ; TLS_SERVER_EVENT_DISTINCT]);;

let S2N_ENT_EE_EVENT_NOT_CH = prove
 (`!x. ~(tls_server_ee_event x = SOME RecvClientHello)`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_server_ee_event; option_DISTINCT;
              option_INJ; TLS_SERVER_EVENT_DISTINCT]);;

let S2N_ENT_CERT_EVENT_NOT_CH = prove
 (`!x. ~(tls_server_certificate_event x = SOME RecvClientHello)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM;
              tls_server_certificate_event; option_DISTINCT;
              option_INJ; TLS_SERVER_EVENT_DISTINCT]);;

let S2N_ENT_SEND_EVENT_NOT_CH = prove
 (`!x. ~(tls_server_handshake_event F x = SOME RecvClientHello)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM;
              tls_server_handshake_event; option_DISTINCT] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[option_INJ; option_DISTINCT; TLS_SERVER_EVENT_DISTINCT;
              S2N_ENT_SH_EVENT_NOT_CH; S2N_ENT_EE_EVENT_NOT_CH]);;

let S2N_ENT_RECV_EVENT_CH = prove
 (`!u body. tls_server_handshake_event T (SOME(u:byte,body:byte list)) =
            SOME RecvClientHello
            ==> u = tls_msg_client_hello`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_server_handshake_event] THEN
  ASM_CASES_TAC `u = tls_msg_client_hello` THEN ASM_REWRITE_TAC[] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[option_INJ; option_DISTINCT; TLS_SERVER_EVENT_DISTINCT;
              S2N_ENT_CERT_EVENT_NOT_CH]);;

let S2N_ENT_OPT_MAP_HE = prove
 (`!x y. tls_opt_map HandshakeEvent x = SOME (HandshakeEvent y) <=>
         x = SOME y`,
  GEN_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:tls_server_event option` (cases "option")) THEN
  REWRITE_TAC[tls_opt_map; option_DISTINCT; option_INJ;
              injectivity "tls_server_record_event"]);;

let S2N_ENT_OPT_ALL_SOME = prove
 (`!(Q:A->bool) x. tls_opt_all Q x ==> ?y. x = SOME y /\ Q y`,
  GEN_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:A option` (cases "option")) THEN
  REWRITE_TAC[tls_opt_all; option_DISTINCT; injectivity "option"] THEN
  MESON_TAC[]);;

let S2N_ENT_RECV_CH_MSG = prove
 (`!P cfg ss ms b m.
     tls_srv_ok P cfg ss ms b m /\
     tls_ev_event (EvMsg b m) = SOME (HandshakeEvent RecvClientHello)
     ==> ?ch. tls_msg_ch m = SOME ch`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_srv_ok; tls_ev_event; tls_server_event_of;
              S2N_ENT_OPT_MAP_HE] THEN
  SPEC_TAC(`tls_decode tls_get_handshake m`,`d:(byte#byte list)option`) THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `d:(byte#byte list)option` (cases "option")) THENL
   [REWRITE_TAC[tls_server_handshake_event; option_DISTINCT]; ALL_TAC] THEN
  MP_TAC(ISPEC `a:byte#byte list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:byte` (X_CHOOSE_THEN `body:byte list`
    SUBST_ALL_TAC)) THEN
  ASM_CASES_TAC `b:bool` THENL
   [ALL_TAC; ASM_REWRITE_TAC[S2N_ENT_SEND_EVENT_NOT_CH]] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (ASSUME_TAC o MATCH_MP S2N_ENT_RECV_EVENT_CH o
     REWRITE_RULE[ASSUME `b:bool`])) THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_ENT_OPT_ALL_SOME) THEN
  REWRITE_TAC[injectivity "option"; LEFT_EXISTS_AND_THM; UNWIND_THM1;
              tls_msg_finished; tls_msg_client_hello] THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_ENT_OPT_ALL_SOME) THEN
  MESON_TAC[]);;

let S2N_ENT_CH1_SOME = prove
 (`!tr P cfg ss ms.
     tls_srv_legal P cfg ss ms tr /\
     (?e. MEM e tr /\ tls_ev_event e = SOME (HandshakeEvent RecvClientHello))
     ==> ?ch. tls_ms_ch1 (tls_ev_msgs tr) = SOME ch`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[MEM; tls_ms_ch1] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[tls_srv_legal; tls_ev_msgs; tls_first_dec;
              RIGHT_OR_DISTRIB; EXISTS_OR_THM; LEFT_AND_EXISTS_THM;
              UNWIND_THM2; tls_ev_event; TLS_ORELSE_NONE] THEN
  REWRITE_TAC[option_DISTINCT; injectivity "tls_server_record_event";
              TLS_SERVER_RECORD_EVENT_DISTINCT; NOT_EXISTS_THM] THENL
   [STRIP_TAC THENL
     [MP_TAC(REWRITE_RULE[tls_ev_event]
        (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `ms:(byte list)list`; `a0:bool`; `a1:byte list`]
               S2N_ENT_RECV_CH_MSG)) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `ch:tls_client_hello` ASSUME_TAC) THEN
      EXISTS_TAC `ch:tls_client_hello` THEN ASM_REWRITE_TAC[tls_orelse];
      FIRST_X_ASSUM(MP_TAC o
        SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
               `APPEND ms [a1:byte list]`]) THEN
      REWRITE_TAC[tls_ms_ch1] THEN ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `ch:tls_client_hello` ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      STRUCT_CASES_TAC(ISPEC `tls_msg_ch a1` (cases "option")) THEN
      REWRITE_TAC[tls_orelse; option_DISTINCT; injectivity "option"] THEN
      MESON_TAC[]];
    BOOL_CASES_TAC `a:bool` THEN
    REWRITE_TAC[tls_ev_event; option_DISTINCT; injectivity "option";
                TLS_SERVER_RECORD_EVENT_DISTINCT] THEN
    FIRST_X_ASSUM(MP_TAC o
        SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
               `ms:(byte list)list`]) THEN
    REWRITE_TAC[tls_ms_ch1] THEN MESON_TAC[]]);;

let S2N_ENT_HEAD_CH = prove
 (`!tr rs st.
     MAP tls_ev_event tr = MAP SOME rs /\ ~(rs = []) /\
     tls_server_run S_START (tls_server_handshake_events rs) st /\
     tls_srv_ccs_ok F F F rs
     ==> ?e. MEM e tr /\
             tls_ev_event e = SOME (HandshakeEvent RecvClientHello)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN
  STRUCT_CASES_TAC(ISPEC `tr:tls_ev list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_server_record_event`
    (cases "tls_server_record_event")) THEN
  REWRITE_TAC[tls_srv_ccs_ok; TLS_HEVS_CONS; tls_server_record_handshake;
              APPEND; TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM;
              TLS_SERVER_RECORD_EVENT_DISTINCT; option_INJ; MEM] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `h':tls_ev` THEN ASM_REWRITE_TAC[]);;

let S2N_ENT_FIRST_DEC_APPEND = prove
 (`!(f:byte list->A option) a b.
     tls_first_dec f (APPEND a b) =
     tls_orelse (tls_first_dec f a) (tls_first_dec f b)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; tls_first_dec; tls_orelse] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[TLS_ORELSE_ASSOC]);;

let s2n_ent_has_const name tm =
  can (find_term (fun t -> is_const t && fst(dest_const t) = name)) tm;;

(* the session id condition of the new trace is that of the old one          *)

let S2N_ENT_SID_STEP = prove
 (`!P cfg ss tr st rs e r.
     tls_srv_legal P cfg ss [] tr /\
     MAP tls_ev_event tr = MAP SOME rs /\
     tls_server_run S_START (tls_server_handshake_events rs) st /\
     tls_srv_ccs_ok F F F rs /\
     (tls_opt_all (\ch. ~(tls_ch_sid ch = [])) (tls_ms_ch1 (tls_ev_msgs tr))
      ==> tls_srv_ccs_first rs) /\
     (~(s2n_ent_open rs) \/ r = SendChangeCipherSpec)
     ==> (tls_opt_all (\ch. ~(tls_ch_sid ch = []))
            (tls_ms_ch1 (tls_ev_msgs (APPEND tr [e])))
          ==> tls_srv_ccs_first (APPEND rs [r]))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_CASES_TAC `rs:tls_server_record_event list = []` THENL
   [DISCH_TAC THEN
    MP_TAC(SPECL [`rs:tls_server_record_event list`;
                  `r:tls_server_record_event`] S2N_ENT_FIRST_APPEND) THEN
    ASM_REWRITE_TAC[tls_srv_ccs_first; s2n_ent_open];
    ALL_TAC] THEN
  SUBGOAL_THEN `?e. MEM e tr /\
                    tls_ev_event e = SOME (HandshakeEvent RecvClientHello)`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`tr:tls_ev list`; `rs:tls_server_record_event list`;
                  `st:tls_server_state`] S2N_ENT_HEAD_CH) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?ch. tls_ms_ch1 (tls_ev_msgs tr) = SOME ch`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`tr:tls_ev list`; `P:tls_prims`; `cfg:tls_cfg`;
                  `ss:byte list`; `[]:(byte list)list`] S2N_ENT_CH1_SOME) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) &&
    s2n_ent_has_const "tls_opt_all" (lhand(concl th)))) THEN
  ASM_REWRITE_TAC[tls_opt_all] THEN
  DISCH_TAC THEN
  REWRITE_TAC[tls_ms_ch1; TLS_EV_MSGS_APPEND; S2N_ENT_FIRST_DEC_APPEND] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_ms_ch1]) THEN
  ASM_REWRITE_TAC[tls_orelse; tls_opt_all] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC S2N_ENT_FIRST_APPEND THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE CORE.                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ENT_NEXT = prove
 (`!P cfg ss tr st es r.
     tls_srv_trace P cfg ss tr st /\
     tls_no_rccs (MAP tls_ev_event tr) = MAP SOME es /\
     s2n_ent_ok es r
     ==> tls_srv_next_event tr r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TLS_SRV_TRACE_ORDER; tls_srv_order; s2n_ent_ok] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `rs:tls_server_record_event list`
    STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
                     s2n_ent_has_const "tls_srv_ccs_ok" (concl th))) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `st1:tls_server_state` ASSUME_TAC o
    check (fun th -> is_exists(concl th))) THEN
  SUBGOAL_THEN `es = FILTER (\r. ~(r = RecvChangeCipherSpec)) rs`
    SUBST_ALL_TAC THENL
   [MATCH_MP_TAC S2N_ENT_MAP_SOME_INJ THEN
    REWRITE_TAC[GSYM S2N_ENT_NO_RCCS_SOME] THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = `tls_no_rccs (MAP tls_ev_event tr)`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tls_srv_next_event] THEN X_GEN_TAC `e:tls_ev` THEN
  DISCH_TAC THEN
  REWRITE_TAC[tls_srv_order] THEN
  EXISTS_TAC `st1:tls_server_state` THEN
  EXISTS_TAC `APPEND rs [r:tls_server_record_event]` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MAP_APPEND; MAP] THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `tls_server_run S_START
      (tls_server_handshake_events
        (APPEND (FILTER (\r. ~(r = RecvChangeCipherSpec)) rs) [r])) st1` THEN
    REWRITE_TAC[TLS_HEVS_APPEND; S2N_ENT_EVENTS_FILTER];
    REWRITE_TAC[S2N_ENT_CCS_OK_APPEND] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `r = SendChangeCipherSpec`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `r = RecvChangeCipherSpec`)) THEN
    REWRITE_TAC[MEM_FILTER; TLS_SERVER_RECORD_EVENT_DISTINCT] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT] THEN MESON_TAC[];
    REWRITE_TAC[S2N_ENT_AUTH_OK_APPEND] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) &&
      lhand(concl th) = `r = HandshakeEvent SendFinished`)) THEN
    REWRITE_TAC[MEM_FILTER; TLS_SERVER_RECORD_EVENT_DISTINCT] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT] THEN MESON_TAC[];
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                  `tr:tls_ev list`; `st:tls_server_state`;
                  `rs:tls_server_record_event list`; `e:tls_ev`;
                  `r:tls_server_record_event`] S2N_ENT_SID_STEP) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_disj(concl th) &&
        s2n_ent_has_const "s2n_ent_open" (concl th))) THEN
      MP_TAC(SPEC `rs:tls_server_record_event list` S2N_ENT_OPEN_FILTER) THEN
      MESON_TAC[];
      DISCH_THEN ACCEPT_TAC]]);;

(* the trace of a state of the invariant with nothing in flight              *)

let S2N_ENT_TRACE_OF_INV = prove
 (`!P cfg (g:tls_ghost).
     tls_inv_abs P cfg g /\ tls_g_fl g = []
     ==> ?st. tls_srv_trace P cfg (tls_g_ss g) (tls_g_tr g) st`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `g:tls_ghost` TLS_GHOST_EX) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              tls_srv_view] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND_NIL]) THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation: the entries of the tables, the runs of the machine and the    *)
(* condition of the core on explicit lists.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_ENT_CONV =
  let cs = Compute.bool_compset() in
  Compute.add_thms
   ([ITLIST; APPEND; MAP; LENGTH; FST; SND; ALL; MEM; HD; TL; EL; LET_END_DEF;
     NOT_CONS_NIL;
     tls13_handshake_gcc13_O2; tls13_handshake_row_gcc13_O2;
     tls13_handshake_types_gcc13_O2; tls13_sm_entry_gcc13_O2;
     tls13_sm_types_gcc13_O2; tls13_sm_record_type_gcc13_O2;
     tls13_sm_message_type_gcc13_O2; tls13_sm_writer_gcc13_O2;
     tls13_sm_handler_offset_gcc13_O2;
     tls13_rfc_message_events_gcc13_O2; tls13_rfc_append_gcc13_O2;
     tls13_rfc_events_of_gcc13_O2; tls13_rfc_events_gcc13_O2;
     tls13_rfc_handshake_gcc13_O2; tls13_rfc_map_gcc13_O2;
     tls13_rfc_message_records_gcc13_O2; tls13_rfc_records_of_gcc13_O2;
     tls13_rfc_records_gcc13_O2; tls_server_retries; tls_server_flight1;
     tls_server_flight2_events; SUB_LIST] @ TLS_MSG_TYPES) cs;
  List.iter (fun t -> Compute.add_conv (t,2,NUM_RED_CONV) cs)
   [`(+):num->num->num`; `(-):num->num->num`; `( * ):num->num->num`;
    `(EXP):num->num->num`; `(DIV):num->num->num`; `(MOD):num->num->num`;
    `(<=):num->num->bool`; `(<):num->num->bool`; `(=):num->num->bool`];
  List.iter (fun t -> Compute.add_conv (t,1,NUM_RED_CONV) cs)
   [`SUC`; `ODD`; `EVEN`];
  Compute.add_conv (`(=):byte->byte->bool`,2,WORD_RED_CONV) cs;
  Compute.add_conv (`EL:num->A list->A`,2,EL_CONV) cs;
  Compute.add_conv (`SUB_LIST:num#num->A list->A list`,2,SUB_LIST_CONV) cs;
  Compute.add_conv (`REPLICATE:num->A->A list`,2,TLS13_TABLES_REPLICATE_CONV)
    cs;
  Compute.CBV_CONV cs THENC
  REWRITE_CONV[GSYM APPEND_ASSOC; APPEND; TLS_SERVER_EVENT_DISTINCT;
               TLS_SERVER_EVENT_INJECTIVE];;

let S2N_ENT_EX_EQ1 = prove
 (`!a:A. (?x. x = a) <=> T`, REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_ENT_EX_EQ2 = prove
 (`!a:A. (?x. a = x) <=> T`, REWRITE_TAC[] THEN MESON_TAC[]);;

(* PURE_REWRITE_CONV: the rewrites of the library turn F = x into ~x, which  *)
(* blocks the unwinding of the states S_SENT_EE x.                           *)

let s2n_ent_eval_rules =
  [s2n_ent_ok; s2n_ent_open; MEM; APPEND; S2N_ENT_EVENTS_NIL; TLS_HEVS_CONS;
   tls_server_record_handshake; TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM;
   TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE;
   TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE;
   TLS_SERVER_RECORD_EVENT_DISTINCT; TLS_SERVER_RECORD_EVENT_INJECTIVE;
   UNWIND_THM1; UNWIND_THM2; BETA_THM; FORALL_SIMP; EXISTS_SIMP;
   AND_CLAUSES; OR_CLAUSES; NOT_CLAUSES; IMP_CLAUSES;
   COND_CLAUSES; tls_server_finished; tls_server_flight2;
   GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM; EQ_REFL;
   NOT_CONS_NIL; CONS_11; S2N_ENT_EX_EQ1; S2N_ENT_EX_EQ2];;

let S2N_ENT_OK_CONV = PURE_REWRITE_CONV s2n_ent_eval_rules;;

(* ------------------------------------------------------------------------- *)
(* s2n_ent_rel_th t mn: |- s2n_rel_progress 2 t mn tr <=>                    *)
(*   tls_no_rccs (MAP tls_ev_event tr) = MAP SOME es   for the explicit es,  *)
(* the events of the first mn entries of the row of t without the client's   *)
(* change_cipher_spec records.                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_ent_rel_cache = Hashtbl.create 64;;

let s2n_ent_rel_th t mn =
  try Hashtbl.find s2n_ent_rel_cache (t,mn) with Not_found ->
  let tm = parse_term (Printf.sprintf
    "s2n_rel_progress 2 %d %d (tr:tls_ev list)" t mn) in
  let th1 = REWRITE_CONV[s2n_rel_progress; COND_CLAUSES; EQ_REFL] tm in
  let th2 = CONV_RULE(RAND_CONV(RAND_CONV S2N_ENT_CONV)) th1 in
  let th3 = CONV_RULE(RAND_CONV
      (REWRITE_CONV[tls_opt_all; S2N_ENT_NO_RCCS_SOME; FILTER;
                    TLS_SERVER_RECORD_EVENT_DISTINCT; COND_CLAUSES;
                    BETA_THM; EQ_REFL; option_INJ])) th2 in
  Hashtbl.add s2n_ent_rel_cache (t,mn) th3; th3;;

(* ------------------------------------------------------------------------- *)
(* The tactics: one position of the table (t, mn), the positions of a row.   *)
(* ------------------------------------------------------------------------- *)

let S2N_ENT_CASES10 = prove
 (`!mn. mn < 10 ==> mn = 0 \/ mn = 1 \/ mn = 2 \/ mn = 3 \/ mn = 4 \/ mn = 5 \/
                    mn = 6 \/ mn = 7 \/ mn = 8 \/ mn = 9`,
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[]);;

let S2N_ENT_CASES12 = prove
 (`!mn. mn < 12 ==> mn = 0 \/ mn = 1 \/ mn = 2 \/ mn = 3 \/ mn = 4 \/ mn = 5 \/
                    mn = 6 \/ mn = 7 \/ mn = 8 \/ mn = 9 \/ mn = 10 \/
                    mn = 11`,
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[]);;

(* the goal tls_srv_next_event tr r, with the equation of the events of tr   *)
(* and a trace among the assumptions                                         *)

let S2N_ENT_NEXT_TAC : tactic = fun (asl,w) ->
  let f,r = dest_comb w in
  let _,tr = dest_comb f in
  let mapev = mk_comb(mk_comb(`MAP:(tls_ev->(tls_server_record_event)option)
                                   ->tls_ev list
                                   ->((tls_server_record_event)option)list`,
                              `tls_ev_event`),tr) in
  let eqth = snd(find (fun (_,th) ->
    is_eq(concl th) &&
    (try lhs(concl th) = mk_comb(`tls_no_rccs`,mapev)
     with Failure _ -> false)) asl) in
  let es = rand(rand(concl eqth)) in
  let okth = EQT_ELIM(S2N_ENT_OK_CONV
    (mk_comb(mk_comb(`s2n_ent_ok`,es),r))) in
  let trth = snd(find (fun (_,th) ->
    try fst(dest_const(rator(rator(rator(rator(rator(concl th))))))) =
        "tls_srv_trace"
    with Failure _ -> false) asl) in
  ACCEPT_TAC (MATCH_MP S2N_ENT_NEXT (CONJ trth (CONJ eqth okth))) (asl,w);;

(* a goal !e. tls_ev_event e = SOME x ==> the relation at mn + 1 for the     *)
(* trace with e appended                                                     *)

let S2N_ENT_PS_TAC : tactic =
  GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[MAP_APPEND; MAP; S2N_ENT_NO_RCCS_APPEND;
                  S2N_ENT_NO_RCCS_SING; TLS_SERVER_RECORD_EVENT_DISTINCT;
                  COND_CLAUSES; APPEND; CONS_11];;

let S2N_ENT_GET_TRACE_TAC : tactic = fun (asl,w) ->
  let inv = snd(find (fun (_,th) ->
    try fst(dest_const(rator(rator(rator(concl th))))) = "tls_inv_abs"
    with Failure _ -> false) asl) in
  let fl = snd(find (fun (_,th) ->
    try lhs(concl th) = `tls_g_fl g` with Failure _ -> false) asl) in
  X_CHOOSE_THEN `st:tls_server_state` ASSUME_TAC
    (MATCH_MP S2N_ENT_TRACE_OF_INV (CONJ inv fl)) (asl,w);;

(* the handshake messages that the client writes (S2N_MP_ENTRY_EVENT)        *)

let S2N_ENT_RECV_REWS =
  [s2n_hsl_recv_ev; tls_msg_client_hello; tls_msg_end_of_early_data;
   tls_msg_certificate; tls_msg_certificate_verify; tls_msg_finished];;

let s2n_ent_recv_case t mn =
  CONV_TAC S2N_ENT_CONV THEN
  REWRITE_TAC[s2n_ent_rel_th t mn] THEN
  REWRITE_TAC S2N_ENT_RECV_REWS THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[] THEN
  TRY(DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `st:tls_server_state` STRIP_ASSUME_TAC o
        REWRITE_RULE[tls_in_wait]) THEN
      S2N_ENT_NEXT_TAC);;

(* the entries that the server writes (S2N_ENT_SEND)                         *)

let S2N_ENT_SEND_REWS = s2n_hsl_send_ev :: TLS_MSG_TYPES;;

let s2n_ent_send_case t mn =
  CONV_TAC S2N_ENT_CONV THEN
  REWRITE_TAC[s2n_ent_rel_th t mn; s2n_ent_rel_th t (mn + 1)] THEN
  REWRITE_TAC S2N_ENT_SEND_REWS THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  S2N_ENT_GET_TRACE_TAC THEN
  CONJ_TAC THENL [S2N_ENT_NEXT_TAC; S2N_ENT_PS_TAC];;

(* the change_cipher_spec record of the client (S2N_ENT_CCS_RECV)            *)

let s2n_ent_ccsrecv_case t mn =
  CONV_TAC S2N_ENT_CONV THEN
  REWRITE_TAC[s2n_ent_rel_th t mn] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `st:tls_server_state` STRIP_ASSUME_TAC o
    REWRITE_RULE[tls_in_wait]) THEN
  S2N_ENT_NEXT_TAC;;

(* skipping the entry of a change_cipher_spec record (S2N_ENT_SKIP)          *)

let s2n_ent_skip_case t mn =
  CONV_TAC S2N_ENT_CONV THEN
  TRY(REWRITE_TAC[s2n_ent_rel_th t mn; s2n_ent_rel_th t (mn + 1)]);;

(* the case split on mn < n for the row of t, with the tactic f t mn for     *)
(* each position (the goal has t replaced by the numeral)                    *)

let s2n_ent_all_cases t n f =
  let cases = if n = 10 then S2N_ENT_CASES10 else S2N_ENT_CASES12 in
  ASM_CASES_TAC (parse_term (Printf.sprintf "mn < %d" n)) THENL
   [FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o
                  MATCH_MP cases) THENL
      (map (fun mn -> f t mn) (0 -- (n-1)));
    CONV_TAC S2N_ENT_CONV THEN ASM_REWRITE_TAC[]];;

(* the two rows of the scope: a statement with the antecedent t = 35 \/ t =  *)
(* 51 and the position mn, whose cases the tactic f proves                   *)

let S2N_ENT_TYPES_TAC f =
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `t = 35` THENL
   [POP_ASSUM SUBST_ALL_TAC THEN s2n_ent_all_cases 35 10 f; ALL_TAC] THEN
  ASM_CASES_TAC `t = 51` THENL
   [POP_ASSUM SUBST_ALL_TAC THEN s2n_ent_all_cases 51 12 f; ALL_TAC] THEN
  ASM_REWRITE_TAC[];;
