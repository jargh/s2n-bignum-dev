(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The number of Finished messages of a trace and the state of the machine   *)
(* of RFC 8446, A.2 after it: a trace that leaves the server waiting for the *)
(* client (before its ClientHello, also after a HelloRetryRequest, or before *)
(* its Finished) has at most one Finished message, the server's. The         *)
(* drivers need it where handshake.io must still be allocated (s2n_int_hio   *)
(* has the disjunct with the freed blob for the traces with both Finished    *)
(* messages): TLS_SRV_READS_NFIN at the entry of the calls that read.        *)
(*                                                                           *)
(* tls_st_nfin st is the number of Finished messages (the server's and the   *)
(* client's) that a run of the machine from the start has seen when it is    *)
(* in the state st: 0 before the server's Finished, 1 from it to the         *)
(* client's, 2 in CONNECTED. TLS_ST_NFIN_RUN is the count along a run,       *)
(* TLS_NFIN_OF_EVENTS the correspondence between the messages of a trace     *)
(* (those whose first byte is the type of Finished: tls_nfin) and the        *)
(* Finished events of its run, TLS_SRV_TRACE_NFIN the two together.          *)
(* ========================================================================= *)

needs "common/tls13_server_iter.ml";;

let tls_nfin_ev = new_definition
 `tls_nfin_ev (es:tls_server_event list) =
    LENGTH (FILTER (\e. e = SendFinished \/ e = RecvFinished) es)`;;

let tls_st_nfin = define
 `tls_st_nfin S_START = 0 /\
  tls_st_nfin S_RECVD_CH = 0 /\
  tls_st_nfin S_SENT_SH = 0 /\
  (!e. tls_st_nfin (S_SENT_EE e) = 0) /\
  (!e. tls_st_nfin (S_SENT_CR e) = 0) /\
  (!e r. tls_st_nfin (S_SENT_CERT e r) = 0) /\
  (!e r. tls_st_nfin (S_SENT_CV e r) = 0) /\
  (!r. tls_st_nfin (S_WAIT_EOED r) = 1) /\
  tls_st_nfin S_WAIT_CERT = 1 /\
  tls_st_nfin S_WAIT_CV = 1 /\
  tls_st_nfin S_WAIT_FINISHED = 1 /\
  tls_st_nfin S_CONNECTED = 2`;;

let TLS_NFIN_EV_CONS = prove
 (`!e es. tls_nfin_ev (CONS e es) =
          tls_nfin_ev es +
          (if e = SendFinished \/ e = RecvFinished then 1 else 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_nfin_ev; FILTER] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH; ADD_CLAUSES; ADD1]);;

let TLS_NFIN_EV_APPEND = prove
 (`!es1 es2. tls_nfin_ev (APPEND es1 es2) =
             tls_nfin_ev es1 + tls_nfin_ev es2`,
  REWRITE_TAC[tls_nfin_ev; FILTER_APPEND; LENGTH_APPEND]);;

let TLS_NFIN_CONS = prove
 (`!m ms. tls_nfin (CONS m ms) =
          tls_nfin ms + (if ~(m = []) /\ HD m = tls_msg_finished
                         then 1 else 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_nfin; FILTER] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH; ADD_CLAUSES; ADD1]);;

(* ------------------------------------------------------------------------- *)
(* The count along a run of the machine.                                     *)
(* ------------------------------------------------------------------------- *)

let TLS_ST_NFIN_STEP = prove
 (`!s e s'. tls_server_step s e s'
            ==> tls_st_nfin s +
                (if e = SendFinished \/ e = RecvFinished then 1 else 0) =
                tls_st_nfin s'`,
  MATCH_MP_TAC tls_server_state_INDUCT THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_st_nfin; tls_server_finished; tls_server_flight2;
                  TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[tls_st_nfin; ARITH]);;

let TLS_ST_NFIN_RUN = prove
 (`!es s s'. tls_server_run s es s'
             ==> tls_st_nfin s + tls_nfin_ev es = tls_st_nfin s'`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; tls_nfin_ev; FILTER; LENGTH;
                ADD_CLAUSES] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `s:tls_server_state` THEN X_GEN_TAC `s2:tls_server_state` THEN
    REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_NFIN_EV_CONS] THEN
    DISCH_THEN(X_CHOOSE_THEN `s1:tls_server_state` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s1:tls_server_state`;
                                  `s2:tls_server_state`]) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TLS_ST_NFIN_STEP) THEN ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The events of the messages: a message that the server accepts as an event *)
(* is a Finished message exactly when its event is a Finished event.         *)
(* ------------------------------------------------------------------------- *)

let TLS_MSG_FIN_DISTINCT = prove
 (`~(tls_msg_finished = tls_msg_client_hello) /\
   ~(tls_msg_client_hello = tls_msg_finished) /\
   ~(tls_msg_finished = tls_msg_end_of_early_data) /\
   ~(tls_msg_end_of_early_data = tls_msg_finished) /\
   ~(tls_msg_finished = tls_msg_certificate) /\
   ~(tls_msg_certificate = tls_msg_finished) /\
   ~(tls_msg_finished = tls_msg_certificate_verify) /\
   ~(tls_msg_certificate_verify = tls_msg_finished) /\
   ~(tls_msg_finished = tls_msg_server_hello) /\
   ~(tls_msg_server_hello = tls_msg_finished) /\
   ~(tls_msg_finished = tls_msg_encrypted_extensions) /\
   ~(tls_msg_encrypted_extensions = tls_msg_finished) /\
   ~(tls_msg_finished = tls_msg_certificate_request) /\
   ~(tls_msg_certificate_request = tls_msg_finished)`,
  REWRITE_TAC[tls_msg_finished; tls_msg_client_hello;
              tls_msg_end_of_early_data; tls_msg_certificate;
              tls_msg_certificate_verify; tls_msg_server_hello;
              tls_msg_encrypted_extensions; tls_msg_certificate_request] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let TLS_CERT_EVENT_SHAPE = prove
 (`!x e. tls_server_certificate_event x = SOME e
         ==> ?c. e = RecvCertificate c`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:(byte list#(byte list#tls_exts)list)option`
                         (cases "option")) THEN
  REWRITE_TAC[tls_server_certificate_event; option_DISTINCT] THEN
  MP_TAC(ISPEC `a:byte list#(byte list#tls_exts)list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:byte list`
    (X_CHOOSE_THEN `cs:(byte list#tls_exts)list` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[tls_server_certificate_event; option_INJ] THEN
  X_GEN_TAC `e:tls_server_event` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `cs = ([]:(byte list#tls_exts)list)` THEN REFL_TAC);;

let TLS_EE_EVENT_SHAPE = prove
 (`!x e. tls_server_ee_event x = SOME e
         ==> ?b. e = SendEncryptedExtensions b`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:tls_exts option` (cases "option")) THEN
  REWRITE_TAC[tls_server_ee_event; option_DISTINCT; option_INJ] THEN
  X_GEN_TAC `e:tls_server_event` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `MEM tls_ext_early_data (MAP FST (a:tls_exts))` THEN REFL_TAC);;

let TLS_HELLO_EVENT_SHAPE = prove
 (`!x e. tls_server_hello_event x = SOME e
         ==> e = SendHelloRetryRequest \/ e = SendServerHello`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:tls_server_hello option`
                                      (cases "option")) THEN
  REWRITE_TAC[tls_server_hello_event; option_DISTINCT] THEN
  STRUCT_CASES_TAC(SPEC `a:tls_server_hello` (cases "tls_server_hello")) THEN
  REWRITE_TAC[tls_server_hello_event; option_INJ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_INJ] THEN MESON_TAC[]);;

let TLS_EVENT_OF_FIN = prove
 (`!r m e. tls_server_event_of r m = SOME e
           ==> ((~(m = []) /\ HD m = tls_msg_finished) <=>
                (e = SendFinished \/ e = RecvFinished))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_EVENT_OF_CMSG) THEN
  REWRITE_TAC[tls_cmsg] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `b:byte list`
    (fun th -> ASSUME_TAC th THEN
       MP_TAC(REWRITE_RULE[MATCH_MP TLS_DECODE_DECODES
                             TLS_DECODES_GET_HANDSHAKE] th)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST_ALL_TAC) THEN
  UNDISCH_TAC `tls_server_event_of r (tls_handshake (t:byte,b:byte list)) =
               SOME e` THEN
  REWRITE_TAC[tls_server_event_of] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[tls_server_handshake_event] THEN
  REWRITE_TAC[tls_handshake; NOT_CONS_NIL; HD] THEN
  BOOL_CASES_TAC `r:bool` THEN REWRITE_TAC[] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[TLS_MSG_FIN_DISTINCT; option_INJ; option_DISTINCT;
                  TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
  TRY(DISCH_THEN(MP_TAC o MATCH_MP TLS_CERT_EVENT_SHAPE)) THEN
  TRY(DISCH_THEN(MP_TAC o MATCH_MP TLS_EE_EVENT_SHAPE)) THEN
  TRY(DISCH_THEN(MP_TAC o MATCH_MP TLS_HELLO_EVENT_SHAPE)) THEN
  ASM_REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE;
                  TLS_MSG_FIN_DISTINCT] THEN
  MESON_TAC[TLS_SERVER_EVENT_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The messages of a trace and the events of its run.                        *)
(* ------------------------------------------------------------------------- *)

let TLS_NFIN_OF_EVENTS = prove
 (`!tr rs. MAP tls_ev_event tr = MAP SOME rs
           ==> tls_nfin (tls_ev_msgs tr) =
               tls_nfin_ev (tls_server_handshake_events rs)`,
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; tls_ev_msgs; tls_server_handshake_events;
                ITLIST; tls_nfin; tls_nfin_ev; FILTER; LENGTH];
    GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t':tls_server_record_event list`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (X_CHOOSE_THEN `r:bool` (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC))
      (X_CHOOSE_THEN `r:bool` SUBST_ALL_TAC)) THENL
     [UNDISCH_TAC `tls_ev_event (EvMsg r m) = SOME h'` THEN
      REWRITE_TAC[tls_ev_event] THEN DISCH_TAC THEN
      MP_TAC(MATCH_MP TLS_OPT_MAP_SOME (ASSUME
        `tls_opt_map HandshakeEvent (tls_server_event_of r m) = SOME h'`)) THEN
      DISCH_THEN(X_CHOOSE_THEN `e:tls_server_event` ASSUME_TAC) THEN
      UNDISCH_TAC `tls_opt_map HandshakeEvent (tls_server_event_of r m) =
                   SOME h'` THEN
      ASM_REWRITE_TAC[tls_opt_map; option_INJ] THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      MP_TAC(MATCH_MP TLS_EVENT_OF_FIN (ASSUME
        `tls_server_event_of r (m:byte list) =
         SOME (e:tls_server_event)`)) THEN
      REWRITE_TAC[tls_ev_msgs; TLS_NFIN_CONS; TLS_HEVS_CONS;
                  tls_server_record_handshake; APPEND; TLS_NFIN_EV_CONS] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `tls_ev_event (EvCcs r) = SOME h'` THEN
      BOOL_CASES_TAC `r:bool` THEN
      REWRITE_TAC[tls_ev_event; option_INJ] THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS; tls_server_record_handshake;
                  APPEND] THEN
      ASM_REWRITE_TAC[]]]);;

let TLS_SRV_TRACE_NFIN = prove
 (`!P cfg ss tr st. tls_srv_trace P cfg ss tr st
                    ==> tls_nfin (tls_ev_msgs tr) = tls_st_nfin st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs:tls_server_record_event list`]
                TLS_NFIN_OF_EVENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`tls_server_handshake_events rs`; `S_START`;
                `st:tls_server_state`] TLS_ST_NFIN_RUN) THEN
  ASM_REWRITE_TAC[tls_st_nfin; ADD_CLAUSES]);;

let TLS_ST_NFIN_2 = prove
 (`!st. tls_st_nfin st = 2 <=> st = S_CONNECTED`,
  MATCH_MP_TAC tls_server_state_INDUCT THEN
  REWRITE_TAC[tls_st_nfin; TLS_SERVER_STATE_DISTINCT] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let TLS_SRV_TRACE_NFIN_CONNECTED = prove
 (`!P cfg ss tr st. tls_srv_trace P cfg ss tr st
        ==> (tls_nfin (tls_ev_msgs tr) = 2 <=> st = S_CONNECTED)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP TLS_SRV_TRACE_NFIN) THEN
  REWRITE_TAC[TLS_ST_NFIN_2]);;

(* ------------------------------------------------------------------------- *)
(* For the drivers: while the server waits for the client (tls_srv_reads)    *)
(* the trace has not both Finished messages, and a trace that is complete    *)
(* has both.                                                                 *)
(* ------------------------------------------------------------------------- *)

let TLS_IN_WAIT_NFIN = prove
 (`!P cfg g. tls_in_wait P cfg g
             ==> ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_in_wait; tls_srv_waits] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_SRV_TRACE_NFIN_CONNECTED) THEN
  ASM_REWRITE_TAC[TLS_SERVER_STATE_DISTINCT]);;

let TLS_SRV_READS_NFIN = prove
 (`!P cfg g. tls_srv_reads P cfg g
             ==> ~(tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_reads] THEN
  MESON_TAC[TLS_IN_WAIT_NFIN]);;

let TLS_IN_DONE_NFIN = prove
 (`!P cfg g. tls_in_done P cfg g
             ==> tls_nfin (tls_ev_msgs (tls_g_tr g)) = 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_in_done] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TLS_SRV_TRACE_NFIN_CONNECTED) THEN
  REWRITE_TAC[]);;
