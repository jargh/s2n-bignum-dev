(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The handshake of a TLS 1.3 server as the state machine of RFC 8446,       *)
(* Appendix A.2: the messages that it receives and sends, in the orders that *)
(* the diagram there allows, ending in the state CONNECTED.                  *)
(*                                                                           *)
(* The events are the receipt and the sending of the handshake messages, and *)
(* the receipt of early data. Two of them say a little about the message:    *)
(* whether the EncryptedExtensions accepts early data (with the early_data   *)
(* extension, RFC 8446, 4.2.10), which decides the branch to WAIT_EOED, and  *)
(* whether a Certificate received has an empty certificate_list, which       *)
(* decides the branch from WAIT_CERT. The function tls_server_event_of below *)
(* gives the event of a message from its bytes, with the decoders of         *)
(* common/tls13.ml.                                                          *)
(*                                                                           *)
(* The states are those of the diagram, except that NEGOTIATED and          *)
(* WAIT_FLIGHT2 are left as soon as they are reached, without an event       *)
(* ("Select parameters" is internal to the server, and the branch from       *)
(* WAIT_FLIGHT2 depends on whether a CertificateRequest was sent), and that  *)
(* the sending of the server's first flight, one arc of the diagram, goes    *)
(* through the states S_SENT_SH ... S_SENT_CV after each message. The states *)
(* after the ServerHello record whether early data was accepted (e) and      *)
(* whether a CertificateRequest was sent (r).                                *)
(*                                                                           *)
(* Not covered here: the changes of keys (K_send, K_recv), which belong to   *)
(* the record layer; the change_cipher_spec records of the middlebox         *)
(* compatibility mode (Appendix D.4, and section 5 for their receipt), which *)
(* are not handshake messages; the messages after CONNECTED (4.6); and the   *)
(* requirements of the text on the choices that the diagram leaves open,    *)
(* such as that a server authenticating with a PSK sends no                  *)
(* CertificateRequest (4.3.2) and that a server using a certificate sends    *)
(* Certificate and CertificateVerify (4.4).                                  *)
(* ========================================================================= *)

needs "common/tls13.ml";;

(* ------------------------------------------------------------------------- *)
(* Events and states.                                                        *)
(* ------------------------------------------------------------------------- *)

let tls_server_event_INDUCT,tls_server_event_RECURSION = define_type
 "tls_server_event =
    RecvClientHello
  | SendHelloRetryRequest
  | SendServerHello
  | SendEncryptedExtensions bool
  | SendCertificateRequest
  | SendCertificate
  | SendCertificateVerify
  | SendFinished
  | RecvEarlyData
  | RecvEndOfEarlyData
  | RecvCertificate bool
  | RecvCertificateVerify
  | RecvFinished";;

let tls_server_state_INDUCT,tls_server_state_RECURSION = define_type
 "tls_server_state =
    S_START
  | S_RECVD_CH
  | S_SENT_SH
  | S_SENT_EE bool
  | S_SENT_CR bool
  | S_SENT_CERT bool bool
  | S_SENT_CV bool bool
  | S_WAIT_EOED bool
  | S_WAIT_CERT
  | S_WAIT_CV
  | S_WAIT_FINISHED
  | S_CONNECTED";;

let TLS_SERVER_EVENT_DISTINCT = distinctness "tls_server_event";;

let TLS_SERVER_EVENT_INJECTIVE = injectivity "tls_server_event";;

let TLS_SERVER_STATE_DISTINCT = distinctness "tls_server_state";;

let TLS_SERVER_STATE_INJECTIVE = injectivity "tls_server_state";;

(* ------------------------------------------------------------------------- *)
(* The transitions, one for each arc of the diagram (and for each message of *)
(* the arc from NEGOTIATED). The state reached through WAIT_FLIGHT2 with r   *)
(* is tls_server_flight2 r, and the state after the server's Finished is     *)
(* WAIT_EOED if early data was accepted and WAIT_FLIGHT2 otherwise.          *)
(* ------------------------------------------------------------------------- *)

let tls_server_flight2 = new_definition
 `tls_server_flight2 r = if r then S_WAIT_CERT else S_WAIT_FINISHED`;;

let tls_server_finished = new_definition
 `tls_server_finished e r =
    if e then S_WAIT_EOED r else tls_server_flight2 r`;;

let tls_server_step_RULES,tls_server_step_INDUCT,tls_server_step_CASES =
 new_inductive_definition
 `tls_server_step S_START RecvClientHello S_RECVD_CH /\
  tls_server_step S_RECVD_CH SendHelloRetryRequest S_START /\
  tls_server_step S_RECVD_CH SendServerHello S_SENT_SH /\
  (!e. tls_server_step S_SENT_SH (SendEncryptedExtensions e) (S_SENT_EE e)) /\
  (!e. tls_server_step (S_SENT_EE e) SendCertificateRequest (S_SENT_CR e)) /\
  (!e. tls_server_step (S_SENT_EE e) SendCertificate (S_SENT_CERT e F)) /\
  (!e. tls_server_step (S_SENT_CR e) SendCertificate (S_SENT_CERT e T)) /\
  (!e r. tls_server_step (S_SENT_CERT e r) SendCertificateVerify
                         (S_SENT_CV e r)) /\
  (!e. tls_server_step (S_SENT_EE e) SendFinished (tls_server_finished e F)) /\
  (!e. tls_server_step (S_SENT_CR e) SendFinished (tls_server_finished e T)) /\
  (!e r. tls_server_step (S_SENT_CV e r) SendFinished
                         (tls_server_finished e r)) /\
  (!r. tls_server_step (S_WAIT_EOED r) RecvEarlyData (S_WAIT_EOED r)) /\
  (!r. tls_server_step (S_WAIT_EOED r) RecvEndOfEarlyData
                       (tls_server_flight2 r)) /\
  tls_server_step S_WAIT_CERT (RecvCertificate T) S_WAIT_FINISHED /\
  tls_server_step S_WAIT_CERT (RecvCertificate F) S_WAIT_CV /\
  tls_server_step S_WAIT_CV RecvCertificateVerify S_WAIT_FINISHED /\
  tls_server_step S_WAIT_FINISHED RecvFinished S_CONNECTED`;;

(* ------------------------------------------------------------------------- *)
(* Runs: tls_server_run s es s' if the events es lead from s to s'. A        *)
(* server's handshake is a run from START to CONNECTED.                      *)
(* ------------------------------------------------------------------------- *)

let tls_server_run_RULES,tls_server_run_INDUCT,tls_server_run_CASES =
 new_inductive_definition
 `(!s. tls_server_run s [] s) /\
  (!s e es s' s''. tls_server_step s e s' /\ tls_server_run s' es s''
                   ==> tls_server_run s (CONS e es) s'')`;;

let tls_server_handshake = new_definition
 `tls_server_handshake es <=> tls_server_run S_START es S_CONNECTED`;;

(* ------------------------------------------------------------------------- *)
(* The transitions from each state, and determinism: an event leads to at    *)
(* most one state.                                                           *)
(* ------------------------------------------------------------------------- *)

let TLS_SERVER_STEP_FROM = prove
 (`(!e s'. tls_server_step S_START e s' <=>
           e = RecvClientHello /\ s' = S_RECVD_CH) /\
   (!e s'. tls_server_step S_RECVD_CH e s' <=>
           e = SendHelloRetryRequest /\ s' = S_START \/
           e = SendServerHello /\ s' = S_SENT_SH) /\
   (!e s'. tls_server_step S_SENT_SH e s' <=>
           ?x. e = SendEncryptedExtensions x /\ s' = S_SENT_EE x) /\
   (!x e s'. tls_server_step (S_SENT_EE x) e s' <=>
             e = SendCertificateRequest /\ s' = S_SENT_CR x \/
             e = SendCertificate /\ s' = S_SENT_CERT x F \/
             e = SendFinished /\ s' = tls_server_finished x F) /\
   (!x e s'. tls_server_step (S_SENT_CR x) e s' <=>
             e = SendCertificate /\ s' = S_SENT_CERT x T \/
             e = SendFinished /\ s' = tls_server_finished x T) /\
   (!x y e s'. tls_server_step (S_SENT_CERT x y) e s' <=>
               e = SendCertificateVerify /\ s' = S_SENT_CV x y) /\
   (!x y e s'. tls_server_step (S_SENT_CV x y) e s' <=>
               e = SendFinished /\ s' = tls_server_finished x y) /\
   (!y e s'. tls_server_step (S_WAIT_EOED y) e s' <=>
             e = RecvEarlyData /\ s' = S_WAIT_EOED y \/
             e = RecvEndOfEarlyData /\ s' = tls_server_flight2 y) /\
   (!e s'. tls_server_step S_WAIT_CERT e s' <=>
           e = RecvCertificate T /\ s' = S_WAIT_FINISHED \/
           e = RecvCertificate F /\ s' = S_WAIT_CV) /\
   (!e s'. tls_server_step S_WAIT_CV e s' <=>
           e = RecvCertificateVerify /\ s' = S_WAIT_FINISHED) /\
   (!e s'. tls_server_step S_WAIT_FINISHED e s' <=>
           e = RecvFinished /\ s' = S_CONNECTED) /\
   (!e s'. ~tls_server_step S_CONNECTED e s')`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[tls_server_step_CASES] THEN
  REWRITE_TAC[TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE] THEN
  MESON_TAC[]);;

let TLS_SERVER_STEP_DETERMINISTIC = prove
 (`!s e s1 s2. tls_server_step s e s1 /\ tls_server_step s e s2 ==> s1 = s2`,
  MATCH_MP_TAC tls_server_state_INDUCT THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM] THEN
  REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TLS_SERVER_EVENT_DISTINCT;
    TLS_SERVER_EVENT_INJECTIVE]) THEN
  ASM_MESON_TAC[TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE]);;

let TLS_SERVER_RUN_CLAUSES = prove
 (`(!s s'. tls_server_run s [] s' <=> s' = s) /\
   (!s e es s''. tls_server_run s (CONS e es) s'' <=>
                 ?s'. tls_server_step s e s' /\ tls_server_run s' es s'')`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [tls_server_run_CASES] THEN
  REWRITE_TAC[NOT_CONS_NIL; CONS_11] THEN MESON_TAC[]);;

let TLS_SERVER_RUN_CONS = prove
 (`!s e es s''. tls_server_run s (CONS e es) s'' <=>
                ?s'. tls_server_step s e s' /\ tls_server_run s' es s''`,
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES]);;

let TLS_SERVER_RUN_DETERMINISTIC = prove
 (`!es s s1 s2. tls_server_run s es s1 /\ tls_server_run s es s2 ==> s1 = s2`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[TLS_SERVER_RUN_CLAUSES] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `u1:tls_server_state` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `u2:tls_server_state` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `u1:tls_server_state = u2` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[TLS_SERVER_STEP_DETERMINISTIC];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `u2:tls_server_state` THEN ASM_REWRITE_TAC[]]);;

let TLS_SERVER_RUN_APPEND = prove
 (`!es1 es2 s s''.
        tls_server_run s (APPEND es1 es2) s'' <=>
        ?s'. tls_server_run s es1 s' /\ tls_server_run s' es2 s''`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; TLS_SERVER_RUN_CLAUSES; UNWIND_THM2] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The handshakes are the sequences of events of the following form (the    *)
(* language of the machine), TLS_SERVER_HANDSHAKE below: n rounds of a       *)
(* ClientHello and a HelloRetryRequest; a ClientHello; the server's flight,  *)
(* in which the EncryptedExtensions accepts early data if e, a               *)
(* CertificateRequest is sent if r, and a Certificate and a                  *)
(* CertificateVerify if a; then, if e, m early data and the EndOfEarlyData;  *)
(* if r, an empty Certificate or (if c) a Certificate and a                  *)
(* CertificateVerify; and the client's Finished.                             *)
(* ------------------------------------------------------------------------- *)

let tls_server_retries = new_definition
 `tls_server_retries n =
    ITLIST APPEND (REPLICATE n [RecvClientHello; SendHelloRetryRequest]) []`;;

let tls_server_flight1 = new_definition
 `tls_server_flight1 e r a =
    ITLIST APPEND
     [[SendServerHello; SendEncryptedExtensions e];
      (if r then [SendCertificateRequest] else []);
      (if a then [SendCertificate; SendCertificateVerify] else []);
      [SendFinished]] []`;;

let tls_server_flight2_events = new_definition
 `tls_server_flight2_events e m r c =
    ITLIST APPEND
     [(if e then APPEND (REPLICATE m RecvEarlyData) [RecvEndOfEarlyData]
       else []);
      (if r then (if c then [RecvCertificate F; RecvCertificateVerify]
                  else [RecvCertificate T])
       else []);
      [RecvFinished]] []`;;

let TLS_SERVER_RETRIES = prove
 (`(tls_server_retries 0 = []) /\
   (!n. tls_server_retries (SUC n) =
        CONS RecvClientHello
         (CONS SendHelloRetryRequest (tls_server_retries n)))`,
  REWRITE_TAC[tls_server_retries; REPLICATE; ITLIST; APPEND]);;

let TLS_SERVER_FLIGHTS = prove
 (`!e r a m c x.
     APPEND (tls_server_flight1 e r a) x =
     CONS SendServerHello
      (CONS (SendEncryptedExtensions e)
       (APPEND (if r then [SendCertificateRequest] else [])
        (APPEND (if a then [SendCertificate; SendCertificateVerify] else [])
         (CONS SendFinished x))))`,
  REWRITE_TAC[tls_server_flight1; ITLIST; APPEND_NIL; GSYM APPEND_ASSOC;
              APPEND]);;

let TLS_SERVER_FLIGHT2_EVENTS = prove
 (`(!m r c. tls_server_flight2_events F m r c =
            tls_server_flight2_events F 0 r c) /\
   (!r c. tls_server_flight2_events T 0 r c =
          CONS RecvEndOfEarlyData (tls_server_flight2_events F 0 r c)) /\
   (!m r c. tls_server_flight2_events T (SUC m) r c =
            CONS RecvEarlyData (tls_server_flight2_events T m r c))`,
  REWRITE_TAC[tls_server_flight2_events; ITLIST; REPLICATE; APPEND;
              APPEND_NIL]);;

(* The runs to CONNECTED from each state, from the end of the diagram back. *)

let TLS_SERVER_CASES_TAC ths =
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `es:tls_server_event list` list_CASES) THEN
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM;
              TLS_SERVER_STATE_DISTINCT; NOT_CONS_NIL; CONS_11] THEN
  REWRITE_TAC[RIGHT_OR_DISTRIB; LEFT_OR_DISTRIB; EXISTS_OR_THM;
              GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
              UNWIND_THM2] THEN
  REWRITE_TAC ths;;

let TLS_SERVER_LIST_TAC =
  REWRITE_TAC[EXISTS_BOOL_THM; COND_CLAUSES; APPEND; CONS_11; NOT_CONS_NIL;
              RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM; EXISTS_OR_THM;
              GSYM CONJ_ASSOC; TLS_SERVER_EVENT_DISTINCT;
              TLS_SERVER_EVENT_INJECTIVE] THEN
  CONV_TAC TAUT;;

let TLS_SERVER_EXISTS_NUM = prove
 (`!P. (?m. P m) <=> P 0 \/ ?m. P(SUC m)`,
  MESON_TAC[num_CASES]);;

let TLS_SERVER_RUN_CONNECTED = prove
 (`!es s. tls_server_run S_CONNECTED es s <=> es = [] /\ s = S_CONNECTED`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM; NOT_CONS_NIL] THEN
  MESON_TAC[]);;

let TLS_SERVER_RUN_WAIT_FINISHED = prove
 (`!es. tls_server_run S_WAIT_FINISHED es S_CONNECTED <=>
        es = [RecvFinished]`,
  TLS_SERVER_CASES_TAC[TLS_SERVER_RUN_CONNECTED]);;

let TLS_SERVER_RUN_WAIT_CV = prove
 (`!es. tls_server_run S_WAIT_CV es S_CONNECTED <=>
        es = [RecvCertificateVerify; RecvFinished]`,
  TLS_SERVER_CASES_TAC[TLS_SERVER_RUN_WAIT_FINISHED]);;

let TLS_SERVER_RUN_WAIT_CERT = prove
 (`!es. tls_server_run S_WAIT_CERT es S_CONNECTED <=>
        es = [RecvCertificate T; RecvFinished] \/
        es = [RecvCertificate F; RecvCertificateVerify; RecvFinished]`,
  TLS_SERVER_CASES_TAC[TLS_SERVER_RUN_WAIT_FINISHED; TLS_SERVER_RUN_WAIT_CV]);;

let TLS_SERVER_RUN_FLIGHT2 = prove
 (`!r es. tls_server_run (tls_server_flight2 r) es S_CONNECTED <=>
          ?c. es = tls_server_flight2_events F 0 r c`,
  GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[tls_server_flight2; tls_server_flight2_events] THEN
  BOOL_CASES_TAC `r:bool` THEN
  REWRITE_TAC[TLS_SERVER_RUN_WAIT_CERT; TLS_SERVER_RUN_WAIT_FINISHED;
              ITLIST; APPEND; APPEND_NIL; EXISTS_BOOL_THM] THEN
  CONV_TAC TAUT);;

let TLS_SERVER_RUN_WAIT_EOED = prove
 (`!r es. tls_server_run (S_WAIT_EOED r) es S_CONNECTED <=>
          ?m c. es = tls_server_flight2_events T m r c`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STATE_DISTINCT] THEN
    REWRITE_TAC[tls_server_flight2_events; ITLIST; APPEND_NIL] THEN
    REWRITE_TAC[NOT_EXISTS_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o AP_TERM `LENGTH:tls_server_event list->num`) THEN
    REWRITE_TAC[LENGTH; LENGTH_APPEND] THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM] THEN
  REWRITE_TAC[RIGHT_OR_DISTRIB; LEFT_OR_DISTRIB; EXISTS_OR_THM;
              GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
              UNWIND_THM2] THEN
  ASM_REWRITE_TAC[TLS_SERVER_RUN_FLIGHT2] THEN
  GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [TLS_SERVER_EXISTS_NUM] THEN
  REWRITE_TAC[CONJUNCT2 TLS_SERVER_FLIGHT2_EVENTS; CONS_11; EXISTS_OR_THM;
              RIGHT_EXISTS_AND_THM; LEFT_EXISTS_AND_THM] THEN
  CONV_TAC TAUT);;

let TLS_SERVER_RUN_FINISHED = prove
 (`!e r es. tls_server_run (tls_server_finished e r) es S_CONNECTED <=>
            ?m c. es = tls_server_flight2_events e m r c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_server_finished] THEN
  BOOL_CASES_TAC `e:bool` THEN
  REWRITE_TAC[TLS_SERVER_RUN_WAIT_EOED; TLS_SERVER_RUN_FLIGHT2] THEN
  ONCE_REWRITE_TAC[CONJUNCT1 TLS_SERVER_FLIGHT2_EVENTS] THEN
  REWRITE_TAC[EXISTS_SIMP]);;

let TLS_SERVER_RUN_SENT_CV = prove
 (`!e r es. tls_server_run (S_SENT_CV e r) es S_CONNECTED <=>
            ?m c. es = CONS SendFinished (tls_server_flight2_events e m r c)`,
  GEN_TAC THEN GEN_TAC THEN
  TLS_SERVER_CASES_TAC[TLS_SERVER_RUN_FINISHED] THEN
  REWRITE_TAC[NOT_EXISTS_THM; NOT_CONS_NIL]);;

let TLS_SERVER_RUN_SENT_CERT = prove
 (`!e r es. tls_server_run (S_SENT_CERT e r) es S_CONNECTED <=>
            ?m c. es = CONS SendCertificateVerify
                        (CONS SendFinished
                          (tls_server_flight2_events e m r c))`,
  GEN_TAC THEN GEN_TAC THEN
  TLS_SERVER_CASES_TAC[TLS_SERVER_RUN_SENT_CV] THEN
  REWRITE_TAC[NOT_EXISTS_THM; NOT_CONS_NIL; CONS_11; RIGHT_EXISTS_AND_THM;
              LEFT_EXISTS_AND_THM]);;

let TLS_SERVER_RUN_SENT_CR = prove
 (`!e es. tls_server_run (S_SENT_CR e) es S_CONNECTED <=>
          ?a m c.
            es = APPEND (if a then [SendCertificate; SendCertificateVerify]
                         else [])
                        (CONS SendFinished
                          (tls_server_flight2_events e m T c))`,
  GEN_TAC THEN
  TLS_SERVER_CASES_TAC[TLS_SERVER_RUN_SENT_CERT; TLS_SERVER_RUN_FINISHED] THEN
  TLS_SERVER_LIST_TAC);;

let TLS_SERVER_RUN_SENT_EE = prove
 (`!e es. tls_server_run (S_SENT_EE e) es S_CONNECTED <=>
          ?r a m c.
            es = APPEND (if r then [SendCertificateRequest] else [])
                  (APPEND (if a then [SendCertificate; SendCertificateVerify]
                           else [])
                   (CONS SendFinished (tls_server_flight2_events e m r c)))`,
  GEN_TAC THEN
  TLS_SERVER_CASES_TAC[TLS_SERVER_RUN_SENT_CR; TLS_SERVER_RUN_SENT_CERT;
                       TLS_SERVER_RUN_FINISHED] THEN
  TLS_SERVER_LIST_TAC);;

let TLS_SERVER_RUN_SENT_SH = prove
 (`!es. tls_server_run S_SENT_SH es S_CONNECTED <=>
        ?e r a m c.
          es = CONS (SendEncryptedExtensions e)
                (APPEND (if r then [SendCertificateRequest] else [])
                 (APPEND (if a then [SendCertificate; SendCertificateVerify]
                          else [])
                  (CONS SendFinished (tls_server_flight2_events e m r c))))`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `es:tls_server_event list` list_CASES) THEN
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM;
              TLS_SERVER_STATE_DISTINCT; NOT_CONS_NIL; CONS_11] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; GSYM CONJ_ASSOC] THEN
  GEN_REWRITE_TAC LAND_CONV [SWAP_EXISTS_THM] THEN
  REWRITE_TAC[RIGHT_EXISTS_AND_THM; UNWIND_THM2; TLS_SERVER_RUN_SENT_EE]);;

let TLS_SERVER_RUN_RECVD_CH = prove
 (`!es. tls_server_run S_RECVD_CH es S_CONNECTED <=>
        (?es'. es = CONS SendHelloRetryRequest es' /\
               tls_server_run S_START es' S_CONNECTED) \/
        (?e r a m c.
          es = CONS SendServerHello
               (CONS (SendEncryptedExtensions e)
                (APPEND (if r then [SendCertificateRequest] else [])
                 (APPEND (if a then [SendCertificate; SendCertificateVerify]
                          else [])
                  (CONS SendFinished (tls_server_flight2_events e m r c))))))`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `es:tls_server_event list` list_CASES) THEN
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM;
              TLS_SERVER_STATE_DISTINCT; NOT_CONS_NIL; CONS_11] THEN
  REWRITE_TAC[RIGHT_OR_DISTRIB; LEFT_OR_DISTRIB; EXISTS_OR_THM;
              GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
              UNWIND_THM2; TLS_SERVER_RUN_SENT_SH]);;

let TLS_SERVER_RUN_START_CONS = prove
 (`!e es. tls_server_run S_START (CONS e es) S_CONNECTED <=>
          e = RecvClientHello /\ tls_server_run S_RECVD_CH es S_CONNECTED`,
  REWRITE_TAC[TLS_SERVER_RUN_CONS; TLS_SERVER_STEP_FROM] THEN
  REWRITE_TAC[GSYM CONJ_ASSOC; RIGHT_EXISTS_AND_THM; UNWIND_THM2]);;

let TLS_SERVER_RUN_START_NIL = prove
 (`~tls_server_run S_START [] S_CONNECTED`,
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STATE_DISTINCT]);;

let TLS_SERVER_HANDSHAKE = prove
 (`!es. tls_server_handshake es <=>
        ?n e r a m c.
          es = ITLIST APPEND
                [tls_server_retries n; [RecvClientHello];
                 tls_server_flight1 e r a;
                 tls_server_flight2_events e m r c] []`,
  REWRITE_TAC[tls_server_handshake; ITLIST; APPEND_NIL; APPEND;
              TLS_SERVER_FLIGHTS] THEN
  GEN_TAC THEN EQ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
    SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[TLS_SERVER_RETRIES; APPEND; TLS_SERVER_RUN_START_CONS] THEN
    REWRITE_TAC[TLS_SERVER_RUN_RECVD_CH; CONS_11;
                TLS_SERVER_EVENT_DISTINCT] THENL
     [MAP_EVERY EXISTS_TAC [`e:bool`; `r:bool`; `a:bool`;
                            `m:num`; `c:bool`] THEN
      REWRITE_TAC[];
      ASM_REWRITE_TAC[UNWIND_THM1]]] THEN
  WF_INDUCT_TAC `LENGTH(es:tls_server_event list)` THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)
   (ISPEC `es:tls_server_event list` list_CASES) THEN
  REWRITE_TAC[TLS_SERVER_RUN_START_NIL; TLS_SERVER_RUN_START_CONS] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[TLS_SERVER_RUN_RECVD_CH]) THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `es':tls_server_event list`) THEN
    ASM_REWRITE_TAC[LENGTH] THEN ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
    DISCH_THEN SUBST1_TAC THEN
    MAP_EVERY EXISTS_TAC [`SUC n`; `e:bool`; `r:bool`; `a:bool`;
                          `m:num`; `c:bool`] THEN
    REWRITE_TAC[TLS_SERVER_RETRIES; APPEND];
    MAP_EVERY EXISTS_TAC [`0`; `e:bool`; `r:bool`; `a:bool`;
                          `m:num`; `c:bool`] THEN
    ASM_REWRITE_TAC[TLS_SERVER_RETRIES; APPEND]]);;

(* ------------------------------------------------------------------------- *)
(* The event of a handshake message, received (recv) or sent by the server, *)
(* from its bytes: by its type, and for a ServerHello its random (that of a  *)
(* HelloRetryRequest or not), for an EncryptedExtensions whether it has the *)
(* early_data extension, and for a Certificate received whether its          *)
(* certificate_list is empty. NONE for a message that does not decode, or   *)
(* that the server does not receive (or send) in the handshake.              *)
(* ------------------------------------------------------------------------- *)

let tls_server_hello_event = define
 `tls_server_hello_event NONE = NONE /\
  tls_server_hello_event (SOME (ServerHello v r s c m e)) =
    SOME (if r = tls_hello_retry_request_random then SendHelloRetryRequest
          else SendServerHello)`;;

let tls_server_ee_event = define
 `tls_server_ee_event NONE = NONE /\
  tls_server_ee_event (SOME (es:tls_exts)) =
    SOME (SendEncryptedExtensions (MEM tls_ext_early_data (MAP FST es)))`;;

let tls_server_certificate_event = define
 `tls_server_certificate_event NONE = NONE /\
  tls_server_certificate_event
    (SOME (c:byte list,cs:(byte list#tls_exts)list)) =
    SOME (RecvCertificate (cs = []))`;;

let tls_server_handshake_event = define
 `tls_server_handshake_event recv NONE = NONE /\
  tls_server_handshake_event recv (SOME (t:byte,body:byte list)) =
    if recv then
      if t = tls_msg_client_hello then SOME RecvClientHello
      else if t = tls_msg_end_of_early_data then SOME RecvEndOfEarlyData
      else if t = tls_msg_certificate then
        tls_server_certificate_event (tls_decode tls_get_certificate body)
      else if t = tls_msg_certificate_verify then SOME RecvCertificateVerify
      else if t = tls_msg_finished then SOME RecvFinished
      else NONE
    else
      if t = tls_msg_server_hello then
        tls_server_hello_event (tls_decode tls_get_server_hello body)
      else if t = tls_msg_encrypted_extensions then
        tls_server_ee_event (tls_decode tls_get_encrypted_extensions body)
      else if t = tls_msg_certificate_request then SOME SendCertificateRequest
      else if t = tls_msg_certificate then SOME SendCertificate
      else if t = tls_msg_certificate_verify then SOME SendCertificateVerify
      else if t = tls_msg_finished then SOME SendFinished
      else NONE`;;

let tls_server_event_of = new_definition
 `tls_server_event_of recv (msg:byte list) =
    tls_server_handshake_event recv (tls_decode tls_get_handshake msg)`;;

(* ------------------------------------------------------------------------- *)
(* The change_cipher_spec records of the compatibility mode (RFC 8446, 5 and *)
(* D.4), with the handshake's events in the server's sequence of records.   *)
(* Such a record may be received after the first ClientHello and before the *)
(* client's Finished, and "Either side can send change_cipher_spec at any   *)
(* time during the handshake" (D.4), which is taken as the same window; and *)
(* if the client's first ClientHello has a non-empty legacy_session_id      *)
(* (compat), the server sends one immediately after its first handshake     *)
(* message, a ServerHello or a HelloRetryRequest. The conditions are given  *)
(* as functions that can be evaluated on a given sequence.                  *)
(* ------------------------------------------------------------------------- *)

let tls_server_record_event_INDUCT,tls_server_record_event_RECURSION =
 define_type
 "tls_server_record_event =
    HandshakeEvent tls_server_event
  | SendChangeCipherSpec
  | RecvChangeCipherSpec";;

let TLS_SERVER_RECORD_EVENT_DISTINCT =
  distinctness "tls_server_record_event";;

let TLS_SERVER_RECORD_EVENT_INJECTIVE =
  injectivity "tls_server_record_event";;

let tls_server_record_handshake = define
 `tls_server_record_handshake (HandshakeEvent e) = [e] /\
  tls_server_record_handshake SendChangeCipherSpec = [] /\
  tls_server_record_handshake RecvChangeCipherSpec = []`;;

let tls_server_handshake_events = new_definition
 `tls_server_handshake_events rs =
    ITLIST APPEND (MAP tls_server_record_handshake rs) []`;;

let tls_server_ccs_window = define
 `(tls_server_ccs_window seen [] <=> T) /\
  (tls_server_ccs_window seen (CONS r rs) <=>
     ((r = SendChangeCipherSpec \/ r = RecvChangeCipherSpec)
      ==> seen /\ MEM (HandshakeEvent RecvFinished) rs) /\
     tls_server_ccs_window (seen \/ r = HandshakeEvent RecvClientHello) rs)`;;

let tls_server_ccs_first = define
 `(tls_server_ccs_first [] <=> F) /\
  (tls_server_ccs_first (CONS r rs) <=>
     if r = HandshakeEvent SendServerHello \/
        r = HandshakeEvent SendHelloRetryRequest
     then ~(rs = []) /\ HD rs = SendChangeCipherSpec
     else tls_server_ccs_first rs)`;;

let tls_server_handshake_records = new_definition
 `tls_server_handshake_records compat rs <=>
    tls_server_handshake (tls_server_handshake_events rs) /\
    tls_server_ccs_window F rs /\
    (compat ==> tls_server_ccs_first rs)`;;
