(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The abstract facts of the lifts of the tail L972 of the write pass        *)
(* (s2n_l972_cases.ml) for a message that the server sends, from the trace   *)
(* and the position of the message in the tables of the state machine:       *)
(*                                                                           *)
(*  - the event of a message that the server sends (tls_server_event_of F)   *)
(*    fixes its type byte: the EncryptedExtensions, the Certificate, the     *)
(*    CertificateVerify, the ServerHello, the HelloRetryRequest;             *)
(*  - the position (the handshake type 35 or 51 and the message number mn)  *)
(*    fixes the event of the message in flight (the last event of the        *)
(*    records of the row up to mn + 1, when the records up to mn are those   *)
(*    of the trace: S2N_L972_PROG_LAST), the number of the messages of the   *)
(*    trace before it and the count of its Finished messages (a finite check *)
(*    over the nine positions of the two rows at which the server sends one  *)
(*    of these messages: S2N_L972_POS_FACTS, S2N_L972_POSITIONS);            *)
(*  - from them the facts that the lifts use (S2N_L972_A0_FACTS for the      *)
(*    EncryptedExtensions, the Certificate and the CertificateVerify, _A1_   *)
(*    for the HelloRetryRequest, _A2_ for the ServerHello): the message is   *)
(*    not empty and has the type byte of its entry, there are messages       *)
(*    before it and none is a Finished, and the message number advances by   *)
(*    one.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_mem.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables_rfc.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_advance_message_spec.ml";;
needs "common/tls13_server_nfin.ml";;

(* the message type of a message from its event *)
let S2N_L972_EV_TYPE = prove
 (`!m e. tls_server_event_of F m = SOME e
         ==> ~(m = []) /\
             ((e = SendServerHello \/ e = SendHelloRetryRequest) /\
                HD m = tls_msg_server_hello \/
              (?b. e = SendEncryptedExtensions b) /\
                HD m = tls_msg_encrypted_extensions \/
              e = SendCertificateRequest /\
                HD m = tls_msg_certificate_request \/
              e = SendCertificate /\ HD m = tls_msg_certificate \/
              e = SendCertificateVerify /\
                HD m = tls_msg_certificate_verify \/
              e = SendFinished /\ HD m = tls_msg_finished)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_EVENT_OF_CMSG) THEN
  REWRITE_TAC[tls_cmsg] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `b:byte list`
    (fun th -> ASSUME_TAC th THEN
       MP_TAC(REWRITE_RULE[MATCH_MP TLS_DECODE_DECODES
                             TLS_DECODES_GET_HANDSHAKE] th)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST_ALL_TAC) THEN
  UNDISCH_TAC `tls_server_event_of F (tls_handshake (t:byte,b:byte list)) =
               SOME e` THEN
  REWRITE_TAC[tls_server_event_of] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[tls_server_handshake_event] THEN
  REWRITE_TAC[tls_handshake; NOT_CONS_NIL; HD] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_INJ; option_DISTINCT;
                  TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
  TRY(DISCH_THEN(MP_TAC o MATCH_MP TLS_EE_EVENT_SHAPE)) THEN
  TRY(DISCH_THEN(MP_TAC o MATCH_MP TLS_HELLO_EVENT_SHAPE)) THEN
  ASM_REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
  MESON_TAC[TLS_SERVER_EVENT_DISTINCT]);;

let S2N_L972_SH_EVENT = prove
 (`!sh. (tls_server_hello_event (SOME sh) = SOME SendHelloRetryRequest <=>
         tls_server_hello_random sh = tls_hello_retry_request_random) /\
        (tls_server_hello_event (SOME sh) = SOME SendServerHello <=>
         ~(tls_server_hello_random sh = tls_hello_retry_request_random))`,
  GEN_TAC THEN STRUCT_CASES_TAC(SPEC `sh:tls_server_hello`
                                  (cases "tls_server_hello")) THEN
  REWRITE_TAC[tls_server_hello_event; tls_server_hello_random; option_INJ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]);;

let S2N_L972_EV_SH_CASES = prove
 (`!m ev. tls_server_event_of F m = SOME ev /\
          (ev = SendHelloRetryRequest \/ ev = SendServerHello)
          ==> ?body sh. tls_decode tls_get_handshake m =
                          SOME(tls_msg_server_hello,body) /\
                        tls_decode tls_get_server_hello body = SOME sh /\
                        tls_server_hello_event (SOME sh) = SOME ev`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  (FIRST_X_ASSUM MP_TAC THEN
   REWRITE_TAC[tls_server_event_of] THEN
   MP_TAC(ISPEC `tls_decode tls_get_handshake m` (cases "option")) THEN
   DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x:byte#byte list` ASSUME_TAC)) THEN
   ASM_REWRITE_TAC[tls_server_handshake_event; option_DISTINCT] THEN
   MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
   DISCH_THEN(X_CHOOSE_THEN `t:byte`
    (X_CHOOSE_THEN `body:byte list` SUBST_ALL_TAC)) THEN
   REWRITE_TAC[tls_server_handshake_event] THEN
   ASM_CASES_TAC `t = tls_msg_server_hello` THENL
    [ASM_REWRITE_TAC[] THEN
     MP_TAC(ISPEC `tls_decode tls_get_server_hello body` (cases "option")) THEN
     DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `sh:tls_server_hello` ASSUME_TAC)) THEN
     ASM_REWRITE_TAC[tls_server_hello_event; option_DISTINCT] THEN
     DISCH_TAC THEN EXISTS_TAC `body:byte list` THEN
     EXISTS_TAC `sh:tls_server_hello` THEN ASM_REWRITE_TAC[];
     ASM_REWRITE_TAC[] THEN
     REPEAT COND_CASES_TAC THEN
     ASM_REWRITE_TAC[option_INJ; option_DISTINCT;
                     TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE]
                       THEN
     TRY(DISCH_THEN(MP_TAC o MATCH_MP TLS_EE_EVENT_SHAPE) THEN
         REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE;
                     NOT_EXISTS_THM])]));;

let S2N_L972_EV_HRR = prove
 (`!m. tls_server_event_of F m = SOME SendHelloRetryRequest
       ==> tls_hello_retry_request m`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:byte list`; `SendHelloRetryRequest`] S2N_L972_EV_SH_CASES)
    THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `body:byte list` (X_CHOOSE_THEN
    `sh:tls_server_hello`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[TLS_HELLO_RETRY_REQUEST_DECODE] THEN
  EXISTS_TAC `body:byte list` THEN EXISTS_TAC `sh:tls_server_hello` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(CONJUNCT1(SPEC `sh:tls_server_hello` S2N_L972_SH_EVENT)) THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972_EV_SH = prove
 (`!m. tls_server_event_of F m = SOME SendServerHello
       ==> ~tls_hello_retry_request m`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:byte list`; `SendServerHello`] S2N_L972_EV_SH_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `body:byte list` (X_CHOOSE_THEN
    `sh:tls_server_hello`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[TLS_HELLO_RETRY_REQUEST_DECODE; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`body':byte list`; `sh':tls_server_hello`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = `tls_decode tls_get_handshake m` &&
    rand(concl th) = `SOME(tls_msg_server_hello,body':byte list)`)) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  SUBGOAL_THEN `sh':tls_server_hello = sh` SUBST_ALL_TAC THENL
   [MP_TAC(TRANS (SYM(ASSUME `tls_decode tls_get_server_hello body = SOME
     sh'`))
                 (ASSUME `tls_decode tls_get_server_hello body = SOME sh`))
                   THEN
    REWRITE_TAC[option_INJ];
    ALL_TAC] THEN
  MP_TAC(CONJUNCT2(SPEC `sh:tls_server_hello` S2N_L972_SH_EVENT)) THEN
  ASM_REWRITE_TAC[]);;

(* the messages of a trace and the handshake events of its run *)
let S2N_L972_MSGS_LEN = prove
 (`!tr rs. MAP tls_ev_event tr = MAP SOME rs
           ==> LENGTH (tls_ev_msgs tr) =
               LENGTH (tls_server_handshake_events rs)`,
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; tls_ev_msgs; tls_server_handshake_events;
                ITLIST; LENGTH];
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
      REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS; tls_server_record_handshake;
                  APPEND; LENGTH] THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `tls_ev_event (EvCcs r) = SOME h'` THEN
      BOOL_CASES_TAC `r:bool` THEN
      REWRITE_TAC[tls_ev_event; option_INJ] THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS; tls_server_record_handshake;
                  APPEND] THEN
      ASM_REWRITE_TAC[]]]);;

let S2N_L972_HEVS_NO_RCCS = prove
 (`!rs. tls_server_handshake_events
          (FILTER (\e. ~(e = RecvChangeCipherSpec)) rs) =
        tls_server_handshake_events rs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FILTER];
    REWRITE_TAC[FILTER] THEN COND_CASES_TAC THENL
     [REWRITE_TAC[TLS_HEVS_CONS] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST_ALL_TAC o REWRITE_RULE[]) THEN
      REWRITE_TAC[TLS_HEVS_CONS; tls_server_record_handshake; APPEND] THEN
      ASM_REWRITE_TAC[]]]);;


let S2N_L972_NO_RCCS_MAP = prove
 (`!rs. tls_no_rccs (MAP SOME rs) =
        MAP SOME (FILTER (\e. ~(e = RecvChangeCipherSpec)) rs)`,
  REWRITE_TAC[tls_no_rccs] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; FILTER; option_INJ] THEN
  ASM_CASES_TAC `h = RecvChangeCipherSpec` THEN ASM_REWRITE_TAC[MAP]);;

let S2N_L972_APPEND_LCANCEL = prove
 (`!(l:A list) m n. APPEND l m = APPEND l n ==> m = n`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; CONS_11]);;

let S2N_L972_PROG_LAST = prove
 (`!(tr:tls_ev list) (e:tls_ev) rc0 (r:tls_server_record_event).
     tls_no_rccs (MAP tls_ev_event tr) = tls_no_rccs (MAP SOME rc0) /\
     tls_no_rccs (MAP tls_ev_event (APPEND tr [e])) =
       tls_no_rccs (MAP SOME (APPEND rc0 [r])) /\
     ~(r = RecvChangeCipherSpec)
     ==> tls_ev_event e = SOME r`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_no_rccs; MAP_APPEND; MAP; FILTER_APPEND; FILTER] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "APPEND"
     with Failure _ -> false))) THEN
  FIRST_X_ASSUM(fun h2 ->
    if is_eq(concl h2) &&
       (try fst(dest_const(fst(strip_comb(lhs(concl h2))))) = "FILTER"
        with Failure _ -> false)
    then DISCH_THEN(fun h1 -> MP_TAC(REWRITE_RULE[h2] h1))
    else NO_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_L972_APPEND_LCANCEL) THEN
  ASM_REWRITE_TAC[option_INJ] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_CONS_NIL; CONS_11]);;

let S2N_L972_MAP_SOME_INJ = prove
 (`!(l1:A list) l2. MAP SOME l1 = MAP SOME l2 ==> l1 = l2`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `l2:A list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11; option_INJ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_L972_HEVS_OF_PROG = prove
 (`!tr rs0 rc0.
     MAP tls_ev_event tr = MAP SOME rs0 /\
     tls_no_rccs (MAP tls_ev_event tr) = tls_no_rccs (MAP SOME rc0)
     ==> tls_server_handshake_events rs0 = tls_server_handshake_events rc0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(REWRITE_RULE[CONJUNCT1 th] (CONJUNCT2 th))) THEN
  REWRITE_TAC[S2N_L972_NO_RCCS_MAP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_L972_MAP_SOME_INJ) THEN
  DISCH_THEN(fun th ->
    MP_TAC(AP_TERM `tls_server_handshake_events` th) THEN
    REWRITE_TAC[S2N_L972_HEVS_NO_RCCS]));;

let S2N_L972_PROG_FACTS = prove
 (`!tr m rs rc0 X.
     MAP tls_ev_event (APPEND tr [EvMsg F m]) = MAP SOME rs /\
     tls_no_rccs (MAP tls_ev_event tr) = tls_no_rccs (MAP SOME rc0) /\
     tls_no_rccs (MAP tls_ev_event (APPEND tr [EvMsg F m])) =
       tls_no_rccs (MAP SOME (APPEND rc0 [HandshakeEvent X]))
     ==> tls_server_event_of F m = SOME X /\
         LENGTH (tls_ev_msgs tr) =
           LENGTH (tls_server_handshake_events rc0) /\
         tls_nfin (tls_ev_msgs tr) =
           tls_nfin_ev (tls_server_handshake_events rc0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr:tls_ev list`; `EvMsg F m`; `rc0:tls_server_record_event
    list`;
                 `HandshakeEvent X`] S2N_L972_PROG_LAST) THEN
  ASM_REWRITE_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr:tls_ev list`; `EvMsg F m`;
                 `rs:tls_server_record_event list`; `HandshakeEvent X`]
                TLS_MAP_SNOC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                 `rc0:tls_server_record_event list`] S2N_L972_HEVS_OF_PROG)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `tls_ev_event (EvMsg F m) = SOME (HandshakeEvent X)` THEN
    REWRITE_TAC[tls_ev_event] THEN
    MP_TAC(ISPEC `tls_server_event_of F m` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `e:tls_server_event` ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[tls_opt_map; option_DISTINCT; option_INJ] THEN
    REWRITE_TAC[injectivity "tls_server_record_event"] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[];
    MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`]
           S2N_L972_MSGS_LEN) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`]
           TLS_NFIN_OF_EVENTS) THEN ASM_REWRITE_TAC[]]);;


(* the first message of a trace whose first handshake event is RecvClient-  *)
(* Hello is a ClientHello                                                  *)
let S2N_L972_EV_RECV_CH = prove
 (`!b m. tls_server_event_of b m = SOME RecvClientHello
         ==> ~(m = []) /\ HD m = tls_msg_client_hello`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_EVENT_OF_CMSG) THEN
  REWRITE_TAC[tls_cmsg] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `bd:byte list`
    (fun th -> ASSUME_TAC th THEN
       MP_TAC(REWRITE_RULE[MATCH_MP TLS_DECODE_DECODES
                             TLS_DECODES_GET_HANDSHAKE] th)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST_ALL_TAC) THEN
  UNDISCH_TAC `tls_server_event_of b (tls_handshake (t:byte,bd:byte list)) =
               SOME RecvClientHello` THEN
  REWRITE_TAC[tls_server_event_of] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[tls_server_handshake_event] THEN
  REWRITE_TAC[tls_handshake; NOT_CONS_NIL; HD] THEN
  BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_INJ; option_DISTINCT;
                  TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
  TRY(MP_TAC(ISPEC `tls_decode tls_get_certificate bd` (cases "option")) THEN
      DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `x:byte list#(byte list#tls_exts)list` ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[tls_server_certificate_event; option_DISTINCT] THEN
      MP_TAC(ISPEC `x:byte list#(byte list#tls_exts)list` PAIR_SURJECTIVE) THEN
      DISCH_THEN(X_CHOOSE_THEN `c0:byte list` (X_CHOOSE_THEN `cs0:(byte
        list#tls_exts)list` SUBST_ALL_TAC)) THEN
      ASM_REWRITE_TAC[tls_server_certificate_event; option_INJ;
                      TLS_SERVER_EVENT_DISTINCT]) THEN
  TRY(MP_TAC(ISPEC `tls_decode tls_get_server_hello bd` (cases "option")) THEN
      DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `sh:tls_server_hello` ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[tls_server_hello_event; option_DISTINCT] THEN
      STRUCT_CASES_TAC(SPEC `sh:tls_server_hello` (cases "tls_server_hello"))
        THEN
      REWRITE_TAC[tls_server_hello_event; option_INJ] THEN
      COND_CASES_TAC THEN REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]) THEN
  TRY(MP_TAC(ISPEC `tls_decode tls_get_encrypted_extensions bd` (cases
    "option")) THEN
      DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `es:tls_exts` ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[tls_server_ee_event; option_DISTINCT; option_INJ;
                      TLS_SERVER_EVENT_DISTINCT]));;

let S2N_L972_CH_TRACE = prove
 (`!tr rs l. MAP tls_ev_event tr = MAP SOME rs /\
             tls_server_handshake_events rs = CONS RecvClientHello l
             ==> ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                     (tls_ev_msgs tr) = [])`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; tls_server_handshake_events; ITLIST;
                APPEND; CONS_11; TLS_SERVER_EVENT_DISTINCT];
    REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11] THEN
    STRIP_TAC THEN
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
      UNDISCH_TAC `tls_server_handshake_events
        (CONS (HandshakeEvent e) t') = CONS RecvClientHello l` THEN
      REWRITE_TAC[TLS_HEVS_CONS; tls_server_record_handshake; APPEND;
                  CONS_11] THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(SPECL [`r:bool`; `m:byte list`] S2N_L972_EV_RECV_CH) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[tls_ev_msgs; APPEND; FILTER] THEN
      ASM_REWRITE_TAC[NOT_CONS_NIL];
      UNDISCH_TAC `tls_ev_event (EvCcs r) = SOME h'` THEN
      BOOL_CASES_TAC `r:bool` THEN
      REWRITE_TAC[tls_ev_event; option_INJ] THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term (fun x -> x = `tls_server_handshake_events`))
          (concl th))) THEN
      REWRITE_TAC[TLS_HEVS_CONS; tls_server_record_handshake; APPEND] THEN
      DISCH_TAC THEN
      REWRITE_TAC[tls_ev_msgs; APPEND] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_server_record_event list`;
        `l:tls_server_event list`]) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[tls_ev_msgs; APPEND]]]);;

let S2N_L972_PROG_CH = prove
 (`!tr m rs rc0 X l.
     MAP tls_ev_event (APPEND tr [EvMsg F m]) = MAP SOME rs /\
     tls_no_rccs (MAP tls_ev_event tr) = tls_no_rccs (MAP SOME rc0) /\
     tls_no_rccs (MAP tls_ev_event (APPEND tr [EvMsg F m])) =
       tls_no_rccs (MAP SOME (APPEND rc0 [HandshakeEvent X])) /\
     tls_server_handshake_events rc0 = CONS RecvClientHello l
     ==> ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
             (tls_ev_msgs tr) = [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr:tls_ev list`; `EvMsg F m`; `rc0:tls_server_record_event
    list`;
                 `HandshakeEvent X`] S2N_L972_PROG_LAST) THEN
  ASM_REWRITE_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr:tls_ev list`; `EvMsg F m`;
                 `rs:tls_server_record_event list`; `HandshakeEvent X`]
                TLS_MAP_SNOC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                 `rc0:tls_server_record_event list`] S2N_L972_HEVS_OF_PROG)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                       `l:tls_server_event list`] S2N_L972_CH_TRACE) THEN
  ASM_REWRITE_TAC[]);;

(* the event of the second message: a ServerHello or a HelloRetryRequest *)
let S2N_L972_EV_RECV_NOT_SEND = prove
 (`!m x. tls_server_event_of T m = SOME x
         ==> ~(x = SendServerHello) /\ ~(x = SendHelloRetryRequest)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_EVENT_OF_CMSG) THEN
  REWRITE_TAC[tls_cmsg] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `bd:byte list`
    (fun th -> ASSUME_TAC th THEN
       MP_TAC(REWRITE_RULE[MATCH_MP TLS_DECODE_DECODES
                             TLS_DECODES_GET_HANDSHAKE] th)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST_ALL_TAC) THEN
  UNDISCH_TAC `tls_server_event_of T (tls_handshake (t:byte,bd:byte list)) =
               SOME x` THEN
  REWRITE_TAC[tls_server_event_of] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[tls_server_handshake_event] THEN
  REWRITE_TAC[tls_handshake; NOT_CONS_NIL; HD] THEN
  REWRITE_TAC[] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_INJ; option_DISTINCT;
                  TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
  TRY(MP_TAC(ISPEC `tls_decode tls_get_certificate bd` (cases "option")) THEN
      DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `y:byte list#(byte list#tls_exts)list` ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[tls_server_certificate_event; option_DISTINCT] THEN
      MP_TAC(ISPEC `y:byte list#(byte list#tls_exts)list` PAIR_SURJECTIVE) THEN
      DISCH_THEN(X_CHOOSE_THEN `c0:byte list`
        (X_CHOOSE_THEN `cs0:(byte list#tls_exts)list` SUBST_ALL_TAC)) THEN
      ASM_REWRITE_TAC[tls_server_certificate_event; option_INJ;
                      TLS_SERVER_EVENT_DISTINCT] THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]) THEN
  TRY(DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]));;

let S2N_L972_MSG_EVENTS = prove
 (`!tr rs. MAP tls_ev_event tr = MAP SOME rs
           ==> LENGTH (tls_ev_msgs tr) =
                 LENGTH (tls_server_handshake_events rs) /\
               !i. i < LENGTH (tls_ev_msgs tr)
                   ==> ?r. tls_server_event_of r (EL i (tls_ev_msgs tr)) =
                           SOME (EL i (tls_server_handshake_events rs))`,
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; tls_ev_msgs; tls_server_handshake_events;
                ITLIST; LENGTH; LT];
    GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t':tls_server_record_event list`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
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
      REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS; tls_server_record_handshake;
                  APPEND; LENGTH] THEN
      ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:num` THEN
      STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THEN
      REWRITE_TAC[EL; HD; TL; LT_0; LT_SUC] THENL
       [EXISTS_TAC `r:bool` THEN ASM_REWRITE_TAC[];
        DISCH_TAC THEN
        FIRST_X_ASSUM(fun th -> if is_forall(concl th)
          then MP_TAC(SPEC `n:num` th) else NO_TAC) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]];
      UNDISCH_TAC `tls_ev_event (EvCcs r) = SOME h'` THEN
      BOOL_CASES_TAC `r:bool` THEN
      REWRITE_TAC[tls_ev_event; option_INJ] THEN
      DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS; tls_server_record_handshake;
                  APPEND] THEN
      ASM_REWRITE_TAC[]]]);;

let S2N_L972_PROG_HRR = prove
 (`!tr m rs rc0 X l y.
     MAP tls_ev_event (APPEND tr [EvMsg F m]) = MAP SOME rs /\
     tls_no_rccs (MAP tls_ev_event tr) = tls_no_rccs (MAP SOME rc0) /\
     tls_no_rccs (MAP tls_ev_event (APPEND tr [EvMsg F m])) =
       tls_no_rccs (MAP SOME (APPEND rc0 [HandshakeEvent X])) /\
     tls_server_handshake_events rc0 = CONS RecvClientHello (CONS y l)
     ==> 2 <= LENGTH (tls_ev_msgs tr) /\
         ((y = SendServerHello ==> ~tls_has_hrr (tls_ev_msgs tr)) /\
          (y = SendHelloRetryRequest ==> tls_has_hrr (tls_ev_msgs tr)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr:tls_ev list`; `EvMsg F m`;
                 `rc0:tls_server_record_event list`;
                 `HandshakeEvent X`] S2N_L972_PROG_LAST) THEN
  ASM_REWRITE_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr:tls_ev list`; `EvMsg F m`;
                 `rs:tls_server_record_event list`; `HandshakeEvent X`]
                TLS_MAP_SNOC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                 `rc0:tls_server_record_event list`] S2N_L972_HEVS_OF_PROG)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`]
         S2N_L972_MSG_EVENTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `2 <= LENGTH (tls_ev_msgs tr)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> t = `tls_server_event_of`)) (concl th)
    then MP_TAC(SPEC `1` th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[num_CONV `1`; EL; HD; TL] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:bool` ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `r:bool` BOOL_CASES_AX) THENL
   [MP_TAC(SPECL [`HD(TL(tls_ev_msgs tr))`; `y:tls_server_event`]
            S2N_L972_EV_RECV_NOT_SEND) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(SPEC `HD(TL(tls_ev_msgs tr))` S2N_L972_EV_SH) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      REWRITE_TAC[tls_has_hrr; num_CONV `1`; EL; HD; TL] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(SPEC `HD(TL(tls_ev_msgs tr))` S2N_L972_EV_HRR) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      REWRITE_TAC[tls_has_hrr; num_CONV `1`; EL; HD; TL] THEN
      ASM_REWRITE_TAC[]]]);;

(* the functions of the message list that a message of another kind leaves *)
(* as they are *)
let S2N_L972_MS_APPEND = prove
 (`!(ms:(byte list)list) (m:byte list).
     ~(m = []) /\ ~(HD m = tls_msg_server_hello) /\
     ~(HD m = tls_msg_finished) /\
     2 <= LENGTH ms /\ (tls_has_hrr ms ==> 4 <= LENGTH ms)
     ==> (tls_sent_sh (APPEND ms [m]) <=> tls_sent_sh ms) /\
         tls_nfin (APPEND ms [m]) = tls_nfin ms /\
         tls_ms_suite (APPEND ms [m]) = tls_ms_suite ms /\
         (tls_has_hrr (APPEND ms [m]) <=> tls_has_hrr ms) /\
         tls_sh_prefix (APPEND ms [m]) = tls_sh_prefix ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(tls_hello_retry_request (m:byte list))` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HFR_NOT_HRR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `tls_ms_sh (APPEND ms [m:byte list]) = tls_ms_sh ms`
    ASSUME_TAC THENL
   [REWRITE_TAC[tls_ms_sh] THEN
    MP_TAC(ISPECL [`tls_dec_typed tls_msg_server_hello tls_get_server_hello`;
                   `ms:(byte list)list`; `m:byte list`]
           TLS_LAST_DEC_APPEND_NONE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC TLS_DEC_TYPED_OTHER THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(tls_has_hrr (APPEND ms [m:byte list]) <=> tls_has_hrr ms)`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`ms:(byte list)list`; `m:byte list`] S2N_HFR_HAS_HRR_APPEND)
    THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`ms:(byte list)list`; `m:byte list`] S2N_HFR_SENT_SH_APPEND)
    THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[S2N_HFR_NFIN_APPEND] THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    COND_CASES_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_conj(concl th))) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES];
    REWRITE_TAC[tls_ms_suite] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[tls_sh_prefix] THEN
    SUBGOAL_THEN `(if tls_has_hrr (APPEND ms [m:byte list]) then 4 else 2) =
                  (if tls_has_hrr ms then 4 else 2)` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THENL
     [MATCH_MP_TAC SUB_LIST_APPEND_LEFT THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `tls_has_hrr (ms:(byte list)list)`)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC SUB_LIST_APPEND_LEFT THEN FIRST_ASSUM ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The positions of the rows of the handshake types 35 and 51 at which the   *)
(* server sends a message: evaluation of the rows and of the records of the  *)
(* RFC machine up to an entry.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_L972_ROW_CONV =
  let cs = Compute.bool_compset() in
  Compute.add_thms
   ([ITLIST; APPEND; MAP; LENGTH; FST; SND; ALL; MEM; HD; TL; EL; LET_END_DEF;
     NOT_CONS_NIL;
     tls13_handshake_gcc13_O2; tls13_handshake_row_gcc13_O2;
     tls13_handshake_types_gcc13_O2; tls13_sm_entry_gcc13_O2;
     tls13_sm_types_gcc13_O2; tls13_sm_record_type_gcc13_O2;
     tls13_sm_message_type_gcc13_O2; tls13_sm_writer_gcc13_O2;
     s2n_advance_message_next_gcc13_O2;
     s2n_advance_message_own_writer_gcc13_O2]) cs;
  List.iter (fun t -> Compute.add_conv (t,2,NUM_RED_CONV) cs)
   [`(+):num->num->num`; `(-):num->num->num`; `( * ):num->num->num`;
    `(EXP):num->num->num`; `(DIV):num->num->num`; `(MOD):num->num->num`;
    `(<=):num->num->bool`; `(<):num->num->bool`; `(=):num->num->bool`];
  List.iter (fun t -> Compute.add_conv (t,1,NUM_RED_CONV) cs)
   [`SUC`; `ODD`; `EVEN`];
  Compute.add_conv (`(=):int32->int32->bool`,2,WORD_RED_CONV) cs;
  Compute.add_conv (`EL:num->A list->A`,2,EL_CONV) cs;
  Compute.add_conv (`REPLICATE:num->A->A list`,2,TLS13_TABLES_REPLICATE_CONV)
    cs;
  Compute.CBV_CONV cs;;

let S2N_L972_LEN_35 = S2N_L972_ROW_CONV `LENGTH (tls13_handshake_gcc13_O2
  35)`;;
let S2N_L972_LEN_51 = S2N_L972_ROW_CONV `LENGTH (tls13_handshake_gcc13_O2
  51)`;;

(* the records of the row t of the RFC machine up to the entry mn *)
let s2n_l972_rfc t mn =
  TLS13_RFC_CONV_GCC13_O2
   (subst [mk_small_numeral t,`t:num`; mk_small_numeral mn,`mn:num`]
     `tls13_rfc_records_of_gcc13_O2 t 0
        (SUB_LIST(0,mn) (tls13_handshake_row_gcc13_O2 t))`);;

let s2n_l972_hev_conv =
  REWRITE_CONV[tls_server_handshake_events; ITLIST; MAP;
               tls_server_record_handshake; APPEND; LENGTH; tls_nfin_ev;
               FILTER; TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE;
               TLS_SERVER_RECORD_EVENT_DISTINCT;
               injectivity "tls_server_record_event"; ARITH; NOT_CLAUSES;
               OR_CLAUSES];;

(* at the position (t,mn) with a message sent at the entry mn: the event of *)
(* the message, the number of the messages before it, the count of the      *)
(* Finished messages among them                                              *)
let s2n_l972_pos_facts t mn =
  let th0 = s2n_l972_rfc t mn and th1 = s2n_l972_rfc t (mn+1) in
  let rc0 = rand(rand(concl th0)) and rc1 = rand(rand(concl th1)) in
  let r = last (dest_list rc1) in
  let x = rand r in
  let tt = mk_small_numeral t and m0 = mk_small_numeral mn
  and m1 = mk_small_numeral (mn+1) in
  let hl = s2n_l972_hev_conv (mk_comb(`tls_server_handshake_events`, rc0)) in
  let hl_tm = rhs (concl hl) in
  let lc = s2n_l972_hev_conv
    (mk_comb(`LENGTH:tls_server_event list->num`, hl_tm)) in
  let nc = s2n_l972_hev_conv (mk_comb(`tls_nfin_ev`, hl_tm)) in
  let hev_list = dest_list hl_tm in
  let second_ev = if length hev_list >= 2 then el 1 hev_list
                  else `SendServerHello` in
  let stmt = subst [tt,`t:num`; m0,`mn0:num`; m1,`mn1:num`;
                    x,`xx:tls_server_event`;
                    rhs(concl lc),`kk:num`; rhs(concl nc),`nn:num`;
                    (if second_ev = `SendHelloRetryRequest` then `T` else `F`),
                    `hbv:bool`]
   `!tr m rs. MAP tls_ev_event (APPEND tr [EvMsg F m]) = MAP SOME rs /\
      s2n_rel_progress 2 t mn0 tr /\
      s2n_rel_progress 2 t mn1 (APPEND tr [EvMsg F m])
      ==> tls_server_event_of F m = SOME xx /\
          LENGTH (tls_ev_msgs tr) = kk /\ tls_nfin (tls_ev_msgs tr) = nn /\
          ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
              (tls_ev_msgs tr) = []) /\
          (tls_has_hrr (tls_ev_msgs tr) <=> hbv)` in
  let pg = REWRITE_RULE[APPEND] (ISPECL [`tr:tls_ev list`; `m:byte list`;
              `rs:tls_server_record_event list`; rc0; x] S2N_L972_PROG_FACTS)
                in
  let pg2 = REWRITE_RULE[APPEND] (ISPECL [`tr:tls_ev list`; `m:byte list`;
              `rs:tls_server_record_event list`; rc0; x; rand hl_tm]
              S2N_L972_PROG_CH) in
  let pg3 = if length hev_list >= 2 then
      Some(REWRITE_RULE[APPEND] (ISPECL [`tr:tls_ev list`; `m:byte list`;
              `rs:tls_server_record_event list`; rc0; x;
              rand (rand hl_tm); second_ev] S2N_L972_PROG_HRR))
    else None in
  prove(stmt,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[s2n_rel_progress; th0; th1; tls_opt_all] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC pg THEN MP_TAC pg2 THEN
    (match pg3 with
       Some th -> MP_TAC th THEN ASM_REWRITE_TAC[hl] THEN
                  REWRITE_TAC[hl; lc; nc; TLS_SERVER_EVENT_DISTINCT] THEN
                  CONV_TAC TAUT
     | None -> ASM_REWRITE_TAC[hl] THEN
               REWRITE_TAC[hl; lc; nc] THEN REPEAT DISCH_TAC THEN
               REPEAT CONJ_TAC THEN ASM_REWRITE_TAC[tls_has_hrr; ARITH]));;

let s2n_l972_positions =
  [35,1; 35,3; 35,4; 35,5; 51,1; 51,5; 51,6; 51,7; 51,8];;
let s2n_l972_pos_ths =
  map (fun (t,mn) -> (t,mn,s2n_l972_pos_facts t mn)) s2n_l972_positions;;

let S2N_L972_POS_FACTS_STMT =
  let conj_of (t,mn,th) =
    let (_,body) = strip_forall (concl th) in
    let (_,c) = dest_imp body in
    mk_imp(mk_conj(mk_eq(`t:num`,mk_small_numeral t),
                   mk_eq(`mn:num`,mk_small_numeral mn)), c) in
  let hyp = `MAP tls_ev_event (APPEND tr [EvMsg F m]) = MAP SOME rs /\
      s2n_rel_progress 2 t mn tr /\
      s2n_rel_progress 2 t (mn + 1) (APPEND tr [EvMsg F m])` in
  list_mk_forall([`t:num`; `mn:num`; `tr:tls_ev list`; `m:byte list`;
                  `rs:tls_server_record_event list`],
    mk_imp(hyp, list_mk_conj (map conj_of s2n_l972_pos_ths)));;

let S2N_L972_POS_FACTS = prove(S2N_L972_POS_FACTS_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
  FIRST (map (fun (_,_,th) ->
    MATCH_MP_TAC th THEN EXISTS_TAC `rs:tls_server_record_event list` THEN
    ASM_REWRITE_TAC[]) s2n_l972_pos_ths));;

(* the positions: the entry of the row is one that the server writes *)
let S2N_L972_POSITIONS = prove
 (`!t mn. (t = 35 \/ t = 51) /\ mn < LENGTH (tls13_handshake_gcc13_O2 t) /\
          (EL mn (tls13_handshake_row_gcc13_O2 t) = 16 \/
           EL mn (tls13_handshake_row_gcc13_O2 t) = 2 \/
           EL mn (tls13_handshake_row_gcc13_O2 t) = 17 \/
           EL mn (tls13_handshake_row_gcc13_O2 t) = 18 \/
           EL mn (tls13_handshake_row_gcc13_O2 t) = 1)
          ==> (t = 35 /\ (mn = 1 \/ mn = 3 \/ mn = 4 \/ mn = 5) \/
               t = 51 /\ (mn = 1 \/ mn = 5 \/ mn = 6 \/ mn = 7 \/ mn = 8))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN
    DISJ_CASES_THEN SUBST_ALL_TAC (CONJUNCT1 th)) THENL
   [REWRITE_TAC[S2N_L972_LEN_35; IMP_CONJ] THEN
    SPEC_TAC(`mn:num`,`mn:num`) THEN
    CONV_TAC(EXPAND_CASES_CONV THENC S2N_L972_ROW_CONV);
    REWRITE_TAC[S2N_L972_LEN_51; IMP_CONJ] THEN
    SPEC_TAC(`mn:num`,`mn:num`) THEN
    CONV_TAC(EXPAND_CASES_CONV THENC S2N_L972_ROW_CONV)]);;

(* ------------------------------------------------------------------------- *)
(* The facts of the lifts at the nine positions, by the kind of the message. *)
(* ------------------------------------------------------------------------- *)

(* the message number advances by one, and the next entry is in the row *)
let s2n_l972_next_fact t mn =
  let tt = mk_small_numeral t and m0 = mk_small_numeral mn
  and m1 = mk_small_numeral (mn+1) in
  EQT_ELIM(S2N_L972_ROW_CONV
   (subst [tt,`t:num`; m0,`mn0:num`; m1,`mn1:num`]
     `mn1 < LENGTH (tls13_handshake_gcc13_O2 t) /\
      s2n_advance_message_next_gcc13_O2 (word 2) (word 0) t mn0 = mn1`));;

(* the conclusion of the three kinds, at (t,mn) given as terms *)
let s2n_l972_kind_concl_tm (kind:int) tt m0 m1 =
  let c = match kind with
    | 0 ->
     `~(m = []) /\
      (HD m = tls_msg_encrypted_extensions \/ HD m = tls_msg_certificate \/
       HD m = tls_msg_certificate_verify) /\
      ~(tls_ev_msgs tr = []) /\ tls_nfin (tls_ev_msgs tr) = 0 /\
      ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
          (tls_ev_msgs tr) = []) /\
      (tls_has_hrr (tls_ev_msgs tr) <=> t = 51) /\
      (t = 35 ==> 2 <= LENGTH (tls_ev_msgs tr)) /\
      (t = 51 ==> 4 <= LENGTH (tls_ev_msgs tr))`
    | 1 ->
     `~(m = []) /\ tls_hello_retry_request m /\
      LENGTH (tls_ev_msgs tr) = 1 /\ tls_nfin (tls_ev_msgs tr) = 0 /\
      ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
          (tls_ev_msgs tr) = [])`
    | _ ->
     `~(m = []) /\ HD m = tls_msg_server_hello /\
      ~(tls_hello_retry_request m) /\ ~(tls_ev_msgs tr = []) /\
      tls_nfin (tls_ev_msgs tr) = 0 /\
      (t = 35 ==> LENGTH (tls_ev_msgs tr) = 1) /\
      (t = 51 ==> LENGTH (tls_ev_msgs tr) = 3) /\
      ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
          (tls_ev_msgs tr) = [])` in
  mk_conj(subst [tt,`t:num`] c,
    subst [tt,`t:num`; m0,`mn0:num`; m1,`mn1:num`]
     `mn1 < LENGTH (tls13_handshake_gcc13_O2 t) /\
      s2n_advance_message_next_gcc13_O2 (word 2) (word 0) t mn0 = mn1`);;

let s2n_l972_kind_concl (kind:int) t mn =
  s2n_l972_kind_concl_tm kind (mk_small_numeral t) (mk_small_numeral mn)
    (mk_small_numeral (mn+1));;

let s2n_l972_kind_thm (kind:int) t mn pos_th =
  let tt = mk_small_numeral t and m0 = mk_small_numeral mn
  and m1 = mk_small_numeral (mn+1) in
  let hyp = subst [tt,`t:num`; m0,`mn0:num`; m1,`mn1:num`]
    `MAP tls_ev_event (APPEND tr [EvMsg F m]) = MAP SOME rs /\
     s2n_rel_progress 2 t mn0 tr /\
     s2n_rel_progress 2 t mn1 (APPEND tr [EvMsg F m])` in
  let stmt = list_mk_forall([`tr:tls_ev list`; `m:byte list`;
    `rs:tls_server_record_event list`],
    mk_imp(hyp, s2n_l972_kind_concl kind t mn)) in
  let nx = s2n_l972_next_fact t mn in
  prove(stmt,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th ->
      STRIP_ASSUME_TAC(MATCH_MP (SPECL [`tr:tls_ev list`; `m:byte list`;
        `rs:tls_server_record_event list`] pos_th) th)) THEN
    SUBGOAL_THEN `~(tls_ev_msgs tr = [])` ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try lhand(concl th) = `LENGTH (tls_ev_msgs tr)` with Failure _ ->
          false)) THEN
      ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP S2N_L972_EV_TYPE o check (fun th ->
      try lhand(concl th) = `tls_server_event_of F m` with Failure _ ->
        false)) THEN
    REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
    STRIP_TAC THEN
    (if kind = 1 then
       FIRST_ASSUM(MP_TAC o MATCH_MP S2N_L972_EV_HRR o check (fun th ->
         try rand(concl th) = `SOME SendHelloRetryRequest` with Failure _ ->
           false)) THEN DISCH_TAC
     else if kind = 2 then
       FIRST_ASSUM(MP_TAC o MATCH_MP S2N_L972_EV_SH o check (fun th ->
         try rand(concl th) = `SOME SendServerHello` with Failure _ ->
           false)) THEN DISCH_TAC
     else ALL_TAC) THEN
    REWRITE_TAC[nx] THEN ASM_REWRITE_TAC[ARITH_EQ; ARITH_LE; ARITH_LT]);;

(* the positions of each kind *)
let s2n_l972_kind_positions (kind:int) =
  match kind with
    0 -> [35,3; 35,4; 35,5; 51,6; 51,7; 51,8]
  | 1 -> [51,1]
  | _ -> [35,1; 51,5];;

let s2n_l972_kind_ths (kind:int) =
  map (fun (t,mn,pth) -> (t,mn,s2n_l972_kind_thm kind t mn pth))
      (filter (fun (t,mn,_) -> mem (t,mn) (s2n_l972_kind_positions kind))
         s2n_l972_pos_ths);;

(* the entry of the row at mn is one of the kind *)
let s2n_l972_entry_hyp (kind:int) =
  match kind with
    0 -> `EL mn (tls13_handshake_row_gcc13_O2 t) = 16 \/
          EL mn (tls13_handshake_row_gcc13_O2 t) = 2 \/
          EL mn (tls13_handshake_row_gcc13_O2 t) = 17`
  | 1 -> `EL mn (tls13_handshake_row_gcc13_O2 t) = 18`
  | _ -> `EL mn (tls13_handshake_row_gcc13_O2 t) = 1`;;

let s2n_l972_facts_stmt (kind:int) =
  let hyp = mk_conj(`t = 35 \/ t = 51`,
    mk_conj(`mn < LENGTH (tls13_handshake_gcc13_O2 t)`,
    mk_conj(s2n_l972_entry_hyp kind,
    `MAP tls_ev_event (APPEND tr [EvMsg F m]) = MAP SOME rs /\
     s2n_rel_progress 2 t mn tr /\
     s2n_rel_progress 2 t (mn + 1) (APPEND tr [EvMsg F m])`))) in
  list_mk_forall([`t:num`; `mn:num`; `tr:tls_ev list`; `m:byte list`;
                  `rs:tls_server_record_event list`],
    mk_imp(hyp, s2n_l972_kind_concl_tm kind `t:num` `mn:num` `mn + 1`));;

let s2n_l972_facts_thm (kind:int) =
  let ths = s2n_l972_kind_ths kind in
  prove(s2n_l972_facts_stmt kind,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    ASSUME_TAC(SPECL [`t:num`; `mn:num`] S2N_L972_POSITIONS) THEN
    FIRST_X_ASSUM(fun th -> if is_imp(concl th) then
      MP_TAC th THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          FIRST_X_ASSUM(fun e -> if (is_disj(concl e) || is_eq(concl e)) &&
              can (find_term (fun x -> x = `tls13_handshake_row_gcc13_O2`))
                (concl e) then MP_TAC e else NO_TAC) THEN
          CONV_TAC TAUT];
        ALL_TAC] else NO_TAC) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
      (CONJUNCTS_THEN2 SUBST_ALL_TAC
        (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC))) THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)) THEN
    FIRST (
      [(* the entry is not of the kind *)
       FIRST_X_ASSUM(fun th ->
         if is_disj(concl th) || is_eq(concl th) then
           if can (find_term (fun x -> x = `tls13_handshake_row_gcc13_O2`))
                (concl th) then
             MP_TAC(CONV_RULE S2N_L972_ROW_CONV th) THEN REWRITE_TAC[] THEN
             NO_TAC
           else NO_TAC
         else NO_TAC)] @
      map (fun (_,_,th) ->
        MATCH_MP_TAC th THEN EXISTS_TAC `rs:tls_server_record_event list` THEN
        ASM_REWRITE_TAC[]) ths));;

let S2N_L972_A0_FACTS = s2n_l972_facts_thm 0;;
let S2N_L972_A1_FACTS = s2n_l972_facts_thm 1;;
let S2N_L972_A2_FACTS = s2n_l972_facts_thm 2;;

(* ------------------------------------------------------------------------- *)
(* The bytes that the hash of the transcript has absorbed before a message   *)
(* of the server, and after it.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_L972_ABSORB = prove
 (`!H ms (m:byte list).
     ~(m = []) /\ ~(tls_hello_retry_request m)
     ==> s2n_absorbed H ms [EvMsg F m] = tls_transcript H ms`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_absorbed; s2n_fl_msg; LET_DEF; LET_END_DEF; OR_CLAUSES;
              NOT_CLAUSES; COND_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`H:byte list->byte list`; `ms:(byte list)list`;
                `m:byte list`] S2N_HFR_TRANSCRIPT_APPEND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LENGTH_APPEND; ADD_SUB] THEN
  SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_LENGTH]);;

let S2N_L972_TRANSCRIPT_HRR = prove
 (`!H ch (m:byte list).
     tls_hello_retry_request m
     ==> tls_transcript H [ch; m] = APPEND (tls_message_hash H ch) m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_transcript; LENGTH; num_CONV `1`; EL; HD; TL; ITLIST;
              APPEND_NIL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* the transcript after the message is the bytes absorbed before it and the  *)
(* message: a message that is not a HelloRetryRequest, or the HelloRetry-    *)
(* Request after the first ClientHello                                       *)
let S2N_L972_BSS_EQ = prove
 (`!H ms (m:byte list).
     ~(m = []) /\
     (~(tls_hello_retry_request m) \/
      LENGTH ms = 1 /\ tls_hello_retry_request m)
     ==> APPEND (s2n_absorbed H ms [EvMsg F m]) m =
         tls_transcript H (APPEND ms [m])`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`H:byte list->byte list`; `ms:(byte list)list`;
                  `m:byte list`] S2N_L972_ABSORB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`H:byte list->byte list`; `ms:(byte list)list`;
                  `m:byte list`] S2N_HFR_TRANSCRIPT_APPEND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    UNDISCH_TAC `LENGTH (ms:(byte list)list) = 1` THEN
    STRUCT_CASES_TAC(ISPEC `ms:(byte list)list` list_CASES) THENL
     [REWRITE_TAC[LENGTH; ARITH];
      STRUCT_CASES_TAC(ISPEC `t:(byte list)list` list_CASES) THENL
       [DISCH_TAC THEN
        MP_TAC(SPECL [`H:byte list->byte list`; `h:byte list`;
                      `m:byte list`] S2N_ABSORBED_HRR) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
        MP_TAC(SPECL [`H:byte list->byte list`; `h:byte list`;
                      `m:byte list`] S2N_L972_TRANSCRIPT_HRR) THEN
        ASM_REWRITE_TAC[APPEND] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
        REWRITE_TAC[LENGTH; num_CONV `1`; SUC_INJ; NOT_SUC]]]]);;
