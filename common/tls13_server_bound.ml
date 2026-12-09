(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The transcript of the messages of a legal trace is short: for a trace tr  *)
(* of the server (tls_srv_trace, common/tls13_server_trace.ml) the           *)
(* transcript (tls_transcript, RFC 8446, 4.4.1) of its messages has fewer    *)
(* than 2^40 bytes, for any hash function H whose outputs all have the same  *)
(* length hl < 256 (TLS_TRANSCRIPT_BOUND). The code that updates the         *)
(* transcript hash with a message adds its length to a 64-bit count, and the *)
(* bound is what keeps the sum from overflowing. The lemma is about the RFC  *)
(* side only.                                                                *)
(*                                                                           *)
(* The proof has three parts. (1) A message of a legal trace decodes         *)
(* completely as a handshake message (tls_srv_ok starts with tls_opt_all,    *)
(* which is false on NONE): a type byte, a length of three bytes and a body  *)
(* of at most 2^24 - 1 bytes, so it has at most 2^24 + 3 bytes               *)
(* (TLS_BND_MSG_LENGTH, TLS_BND_LEGAL_MSGS). (2) A trace has at most 13      *)
(* messages (TLS_BND_TRACE_COUNT). The machine of RFC 8446, A.2              *)
(* (tls_server_step) has two loops: the cycle S_START, S_RECVD_CH, S_START   *)
(* of a HelloRetryRequest, and the arc RecvEarlyData of S_WAIT_EOED to       *)
(* itself. The second is not the event of any message, because early data is *)
(* in records and tls_server_event_of never gives RecvEarlyData              *)
(* (TLS_BND_EVENT_NOT_EARLY). The first is cut by the legality of the        *)
(* messages: tls_srv_hrr_ok accepts a HelloRetryRequest after exactly one    *)
(* message (TLS_BND_HRR_LEGAL), so there is at most one. All the other arcs  *)
(* go to a state of greater rank (tls_bnd_rank, at most 11: TLS_BND_STEP)    *)
(* and the cycle goes down by one, once, so a trace has at most 11 + 2       *)
(* messages (TLS_BND_COUNT). The legal traces are shorter (tls_srv_ok has no *)
(* CertificateRequest and no Certificate from the client), but 13 is enough. *)
(* (3) The transcript is the concatenation of the messages, except that      *)
(* after a HelloRetryRequest the first message is replaced by a message_hash *)
(* message of 4 + hl bytes: it has at most 4 + hl + 13 * (2^24 + 3) bytes,   *)
(* which is less than 2^28 (TLS_BND_TRANSCRIPT_LENGTH).                      *)
(* ========================================================================= *)

needs "common/tls13_server_trace.ml";;

(* ------------------------------------------------------------------------- *)
(* PART 1. The messages. A message that is legal for tls_srv_ok decodes as a *)
(* handshake message (tls_get_handshake: the type, the length in three       *)
(* bytes, the body) with nothing left over, because tls_opt_all q NONE is    *)
(* false. So it is the encoding tls_handshake (t,body) of a pair whose body  *)
(* has at most 2^24 - 1 bytes.                                               *)
(* ------------------------------------------------------------------------- *)

let TLS_BND_CMSG_LENGTH = prove
 (`!(m:byte list) (q:byte#byte list->bool).
     tls_opt_all q (tls_decode tls_get_handshake m)
     ==> LENGTH m <= 2 EXP 24 + 3`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `tls_decode tls_get_handshake m` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x:byte#byte list` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[tls_opt_all] THEN
  MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte`
    (X_CHOOSE_THEN `body:byte list` SUBST_ALL_TAC)) THEN
  UNDISCH_TAC
   `tls_decode tls_get_handshake m = SOME (t:byte,body:byte list)` THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
  REWRITE_TAC[tls_handshake_wf; tls_bounded] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_handshake; LENGTH; LENGTH_TLS_VECTOR] THEN
  ASM_ARITH_TAC);;

let TLS_BND_MSG_LENGTH = prove
 (`!P cfg ss ms r (m:byte list).
     tls_srv_ok P cfg ss ms r m ==> LENGTH m <= 2 EXP 24 + 3`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_ok] THEN
  MATCH_ACCEPT_TAC(GEN_ALL(SPEC_ALL TLS_BND_CMSG_LENGTH)) THEN NO_TAC);;

let TLS_BND_LEGAL_MSGS = prove
 (`!P cfg ss (tr:tls_ev list) ms.
     tls_srv_legal P cfg ss ms tr
     ==> ALL (\m. LENGTH m <= 2 EXP 24 + 3) (tls_ev_msgs tr)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_ev_msgs; ALL];
    GEN_TAC THEN
    MP_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC))
      (X_CHOOSE_THEN `b:bool` SUBST_ALL_TAC)) THEN
    REWRITE_TAC[tls_srv_legal; tls_ev_msgs; ALL] THENL
     [STRIP_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[TLS_BND_MSG_LENGTH]; ASM_MESON_TAC[]];
      ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* PART 2. The number of messages. The rank of a state is its place in the   *)
(* order of the diagram of RFC 8446, A.2. Every arc of the machine goes to a *)
(* state of greater rank, except the arc of the HelloRetryRequest            *)
(* (S_RECVD_CH to S_START, which goes down by one) and the arc RecvEarlyData *)
(* of S_WAIT_EOED (a loop).                                                  *)
(* ------------------------------------------------------------------------- *)

let tls_bnd_rank = define
 `tls_bnd_rank S_START = 0 /\
  tls_bnd_rank S_RECVD_CH = 1 /\
  tls_bnd_rank S_SENT_SH = 2 /\
  (!e. tls_bnd_rank (S_SENT_EE e) = 3) /\
  (!e. tls_bnd_rank (S_SENT_CR e) = 4) /\
  (!e r. tls_bnd_rank (S_SENT_CERT e r) = 5) /\
  (!e r. tls_bnd_rank (S_SENT_CV e r) = 6) /\
  (!r. tls_bnd_rank (S_WAIT_EOED r) = 7) /\
  tls_bnd_rank S_WAIT_CERT = 8 /\
  tls_bnd_rank S_WAIT_CV = 9 /\
  tls_bnd_rank S_WAIT_FINISHED = 10 /\
  tls_bnd_rank S_CONNECTED = 11`;;

let TLS_BND_RANK_LE = prove
 (`!s. tls_bnd_rank s <= 11`,
  MATCH_MP_TAC tls_server_state_INDUCT THEN
  REWRITE_TAC[tls_bnd_rank; LE_REFL] THEN ARITH_TAC);;

let TLS_BND_STEP = prove
 (`!s e s'. tls_server_step s e s'
            ==> (s = S_RECVD_CH /\ e = SendHelloRetryRequest /\
                 s' = S_START) \/
                e = RecvEarlyData \/
                tls_bnd_rank s + 1 <= tls_bnd_rank s'`,
  MATCH_MP_TAC tls_server_state_INDUCT THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_bnd_rank; tls_server_finished; tls_server_flight2;
                  TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE;
                  TLS_SERVER_STATE_DISTINCT] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[tls_bnd_rank; ARITH]);;

(* ------------------------------------------------------------------------- *)
(* The events of messages. The event of a message (tls_server_event_of) is   *)
(* never RecvEarlyData, and a message whose event is SendHelloRetryRequest   *)
(* and which is legal (tls_srv_ok) has exactly one message before it: a      *)
(* ServerHello with the random of a HelloRetryRequest is not a ServerHello   *)
(* of tls_srv_sh_ok (~tls_sh_is_hrr), so it is one of tls_srv_hrr_ok, which  *)
(* has the clause for [m1] only.                                             *)
(* ------------------------------------------------------------------------- *)

let TLS_BND_SUB_EVENTS = prove
 (`(!x e. tls_server_certificate_event x = SOME e
          ==> ?c. e = RecvCertificate c) /\
   (!x e. tls_server_hello_event x = SOME e
          ==> e = SendHelloRetryRequest \/ e = SendServerHello) /\
   (!x e. tls_server_ee_event x = SOME e
          ==> ?b. e = SendEncryptedExtensions b)`,
  REPEAT CONJ_TAC THEN GEN_TAC THENL
   [STRUCT_CASES_TAC(ISPEC `x:(byte list#(byte list#tls_exts)list)option`
                           (cases "option")) THEN
    REWRITE_TAC[tls_server_certificate_event; option_DISTINCT] THEN
    MP_TAC(ISPEC `a:byte list#(byte list#tls_exts)list` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `c:byte list`
      (X_CHOOSE_THEN `cs:(byte list#tls_exts)list` SUBST_ALL_TAC)) THEN
    REWRITE_TAC[tls_server_certificate_event; option_INJ] THEN
    X_GEN_TAC `e:tls_server_event` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXISTS_TAC `cs = ([]:(byte list#tls_exts)list)` THEN REFL_TAC;
    STRUCT_CASES_TAC(ISPEC `x:tls_server_hello option` (cases "option")) THEN
    REWRITE_TAC[tls_server_hello_event; option_DISTINCT] THEN
    STRUCT_CASES_TAC(SPEC `a:tls_server_hello`
                          (cases "tls_server_hello")) THEN
    REWRITE_TAC[tls_server_hello_event; option_INJ] THEN
    COND_CASES_TAC THEN REWRITE_TAC[option_INJ] THEN MESON_TAC[];
    STRUCT_CASES_TAC(ISPEC `x:tls_exts option` (cases "option")) THEN
    REWRITE_TAC[tls_server_ee_event; option_DISTINCT; option_INJ] THEN
    X_GEN_TAC `e:tls_server_event` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    EXISTS_TAC `MEM tls_ext_early_data (MAP FST (a:tls_exts))` THEN
    REFL_TAC]);;

let TLS_BND_EVENT_NOT_EARLY = prove
 (`!r (m:byte list) e. tls_server_event_of r m = SOME e
                       ==> ~(e = RecvEarlyData)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_server_event_of] THEN
  MP_TAC(ISPEC `tls_decode tls_get_handshake m` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x:byte#byte list` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[tls_server_handshake_event; option_DISTINCT] THEN
  MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte`
    (X_CHOOSE_THEN `body:byte list` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[tls_server_handshake_event] THEN
  BOOL_CASES_TAC `r:bool` THEN REWRITE_TAC[] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_INJ; option_DISTINCT;
                  TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
  ASM_MESON_TAC[TLS_BND_SUB_EVENTS; TLS_SERVER_EVENT_DISTINCT]);;

let TLS_BND_SH_DISTINCT = prove
 (`~(tls_msg_server_hello = tls_msg_encrypted_extensions) /\
   ~(tls_msg_server_hello = tls_msg_certificate) /\
   ~(tls_msg_server_hello = tls_msg_certificate_verify) /\
   ~(tls_msg_server_hello = tls_msg_finished) /\
   ~(tls_msg_server_hello = tls_msg_certificate_request)`,
  REWRITE_TAC[tls_msg_server_hello; tls_msg_encrypted_extensions;
              tls_msg_certificate; tls_msg_certificate_verify;
              tls_msg_finished; tls_msg_certificate_request] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let TLS_BND_HRR_LEGAL = prove
 (`!P cfg ss ms r (m:byte list).
     tls_server_event_of r m = SOME SendHelloRetryRequest /\
     tls_srv_ok P cfg ss ms r m
     ==> LENGTH ms = 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_server_event_of; tls_srv_ok] THEN
  MP_TAC(ISPEC `tls_decode tls_get_handshake m` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x:byte#byte list` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[tls_server_handshake_event; option_DISTINCT;
                  tls_opt_all] THEN
  MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte`
    (X_CHOOSE_THEN `body:byte list` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[tls_server_handshake_event; tls_opt_all] THEN
  BOOL_CASES_TAC `r:bool` THEN REWRITE_TAC[] THENL
   [REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[option_INJ; option_DISTINCT;
                    TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
    ASM_MESON_TAC[TLS_BND_SUB_EVENTS; TLS_SERVER_EVENT_DISTINCT];
    ASM_CASES_TAC `t = tls_msg_server_hello` THENL
     [ASM_REWRITE_TAC[TLS_BND_SH_DISTINCT] THEN
      MP_TAC(ISPEC `tls_decode tls_get_server_hello body`
                   (cases "option")) THEN
      DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `sh:tls_server_hello` ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[tls_server_hello_event; tls_opt_all;
                      option_DISTINCT] THEN
      STRUCT_CASES_TAC(SPEC `sh:tls_server_hello`
                            (cases "tls_server_hello")) THEN
      REWRITE_TAC[tls_server_hello_event; option_INJ] THEN
      COND_CASES_TAC THEN REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT] THEN
      REWRITE_TAC[tls_srv_sh_ok; tls_sh_is_hrr; tls_server_hello_random] THEN
      ASM_REWRITE_TAC[] THEN
      DISJ_CASES_THEN2 SUBST_ALL_TAC
        (X_CHOOSE_THEN `m1:byte list`
          (X_CHOOSE_THEN `ms':(byte list)list` SUBST_ALL_TAC))
        (ISPEC `ms:(byte list)list` list_CASES) THENL
       [REWRITE_TAC[tls_srv_hrr_ok];
        DISJ_CASES_THEN2 SUBST_ALL_TAC
          (X_CHOOSE_THEN `m2:byte list`
            (X_CHOOSE_THEN `ms'':(byte list)list` SUBST_ALL_TAC))
          (ISPEC `ms':(byte list)list` list_CASES) THENL
         [REWRITE_TAC[LENGTH; ARITH];
          REWRITE_TAC[tls_srv_hrr_ok]]];
      REPEAT COND_CASES_TAC THEN
      ASM_REWRITE_TAC[option_INJ; option_DISTINCT;
                      TLS_SERVER_EVENT_DISTINCT;
                      TLS_SERVER_EVENT_INJECTIVE] THEN
      ASM_MESON_TAC[TLS_BND_SUB_EVENTS; TLS_SERVER_EVENT_DISTINCT]]]);;

(* ------------------------------------------------------------------------- *)
(* The count. Along a run of the machine on the events of the messages of a  *)
(* legal trace, the number of the messages left plus the rank of the state   *)
(* is at most 11, plus 2 while a HelloRetryRequest is still possible (at     *)
(* most one message so far: ms has at most one element).                     *)
(* ------------------------------------------------------------------------- *)

let TLS_BND_HEVS_CONS = prove
 (`!r rs. tls_server_handshake_events (CONS r rs) =
          APPEND (tls_server_record_handshake r)
                 (tls_server_handshake_events rs)`,
  REWRITE_TAC[tls_server_handshake_events; MAP; ITLIST]);;

let TLS_BND_EVMSG_EVENT = prove
 (`!b (m:byte list) r0.
     tls_ev_event (EvMsg b m) = SOME r0
     ==> ?e. tls_server_event_of b m = SOME e /\ r0 = HandshakeEvent e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_ev_event] THEN
  MP_TAC(ISPEC `tls_server_event_of b m` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `e:tls_server_event` ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[tls_opt_map; option_DISTINCT; option_INJ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXISTS_TAC `e:tls_server_event` THEN REWRITE_TAC[]);;

let TLS_BND_COUNT = prove
 (`!P cfg ss (tr:tls_ev list) ms rs s st.
     tls_srv_legal P cfg ss ms tr /\
     MAP tls_ev_event tr = MAP SOME rs /\
     tls_server_run s (tls_server_handshake_events rs) st
     ==> LENGTH (tls_ev_msgs tr) + tls_bnd_rank s <=
         11 + (if LENGTH ms <= 1 then 2 else 0)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_ev_msgs; LENGTH; ADD_CLAUSES] THEN
    REPEAT GEN_TAC THEN
    MP_TAC(SPEC `s:tls_server_state` TLS_BND_RANK_LE) THEN
    COND_CASES_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC))
    (X_CHOOSE_THEN `b:bool` SUBST_ALL_TAC)) THENL
   [FIRST_ASSUM(X_CHOOSE_THEN `e:tls_server_event` STRIP_ASSUME_TAC o
      MATCH_MP TLS_BND_EVMSG_EVENT) THEN
    UNDISCH_TAC `tls_server_run s (tls_server_handshake_events
                   (CONS h' t')) st` THEN
    ASM_REWRITE_TAC[TLS_BND_HEVS_CONS; tls_server_record_handshake; APPEND;
                    TLS_SERVER_RUN_CLAUSES] THEN
    DISCH_THEN(X_CHOOSE_THEN `s1:tls_server_state` STRIP_ASSUME_TAC) THEN
    UNDISCH_TAC `tls_srv_legal P cfg ss ms (CONS (EvMsg b m) t)` THEN
    REWRITE_TAC[tls_srv_legal] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`APPEND ms [m:byte list]`;
      `t':tls_server_record_event list`; `s1:tls_server_state`;
      `st:tls_server_state`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(ASSUME_TAC o MATCH_MP TLS_BND_EVENT_NOT_EARLY) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TLS_BND_STEP) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                    `ms:(byte list)list`; `b:bool`; `m:byte list`]
                   TLS_BND_HRR_LEGAL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `LENGTH (tls_ev_msgs t) + tls_bnd_rank s1 <=
                   11 + (if LENGTH (APPEND ms [m:byte list]) <= 1
                         then 2 else 0)` THEN
      ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; tls_ev_msgs; tls_bnd_rank] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[];
      UNDISCH_TAC `LENGTH (tls_ev_msgs t) + tls_bnd_rank s1 <=
                   11 + (if LENGTH (APPEND ms [m:byte list]) <= 1
                         then 2 else 0)` THEN
      REWRITE_TAC[LENGTH_APPEND; LENGTH; tls_ev_msgs] THEN
      REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC];
    UNDISCH_TAC `tls_ev_event (EvCcs b) = SOME h'` THEN
    BOOL_CASES_TAC `b:bool` THEN
    REWRITE_TAC[tls_ev_event; option_INJ] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[TLS_BND_HEVS_CONS; tls_server_record_handshake;
                                APPEND; tls_srv_legal]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`ms:(byte list)list`;
      `t':tls_server_record_event list`; `s:tls_server_state`;
      `st:tls_server_state`]) THEN
    ASM_REWRITE_TAC[tls_srv_legal; tls_ev_msgs]]);;

let TLS_BND_TRACE_COUNT = prove
 (`!P cfg ss (tr:tls_ev list) st.
     tls_srv_trace P cfg ss tr st ==> LENGTH (tls_ev_msgs tr) <= 13`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `[]:(byte list)list`;
                `rs:tls_server_record_event list`; `S_START`;
                `st:tls_server_state`] TLS_BND_COUNT) THEN
  ASM_REWRITE_TAC[LENGTH; tls_bnd_rank] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* PART 3. The transcript. tls_transcript H ms is the concatenation of the   *)
(* messages, or, after a HelloRetryRequest, the message_hash message of the  *)
(* first message (4 + hl bytes) followed by the others. With at most bd      *)
(* bytes in each message it has at most 4 + hl + LENGTH ms * bd bytes. The   *)
(* theorem is the instance with the bounds of PART 1 and PART 2.             *)
(* ------------------------------------------------------------------------- *)

let TLS_BND_ITLIST_LENGTH = prove
 (`!bd (ms:(byte list)list).
     ALL (\m. LENGTH m <= bd) ms
     ==> LENGTH (ITLIST APPEND ms []) <= LENGTH ms * bd`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; ITLIST; LENGTH; MULT_CLAUSES; LE_REFL] THEN
  STRIP_TAC THEN REWRITE_TAC[LENGTH_APPEND] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let TLS_BND_TRANSCRIPT_LENGTH = prove
 (`!H (hl:num) bd (ms:(byte list)list).
     (!x. LENGTH ((H:byte list->byte list) x) = hl) /\
     ALL (\m. LENGTH m <= bd) ms
     ==> LENGTH (tls_transcript H ms) <= 4 + hl + LENGTH ms * bd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_transcript] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1) THEN
    UNDISCH_TAC
     `ALL (\m. LENGTH (m:byte list) <= bd) (ms:(byte list)list)` THEN
    STRUCT_CASES_TAC(ISPEC `ms:(byte list)list` list_CASES) THEN
    REWRITE_TAC[LENGTH; ALL; HD; TL] THEN TRY(ARITH_TAC) THEN
    STRIP_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`bd:num`; `t:(byte list)list`] TLS_BND_ITLIST_LENGTH) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; tls_message_hash; tls_handshake; LENGTH;
                    LENGTH_TLS_VECTOR; MULT_CLAUSES] THEN
    ASM_ARITH_TAC;
    MP_TAC(SPECL [`bd:num`; `ms:(byte list)list`] TLS_BND_ITLIST_LENGTH) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let TLS_TRANSCRIPT_BOUND = prove
 (`!P cfg (ss:byte list) (tr:tls_ev list) st (H:byte list->byte list)
    (hl:num).
    tls_srv_trace P cfg ss tr st /\ (!x. LENGTH (H x) = hl) /\ hl < 256
    ==> LENGTH (tls_transcript H (tls_ev_msgs tr)) < 2 EXP 40`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TLS_BND_TRACE_COUNT) THEN
  SUBGOAL_THEN `ALL (\m. LENGTH (m:byte list) <= 2 EXP 24 + 3)
                    (tls_ev_msgs tr)` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_srv_trace P cfg ss tr st` THEN
    REWRITE_TAC[tls_srv_trace] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_ACCEPT_TAC TLS_BND_LEGAL_MSGS;
    ALL_TAC] THEN
  MP_TAC(SPECL [`H:byte list->byte list`; `hl:num`; `2 EXP 24 + 3`;
                `tls_ev_msgs tr`] TLS_BND_TRANSCRIPT_LENGTH) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  UNDISCH_TAC `LENGTH (tls_ev_msgs tr) <= 13` THEN
  UNDISCH_TAC `hl < 256` THEN ARITH_TAC);;
