(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TAIL L972 OF THE WRITE PASS OF s2n_negotiate_impl FOR THE SERVERHELLO *)
(* (the case A2 of s2n_l972_cases.ml): THE TACTICS OF THE LIFT OF THE GLUE   *)
(* S2N_L972_GLUE2 (s2n_l972_sh_spec.ml) TO THE INVARIANT OF THE DRIVERS.     *)
(*                                                                           *)
(* The glue theorem says what the calls of the tail do relative to the       *)
(* theorems of their callees, for the facts of the state that it has as      *)
(* hypotheses: the transcript absorbs the ServerHello, out and handshake.io  *)
(* are wiped, the secrets update of the type 2 extracts the Handshake Secret *)
(* from the Early Secret and the shared secret of the key exchange (freeing  *)
(* the ephemeral keys and wiping nothing else), derives the handshake        *)
(* traffic secrets and the keys of the Finished messages, the key schedule   *)
(* installs the server's handshake key (2,0), and the message number         *)
(* advances by one. The lift (s2n_l972_sh_lift.ml) instantiates the glue at  *)
(* the ghost values of the entry state and has two goals:                    *)
(*                                                                           *)
(*  - ENTRY: the hypotheses and the precondition of the glue from the        *)
(*    invariant at the entry (the ServerHello is in flight: the position in  *)
(*    the tables is the entry 1 of the row 35 or the entry 5 of the row 51,  *)
(*    no ServerHello has been sent, the extract secret has the type 0, the   *)
(*    trace has the ClientHello and no pre-shared key is chosen; the blocks  *)
(*    of the connection are carved out of the model of the allocator; the    *)
(*    key exchange, the policy and the curve are those of the static facts   *)
(*    of s2n_l972_statics.ml and of the key objects of AWS-LC's region; the  *)
(*    key schedule contract has the instance of the server key schedule for  *)
(*    the key (2,0)).                                                        *)
(*                                                                           *)
(*  - AFTER: the postcondition and the frame of the lemma from those of the  *)
(*    glue, at its three exits (the success, a failure of the key schedule   *)
(*    and a failure of the secrets update). For the success the invariant    *)
(*    holds at the state in which the ServerHello is absorbed into the       *)
(*    trace (s2n_imw_done): the parts that the tail does not write come      *)
(*    from the blindness lemmas of the regions of the tail for the           *)
(*    ServerHello (S2N_L972SH_BLIND2 and S2N_L972SH_BLIND2_CFG,              *)
(*    s2n_l972_sh_blind_spec.ml), and the parts that it writes (out and      *)
(*    handshake.io wiped, the secrets of the handshake, the server's         *)
(*    handshake key and the sequence number zero, the ephemeral keys and     *)
(*    the blobs of the KEM groups, the transcript hashes, the message        *)
(*    number advanced) from the postcondition of the glue and the RFC 8446   *)
(*    facts of the key schedule.                                             *)
(*                                                                           *)
(* This file has the lemmas and the tactics. The helpers copied from the     *)
(* lifts of the other cases (the carving of the six blocks, the closers of   *)
(* the disjointness of regions and of the kept predicates, the facts of the  *)
(* invariant at the entry, the closers of the atoms of the invariant at the  *)
(* final state) have the prefixes l972sa_, l972saa_, l972sax_, s2n_l972sa_,  *)
(* S2N_L972SA_, S2N_L972SW_ and l972sm_, s2n_l972sm_, S2N_L972SM_; those of  *)
(* this lift have l972sh_ and S2N_L972SH_.                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_sh_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_cases.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_statics.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_sh_blind_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_cf_after.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_mem.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables_rfc.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_advance_message_spec.ml";;
needs "common/tls13_server_nfin.ml";;

(* ------------------------------------------------------------------------- *)
(* The abstract facts of the position of the message in flight: the messages *)
(* of a trace, the events of the server and the rows 35 and 51 of the tables *)
(* of the state machine (copied from the lifts of the other cases).          *)
(* ------------------------------------------------------------------------- *)

(* the message type of a message from its event *)
let S2N_L972SA_EV_TYPE = prove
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

let S2N_L972SA_SH_EVENT = prove
 (`!sh. (tls_server_hello_event (SOME sh) = SOME SendHelloRetryRequest <=>
         tls_server_hello_random sh = tls_hello_retry_request_random) /\
        (tls_server_hello_event (SOME sh) = SOME SendServerHello <=>
         ~(tls_server_hello_random sh = tls_hello_retry_request_random))`,
  GEN_TAC THEN STRUCT_CASES_TAC(SPEC `sh:tls_server_hello`
                                  (cases "tls_server_hello")) THEN
  REWRITE_TAC[tls_server_hello_event; tls_server_hello_random; option_INJ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]);;

let S2N_L972SA_EV_SH_CASES = prove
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

let S2N_L972SA_EV_HRR = prove
 (`!m. tls_server_event_of F m = SOME SendHelloRetryRequest
       ==> tls_hello_retry_request m`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:byte list`; `SendHelloRetryRequest`] S2N_L972SA_EV_SH_CASES)
    THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `body:byte list` (X_CHOOSE_THEN
    `sh:tls_server_hello`
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[TLS_HELLO_RETRY_REQUEST_DECODE] THEN
  EXISTS_TAC `body:byte list` THEN EXISTS_TAC `sh:tls_server_hello` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(CONJUNCT1(SPEC `sh:tls_server_hello` S2N_L972SA_SH_EVENT)) THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972SA_EV_SH = prove
 (`!m. tls_server_event_of F m = SOME SendServerHello
       ==> ~tls_hello_retry_request m`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:byte list`; `SendServerHello`] S2N_L972SA_EV_SH_CASES) THEN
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
  MP_TAC(CONJUNCT2(SPEC `sh:tls_server_hello` S2N_L972SA_SH_EVENT)) THEN
  ASM_REWRITE_TAC[]);;

(* the messages of a trace and the handshake events of its run *)
let S2N_L972SA_MSGS_LEN = prove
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

let S2N_L972SA_HEVS_NO_RCCS = prove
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

let S2N_L972SA_NO_RCCS_MAP = prove
 (`!rs. tls_no_rccs (MAP SOME rs) =
        MAP SOME (FILTER (\e. ~(e = RecvChangeCipherSpec)) rs)`,
  REWRITE_TAC[tls_no_rccs] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MAP; FILTER; option_INJ] THEN
  ASM_CASES_TAC `h = RecvChangeCipherSpec` THEN ASM_REWRITE_TAC[MAP]);;

let S2N_L972SA_APPEND_LCANCEL = prove
 (`!(l:A list) m n. APPEND l m = APPEND l n ==> m = n`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; CONS_11]);;

let S2N_L972SA_PROG_LAST = prove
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
  DISCH_THEN(MP_TAC o MATCH_MP S2N_L972SA_APPEND_LCANCEL) THEN
  ASM_REWRITE_TAC[option_INJ] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_CONS_NIL; CONS_11]);;

let S2N_L972SA_MAP_SOME_INJ = prove
 (`!(l1:A list) l2. MAP SOME l1 = MAP SOME l2 ==> l1 = l2`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `l2:A list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11; option_INJ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_L972SA_HEVS_OF_PROG = prove
 (`!tr rs0 rc0.
     MAP tls_ev_event tr = MAP SOME rs0 /\
     tls_no_rccs (MAP tls_ev_event tr) = tls_no_rccs (MAP SOME rc0)
     ==> tls_server_handshake_events rs0 = tls_server_handshake_events rc0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(REWRITE_RULE[CONJUNCT1 th] (CONJUNCT2 th))) THEN
  REWRITE_TAC[S2N_L972SA_NO_RCCS_MAP] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_L972SA_MAP_SOME_INJ) THEN
  DISCH_THEN(fun th ->
    MP_TAC(AP_TERM `tls_server_handshake_events` th) THEN
    REWRITE_TAC[S2N_L972SA_HEVS_NO_RCCS]));;

let S2N_L972SA_PROG_FACTS = prove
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
                 `HandshakeEvent X`] S2N_L972SA_PROG_LAST) THEN
  ASM_REWRITE_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr:tls_ev list`; `EvMsg F m`;
                 `rs:tls_server_record_event list`; `HandshakeEvent X`]
                TLS_MAP_SNOC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                 `rc0:tls_server_record_event list`] S2N_L972SA_HEVS_OF_PROG)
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
           S2N_L972SA_MSGS_LEN) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`]
           TLS_NFIN_OF_EVENTS) THEN ASM_REWRITE_TAC[]]);;

(* the first message of a trace whose first handshake event is RecvClient-  *)
(* Hello is a ClientHello                                                  *)
let S2N_L972SA_EV_RECV_CH = prove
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

let S2N_L972SA_CH_TRACE = prove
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
      MP_TAC(SPECL [`r:bool`; `m:byte list`] S2N_L972SA_EV_RECV_CH) THEN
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

let S2N_L972SA_PROG_CH = prove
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
                 `HandshakeEvent X`] S2N_L972SA_PROG_LAST) THEN
  ASM_REWRITE_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr:tls_ev list`; `EvMsg F m`;
                 `rs:tls_server_record_event list`; `HandshakeEvent X`]
                TLS_MAP_SNOC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                 `rc0:tls_server_record_event list`] S2N_L972SA_HEVS_OF_PROG)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                       `l:tls_server_event list`] S2N_L972SA_CH_TRACE) THEN
  ASM_REWRITE_TAC[]);;

(* the event of the second message: a ServerHello or a HelloRetryRequest *)
let S2N_L972SA_EV_RECV_NOT_SEND = prove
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

let S2N_L972SA_MSG_EVENTS = prove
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

let S2N_L972SA_PROG_HRR = prove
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
                 `HandshakeEvent X`] S2N_L972SA_PROG_LAST) THEN
  ASM_REWRITE_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr:tls_ev list`; `EvMsg F m`;
                 `rs:tls_server_record_event list`; `HandshakeEvent X`]
                TLS_MAP_SNOC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                 `rc0:tls_server_record_event list`] S2N_L972SA_HEVS_OF_PROG)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`]
         S2N_L972SA_MSG_EVENTS) THEN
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
            S2N_L972SA_EV_RECV_NOT_SEND) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    CONJ_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(SPEC `HD(TL(tls_ev_msgs tr))` S2N_L972SA_EV_SH) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      REWRITE_TAC[tls_has_hrr; num_CONV `1`; EL; HD; TL] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN
      MP_TAC(SPEC `HD(TL(tls_ev_msgs tr))` S2N_L972SA_EV_HRR) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
      REWRITE_TAC[tls_has_hrr; num_CONV `1`; EL; HD; TL] THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The positions of the rows of the handshake types 35 and 51 at which the   *)
(* server sends a message: evaluation of the rows and of the records of the  *)
(* RFC machine up to an entry.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SA_ROW_CONV =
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

let S2N_L972SA_LEN_35 = S2N_L972SA_ROW_CONV `LENGTH (tls13_handshake_gcc13_O2
  35)`;;

let S2N_L972SA_LEN_51 = S2N_L972SA_ROW_CONV `LENGTH (tls13_handshake_gcc13_O2
  51)`;;

(* the records of the row t of the RFC machine up to the entry mn *)
let s2n_l972sa_rfc t mn =
  TLS13_RFC_CONV_GCC13_O2
   (subst [mk_small_numeral t,`t:num`; mk_small_numeral mn,`mn:num`]
     `tls13_rfc_records_of_gcc13_O2 t 0
        (SUB_LIST(0,mn) (tls13_handshake_row_gcc13_O2 t))`);;

let s2n_l972sa_hev_conv =
  REWRITE_CONV[tls_server_handshake_events; ITLIST; MAP;
               tls_server_record_handshake; APPEND; LENGTH; tls_nfin_ev;
               FILTER; TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE;
               TLS_SERVER_RECORD_EVENT_DISTINCT;
               injectivity "tls_server_record_event"; ARITH; NOT_CLAUSES;
               OR_CLAUSES];;

(* at the position (t,mn) with a message sent at the entry mn: the event of *)
(* the message, the number of the messages before it, the count of the      *)
(* Finished messages among them                                              *)
let s2n_l972sa_pos_facts t mn =
  let th0 = s2n_l972sa_rfc t mn and th1 = s2n_l972sa_rfc t (mn+1) in
  let rc0 = rand(rand(concl th0)) and rc1 = rand(rand(concl th1)) in
  let r = last (dest_list rc1) in
  let x = rand r in
  let tt = mk_small_numeral t and m0 = mk_small_numeral mn
  and m1 = mk_small_numeral (mn+1) in
  let hl = s2n_l972sa_hev_conv (mk_comb(`tls_server_handshake_events`, rc0)) in
  let hl_tm = rhs (concl hl) in
  let lc = s2n_l972sa_hev_conv
    (mk_comb(`LENGTH:tls_server_event list->num`, hl_tm)) in
  let nc = s2n_l972sa_hev_conv (mk_comb(`tls_nfin_ev`, hl_tm)) in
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
              `rs:tls_server_record_event list`; rc0; x] S2N_L972SA_PROG_FACTS)
                in
  let pg2 = REWRITE_RULE[APPEND] (ISPECL [`tr:tls_ev list`; `m:byte list`;
              `rs:tls_server_record_event list`; rc0; x; rand hl_tm]
              S2N_L972SA_PROG_CH) in
  let pg3 = if length hev_list >= 2 then
      Some(REWRITE_RULE[APPEND] (ISPECL [`tr:tls_ev list`; `m:byte list`;
              `rs:tls_server_record_event list`; rc0; x;
              rand (rand hl_tm); second_ev] S2N_L972SA_PROG_HRR))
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

let s2n_l972sa_positions =
  [35,1; 35,3; 35,4; 35,5; 51,1; 51,5; 51,6; 51,7; 51,8];;

let s2n_l972sa_pos_ths =
  map (fun (t,mn) -> (t,mn,s2n_l972sa_pos_facts t mn)) s2n_l972sa_positions;;

(* the positions: the entry of the row is one that the server writes *)
let S2N_L972SA_POSITIONS = prove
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
   [REWRITE_TAC[S2N_L972SA_LEN_35; IMP_CONJ] THEN
    SPEC_TAC(`mn:num`,`mn:num`) THEN
    CONV_TAC(EXPAND_CASES_CONV THENC S2N_L972SA_ROW_CONV);
    REWRITE_TAC[S2N_L972SA_LEN_51; IMP_CONJ] THEN
    SPEC_TAC(`mn:num`,`mn:num`) THEN
    CONV_TAC(EXPAND_CASES_CONV THENC S2N_L972SA_ROW_CONV)]);;

(* ------------------------------------------------------------------------- *)
(* The facts of the lifts at the nine positions, by the kind of the message. *)
(* ------------------------------------------------------------------------- *)

(* the message number advances by one, and the next entry is in the row *)
let s2n_l972sa_next_fact t mn =
  let tt = mk_small_numeral t and m0 = mk_small_numeral mn
  and m1 = mk_small_numeral (mn+1) in
  EQT_ELIM(S2N_L972SA_ROW_CONV
   (subst [tt,`t:num`; m0,`mn0:num`; m1,`mn1:num`]
     `mn1 < LENGTH (tls13_handshake_gcc13_O2 t) /\
      s2n_advance_message_next_gcc13_O2 (word 2) (word 0) t mn0 = mn1`));;

(* the conclusion of the three kinds, at (t,mn) given as terms *)
let s2n_l972sa_kind_concl_tm (kind:int) tt m0 m1 =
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

let s2n_l972sa_kind_concl (kind:int) t mn =
  s2n_l972sa_kind_concl_tm kind (mk_small_numeral t) (mk_small_numeral mn)
    (mk_small_numeral (mn+1));;

let s2n_l972sa_kind_thm (kind:int) t mn pos_th =
  let tt = mk_small_numeral t and m0 = mk_small_numeral mn
  and m1 = mk_small_numeral (mn+1) in
  let hyp = subst [tt,`t:num`; m0,`mn0:num`; m1,`mn1:num`]
    `MAP tls_ev_event (APPEND tr [EvMsg F m]) = MAP SOME rs /\
     s2n_rel_progress 2 t mn0 tr /\
     s2n_rel_progress 2 t mn1 (APPEND tr [EvMsg F m])` in
  let stmt = list_mk_forall([`tr:tls_ev list`; `m:byte list`;
    `rs:tls_server_record_event list`],
    mk_imp(hyp, s2n_l972sa_kind_concl kind t mn)) in
  let nx = s2n_l972sa_next_fact t mn in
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
    FIRST_ASSUM(MP_TAC o MATCH_MP S2N_L972SA_EV_TYPE o check (fun th ->
      try lhand(concl th) = `tls_server_event_of F m` with Failure _ ->
        false)) THEN
    REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
    STRIP_TAC THEN
    (if kind = 1 then
       FIRST_ASSUM(MP_TAC o MATCH_MP S2N_L972SA_EV_HRR o check (fun th ->
         try rand(concl th) = `SOME SendHelloRetryRequest` with Failure _ ->
           false)) THEN DISCH_TAC
     else if kind = 2 then
       FIRST_ASSUM(MP_TAC o MATCH_MP S2N_L972SA_EV_SH o check (fun th ->
         try rand(concl th) = `SOME SendServerHello` with Failure _ ->
           false)) THEN DISCH_TAC
     else ALL_TAC) THEN
    REWRITE_TAC[nx] THEN ASM_REWRITE_TAC[ARITH_EQ; ARITH_LE; ARITH_LT]);;

(* the positions of each kind *)
let s2n_l972sa_kind_positions (kind:int) =
  match kind with
    0 -> [35,3; 35,4; 35,5; 51,6; 51,7; 51,8]
  | 1 -> [51,1]
  | _ -> [35,1; 51,5];;

let s2n_l972sa_kind_ths (kind:int) =
  map (fun (t,mn,pth) -> (t,mn,s2n_l972sa_kind_thm kind t mn pth))
      (filter (fun (t,mn,_) -> mem (t,mn) (s2n_l972sa_kind_positions kind))
         s2n_l972sa_pos_ths);;

(* the entry of the row at mn is one of the kind *)
let s2n_l972sa_entry_hyp (kind:int) =
  match kind with
    0 -> `EL mn (tls13_handshake_row_gcc13_O2 t) = 16 \/
          EL mn (tls13_handshake_row_gcc13_O2 t) = 2 \/
          EL mn (tls13_handshake_row_gcc13_O2 t) = 17`
  | 1 -> `EL mn (tls13_handshake_row_gcc13_O2 t) = 18`
  | _ -> `EL mn (tls13_handshake_row_gcc13_O2 t) = 1`;;

let s2n_l972sa_facts_stmt (kind:int) =
  let hyp = mk_conj(`t = 35 \/ t = 51`,
    mk_conj(`mn < LENGTH (tls13_handshake_gcc13_O2 t)`,
    mk_conj(s2n_l972sa_entry_hyp kind,
    `MAP tls_ev_event (APPEND tr [EvMsg F m]) = MAP SOME rs /\
     s2n_rel_progress 2 t mn tr /\
     s2n_rel_progress 2 t (mn + 1) (APPEND tr [EvMsg F m])`))) in
  list_mk_forall([`t:num`; `mn:num`; `tr:tls_ev list`; `m:byte list`;
                  `rs:tls_server_record_event list`],
    mk_imp(hyp, s2n_l972sa_kind_concl_tm kind `t:num` `mn:num` `mn + 1`));;

let s2n_l972sa_facts_thm (kind:int) =
  let ths = s2n_l972sa_kind_ths kind in
  prove(s2n_l972sa_facts_stmt kind,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    ASSUME_TAC(SPECL [`t:num`; `mn:num`] S2N_L972SA_POSITIONS) THEN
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
             MP_TAC(CONV_RULE S2N_L972SA_ROW_CONV th) THEN REWRITE_TAC[] THEN
             NO_TAC
           else NO_TAC
         else NO_TAC)] @
      map (fun (_,_,th) ->
        MATCH_MP_TAC th THEN EXISTS_TAC `rs:tls_server_record_event list` THEN
        ASM_REWRITE_TAC[]) ths));;

let S2N_L972SA_A2_FACTS = s2n_l972sa_facts_thm 2;;

(* ------------------------------------------------------------------------- *)
(* The bytes that the hash of the transcript has absorbed before a message   *)
(* of the server, and after it.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SA_ABSORB = prove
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

let S2N_L972SA_TRANSCRIPT_HRR = prove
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
let S2N_L972SA_BSS_EQ = prove
 (`!H ms (m:byte list).
     ~(m = []) /\
     (~(tls_hello_retry_request m) \/
      LENGTH ms = 1 /\ tls_hello_retry_request m)
     ==> APPEND (s2n_absorbed H ms [EvMsg F m]) m =
         tls_transcript H (APPEND ms [m])`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`H:byte list->byte list`; `ms:(byte list)list`;
                  `m:byte list`] S2N_L972SA_ABSORB) THEN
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
                      `m:byte list`] S2N_L972SA_TRANSCRIPT_HRR) THEN
        ASM_REWRITE_TAC[APPEND] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC;
        REWRITE_TAC[LENGTH; num_CONV `1`; SUC_INJ; NOT_SUC]]]]);;

(* ------------------------------------------------------------------------- *)
(* Facts of the ghost state of the entry (copied).                           *)
(* ------------------------------------------------------------------------- *)

(* a trace that ends with a message of the server has items to write *)
let S2N_L972SA_ITEMS_NE = prove
 (`!(tr:tls_ev list) b d (m:byte list).
     ~(m = []) ==> ~(tls_items b d (APPEND tr [EvMsg F m]) = [])`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[APPEND; tls_items; tls_flush] THEN
    ASM_REWRITE_TAC[NOT_CONS_NIL; APPEND_EQ_NIL] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_CONS_NIL; APPEND_EQ_NIL];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(fun ih -> ASSUME_TAC(GENL [`b':bool`; `d':byte list`]
      (MP (SPECL [`b':bool`; `d':byte list`; `m:byte list`] ih)
          (ASSUME `~(m:byte list = [])`)))) THEN
    STRUCT_CASES_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
    REWRITE_TAC[APPEND; tls_items] THEN
    REPEAT COND_CASES_TAC THEN
    ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; tls_flush]]);;

let S2N_L972SA_RO_OK_NE = prove
 (`!(items:tls_item list) (ro:tls_rec list).
     ~(items = []) /\ tls_ro_ok F items ro ==> ~(ro = [])`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `items:tls_item list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_item` (cases "tls_item")) THEN
  STRUCT_CASES_TAC(ISPEC `ro:tls_rec list` list_CASES) THEN
  REWRITE_TAC[tls_ro_ok; NOT_CONS_NIL]);;

let S2N_L972SA_RO_NE = prove
 (`!(tr:tls_ev list) (m:byte list) (ro:tls_rec list).
     ~(m = []) /\ tls_ro_ok F (tls_items T [] (APPEND tr [EvMsg F m])) ro
     ==> ~(ro = [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_L972SA_RO_OK_NE THEN
  EXISTS_TAC `tls_items T [] (APPEND (tr:tls_ev list) [EvMsg F (m:byte list)])`
    THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_L972SA_ITEMS_NE THEN ASM_REWRITE_TAC[]);;

let S2N_L972SA_WIRE_NE = prove
 (`!P (tr:tls_ev list) ss (ro:tls_rec list).
     ~(ro = []) ==> ~(tls_srv_wire P tr ss ro = [])`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ro:tls_rec list` list_CASES) THEN
  REWRITE_TAC[NOT_CONS_NIL] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_srv_wire; tls_wire_out] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[tls_protect; tls_plain; tls_record; APPEND; NOT_CONS_NIL]);;

let S2N_L972SA_VAL2 = prove
 (`!sm:int32. sm = word 2 ==> val sm = 2`,
  GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_L972SA_STYPE0 = prove
 (`!x eds. (x = 16 \/ x = 2 \/ x = 17)
           ==> 0 = s2n_tsu_stype_gcc13_O2 x eds /\ ~(x = CLIENT_FINISHED)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_tsu_stype_gcc13_O2] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_L972SA_MSGS_NE = prove
 (`!(tr:tls_ev list) (m:byte list).
     ~(tls_ev_msgs (APPEND tr [EvMsg F m]) = [])`,
  REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; APPEND_EQ_NIL; NOT_CONS_NIL]);;

let S2N_L972SA_MSGS_NE2 = prove
 (`!(tr:tls_ev list) (m:byte list).
     ~(APPEND (tls_ev_msgs tr) (tls_ev_msgs [EvMsg F m]) = [])`,
  REWRITE_TAC[tls_ev_msgs; APPEND_EQ_NIL; NOT_CONS_NIL]);;

let S2N_L972SA_CH_NE = prove
 (`!tr (m:byte list).
     ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
         (tls_ev_msgs tr) = [])
     ==> ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
             (tls_ev_msgs (APPEND tr [EvMsg F m])) = [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; FILTER_APPEND; FILTER] THEN
  REWRITE_TAC[APPEND_EQ_NIL] THEN MESON_TAC[]);;

let S2N_L972SA_BIT8 = prove
 (`!(conn:int64) s.
     bit 0 (read (memory :> bytes8 (word_add conn (word 1))) s) <=>
     bit 8 (read (memory :> bytes32 conn) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes8; bytes32; READ_COMPONENT_COMPOSE; asword; through;
              read] THEN
  REWRITE_TAC[BIT_WORD; DIMINDEX_8; DIMINDEX_32] THEN
  SUBGOAL_THEN `read (bytes(word_add conn (word 1),1)) (read memory s) =
                (read (bytes(conn,4)) (read memory s) DIV 2 EXP 8) MOD 2 EXP 8`
    SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`; READ_BYTES_DIV;
                READ_BYTES_MOD] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  REWRITE_TAC[ODD_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[DIV_1] THEN
  SPEC_TAC(`read (bytes(conn:int64,4)) (read memory (s:armstate)) DIV 256`,
           `z:num`) THEN
  GEN_TAC THEN
  SUBGOAL_THEN `(z MOD 256) MOD 2 = z MOD 2` ASSUME_TAC THENL
   [MP_TAC(SPECL [`z:num`; `2`; `8`; `1`] MOD_MOD_EXP_MIN) THEN
    REWRITE_TAC[MIN] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[]]);;

let S2N_L972SA_KEYS0 = prove
 (`!x early md. (x = 16 \/ x = 2 \/ x = 17)
      ==> s2n_server_key_schedule_keys_gcc13_O2 x early md = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_server_key_schedule_keys_gcc13_O2] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The carve lemma for the six blocks of the tail (the five blocks of the    *)
(* carving of the key schedule lifts and the blob of out) and the start of a *)
(* lift: the ghost values of the entry state (copied).                       *)
(* ------------------------------------------------------------------------- *)

(* the carve lemma for the six blocks of the tail: the five blocks of     *)
(* S2N_HFR_CARVE and the blob of out                                       *)
let l972sa_blk_sizes = hfr_blk_sizes @ [`osz:num`];;

let l972sa_blk_ptrs = hfr_blk_ptrs @ [`obdata:int64`];;

let l972sa_blk_list6 =
  mk_list(map2 (fun p n -> mk_pair(p,n)) l972sa_blk_ptrs l972sa_blk_sizes,
          `:int64#num`);;

let S2N_L972SA_CARVE_STMT =
  let vs,body = strip_forall S2N_HFR_CARVE_STMT in
  let ant,conc = dest_imp body in
  let sub = subst [l972sa_blk_list6, hfr_blk_list] in
  let n = length vs in
  let v1,v2 = chop_list (n - 2) vs in
  let vs' = v1 @ [`obdata:int64`; `osz:num`] @ v2 in
  let pw = mk_comb(mk_comb(`PAIRWISE:(int64#num->int64#num->bool)->
       (int64#num)list->bool`,
    `nonoverlapping:int64#num->int64#num->bool`), l972sa_blk_list6) in
  let ant' = mk_conj(mk_conj(mk_conj(sub ant,
    `MEM (obdata:int64,osz:num) ((live:H->(int64#num)list) h)`),
    `22 <= osz`), pw) in
  let cs = conjuncts (sub conc) in
  let carved = sub (list_mk_icomb "s2n_hsee_carves"
    [hfr_blk_list; `regions:(int64#num)list`]) in
  let mkall = mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
    `nonoverlapping (obdata:int64,osz:num)`), carved) in
  let ex6 = `EX (contained (obdata:int64,osz:num)) (regions:(int64#num)list)`
    in
  let c1,c2 = chop_list 14 cs in
  let cs' = c1 @ [mkall] @ c2 @ [ex6] in
  list_mk_forall(vs', mk_imp(ant', list_mk_conj cs'));;

let S2N_L972SA_NOV_NE = prove
 (`!c cn b bn. 0 < cn /\ 0 < bn /\ nonoverlapping (c:int64,cn) (b,bn)
               ==> ~(c = b)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  UNDISCH_TAC `nonoverlapping (b:int64,cn) (b,bn)` THEN
  REWRITE_TAC[nonoverlapping; NONOVERLAPPING_MODULO_REFL] THEN
  ASM_ARITH_TAC);;

let l972sa_carve_env =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`];;

let l972sa_carve_pairs =
  let rec pairs l = match l with
      [] -> []
    | x::t -> map (fun y -> (x,y)) t @ pairs t in
  pairs (zip l972sa_blk_ptrs l972sa_blk_sizes);;

let l972sa_blk_nov (b,bn) =
  MP_TAC(SPECL [l972sa_blk_list6; `regions:(int64#num)list`; b; bn]
          S2N_HSEE_CARVES_BLOCK) THEN ASM_REWRITE_TAC[MEM; PAIR_EQ];;

let S2N_L972SA_CARVE_TAC =
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the facts of each live block *)
  MAP_EVERY (fun (b,bn) ->
    MP_TAC(SPECL (l972sa_carve_env @ [`h:H`; `s:armstate`; b; bn])
                 ALLOC_IB_LIVE_FACTS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC) (zip l972sa_blk_ptrs l972sa_blk_sizes) THEN
  (* the blocks are apart (hypothesis), hence different *)
  (FIRST_X_ASSUM(fun th ->
     if hfr_is_app "PAIRWISE" (concl th) then
       MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[PAIRWISE; ALL] th))
     else NO_TAC)) THEN
  MAP_EVERY (fun ((c,cn),(b,bn)) ->
    MP_TAC(SPECL [c; cn; b; bn] S2N_L972SA_NOV_NE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if concl th = mk_neg(mk_eq(c,b)) then
        ASSUME_TAC(MATCH_MP S2N_HFR_NE_SYM th) else NO_TAC)) l972sa_carve_pairs
          THEN
  SUBGOAL_THEN
   (subst [l972sa_blk_list6,`bl:(int64#num)list`] `s2n_hsee_carves_ok bl`)
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_hsee_carves_ok; FST; SND] THEN
    REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   (subst [l972sa_blk_list6,`bl:(int64#num)list`]
      `ALL (nonoverlapping (ea:int64,el:num)) bl`)
  ASSUME_TAC THENL
   [REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL ([l972sa_blk_list6; `f:int64`; `g:int64`; `ea:int64`; `el:num`;
                 `ev:num`; `sk:num`; `regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`])
         S2N_HSEE_CARVES_MODEL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REPEAT CONJ_TAC THENL
   ([ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_MALLOC_OLD THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `free:H->int64->H`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_FREE_OLD THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`] THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [l972sa_blk_list6; `heap_repr:H->armstate->bool`;
                  `live:H->(int64#num)list`; `h:H`; `s:armstate`]
            S2N_HSEE_CARVES_REPR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[MAP; FST; PAIRWISE; ALL] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[ALL]];
    MP_TAC(SPECL [l972sa_blk_list6; `regions:(int64#num)list`]
            S2N_HSEE_CARVES_ALL_EX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_ALL THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:int64`; `l:num`] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `a:int64`; `l:num`]
            S2N_HFR_EX_BOUND) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [l972sa_blk_list6; `regions:(int64#num)list`; `word 0:int64`;
                  `1`] S2N_HSEE_CARVES_APART) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [l972sa_blk_list6; `regions:(int64#num)list`; `ea:int64`;
                  `el:num`] S2N_HSEE_CARVES_APART) THEN
    ASM_REWRITE_TAC[]] @
    map l972sa_blk_nov (zip l972sa_blk_ptrs l972sa_blk_sizes) @
   [REWRITE_TAC[PAIRWISE; ALL] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[PAIRWISE; ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    ASM_REWRITE_TAC[]] @
    [REWRITE_TAC[GSYM VAL_EQ_0] THEN
     FIRST_ASSUM(MP_TAC o check (fun th ->
       concl th = `0 < val (config:int64)`)) THEN ARITH_TAC] @
    map (fun _ -> ASM_REWRITE_TAC[]) (1--7));;

let S2N_L972SA_CARVE = prove(S2N_L972SA_CARVE_STMT, S2N_L972SA_CARVE_TAC);;

let l972sa_intro_tac =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPEC `gS:tls_ghost` TLS_GHOST_EX) THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list`
   (X_CHOOSE_THEN `tr:tls_ev list`
   (X_CHOOSE_THEN `fl:tls_ev list`
   (X_CHOOSE_THEN `ri:tls_rec list`
   (X_CHOOSE_THEN `ro:tls_rec list`
   (X_CHOOSE_THEN `R:byte list`
   (X_CHOOSE_THEN `rest:byte list`
   (X_CHOOSE_THEN `S:byte list`
   (X_CHOOSE_THEN `inp:byte list` SUBST_ALL_TAC))))))))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri;
                              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
                              tls_g_inp]);;

(* the case: the event is the message m, the record type 22 *)
let l972sa_case_tac (case_def:thm) (case_name:string) =
  FIRST_X_ASSUM(fun th ->
    if can (find_term (fun t -> is_const t && fst(dest_const t) = case_name))
         (concl th)
    then MP_TAC (REWRITE_RULE[case_def] th) else NO_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC)
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try is_eq(concl th) && lhs(concl th) = `fl:tls_ev list` with _ -> false));;

let l972sa_env_unfold_tac =
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_srv_env_hyp" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[s2n_srv_env_hyp; s2n_srv_env_lib;
        s2n_srv_env_stack; s2n_srv_apart_stack; s2n_srv_apart_fixed;
        ALLPAIRS; ALL_APPEND; ALL] th)
    else NO_TAC);;

let l972sa_ghost_pairs =
  hfr_ghost_pairs @
  [`obdata:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_connection__out)))`;
   `ohwm:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__out__high_water_mark)))`;
   `ofl:byte`, `read (memory :> bytes8 (word_add conn
     (word s2n_connection__out__alloced)))`;
   `osize:int32`, `read (memory :> bytes32 (word_add conn
     (word s2n_connection__out__blob__size)))`];;

let l972sa_ghost_tac : tactic =
  MAP_EVERY (fun (v,f) -> GHOST_INTRO_TAC v f) l972sa_ghost_pairs;;

let l972sa_blocks =
  `[conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
    sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
    iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)]`;;

let l972sa_carve_regions =
  list_mk_icomb "s2n_hsee_carves" [l972sa_blocks; `regions:(int64#num)list`];;

let l972sa_carve_repr =
  list_mk_icomb "s2n_hsee_carves_repr"
    [`heap_repr:H->armstate->bool`; `live:H->(int64#num)list`; l972sa_blocks];;

let l972sa_carve_live =
  list_mk_icomb "s2n_hsee_carves_live"
    [`live:H->(int64#num)list`; l972sa_blocks];;

let l972sa_inst_terms (ik:term) (pa:term) (q:term) (nl:term) (wsl:term) =
  [`conn:int64`; `actual:byte`; `cmode:int32`; `cv:byte`; `sv:byte`;
   `word 0:int32`; `sec:int64`; `cs:int64`; `alg:int32`; `est:int32`;
   `hs:int64`; `sb:byte list`;
   `tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg F (m:byte list)])`;
   `ctx:num->int64`;
   `\a. if a = val(alg:int32) /\ ~(tls_ev_msgs (tr:tls_ev list) = [])
        then s2n_absorbed ((H:tls_hashf) a) (tls_ev_msgs tr)
               [EvMsg F (m:byte list)] else []`;
   `val(wa32:int32)`; `~(wrb:byte = word 0)`;
   `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`; `sm12:num`;
   `flen:byte`; `fips:byte`; `mds:num->int64`; `H:tls_hashf`;
   `HL:num->num`; `mreg:num`; `pc:num`;
   `word_sub (stackpointer:int64) (word 96)`;
   `imp "__tls_get_addr":int64`; `imp "EVP_MD_CTX_new":int64`;
   `imp "EVP_MD_CTX_free":int64`; `imp "EVP_DigestInit_ex":int64`;
   `imp "EVP_MD_CTX_md":int64`; `imp "EVP_DigestUpdate":int64`;
   `imp "EVP_MD_CTX_size":int64`; `imp "EVP_DigestFinal_ex":int64`;
   `imp "EVP_DigestFinalXOF":int64`; `imp "EVP_MD_CTX_copy_ex":int64`;
   `imp "memmove":int64`; `imp "memset":int64`;
   `sk:num`; `sk + 1888`; `ka:int64`; `kl:num`;
   `mdr:num->int64->num->byte list->bool`; `mo:num->K`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`; `qflags:byte`; `scb:int64`;
   `scbctx:int64`; `config:int64`; `fflags:byte`; `u:byte`; `kcb:int64`;
   `kctx:int64`; `cr:byte list`; `h1:H`; `cont:int64#num->num`;
   l972sa_carve_regions; `align:num`;
   l972sa_carve_repr;
   l972sa_carve_live;
   `alloc:H->num->int64#H`; `free:H->int64->H`;
   `imp "malloc":int64`; `imp "free":int64`; `word 0:int64`; `0`;
   `eds:int32`; `iodata:int64`; `wc:int32`; `hwm:int32`; `flb:byte`;
   `obdata:int64`; `ohwm:int32`; `ofl:byte`;
   `m:byte list`; `rq:num->byte`; nl; wsl; ik; pa; q; `cfl:int32`;
   `sendf:int64`; `sctx:int64`; `rctx:int64`;
   `imp "setsockopt":int64`; `eloc:int64`];;

(* ------------------------------------------------------------------------- *)
(* The unfolding of the abstract invariant, the registers, the facts about   *)
(* out, and the blocks of the connection (copied).                           *)
(* ------------------------------------------------------------------------- *)

let l972sa_abs_unfold_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "tls_inv_abs" th then
      STRIP_ASSUME_TAC(REWRITE_RULE[tls_inv_abs; tls_inv_st; tls_srv_view;
        tls_srv_trace; tls_g_fl; tls_g_tr; tls_g_ss; tls_g_ri; tls_g_ro;
        tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] th)
    else NO_TAC);;

let l972sa_regs_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if hsl_is_app "s2n_imw_regs" th then
      MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[s2n_imw_regs] th))
    else NO_TAC);;

let S2N_L972SA_SUB_LIST_ALL = prove
 (`!(l:A list) n. n = LENGTH l ==> SUB_LIST(0,n) l = l`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SUB_LIST_LENGTH]);;

let l972sa_out_facts_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_out_facts: no assumption " ^ name) in
  let refl = REFL `[EvMsg F (m:byte list)]` in
  let sending = fnd "sending" (fun c -> is_forall c &&
    can (find_term (fun x -> x = `LENGTH:byte list->num`)) c &&
    can (find_term (fun x -> x = `iodata:int64`)) c) in
  let ro_ok = fnd "ro_ok" (fun c -> is_forall c &&
    can (find_term (fun x -> x = `tls_ro_ok`)) c) in
  let sg = CONJUNCTS (MP (SPEC `m:byte list` sending) refl) in
  let wcl = el 1 sg in           (* val wc = LENGTH m *)
  let rk = MP (SPEC `m:byte list` ro_ok) refl in
  let rk' = REWRITE_RULE[MATCH_MP S2N_L972SA_SUB_LIST_ALL wcl] rk in
  let mne = fnd "m<>[]" (fun c -> c = `~(m:byte list = [])`) in
  let rne = MP (SPECL [`tr:tls_ev list`; `m:byte list`; `ro:tls_rec list`]
                  S2N_L972SA_RO_NE) (CONJ mne rk') in
  let wire = fnd "wire" (fun c -> is_eq c && lhs c = `S:byte list` &&
    has_const_named "tls_g_wire" c) in
  let wire' = REWRITE_RULE[tls_g_wire; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ro]
    wire in
  let sne = REWRITE_RULE[GSYM wire'] (SPECL [`P:tls_prims`;
      `APPEND (tr:tls_ev list) [EvMsg F (m:byte list)]`; `ss:byte list`]
      (MATCH_MP S2N_L972SA_WIRE_NE rne)) in
  MAP_EVERY ASSUME_TAC (sg @ [rk'; rne; sne]) (asl,w);;

let l972sa_obnz_tac : tactic =
  SUBGOAL_THEN `~(obdata = word 0:int64)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun imp ->
      if is_imp(concl imp) && lhand(concl imp) = `obdata = word 0:int64` then
        (let cs = CONJUNCTS(MP imp (ASSUME `obdata = word 0:int64`)) in
         let seq = find (fun th -> concl th = `S = []:byte list`) cs in
         FIRST_ASSUM(fun sne ->
           if concl sne = `~(S = []:byte list)` then CONTR_TAC(MP (NOT_ELIM
             sne) seq)
           else NO_TAC))
      else NO_TAC);
    ALL_TAC];;

let l972sa_has_nest (th:thm) =
  can (find_term (fun t -> match t with
    Comb(Comb(Const("word_add",_),Comb(Comb(Const("word_add",_),c),
      Comb(Const("word",_),a))),Comb(Const("word",_),b)) -> is_numeral a &&
        is_numeral b
  | _ -> false)) (concl th);;

let l972sa_nest_norm_tac : tactic =
  RULE_ASSUM_TAC(fun th ->
    if l972sa_has_nest th then
      CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (REWRITE_RULE[S2N_WORD_ADD_NEST] th)
    else th);;

let l972sa_owned_facts (asl:(string*thm) list) (extra:thm list) : thm list *
  thm list =
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_blocks: no assumption " ^ name) in
  let geqs = hfr_geqs asl in
  let hsnz = fnd "hs" (fun c -> c = `~(hs = word 0:int64)`)
  and secnz = fnd "sec" (fun c -> c = `~(sec = word 0:int64)`)
  and ionz = fnd "iodata" (fun c -> c = `~(iodata = word 0:int64)`)
  and obnz = fnd "obdata" (fun c -> c = `~(obdata = word 0:int64)`)
  and ofl3 = fnd "ofl" (fun c -> c = `ofl = word 3:byte`) in
  let bit0 = EQT_INTRO(CONV_RULE (RAND_CONV (REWRITE_CONV[BIT_WORD; DIMINDEX_8]
    THENC NUM_REDUCE_CONV))
      (REFL `bit 0 (word 3:byte)`)) in
  ignore bit0;
  let b0 = prove(`bit 0 (word 3:byte)`,
    REWRITE_TAC[BIT_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV) in
  let b0' = REWRITE_RULE[GSYM ofl3] b0 in
  let owned = fnd "owned" (fun c -> try fst(dest_const(rator(rator c))) =
    "PAIRWISE" &&
    can (find_term (fun t -> t = `s2n_owned`)) c with _ -> false) in
  let cfgo = fnd "cfgowned" (fun c -> try fst(dest_const(rator(rator c))) =
    "ALL" &&
    can (find_term (fun t -> t = `s2n_owned`)) c &&
    can (find_term (fun t -> t = `config:int64`)) c with _ -> false) in
  let rw = geqs @ extra @ [hsnz; secnz; ionz; obnz; b0'; WORD_ADD_0] in
  let defs = [s2n_owned; LET_DEF; LET_END_DEF; s2n_fp_blk; PAIRWISE; ALL;
              COND_CLAUSES; NOT_CLAUSES] in
  let cvt th =
    let th1 = REWRITE_RULE (rw @ defs) th in
    let th2 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                (REWRITE_RULE [S2N_WORD_ADD_NEST] th1) in
    REWRITE_RULE (rw @ [COND_CLAUSES]) th2 in
  (CONJUNCTS (cvt owned), CONJUNCTS (cvt cfgo));;

let l972sa_blocks_list =
  `[conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
    sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
    iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)]`;;

let l972sa_blocks_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_blocks: no assumption " ^ name) in
  let geqs = hfr_geqs asl in
  let hsz17 = fnd "17413" (fun c -> c = `17413 <= val (hsize:int32)`) in
  let hszne = MP (SPEC `val (hsize:int32)`
    (ARITH_RULE `!x. 17413 <= x ==> ~(x = 0)`)) hsz17 in
  let minf = fnd "MIN" (fun c -> is_comb c &&
    can (find_term (fun t -> t = `MIN`)) c && can (find_term (fun t -> t =
      `22`)) c) in
  let osz22 = MP (SPECL [`val (read (memory :> bytes16 (word_add conn
      (word 2064))) (s:armstate))`; `16384`; `val (osize:int32)`]
    (ARITH_RULE `!a b c. MIN a b + 22 <= c ==> 22 <= c`))
    (REWRITE_RULE geqs minf) in
  let oszne = MP (SPEC `val (osize:int32)`
    (ARITH_RULE `!x. 22 <= x ==> ~(x = 0)`)) osz22 in
  let (own,cfg) = l972sa_owned_facts asl [hszne; oszne] in
  let cfg' = map (REWRITE_RULE[ARITH_EQ]) cfg in
  let memob = REWRITE_RULE (geqs @ [fnd "alc=size" (fun c -> is_eq c &&
      is_comb (lhs c) && can (find_term (fun t -> t = `1764`)) c)])
     (fnd "MEM out" (fun c -> try fst(dest_pair(rand(rator c))) =
       `obdata:int64` &&
       fst(dest_const(rator(rator c))) = "MEM" with _ -> false)) in
  let g6 = `PAIRWISE nonoverlapping [conn:int64,s2n_connection_size;
    hs:int64,s2n_handshake_hashes_size; sec:int64,s2n_crypto_parameters_size;
    config:int64,s2n_config_size; iodata:int64,val(hsize:int32);
    obdata:int64,val(osize:int32)]` in
  let asl2 = map (fun th -> ("",th)) (own @ cfg') @ asl in
  let pw = TAC_PROOF((asl2, g6),
    REWRITE_TAC[PAIRWISE; ALL] THEN REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC)]) in
  MAP_EVERY ASSUME_TAC [osz22; memob; pw] (asl,w);;

let l972sa_carve_tac : tactic =
  hfr_have `ALL (nonoverlapping (word 0:int64,1)) regions`
    (FIRST_ASSUM(MP_TAC o check (fun th ->
       concl th = `ALL (nonoverlapping (word 0:int64,4096)) regions`)) THEN
     MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN MATCH_ACCEPT_TAC S2N_HFR_W01) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `imp "malloc":int64`; `imp "free":int64`; `ea:int64`;
                `el:num`; `ev:num`; `sk:num`; `conn:int64`; `hs:int64`;
                `sec:int64`; `config:int64`; `iodata:int64`;
                `val(hsize:int32)`; `obdata:int64`; `val(osize:int32)`;
                `h1:H`; `s:armstate`] S2N_L972SA_CARVE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

(* ------------------------------------------------------------------------- *)
(* The disjointness of regions with the stack windows and the carved blocks, *)
(* the agreement of two states outside the frame of the glue, and the        *)
(* closers of the kept parts (copied).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SA_SLOT_WIN = prove
 (`!(sp:int64) k sk. 8 <= k /\ k <= 128 /\ sk <= 24576
     ==> nonoverlapping (word_sub sp (word k),8)
           (word_sub (word_sub sp (word 96)) (word (sk + 2080)), sk + 2048)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let l972sax_blk_inst = l972sa_blocks_list;;

let S2N_L972SA_SUBSUB = prove
 (`!(sp:int64) a b. word_sub (word_sub sp (word a)) (word b) =
                   word_sub sp (word (a + b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WORD_SUB; WORD_ADD] THEN CONV_TAC
    WORD_RULE);;

let l972sax_big_win = `(word_sub stackpointer (word (sk + 130960)),sk +
  130960):int64#num`;;

(* a window below the stack pointer with numeral offsets nested *)
let rec l972sax_is_stackwin (x:term) =
  x = `stackpointer:int64` ||
  (match x with
     Comb(Comb(Const("word_sub",_),y),Comb(Const("word",_),_)) ->
       l972sax_is_stackwin y
   | _ -> false);;

let l972sax_container (a:term) : (term * tactic) =
  if (match a with
        Comb(Comb(Const(",",_),(Comb(Comb(Const("word_sub",_),y),_) as w)),_)
          ->
          l972sax_is_stackwin y && w <> `word_sub stackpointer (word (sk +
            130960)):int64`
      | _ -> false) then
    (l972sax_big_win,
     REWRITE_TAC[S2N_L972SA_SUBSUB] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     MATCH_MP_TAC S2N_HFR_MIDWIN2 THEN CONJ_TAC THEN ARITH_TAC)
  else if a = hfr_win_small then
    (hfr_win_big,
     MATCH_MP_TAC S2N_HFR_SUBWIN THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)
  else if a = hfr_w01 then
    (hfr_w4096, MATCH_MP_TAC S2N_HFR_CONT_PREFIX THEN ARITH_TAC)
  else if a = hfr_cs_prf then
    (hfr_data,
     MATCH_MP_TAC CONTAINED_TRANS THEN
     MAP_EVERY EXISTS_TAC [`cs:int64`; `104`] THEN CONJ_TAC THENL
      [MATCH_MP_TAC S2N_HSL_CONTAINED_OFF THEN CONJ_TAC THEN ARITH_TAC;
       FIRST_ASSUM ACCEPT_TAC])
  else if (match a with
       Comb(Comb(Const(",",_),Comb(Comb(Const("word_sub",_),spv),
             Comb(Const("word",_),d))),_) -> spv = `sp:int64` && is_numeral d
     | _ -> false) then
    (`(word_sub sp (word (sk + 1888)),sk + 1888):int64#num`,
     MATCH_MP_TAC S2N_HFR_MIDWIN2 THEN CONJ_TAC THEN ARITH_TAC)
  else if a = hfr_ksw then
    (hfr_win_big,
     REWRITE_TAC[S2N_HFR_SUB_SUB] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     MATCH_MP_TAC S2N_HFR_MIDWIN THEN REPEAT CONJ_TAC THENL
      [ARITH_TAC;
       FIRST_ASSUM(MP_TAC o check (fun th -> concl th = `2080 <= n`)) THEN
       ARITH_TAC;
       FIRST_ASSUM ACCEPT_TAC])
  else if a <> hfr_data && (match a with
       Comb(Comb(Const(",",_),Comb(Const("word",_),
         Comb(Comb(Const("+",_),pcv),c))),_) -> pcv = `pc:num` && is_numeral c
     | _ -> false) then
    (hfr_data,
     MATCH_MP_TAC S2N_HFR_CONT_PCDATA THEN REPEAT CONJ_TAC THEN ARITH_TAC)
  else if a = hfr_iodata_hwm then (hfr_iodata_blk, hfr_cont_leaf)
  else if a = `(obdata:int64,val(ohwm:int32))` then
    (`(obdata:int64,val(osize:int32))`, hfr_cont_leaf)
  else if a = hfr_cs104 || a = hfr_ra24 || a = hfr_ciph104 then
    (hfr_data, FIRST_ASSUM ACCEPT_TAC)
  else
    let (b,l) = dest_pair a in
    let base = (match b with
        Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),k))
          when is_numeral k -> x
      | _ -> b) in
    (try
      let sz = (try assoc base hfr_blk_sz
                with Failure _ -> assoc base !hfr_blk_extra) in
      (mk_pair(base,sz), hfr_cont_leaf)
     with Failure _ -> (a, MATCH_ACCEPT_TAC CONTAINED_REFL));;

let rec l972sax_nov_close : tactic =
  fun (asl,w) ->
    let (f,b) = dest_comb w in
    let a = rand f in
    (FIRST
      [FIRST_ASSUM ACCEPT_TAC;
       (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN FIRST_ASSUM ACCEPT_TAC);
       (MATCH_MP_TAC NONOVERLAPPING_TRIVIAL THEN REWRITE_TAC[] THEN NO_TAC);
       hfr_samebase;
       (MATCH_MP_TAC S2N_L972SA_SLOT_WIN THEN REPEAT CONJ_TAC THEN
        FIRST [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]);
       (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN
        MATCH_MP_TAC S2N_L972SA_SLOT_WIN THEN REPEAT CONJ_TAC THEN
        FIRST [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]);
       (fun g ->
          let (ca,ta) = l972sax_container a and (cb,tb) = l972sax_container b
            in
          if ca = a && cb = b then failwith "l972x_nov_close" else
          let (ba,la) = dest_pair ca and (bb,lb) = dest_pair cb in
          (MATCH_MP_TAC NONOVERLAPPING_SUBREGIONS THEN
           MAP_EVERY EXISTS_TAC [ba; la; bb; lb] THEN
           REPEAT CONJ_TAC THENL
            [FIRST [FIRST_ASSUM ACCEPT_TAC;
                    (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN
                     FIRST_ASSUM ACCEPT_TAC);
                    l972sax_nov_close];
             ta; tb]) g);
       NONOVERLAPPING_TAC]) (asl,w);;

let rec l972sax_all_carves_for (a:term) : tactic =
  let (ba,la) = dest_pair a in
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    (if la = `0` then MATCH_ACCEPT_TAC S2N_HFR_ALL_EMPTY else NO_TAC);
    (MP_TAC(SPECL [l972sax_blk_inst; `regions:(int64#num)list`; ba; la]
             S2N_HSEE_CARVES_APART) THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (fun g ->
       let (cb,tb) = l972sax_container a in
       if cb = a then failwith "l972x_all_carves_for" else
       let (bb,lb) = dest_pair cb in
       (MATCH_MP_TAC S2N_HFR_ALL_CONT THEN
        MAP_EVERY EXISTS_TAC [bb; lb] THEN CONJ_TAC THENL
         [tb; l972sax_all_carves_for cb]) g)];;

let l972sax_all_carves_close : tactic =
  fun (asl,w) ->
    let (f,l) = dest_comb w in
    let a = rand (rand f) in
    l972sax_all_carves_for a (asl,w);;

let l972sax_nov_one : tactic =
  fun (asl,w) ->
    if hfr_is_app "ALL" w then l972sax_all_carves_close (asl,w)
    else l972sax_nov_close (asl,w);;

(* the goals ALL (nonoverlapping x) l, ALLPAIRS, and the lists of regions *)

let l972sax_nov_all : tactic =
  REWRITE_TAC[ALL; ALLPAIRS; ALL_APPEND; MAP; s2n_tls13_secret_slot_gcc13_O2;
              VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REPEAT CONJ_TAC THEN l972sax_nov_one;;

(* the same, leaving the goals that fail *)

let l972sax_bounds_tm =
  mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
    `\(a:int64,n:num). val a + n <= 2 EXP 64`), l972sax_blk_inst);;

(* the hash state of the suite is the one updated *)

let l972sax_entry_close_base : tactic =
  FIRST (map (fun t -> t THEN NO_TAC)
   [FIRST_ASSUM ACCEPT_TAC;
    REFL_TAC;
    hfr_cl_stack_arith;
    ARITH_TAC;
    hfr_cl_mn32;
    hfr_cl_zx;
    hfr_cl_sctx;
    hfr_cl_version;
    hfr_cl_nz;
    hfr_cl_len;
    hfr_cl_bss58;
    hfr_cl_bss34;
    hfr_cl_cs;
    hfr_cl_est;
    hfr_cl_stype;
    hfr_cl_fips;
    hfr_cl_xcontract;
    hfr_cl_hashes;
    hfr_cl_io;
    hfr_cl_lambda;
    hfr_cl_cont;
    hfr_cl_conj;
    hfr_rw [`scb = word 0:int64`];
    hfr_rw [`kcb = word 0:int64`];
    l972sax_nov_all]);;

(* ------------------------------------------------------------------------- *)
(* Predicates of the bytes outside the frames are kept: the frames of the    *)
(* secrets update and of the advance of the message (the registers x18,      *)
(* x19, x20, x29, x30, sp and a list of regions), and of the key schedule *)
(* update (sp, x19, x29, x30 and the 32 bytes of its frame). *)
(* ------------------------------------------------------------------------- *)

let l972sax_agree_eq (flem:thm) (fr:thm) (asl:(string*thm) list) (rd:term) :
  thm =
  let sv' = rand rd in
  let compo = rand (rator rd) in
  let cmp = rand compo in
  let (a0,k) = hfr_region_of_cmp cmp in
  let an_th = hfr_addr_norm a0 in
  let a = rhs(concl an_th) in
  let w = hfr_frame_regions fr in
  let sv = (match concl fr with Comb(Comb(_,s),s') -> s | _ -> failwith
    "frame") in
  let nov = TAC_PROOF((hfr_nov_asl asl,
    mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a,k))), w)),
                      l972sax_nov_all) in
  let nov0 = if a = a0 then nov else
    TAC_PROOF(([],
      mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a0,k))), w)),
              REWRITE_TAC[an_th] THEN ACCEPT_TAC nov) in
  let inst = SPECL [w; a0; k; sv; sv'] flem in
  let inst' = REWRITE_RULE [MAP] inst in
  let agree = (try MP inst (CONJ nov0 fr)
               with Failure _ -> MP inst' (CONJ nov0 fr)) in
  let goal = mk_eq(rd, subst [sv,sv'] rd) in
  (* an address with reads of memory is rewritten by the unfolding of bytes64
     and the composition of components too: so are the agreement equations *)
  let agree1 = REWRITE_RULE[bytes64; bytes32; bytes16; bytes8; bytelist;
                COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE] agree in
  TAC_PROOF((asl,goal),
    REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; bytelist;
                COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE; agree;
                REWRITE_RULE [READ_COMPONENT_COMPOSE] agree; agree1]);;

(* the frame fact between the two states of the frame (u0 and u1, or s and
   s' when the postcondition of a lift is shown) *)

let l972sax_keep_rw_tac (flem:thm) : tactic =
  fun (asl,w) ->
    let fr = hfr_find_frame asl in
    let sv' = (match concl fr with Comb(Comb(_,_),s') -> s' | _ -> failwith
      "frame") in
    let reads = setify (find_terms (hfr_is_mem_read sv') w) in
    if !hfr_debug then Printf.printf "@@ keep: %d reads\n%!" (length reads);
    let eqs = map (fun r ->
      let t1 = Sys.time() in
      if !hfr_debug then Printf.printf "@@ keep read: %s\n%!" (string_of_term
        r);
      let e = l972sax_agree_eq flem fr asl r in
      if !hfr_debug then Printf.printf "@@ keep read %.1fs\n%!" (Sys.time() -.
        t1);
      e) reads in
    GEN_REWRITE_TAC DEPTH_CONV eqs (asl,w);;

let l972sax_keep_tac (flem:thm) : tactic =
  l972sax_keep_rw_tac flem THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; ASM_REWRITE_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* The bytes outside the frame of a callee with its window and regions ws.   *)
(* ------------------------------------------------------------------------- *)

let l972sax_agree_eq_ks (flem:thm) (fr:thm) (asl:(string*thm) list) (rd:term) :
  thm
  =
  let sv' = rand rd in
  let compo = rand (rator rd) in
  let cmp = rand compo in
  let (a0,k) = hfr_region_of_cmp cmp in
  let an_th = hfr_addr_norm a0 in
  let a = rhs(concl an_th) in
  let (w,bn) = hfr_ks_frame_parts fr in
  let (b,n) = dest_pair bn in
  let sv = (match concl fr with Comb(Comb(_,s),s') -> s | _ -> failwith
    "frame") in
  let nova = hfr_nov_asl asl in
  let nov1 = TAC_PROOF((nova,
    mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a,k))), w)), l972sax_nov_all) in
  let nov2 = TAC_PROOF((nova,
    mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a,k)), bn)), l972sax_nov_close) in
  let conv_back g = if a = a0 then g else
    TAC_PROOF(([], rand(concl g) |> (fun _ -> failwith "x")), ALL_TAC) in
  ignore conv_back;
  let nov1' = if a = a0 then nov1 else
    TAC_PROOF(([],
      mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                          mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a0,k))), w)),
              REWRITE_TAC[an_th] THEN ACCEPT_TAC nov1) in
  let nov2' = if a = a0 then nov2 else
    TAC_PROOF(([], mk_comb(mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                                  mk_pair(a0,k)), bn)),
              REWRITE_TAC[an_th] THEN ACCEPT_TAC nov2) in
  let inst = SPECL [w; a0; k; b; n; sv; sv'] flem in
  let agree = MP inst (CONJ nov1' (CONJ nov2' fr)) in
  let goal = mk_eq(rd, subst [sv,sv'] rd) in
  TAC_PROOF((asl,goal),
    REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; bytelist;
                COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE; agree;
                REWRITE_RULE [READ_COMPONENT_COMPOSE] agree]);;

let l972sax_keep_rw_ks_tac2 (flem:thm) : tactic =
  fun (asl,w) ->
    let fr = hfr_find_frame asl in
    let sv' = (match concl fr with Comb(Comb(_,_),s') -> s' | _ -> failwith
      "frame") in
    let reads = filter (fun r -> not (hfr_is_region_read r))
                  (setify (find_terms (hfr_is_mem_read sv') w)) in
    let eqs = map (fun r -> l972sax_agree_eq_ks flem fr asl r) reads in
    GEN_REWRITE_TAC DEPTH_CONV eqs (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The closers of the conjuncts about the key schedule: PA, the kept         *)
(* predicates.                                                               *)
(* ------------------------------------------------------------------------- *)

let l972sax_cl_kept (flem:thm) : tactic =
  REWRITE_TAC[s2n_key_schedule_update_kept_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`u0:armstate`; `u1:armstate`] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  hfr_expand_all_tac THEN l972sax_keep_tac flem;;

(* the kept conjuncts stated for the frames of the first three steps:
   !s s'. J s /\ frame s s' ==> J s', with a conditional frame *)

let l972sax_cl_kept2 (flem:thm) : tactic =
  hfr_rw [`sm = word 2:int32`] THEN
  TRY(FIRST
   [hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
              (val (mn:int32)) = 13`];
    hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
              (val (mn:int32)) = 0`]]) THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  (fun (asl,w) ->
    let (vs,_) = strip_forall w in
    (match vs with
       [_;_] -> MAP_EVERY X_GEN_TAC [`u0:armstate`; `u1:armstate`]
     | [_;_;_] -> MAP_EVERY X_GEN_TAC [`rr:int32`; `u0:armstate`;
                                       `u1:armstate`]
     | _ -> failwith "l972x_cl_kept2: variables") (asl,w)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  hfr_expand_all_tac THEN l972sax_keep_tac flem;;

let l972sax_cl_kept3 (flem:thm) : tactic =
  GEN_TAC THEN l972sax_cl_kept flem;;

(* The repaired terms of the glue instance: the key schedule contract
   needs the handshake hashes struct apart from its window (nl) and from the
   regions that it writes (a pure conjunct of Ik), the empty ws for the
   message types without keys, and the postcondition Q with the region state
   at the call as a witness. *)

let l972sax_cipher_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("l972x_cipher_tac: no assumption " ^ name) in
    let env = fnd "env" (fun c -> c = `s2n_srv_env pc imp hs12 sm12 s`) in
    let exsu = fnd "exsu" (fun c -> is_comb c &&
      hfr_is_app "EX" c &&
      can (find_term (fun t -> t = `s2n_static_suites_gcc13_O2`)) c &&
      can (find_term (fun t -> t = `cs:int64`)) c) in
    let r1 = fnd "r1" (fun c -> c = `read (memory :> bytes64 (word_add cs (word
      48))) s = ra`) in
    let r2 = fnd "r2" (fun c -> c = `contained (ra:int64,24) (word (pc +
      1016080),205832)`) in
    let r4 = fnd "r4" (fun c -> c = `read (memory :> bytes64 (word_add ra (word
      0))) s = ciph`) in
    let nov0 = TAC_PROOF((hfr_nov_asl asl, `nonoverlapping (word 0:int64,1)
      (word (pc + 1016080),205832)`),
                         l972sax_nov_close) in
    let th = SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                    `s:armstate`; `cs:int64`; `ra:int64`; `ciph:int64`]
                   S2N_HFR_RA_CIPHER in
    ASSUME_TAC (MP th (end_itlist CONJ [env; exsu; r1; r2; nov0; r4]))
      (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The preparation of the entry state: the stuffers, the bounds, the         *)
(* position fields (copied).                                                 *)
(* ------------------------------------------------------------------------- *)

(* extra preparation of the entry, part 1: the stuffers and the bounds *)
let l972sa_stuffer_tac : tactic =
  fun (asl,w) ->
    let geqs = hfr_geqs asl in
    let sts = filter (fun (_,th) -> hfr_is_app "s2n_int_stuffer" (concl th))
      asl in
    let ths = map (fun (_,th) ->
      REWRITE_RULE geqs (hsl_norm_stuffer_rule th)) sts in
    MAP_EVERY ASSUME_TAC (List.concat (map CONJUNCTS ths)) (asl,w);;

let l972sa_bounds_tac : tactic =
  fun (asl,w) ->
    let bnd = snd (find (fun (_,t) -> concl t = l972sax_bounds_tm) asl) in
    MAP_EVERY ASSUME_TAC (CONJUNCTS (CONV_RULE (DEPTH_CONV GEN_BETA_CONV)
      (REWRITE_RULE [ALL] bnd))) (asl,w);;

(* F4: the bit 8 of the flags *)
let l972sa_bit8_tac : tactic = fun (asl,w) ->
  let b0 = snd (find (fun (_,t) -> concl t =
    `~bit 0 (read (memory :> bytes8 (word_add conn (word 1))) s)`) asl) in
  let th = REWRITE_RULE[S2N_L972SA_BIT8] b0 in
  ASSUME_TAC (REWRITE_RULE (hfr_geqs asl) th) (asl,w);;

(* F5: the hash of the suite is updated *)
let l972sa_upd_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_upd: no assumption " ^ name) in
  let rqf = TAC_PROOF((asl,
    `ALL (\a. ~(rq a = word 0:byte) <=> a = tls_suite_prf cst)
      [1;2;3;4;5;6;7]`),
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  let pvf = fnd "prf" (fun c -> c = `val (alg:int32) = tls_suite_prf cst`) in
  let p45 = fnd "prf45" (fun c -> c = `val (alg:int32) = 4 \/ val alg = 5`) in
  let p45' = REWRITE_RULE [pvf] p45 in
  let upd = MATCH_MP (SPECL [`rq:num->byte`; `tls_suite_prf cst`;
                             `val (alg:int32)`] S2N_HFR_HASH_UPDATED)
              (CONJ p45' rqf) in
  ASSUME_TAC (EQ_MP (SYM upd) pvf) (asl,w);;

(* F6: the trace with the message in flight *)
let l972sa_trace_tac : tactic = fun (asl,w) ->
  let th = TAC_PROOF((asl,
    `tls_srv_trace P cfg ss (APPEND tr [EvMsg F m]) st`),
    REWRITE_TAC[tls_srv_trace] THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      EXISTS_TAC `rs:tls_server_record_event list` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC])  in
  ASSUME_TAC th (asl,w);;

let l972sa_bounds7_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_bounds7: no assumption " ^ name) in
  let trth = fnd "trace" (fun c -> c = `tls_srv_trace P cfg ss (APPEND tr
    [EvMsg F m]) st`) in
  let hl = fnd "hlaw" (fun c -> c = `s2n_hfr_hlaw H HL`) in
  let sz = fnd "sizes" (fun c -> c = `s2n_hash_sizes_law HL`) in
  let ph = fnd "ph" (fun c -> c = `tls_p_H P = (H:tls_hashf)`) in
  let mk a =
    let an = mk_small_numeral a in
    let inst = SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
      `APPEND (tr:tls_ev list) [EvMsg F (m:byte list)]`; `st:tls_server_state`;
      `H:num->byte list->byte list`; `HL:num->num`; an; `wc:int32`]
      S2N_HFR_BSS_LEN in
    let ant = fst (dest_imp (concl inst)) in
    let cs = conjuncts ant in
    let pf c = if c = concl trth then trth else if c = concl hl then hl
      else if c = concl sz then sz else if c = concl ph then ph
      else EQT_ELIM(NUM_REDUCE_CONV c) in
    REWRITE_RULE[TLS_EV_MSGS_APPEND_MSG] (MP inst (end_itlist CONJ (map pf
      cs))) in
  MAP_EVERY ASSUME_TAC (map mk [1;2;3;4;5;6;7]) (asl,w);;

let l972sa_cl_aligned : tactic =
  MATCH_MP_TAC ALIGNED_WORD_SUB THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[aligned; WORD_VAL] THEN CONV_TAC WORD_REDUCE_CONV THEN
    REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_DIVIDES_CONV];;

(* the secrets atom of the drivers' invariant, with no Finished in the trace *)
let l972sa_secrets_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972_secrets: no assumption " ^ name) in
  let geqs = hfr_geqs asl in
  let sd = fnd "secrets" (fun c -> hfr_is_app "s2n_drv_secrets" c) in
  let nf0 = fnd "nfin0" (fun c -> c = `tls_nfin (tls_ev_msgs (tr:tls_ev list))
    = 0`) in
  let th1 = REWRITE_RULE [s2n_drv_secrets] sd in
  let th2 = REWRITE_RULE [nf0; ARITH_EQ; AND_CLAUSES; OR_CLAUSES] th1 in
  let th3 = REWRITE_RULE (geqs @ [s2n_int_secrets; LET_DEF; LET_END_DEF]) th2
    in
  MAP_EVERY ASSUME_TAC (CONJUNCTS th3) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The closers of the conjuncts of the entry goal that do not depend on the  *)
(* message (copied).                                                         *)
(* ------------------------------------------------------------------------- *)

(* the closers of the entry conjuncts of the case A0 *)

let S2N_L972SA_ABS_LEN = prove
 (`!H ms (m:byte list) wc.
     ~(m = []) /\
     (~(tls_hello_retry_request m) \/
      LENGTH ms = 1 /\ tls_hello_retry_request m) /\
     LENGTH (tls_transcript H (APPEND ms [m])) + wc < 2 EXP 64
     ==> LENGTH (s2n_absorbed H ms [EvMsg F m]) + wc < 2 EXP 64`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`H:byte list->byte list`; `ms:(byte list)list`;
                `m:byte list`] S2N_L972SA_BSS_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `LENGTH:byte list->num`) THEN
  REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC);;

(* ALL (\a. LENGTH (if ... absorbed ... ) + val wc < 2 EXP 64) [1;...;7] *)
let l972sa_cl_len : tactic =
  W(fun (asl,w) ->
    if not (can (find_term (fun x -> is_const x && fst(dest_const x) =
                              "s2n_absorbed")) w) then NO_TAC
    else
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THEN
    (COND_CASES_TAC THENL
     [MATCH_MP_TAC S2N_L972SA_ABS_LEN THEN
      REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32; LENGTH] THEN ARITH_TAC]));;

(* the transcript after the message is the bytes absorbed and the message *)
let l972sa_cl_bss : tactic =
  fun (asl,w) ->
    let fnd p = snd (find (fun (_,t) -> p (concl t)) asl) in
    let upd = fnd (fun c -> c = `s2n_conn_hash_updated_gcc13_O2 (rq:num->byte)
                                  (val (alg:int32))`) in
    let msgsne = fnd (fun c -> c = `~(tls_ev_msgs (tr:tls_ev list) = [])`) in
    (REWRITE_TAC[upd; msgsne; TLS_EV_MSGS_APPEND_MSG] THEN
     MATCH_MP_TAC S2N_L972SA_BSS_EQ THEN CONJ_TAC THENL
      [FIRST_ASSUM ACCEPT_TAC; DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC])
    (asl,w);;

(* the secrets type of the message type of the entry *)
let l972sa_cl_stype : tactic =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_disj c &&
       can (find_term (fun x -> x = `sm:int32`)) c &&
       can (find_term (fun x -> is_const x &&
              fst(dest_const x) = "s2n_conn_message_type_gcc13_O2")) c
    then ACCEPT_TAC (CONJUNCT1 (SPEC `val (eds:int32)`
                          (MATCH_MP S2N_L972SA_STYPE0 th)))
         THEN NO_TAC
    else NO_TAC);;

(* the extract secret type is at most 3 *)
let l972sa_cl_est : tactic =
  fun (asl,w) ->
    let fnd p = snd (find (fun (_,t) -> p (concl t)) asl) in
    let sent = `tls_sent_sh (tls_ev_msgs (tr:tls_ev list))` in
    let nf = `tls_nfin (tls_ev_msgs (tr:tls_ev list)) = 0` in
    let nfin0 = fnd (fun c -> c = nf) in
    let i1 = fnd (fun c -> c = mk_imp(mk_neg sent, `val (est:int32) = 0`)) in
    let i2 = fnd (fun c -> is_imp c && lhand c = mk_conj(sent, nf)) in
    (ASM_CASES_TAC sent THENL
      [MP_TAC (CONJUNCT1 (MP i2 (CONJ (ASSUME sent) nfin0))) THEN ARITH_TAC;
       MP_TAC (MP i1 (ASSUME (mk_neg sent))) THEN ARITH_TAC]) (asl,w);;

let l972sa_cl_sp : tactic =
  FIRST_ASSUM(fun th ->
    if (try lhs(concl th) = `read SP s` with Failure _ -> false)
    then REWRITE_TAC[th] THEN CONV_TAC WORD_RULE THEN NO_TAC else NO_TAC);;

let l972sa_cl_sk : tactic =
  hfr_mp_asm `sk <= 24576` THEN ARITH_TAC;;

let l972sa_cl_bit8 : tactic =
  hfr_mp_asm `~bit 8 (cfl:int32)` THEN CONV_TAC TAUT;;

(* the key schedule contract of the message types without keys *)
let l972sa_ks_keys_tac : tactic =
  MATCH_MP_TAC S2N_L972SA_KEYS0 THEN FIRST_ASSUM ACCEPT_TAC;;

let l972sa_ks_close : tactic =
  FIRST (map (fun t -> t THEN NO_TAC)
    [FIRST_ASSUM ACCEPT_TAC; l972sa_ks_keys_tac; hfr_cl_cmode;
      l972sax_entry_close_base]);;

let l972sa_close_hyp : tactic = TRY DISCH_TAC THEN REPEAT CONJ_TAC THEN
  l972sa_ks_close;;

let l972sa_ch_post_rest : tactic =
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_hfr_q] THEN
  SUBGOAL_THEN `read W0 u1 = word 0:int32` ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]
     THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `read W0 u1 = word 0:int32` then REWRITE_TAC[th] else NO_TAC)
      THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `read (memory :> bytes(ka:int64,kl:num)) u1` THEN
    REWRITE_TAC[] THEN l972sax_keep_tac S2N_HFR_FRAME_BYTES_R1;
    ALL_TAC] THEN
  REWRITE_TAC hfr_fin_defs THEN REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  (fun (asl,w) ->
    FIRST_X_ASSUM(fun th ->
      if hfr_is_app "s2n_hfr_fin_hashes" (concl th) then
        MAP_EVERY ASSUME_TAC
          (CONJUNCTS (REWRITE_RULE (hfr_fin_defs @
                                    [ARITH_EQ; COND_CLAUSES]) th))
      else NO_TAC) (asl,w)) THEN
  l972sax_keep_rw_tac S2N_HFR_FRAME_BYTES_R1 THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

let l972sa_ch_post : tactic =
  X_GEN_TAC `u0:armstate` THEN X_GEN_TAC `u1:armstate` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN l972sa_ch_post_rest;;

let l972sa_cl_ks_ch : tactic =
  REWRITE_TAC[s2n_key_schedule_contract_gcc13_O2] THEN
  MAP_EVERY X_GEN_TAC [`rt:int64`; `sp:int64`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "al") (LABEL_TAC "nv")) THEN
  USE_THEN "nv" (fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS (REWRITE_RULE[ALL_APPEND; ALL; MAP] th)))
      THEN
  MP_TAC hfr_wsth_ch THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN l972sa_close_hyp; ALL_TAC] THEN
  hfr_conn_ne THEN
  CONJ_TAC THENL [hfr_ch_pre; CONJ_TAC] THENL [l972sa_ch_post; hfr_ch_frame];;

let l972sa_cl_h4 : tactic =
  fun (asl,w) ->
    let (vs,b) = strip_forall w in
    let hd = hfr_head_name b in
    if hd = "s2n_key_schedule_contract_gcc13_O2" then
      l972sa_cl_ks_ch (asl,w)
    else if hd = "s2n_hfr_pa" then hfr_cl_pa_refl (asl,w)
    else if hd = "s2n_key_schedule_update_kept_gcc13_O2" then
      (if vs = [] then l972sax_cl_kept S2N_HFR_FRAME_BYTES_R4 (asl,w)
       else l972sax_cl_kept3 S2N_HFR_FRAME_BYTES_R4 (asl,w))
    else if vs <> [] && is_imp b then begin
      let (a,_) = dest_imp b in
      if hfr_head_name a = "s2n_handshake_hashes_frame_gcc13_O2" then
        (if can (find_term (fun t -> is_const t &&
              fst(dest_const t) = "s2n_handshake_hashes_ctxs_gcc13_O2")) a
         then hfr_cl_pa_tu (asl,w) else hfr_cl_pa_su (asl,w))
      else l972sax_cl_kept2 S2N_HFR_FRAME_BYTES_R6 (asl,w)
    end
    else failwith "l972_cl_h4";;

let l972sa_entry_close : tactic =
  FIRST [FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
         l972sa_cl_aligned THEN NO_TAC;
         l972sa_cl_sp;
         l972sa_cl_stype;
         l972sa_cl_h4 THEN NO_TAC;
         l972sa_cl_bss THEN NO_TAC;
         l972sa_cl_len THEN NO_TAC;
         l972sa_cl_est THEN NO_TAC;
         l972sa_cl_bit8 THEN NO_TAC;
         l972sa_cl_sk THEN NO_TAC;
         l972sax_entry_close_base];;

let S2N_L972SM_MEASURE = prove
 (`!(inp:byte list) (a:int32) (nx:num) (n:num).
     val a < 30 /\ val a < nx /\ nx <= val a + 2 /\
     32 * LENGTH inp + (32 - val a) = n
     ==> 32 * LENGTH inp + (32 - val (word nx:int32)) < n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  SUBGOAL_THEN `nx MOD 2 EXP 32 = nx` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    REWRITE_TAC[ARITH_RULE `2 EXP 32 = 4294967296`] THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The definitions of the invariant that the facts at the state unfold, and  *)
(* the tactic that gives the facts of the invariant at a state (copied).     *)
(* ------------------------------------------------------------------------- *)

let l972sm_inv_defs =
  [s2n_drv_inv; s2n_drv_core; s2n_drv_mem; s2n_drv_int_core;
   s2n_srv_io_state; s2n_srv_io_sending; s2n_srv_io_ro; s2n_srv_fl_pos;
   s2n_srv_fl_nc; s2n_int_noprot; s2n_srv_pos_ok; s2n_srv_in_status;
     s2n_srv_in_rel; s2n_srv_pending_in;
   s2n_cfg_rel; ALL] @ hfr_inv_defs;;

let l972sm_facts_tac : tactic =
  fun (asl,w) ->
    let geqs = hfr_geqs asl in
    let inv = snd (find (fun (_,th) -> hsl_is_app "s2n_drv_inv" th) asl) in
    let th1 = REWRITE_RULE l972sm_inv_defs inv in
    let th2 = REWRITE_RULE (geqs @ [WORD_ADD_0]) th1 in
    MAP_EVERY ASSUME_TAC (CONJUNCTS th2) (asl,w);;

let S2N_L972SA_FRAME_BYTES_R2 = hfr_mk_frame_bytes `[X18; X30]`;;

(* ------------------------------------------------------------------------- *)
(* The registers that the glue keeps: the frame of the glue changes the      *)
(* registers permitted by the ABI, X18 and X30 only (copied).                *)
(* ------------------------------------------------------------------------- *)

(* the registers that the glue keeps: the frame of the glue changes the      *)
(* registers permitted by the ABI, X18 and X30 only                          *)

let l972sa_regs_keep_th (c:term) : thm =
  let stm = subst [c,`RR:(armstate,int64)component`]
   `!(W:(int64#num)list) (s:armstate) s'.
      (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
       MAYCHANGE (MAP (\r. memory :> bytes r) W)) s s'
      ==> read (RR:(armstate,int64)component) s' = read RR s` in
  let seq_tac =
    MATCH_MP_TAC(prove
     (`!(c:(armstate,int64)component) R1 R2.
         (!s s'. R1 s s' ==> read c s' = read c s) /\
         (!s s'. R2 s s' ==> read c s' = read c s)
         ==> !s s'. (R1 ,, R2) s s' ==> read c s' = read c s`,
      REWRITE_TAC[seq] THEN MESON_TAC[])) THEN CONJ_TAC in
  let keep_tac (asl,w) =
    let c = rand(rator(lhs w)) and s' = rand(lhs w) and s = rand(rhs w) in
    let mth = find (fun th -> match concl th with
        Comb(Comb(Comb(Const("MAYCHANGE",_),_),a),b) -> a = s && b = s'
      | _ -> false) (map snd asl) in
    let cs = rand(rator(rator(concl mth))) in
    if is_comb cs && (try fst(dest_const(fst(strip_comb cs))) = "MAP"
                      with Failure _ -> false) then
      (MP_TAC(ISPECL [c; rand cs; s; s'] (CONJUNCT1
        MAYCHANGE_REGIONS_PRESERVES))
       THEN ANTS_TAC THENL
        [CONJ_TAC THENL [ORTHOGONAL_COMPONENTS_TAC; ACCEPT_TAC mth];
         DISCH_THEN ACCEPT_TAC]) (asl,w)
    else
    let pth = ISPECL [c; cs; s; s'] MAYCHANGE_PRESERVES_ORTHOGONAL_COMPONENT in
    let allth = TAC_PROOF((asl,lhand(lhand(concl pth))),
      REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN ORTHOGONAL_COMPONENTS_TAC) in
    ACCEPT_TAC (MP pth (CONJ allth mth)) (asl,w) in
  prove(stm,
    GEN_TAC THEN
    MATCH_MP_TAC(MESON[]
     `(!s s'. (R:armstate->armstate->bool) s s' ==>
       read (RR:(armstate,int64)component) s' = read RR s)
      ==> (!s s'. R s s' ==> read RR s' = read RR s)`) THEN
    REWRITE_TAC[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    REPEAT seq_tac THEN REPEAT GEN_TAC THEN DISCH_TAC THEN keep_tac);;

let l972sa_regs_keep_ths =
  map (fun r -> (r, l972sa_regs_keep_th r))
    [`X19`; `X20`; `X21`; `X22`; `X23`; `X24`; `X25`; `X26`; `X27`; `X28`;
     `X29`; `SP`];;

(* ------------------------------------------------------------------------- *)
(* The registers, the loaded code and the saved registers at the return      *)
(* (copied).                                                                 *)
(* ------------------------------------------------------------------------- *)

(* the registers, the loaded code and the saved registers at the return *)

let l972sa_loaded_tac : tactic =
  fun (asl,w) ->
    let l = `s2n_tls_libs2n_gcc13_O2_mc` in
    let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
    let n = rhs(concl lth) in
    let pre = snd(find (fun (_,t) -> concl t =
      `aligned_bytes_loaded s (word pc:int64) s2n_tls_libs2n_gcc13_O2_mc`)
      asl) in
    let th1 = MP (SPECL [l; n] aligned_bytes_loaded_update) lth in
    let th2 = SPECL [`s:armstate`; `word pc:int64`] th1 in
    let th3 = SPEC `s':armstate` (MP th2 pre) in
    (MATCH_MP_TAC th3 THEN l972sax_keep_tac S2N_L972SA_FRAME_BYTES_R2)
      (asl,w);;

let l972sa_regs_post_tac : tactic = fun (asl,w) ->
  let fr = hfr_find_frame asl in
  let wl = hfr_frame_regions fr in
  let keeps = map (fun (r,th) ->
    MP (REWRITE_RULE [MAP]
          (SPECL [wl; `s:armstate`; `s':armstate`] th)) fr)
    l972sa_regs_keep_ths in
  (REWRITE_TAC[s2n_imw_regs] THEN REPEAT CONJ_TAC THEN
   FIRST [l972sa_loaded_tac;
          (REWRITE_TAC keeps THEN FIRST_ASSUM ACCEPT_TAC);
          l972sax_keep_tac S2N_L972SA_FRAME_BYTES_R2]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The failure exits of the tail (copied).                                   *)
(* ------------------------------------------------------------------------- *)

(* the failure exits of the tail *)

let l972sa_inv_abs_tac : tactic = fun (asl,w) ->
  let inv = snd(find (fun (_,t) -> try
    fst(dest_const(fst(strip_comb(concl t)))) = "s2n_drv_inv" with
    Failure _ -> false) asl) in
  let th = REWRITE_RULE [s2n_drv_inv; s2n_drv_core] inv in
  let cs = CONJUNCTS th in
  let pick nm = find (fun t -> try
    fst(dest_const(fst(strip_comb(concl t)))) = nm with Failure _ -> false) cs
      in
  MAP_EVERY ASSUME_TAC [pick "tls_inv_abs"; pick "tls_head_ok"] (asl,w);;

let l972sa_fail_step_tac : tactic =
  EXISTS_TAC `s2n_imw_with_S (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp)
                (S:byte list)` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMW_STEP_FAILED_S THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[tls_g_S; TLS_IS_PREFIX_REFL];
      REWRITE_TAC[tls_g_S] THEN
      FIRST_ASSUM(fun th ->
        if (try lhs(concl th) = `S:byte list` &&
                fst(dest_const(fst(strip_comb(rhs(concl th))))) = "tls_g_wire"
            with Failure _ -> false)
        then GEN_REWRITE_TAC LAND_CONV [th] THEN
             REWRITE_TAC[TLS_IS_PREFIX_REFL]
        else NO_TAC)];
    REWRITE_TAC[S2N_IMW_WITH_S_FIELDS; tls_g_inp] THEN
    l972sax_keep_tac S2N_L972SA_FRAME_BYTES_R2;
    REWRITE_TAC[S2N_IMW_WITH_S_FIELDS; tls_g_S] THEN
    l972sax_keep_tac S2N_L972SA_FRAME_BYTES_R2];;

(* ------------------------------------------------------------------------- *)
(* The success exit of the tail (copied).                                    *)
(* ------------------------------------------------------------------------- *)

(* the success exit of the tail *)

let l972sa_ag_thm (asl:(string*thm) list) : thm =
  let fr = hfr_find_frame asl in
  let wl = hfr_frame_regions fr in
  let tm = hfr_ag_term wl in
  TAC_PROOF((asl, tm),
    X_GEN_TAC `a:int64` THEN DISCH_TAC THEN
    FIRST_ASSUM(fun nv ->
      let ag = MP (REWRITE_RULE [MAP]
                    (ISPECL [wl; `a:int64`; `1`; `s:armstate`; `s':armstate`]
                       S2N_L972SA_FRAME_BYTES_R2))
                  (CONJ nv fr) in
      REWRITE_TAC[bytes8; COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE; ag;
                  REWRITE_RULE [READ_COMPONENT_COMPOSE] ag]));;

(* ------------------------------------------------------------------------- *)
(* The kept parts of the invariant at the final state (copied).              *)
(* ------------------------------------------------------------------------- *)

(* the kept parts of the invariant at the final state *)

let l972sa_kblind_args =
  [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`; `sk:num`;
   `130960`; `stackpointer:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
   `ka:int64`; `kl:num`; `blocked:int64`; `io:int64`; `iol:num`;
   `eloc:int64`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`;
   `pkv:num->int64->num option`; `mds:num->int64`;
   `mdr:num->int64->num->byte list->bool`; `blkv:num->int64->num option`;
   `aeadv:num->int64->(num#byte list)option`; `cipv:num->int64->C option`;
   `kv:num->int64->kex_obj option`; `P:tls_prims`; `cfg:tls_cfg`;
   `conn:int64`; `recvf:int64`; `sendf:int64`; `rctx:int64`; `sctx:int64`;
   `inpf:num->byte list`; `outpf:num->byte list`; `h1:H`;
   `TlsGhost ss tr [EvMsg F m] ri ro R rest S inp`;
   `s:armstate`; `s':armstate`];;

let S2N_L972SA_BIT2_251 = prove
 (`!f:byte. ~bit 2 (word_and f (word 251))`,
  GEN_TAC THEN BITBLAST_TAC);;

(* the flags byte of out after the wipe: the bits 0 and 1 as they were, the *)
(* bit 2 (tainted) clear                                                    *)
let l972sa_oflags_tac : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  let post = snd (find (fun (_,t) -> concl t = `read (memory :> bytes8
      (word_add conn (word 1788))) s' = word_and ofl (word 251)`) asl) in
  let g = `s2n_l972k_oflags conn s s'` in
  let th = TAC_PROOF((asl,g),
    REWRITE_TAC[s2n_l972k_oflags; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    REWRITE_TAC (post :: geqs @ [S2N_HFR_BIT251; S2N_L972SA_BIT2_251])) in
  ASSUME_TAC th (asl,w);;

(* the generic keep: the reads of the final state outside the frame of the  *)
(* glue are those of the entry state, and the region at the return is that  *)
(* of the entry for the decoders                                            *)
let l972saa_keep_round (flem:thm) : tactic =
  fun (asl,w) ->
    let fr = hfr_find_frame asl in
    let reads = hfr_inner_reads `s':armstate` w in
    let eqs = mapfilter (fun r -> l972sax_agree_eq flem fr asl r) reads in
    if eqs = [] then failwith "l972a_keep_round: no progress" else
    GEN_REWRITE_TAC DEPTH_CONV (eqs @ hfr_geqs asl) (asl,w);;

let l972saa_keep_iter_tac (flem:thm) : tactic =
  TRY hfr_post_rw_tac THEN REPEAT (l972saa_keep_round flem);;

let l972sa_inv_unfold_defs = hfr_inv_defs @ [s2n_drv_inv; s2n_drv_core;
  s2n_drv_mem; s2n_drv_int_core; s2n_drv_secrets; s2n_srv_pos_ok;
  s2n_srv_hs_in; s2n_cfg_rel; s2n_srv_io_state; s2n_srv_io_sending;
  s2n_srv_io_ro; s2n_srv_fl_pos; s2n_srv_fl_nc; s2n_int_noprot;
  s2n_srv_io_ccs];;

let l972sa_cfg_facts_tac : tactic = fun (asl,w) ->
  let th = snd (find (fun (_,t) ->
    hfr_has_head "s2n_cfg_rel" t &&
    can (find_term (fun x -> x = `s':armstate`)) (concl t)) asl) in
  let th' = REWRITE_RULE (l972sa_inv_unfold_defs @ [APPEND_NIL; ALL]) th in
  MAP_EVERY ASSUME_TAC (hfr_conjs th') (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The heap of the glue post with the carved representation (copied).        *)
(* ------------------------------------------------------------------------- *)

(* the heap of the glue post: h' with the carved representation *)

let l972sa_carve_bl =
  `[conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
    sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
    iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)]`;;

(* the six block pointers are pairwise different (their blocks are apart) *)
let l972sa_ne_tac : tactic = fun (asl,w) ->
  let sz = map (subst [`val(hsize:int32)`,`hsz:num`;
                       `val(osize:int32)`,`osz:num`]) l972sa_blk_sizes in
  let pairs = (let rec pairs l = match l with
      [] -> []
    | x::t -> map (fun y -> (x,y)) t @ pairs t in
    pairs (zip l972sa_blk_ptrs sz)) in
  let pos_tac (x:term) : tactic =
    if is_numeral x then ARITH_TAC
    else if x = `val(hsize:int32)` then
      FIRST_ASSUM(fun th -> if concl th = `17413 <= val (hsize:int32)` then
        MP_TAC th THEN ARITH_TAC else NO_TAC)
    else
      FIRST_ASSUM(fun th -> if concl th = `22 <= val (osize:int32)` then
        MP_TAC th THEN ARITH_TAC else NO_TAC) in
  let ne ((a,an),(b,bn)) =
    let g = mk_neg(mk_eq(a,b)) in
    TAC_PROOF((asl,g),
      MATCH_MP_TAC(SPECL [a; an; b; bn] S2N_L972SA_NOV_NE) THEN
      REPEAT CONJ_TAC THENL
       [pos_tac an; pos_tac bn;
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN
                FIRST_ASSUM ACCEPT_TAC)]]) in
  let ths = List.concat (map (fun (x,y) ->
    let t = ne (x,y) in [t; MATCH_MP S2N_HFR_NE_SYM t]) pairs) in
  MAP_EVERY ASSUME_TAC ths (asl,w);;

(* h' of the carved model is a heap of the allocator with the blocks live *)
let l972sa_heap_tac : tactic = fun (asl,w) ->
  let carves = list_mk_icomb "s2n_hsee_carves_repr"
    [`heap_repr:H->armstate->bool`; `live:H->(int64#num)list`; l972sa_carve_bl]
      in
  let hr = snd(find (fun (_,t) -> try
    let c = concl t in
    c = list_mk_comb(carves, [`h':H`; `s':armstate`]) with Failure _ -> false)
    asl) in
  let pw = TAC_PROOF((asl, subst [l972sa_carve_bl,`bl:(int64#num)list`]
    `PAIRWISE (\x y:int64. ~(x = y)) (MAP FST (bl:(int64#num)list))`),
    REWRITE_TAC[MAP; PAIRWISE; ALL; FST] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[ALL] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM(fun th ->
             if is_neg(concl th) then ACCEPT_TAC (MATCH_MP S2N_HFR_NE_SYM th)
             else NO_TAC)]) in
  let rth = SPECL [l972sa_carve_bl; `heap_repr:H->armstate->bool`;
                   `live:H->(int64#num)list`; `h':H`; `s':armstate`]
              S2N_HSEE_CARVES_REPR in
  let both = EQ_MP (MP rth pw) hr in
  let fs = CONJUNCTS (CONV_RULE(DEPTH_CONV GEN_BETA_CONV)
    (REWRITE_RULE[ALL] both)) in
  MAP_EVERY ASSUME_TAC fs (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The fields of the connection and the position after the message (copied). *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SA_VAL_WORD2 = prove
 (`val(word 2:int32) = 2`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The dispatcher of the atoms of the invariant at the final state (copied). *)
(* ------------------------------------------------------------------------- *)

(* the dispatcher of the atoms of the invariant at the final state *)

let l972saa_keep_dec0 (flem:thm) : tactic =
  REPEAT (l972saa_keep_round flem) THEN
  (fun (asl,w) ->
     GEN_REWRITE_TAC DEPTH_CONV (hfr_dec_eqs asl @ hfr_geqs asl) (asl,w));;

(* ------------------------------------------------------------------------- *)
(* An empty region changes nothing: the frame of a list of regions that has  *)
(* one of length 0 is the frame of the list without it.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SM_W0 = prove
 (`!(a:int64) y (m:int64->byte). write (bytes(a,0)) y m = m`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `a:int64` (CONJUNCT1 ASSIGNS_BYTES)) THEN
  REWRITE_TAC[FUN_EQ_THM; ASSIGNS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`m:int64->byte`;
    `write (bytes(a:int64,0)) y (m:int64->byte)`]) THEN
  MESON_TAC[]);;

let S2N_L972SM_WR_MEM = prove
 (`!s:armstate. write memory (read memory s) s = s`,
  MATCH_MP_TAC armstate_INDUCT THEN REWRITE_TAC[armstate_COMPONENTS]);;

let S2N_L972SM_ASSIGNS0 = prove
 (`!a:int64. ASSIGNS (memory :> bytes(a,0)) = (=)`,
  GEN_TAC THEN
  REWRITE_TAC[ASSIGNS_THM; FUN_EQ_THM; WRITE_COMPONENT_COMPOSE;
              S2N_L972SM_W0; S2N_L972SM_WR_MEM] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The frames of lists of regions: the frame of a list is subsumed by that   *)
(* of a list that contains each of its regions in one of its regions; so is  *)
(* the frame of the carved regions by that of the regions of the allocator.  *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SM_REGIONS_SUBSUMED = prove
 (`!(l1:(int64#num)list) (l2:(int64#num)list).
     ALL (\r. EX (contained r) l2) l1
     ==> MAYCHANGE (MAP (\r. memory :> bytes r) l1) subsumed
         MAYCHANGE (MAP (\r. memory :> bytes r) l2)`,
  LIST_INDUCT_TAC THEN X_GEN_TAC `l2:(int64#num)list` THEN
  REWRITE_TAC[ALL; MAP; MAYCHANGE] THENL
   [REWRITE_TAC[MAYCHANGE_REGIONS_ID];
    STRIP_TAC THEN MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
    REPEAT CONJ_TAC THENL
     [MATCH_ACCEPT_TAC MAYCHANGE_REGIONS_IDEMPOT;
      POP_ASSUM_LIST(fun ths -> MP_TAC(el 1 ths)) THEN
      SPEC_TAC(`h:int64#num`,`r:int64#num`) THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let S2N_L972SM_CARVES_SUB = prove
 (`!(bl:(int64#num)list) (R:(int64#num)list).
     ALL (nonoverlapping (word 0:int64,1)) R /\ s2n_hsee_carves_ok bl
     ==> MAYCHANGE (MAP (\r. memory :> bytes r) (s2n_hsee_carves bl R))
         subsumed MAYCHANGE (MAP (\r. memory :> bytes r) R)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_L972SM_REGIONS_SUBSUMED THEN
  MATCH_MP_TAC S2N_HSEE_CARVES_ALL_EX THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A byte of a block that two states hold with the same contents is the same *)
(* byte in the two states (the live blocks of the allocator keep their       *)
(* contents through the calls of the tail).                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SM_BYTE_OF_BLOCK = prove
 (`!(b:int64) n (a:int64) (s:armstate) (s':armstate).
     contained (a,1) (b,n) /\
     read (memory :> bytes(b,n)) s' = read (memory :> bytes(b,n)) s
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALLOC_IB_CONTAINED_BYTE] THEN STRIP_TAC THEN
  ABBREV_TAC `k = val(word_sub (a:int64) b)` THEN
  SUBGOAL_THEN `a = word_add (b:int64) (word k)` SUBST1_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[WORD_VAL] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m:int64->byte. read (bytes(word_add b (word k),1)) m =
                    (read (bytes(b,n)) m DIV 2 EXP (8 * k)) MOD 2 EXP 8`
   ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[READ_BYTES_DIV] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
      [ARITH_RULE `2 EXP 8 = 2 EXP (8 * 1)`] THEN
    REWRITE_TAC[READ_BYTES_MOD] THEN
    SUBGOAL_THEN `MIN (n - k) 1 = 1` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[bytes8; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `read (bytes(b,n)) (read memory (s':armstate)) =
                read (bytes(b,n)) (read memory (s:armstate))`
    (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `read (memory :> bytes(b:int64,n)) s' =
               read (memory :> bytes(b,n)) (s:armstate)` THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

(* the live blocks have distinct addresses *)
let S2N_L972SM_PW_BASE = prove
 (`!(l:(int64#num)list) x y.
     PAIRWISE (\(p:int64,m:num) (q:int64,n:num). ~(p = q)) l /\
     MEM x l /\ MEM y l /\ FST x = FST y ==> x = y`,
  SUBGOAL_THEN `(\(p:int64,m:num) (q:int64,n:num). ~(p = q)) =
                (\a:int64#num b:int64#num. ~(FST a = FST b))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]; ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM; ALL] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  STRIP_TAC THEN ASM_MESON_TAC[]);;

(* a byte in a live block of the real heap: either the contents of the block *)
(* are kept (the blocks of the carved model, whose contents the glue keeps), *)
(* or the byte is in one of the carved blocks and apart from the carved      *)
(* regions *)
let S2N_L972SM_LIVE_AGREE2 = prove
 (`!(live:H->(int64#num)list) (h:H) (bl:(int64#num)list)
    (R:(int64#num)list) (cont:int64#num->num) (a:int64)
    (s:armstate) (s':armstate).
     EX (contained (a,1)) (live h) /\
     PAIRWISE (\(p:int64,m:num) (q:int64,n:num). ~(p = q)) (live h) /\
     ALL (\x. MEM x (live h)) bl /\
     ALL (nonoverlapping (word 0:int64,1)) R /\ s2n_hsee_carves_ok bl /\
     ALL (\blk. read (memory :> bytes blk) s' = cont blk)
         (s2n_hsee_carves_live live bl h) /\
     ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h)
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s \/
         ALL (nonoverlapping (a,1)) (s2n_hsee_carves bl R)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN STRIP_TAC THEN
  ASM_CASES_TAC `MEM (FST (x:int64#num)) (MAP FST (bl:(int64#num)list))` THENL
   [DISJ2_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `y:int64#num` STRIP_ASSUME_TAC o
      REWRITE_RULE[MEM_MAP] o
      check (fun th -> concl th =
        `MEM (FST (x:int64#num)) (MAP FST (bl:(int64#num)list))`)) THEN
    SUBGOAL_THEN `MEM (y:int64#num) ((live:H->(int64#num)list) (h:H))`
      ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL_MEM]; ALL_TAC] THEN
    SUBGOAL_THEN `x:int64#num = y` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_L972SM_PW_BASE THEN
      EXISTS_TAC `(live:H->(int64#num)list) (h:H)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> concl th = `x:int64#num = y`)) THEN
    MP_TAC(SPECL [`bl:(int64#num)list`; `R:(int64#num)list`;
                  `FST(y:int64#num)`; `SND(y:int64#num)`]
             S2N_HSEE_CARVES_BLOCK) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[PAIR]; ALL_TAC] THEN
    REWRITE_TAC[PAIR] THEN
    MATCH_MP_TAC MONO_ALL THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `y:int64#num` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      if (try fst(dest_const(fst(strip_comb(concl th)))) = "nonoverlapping"
          with Failure _ -> false)
      then ACCEPT_TAC(PURE_ONCE_REWRITE_RULE[S2N_HFR_NOV_SYM] th)
      else NO_TAC);
    DISJ1_TAC THEN
    SUBGOAL_THEN `MEM (x:int64#num)
                   (s2n_hsee_carves_live live (bl:(int64#num)list) (h:H))`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[S2N_HSEE_CARVES_LIVE]; ALL_TAC] THEN
    SUBGOAL_THEN `read (memory :> bytes x) (s':armstate) =
                  read (memory :> bytes x) s` MP_TAC THENL
     [ASM_MESON_TAC[ALL_MEM]; ALL_TAC] THEN
    UNDISCH_TAC `contained (a:int64,1) x` THEN
    SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC S2N_L972SM_BYTE_OF_BLOCK THEN
    MAP_EVERY EXISTS_TAC [`p1:int64`; `p2:num`] THEN
    ASM_REWRITE_TAC[]]);;

(* the state facts of the AFTER goal: the conjuncts of its antecedent as     *)
(* assumptions                                                               *)
let l972sm_after_start_tac : tactic =
  X_GEN_TAC `s:armstate` THEN X_GEN_TAC `s':armstate` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else
      NO_TAC));;

(* the frame of the kept hypotheses of my glue has two lists of regions, the *)
(* explicit ones and those of the allocator: the sequence of the two is the  *)
(* frame of the concatenation                                                *)
let S2N_L972SM_MC_APPEND = prove
 (`!(l1:((armstate,num)component)list) l2.
     MAYCHANGE l1 ,, MAYCHANGE l2 = MAYCHANGE (APPEND l1 l2)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972SM_MC_MAP_APPEND = prove
 (`!l1 l2. MAYCHANGE (MAP (\r. memory :> bytes r) l1) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) l2) =
           MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND l1 l2))`,
  REWRITE_TAC[MAP_APPEND; S2N_L972SM_MC_APPEND]);;

(* the disjointness of the carved allocator regions from the fixed regions   *)
(* of the environment, as ALL facts the keep closers find by assumption *)
let l972sm_carves_apart_tac : tactic = fun (asl,w) ->
  let regions = `regions:(int64#num)list` in
  let carves = `s2n_hsee_carves
    [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
     sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
     iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)] regions` in
  let blk = rand (rator carves) in
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972fn_carves_apart: no assumption " ^ name)
    in
  let ok = fnd "ok" (fun c -> c = mk_comb(`s2n_hsee_carves_ok`,blk)) in
  let z = fnd "z" (fun c -> c =
    `ALL (nonoverlapping (word 0:int64,1)) (regions:(int64#num)list)`) in
  let have = mapfilter (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),x)),r)
        when r = carves -> x
    | _ -> failwith "no") asl in
  let ths = mapfilter (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),x)),r)
        when r = regions && not (mem x have) ->
          let (c,k) = dest_pair x in
          MP (SPECL [blk; regions; c; k] S2N_HSEE_CARVES_APART)
             (CONJ z (CONJ ok th))
    | _ -> failwith "no") asl in
  MAP_EVERY ASSUME_TAC ths (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The AFTER goal of the server's Finished: the frame of the glue has the    *)
(* explicit regions and the regions of the allocator with those of the key   *)
(* schedule: they are merged into one list of regions (the explicit ones     *)
(* first), so that the agreement lemma of the frames of one list applies.    *)
(* ------------------------------------------------------------------------- *)

let l972sm_mc_merge_th (comps:term) (w2:term) : thm =
  let regs = map (fun c -> rand (rand c)) (dest_list comps) in
  let w1 = mk_list(regs,`:int64#num`) in
  let tmpl = `MAYCHANGE (cs:((armstate,num)component)list) ,,
              MAYCHANGE (MAP (\r. memory :> bytes r) (w2:(int64#num)list)) =
              MAYCHANGE (MAP (\r. memory :> bytes r)
                (APPEND (w1:(int64#num)list) w2))` in
  let eq = subst [comps,`cs:((armstate,num)component)list`;
                  w1,`w1:(int64#num)list`;
                  w2,`w2:(int64#num)list`] tmpl in
  prove(eq, REWRITE_TAC[GSYM S2N_L972SM_MC_MAP_APPEND; MAP]);;

(* the merged frame: the glue frame is PERMITTED ,, MAYCHANGE regs ,,        *)
(* MAYCHANGE [explicit] ,, MAYCHANGE (MAP f W2)                              *)
let l972sm_frame_merge_tac : tactic = fun (asl,w) ->
  let fr = hfr_find_frame asl in
  let rec find_pair t = match t with
      Comb(Comb(Const(",,",_),a),b) ->
        (match a,b with
           Comb(Const("MAYCHANGE",_),l),
           Comb(Const("MAYCHANGE",_),Comb(Comb(Const("MAP",_),_),w2))
             when is_list l && dest_list l <> [] &&
                  can (find_term (fun x -> x = `memory`)) (hd (dest_list l))
             -> Some (l,w2)
         | _ -> find_pair b)
    | _ -> None in
  let pair = find_pair (rator (rator (concl fr))) in
  (match pair with
     None -> ALL_TAC (asl,w)
   | Some (comps,w2) ->
       let eq = l972sm_mc_merge_th comps w2 in
       let fr' = PURE_REWRITE_RULE [eq] fr in
       (FIRST_X_ASSUM(fun th -> if th = fr then ALL_TAC else NO_TAC) THEN
        ASSUME_TAC fr') (asl,w));;

(* the regions of the frame of the glue that lie in a block of the carve are *)
(* in the regions of the allocator (and in its live blocks)                  *)
let l972sm_blocks6 =
  [`(hs:int64,s2n_handshake_hashes_size)`; `(conn:int64,s2n_connection_size)`;
   `(sec:int64,s2n_crypto_parameters_size)`;
   `(iodata:int64,val(hsize:int32))`; `(obdata:int64,val(osize:int32))`;
   `(config:int64,s2n_config_size)`];;

let l972sm_cont_tac : tactic =
  FIRST [REWRITE_TAC[CONTAINED; LT] THEN NO_TAC; hfr_cont_leaf];;

let l972sm_frame_regs (asl:(string*thm) list) : term list =
  let fr = hfr_find_frame asl in
  let wl = hfr_frame_regions fr in
  let rec flat_app t = match t with
      Comb(Comb(Const("APPEND",_),a),b) ->
        (match a with
           Comb(Const("s2n_hsee_carves",_),_) |
             Comb(Comb(Const("s2n_hsee_carves",_),_),_) -> flat_app b
         | _ -> flat_app a @ flat_app b)
    | _ -> if is_list t then dest_list t else [] in
  flat_app wl;;

let l972sm_ex_tac : tactic = fun (asl,w) ->
  let regs = l972sm_frame_regs asl in
  let nasl = hfr_nov_asl asl in
  let exb blk = snd (find (fun (_,t) -> concl t =
    mk_comb(mk_comb(`EX:(int64#num->bool)->(int64#num)list->bool`,
                    mk_comb(`contained:int64#num->int64#num->bool`,blk)),
            `regions:(int64#num)list`)) asl) in
  let mk r =
    tryfind (fun blk ->
      let c = mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,r),blk) in
      let th = TAC_PROOF((nasl,c), l972sm_cont_tac) in
      MATCH_MP S2N_HFR_EX_SUB (CONJ (exb blk) th)) l972sm_blocks6 in
  let ths = mapfilter mk regs in
  MAP_EVERY ASSUME_TAC ths (asl,w);;

let l972sm_live_tac : tactic = fun (asl,w) ->
  let regs = l972sm_frame_regs asl in
  let nasl = hfr_nov_asl asl in
  let memb blk = snd (find (fun (_,t) -> concl t =
    mk_comb(mk_comb(`MEM:(int64#num)->(int64#num)list->bool`,blk),
            `(live:H->(int64#num)list) h1`)) asl) in
  let mk r =
    tryfind (fun blk ->
      let c = mk_comb(mk_comb(`contained:int64#num->int64#num->bool`,r),blk) in
      let th = TAC_PROOF((nasl,c), l972sm_cont_tac) in
      MATCH_MP S2N_HFR_EX_SUB (CONJ (MATCH_MP S2N_HFR_MEM_EX (memb blk)) th))
      l972sm_blocks6 in
  let ths = mapfilter mk regs in
  MAP_EVERY ASSUME_TAC ths (asl,w);;

(* the frame goal of the AFTER: the frame of the lift from that of the glue, *)
(* with the allocator part of the glue frame split into the carved regions *)
(* and the regions of the key schedule *)
let l972sm_sub_leaf_tac =
  let cont_tac =
    ALLOC_CONTAINED_TAC ORELSE
    (REWRITE_TAC[S2N_L972SA_SUBSUB] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     MATCH_MP_TAC S2N_HFR_MIDWIN2 THEN CONJ_TAC THEN ARITH_TAC) ORELSE
    (MATCH_MP_TAC S2N_HFR_SUBWIN THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN cont_tac in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (MATCH_MP_TAC S2N_L972SM_CARVES_SUB THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let l972sm_sub_tac idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> l972sm_sub_leaf_tac g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let l972sm_frame_goal_tac : tactic =
  fun (asl,w) ->
    let s = rand(rator w) and s' = rand w in
    let tr = snd(find (is_frame_between s s' o snd) asl) in
    let tr' = REWRITE_RULE [GSYM S2N_L972SM_MC_MAP_APPEND; MAP] tr in
    let fc = rator(rator w) in
    let idem = S2N_HSL_FRAME_IDEMPOT_RULE fc in
    (MATCH_MP_TAC MONOTONE_FRAME THEN
     EXISTS_TAC (rator(rator(concl tr'))) THEN
     CONJ_TAC THENL [ACCEPT_TAC tr'; l972sm_sub_tac idem]) (asl,w);;

(* the empty regions of the frame of the glue are dropped from the merged   *)
(* list (the nonoverlap closers have no case for an empty second region)    *)
let l972sm_drop_empty_tac : tactic = fun (asl,w) ->
  let fr = hfr_find_frame asl in
  let wl = hfr_frame_regions fr in
  (match wl with
     Comb(Comb(Const("APPEND",_),w1),w2) when is_list w1 ->
       let regs = dest_list w1 in
       let is_empty r = (try rand r = `0` with Failure _ -> false) in
       if not (exists is_empty regs) then ALL_TAC (asl,w) else
       let w1' = mk_list(filter (fun r -> not (is_empty r)) regs,`:int64#num`)
         in
       let f = `\r:int64#num. memory :> bytes r` in
       let mk w1x = mk_comb(`MAYCHANGE:((armstate,num)component)list->
                              armstate->armstate->bool`,
                            mk_comb(mk_comb(`MAP:((int64#num)->
                               (armstate,num)component)->(int64#num)list->
                               ((armstate,num)component)list`,f),
                              mk_comb(mk_comb(`APPEND:(int64#num)list->
                                (int64#num)list->(int64#num)list`,w1x),w2))) in
       let eq = prove(mk_eq(mk w1,mk w1'),
         REWRITE_TAC[GSYM S2N_L972SM_MC_MAP_APPEND; MAP; MAYCHANGE;
                     S2N_L972SM_ASSIGNS0; SEQ_ID]) in
       let fr' = PURE_REWRITE_RULE [eq] fr in
       (FIRST_X_ASSUM(fun th -> if th = fr then ALL_TAC else NO_TAC) THEN
        ASSUME_TAC fr') (asl,w)
   | _ -> ALL_TAC (asl,w));;

(* the message number of the final state: the value of the glue's post with  *)
(* the state machine and the mode substituted                                *)
let l972sm_d0_mn : tactic =
  FIRST_ASSUM(fun th ->
    if (try lhs(concl th) = `read (memory :> bytes32 (word_add conn
                              (word 2032))) s'`
        with Failure _ -> false) &&
       (try can (find_term (fun x -> is_const x && fst(dest_const x) =
         "s2n_advance_message_next_gcc13_O2")) (rhs(concl th)) with Failure _
          -> false)
    then MP_TAC th else NO_TAC) THEN
  hfr_rw [`sm = word 2:int32`; `cmode = word 0:int32`;
          `htype = word t0:int32`; `mn = word m0:int32`] THEN
  DISCH_THEN ACCEPT_TAC;;

(* ------------------------------------------------------------------------- *)
(* A live block that the glue does not carve keeps its contents: a field of  *)
(* 8 bytes or a prefix of the block is as at the entry. A block of the heap  *)
(* with an address that is none of those of the carved blocks is one of the  *)
(* blocks whose contents the glue keeps (the post of the glue).              *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SM_PREFIX_OF_BLOCK = prove
 (`!(b:int64) bn k (s:armstate) (s':armstate).
     k <= bn /\ read (memory :> bytes(b,bn)) s' = read (memory :> bytes(b,bn))
       s
     ==> read (memory :> bytes(b,k)) s' = read (memory :> bytes(b,k)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m:int64->byte. read (bytes(b,k)) m =
                    read (bytes(b,bn)) m MOD 2 EXP (8 * k)`
   ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[READ_BYTES_MOD] THEN
    SUBGOAL_THEN `MIN bn k = k` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `read (memory :> bytes(b:int64,bn)) s' =
               read (memory :> bytes(b,bn)) (s:armstate)` THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN DISCH_THEN SUBST1_TAC THEN
  REFL_TAC);;

let S2N_L972SM_FIELD64_OF_BLOCK = prove
 (`!(b:int64) bn k (s:armstate) (s':armstate).
     k + 8 <= bn /\
     read (memory :> bytes(b,bn)) s' = read (memory :> bytes(b,bn)) s
     ==> read (memory :> bytes64 (word_add b (word k))) s' =
         read (memory :> bytes64 (word_add b (word k))) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!m:int64->byte. read (bytes(word_add b (word k),8)) m =
                    (read (bytes(b,bn)) m DIV 2 EXP (8 * k)) MOD 2 EXP (8 * 8)`
   ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
    SUBGOAL_THEN `MIN (bn - k) 8 = 8` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[bytes64; READ_COMPONENT_COMPOSE; asword; through; read] THEN
  AP_TERM_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `read (bytes(b,bn)) (read memory (s':armstate)) =
                read (bytes(b,bn)) (read memory (s:armstate))`
    (fun th -> REWRITE_TAC[th]) THEN
  UNDISCH_TAC `read (memory :> bytes(b:int64,bn)) s' =
               read (memory :> bytes(b,bn)) (s:armstate)` THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE]);;

let S2N_L972SM_LIVE_BLOCK_KEPT = prove
 (`!(live:H->(int64#num)list) (h:H) (bl:(int64#num)list)
    (cont:int64#num->num) (b:int64) bn (s:armstate) (s':armstate).
     MEM (b,bn) (live h) /\ ~MEM b (MAP FST bl) /\
     ALL (\blk. read (memory :> bytes blk) s' = cont blk)
         (s2n_hsee_carves_live live bl h) /\
     ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h)
     ==> read (memory :> bytes(b,bn)) s' = read (memory :> bytes(b,bn)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (b:int64,bn:num) (s2n_hsee_carves_live
                  (live:H->(int64#num)list) (bl:(int64#num)list) (h:H))`
    ASSUME_TAC THENL
   [ASM_REWRITE_TAC[S2N_HSEE_CARVES_LIVE; FST]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(b:int64,bn:num)` o check (fun th ->
    is_forall (concl th) &&
    can (find_term (fun t -> t = `s':armstate`)) (concl th))) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(b:int64,bn:num)` o check (fun th ->
    is_forall (concl th) &&
    not (can (find_term (fun t -> t = `s':armstate`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* the live blocks after the call (the heap of the carved model) are those  *)
(* of the entry: the carved blocks are live in both, and the others are the *)
(* blocks of the carved heaps, which are equal                              *)
let S2N_L972SM_LIVE_IFF = prove
 (`!(live:H->(int64#num)list) (h1:H) (h':H) (bl:(int64#num)list).
     PAIRWISE (\(p:int64,m:num) (q:int64,n:num). ~(p = q)) (live h1) /\
     PAIRWISE (\(p:int64,m:num) (q:int64,n:num). ~(p = q)) (live h') /\
     ALL (\x. MEM x (live h1)) bl /\ ALL (\x. MEM x (live h')) bl /\
     s2n_hsee_carves_live live bl h' = s2n_hsee_carves_live live bl h1
     ==> !x. MEM x (live h') <=> MEM x (live h1)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `MEM (FST (x:int64#num)) (MAP FST (bl:(int64#num)list))` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `y:int64#num` STRIP_ASSUME_TAC o
      REWRITE_RULE[MEM_MAP] o
      check (fun th -> concl th =
        `MEM (FST (x:int64#num)) (MAP FST (bl:(int64#num)list))`)) THEN
    SUBGOAL_THEN `MEM (y:int64#num) ((live:H->(int64#num)list) (h1:H)) /\
                  MEM y ((live:H->(int64#num)list) (h':H))`
      STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ALL_MEM]; ALL_TAC] THEN
    EQ_TAC THEN DISCH_TAC THENL
     [SUBGOAL_THEN `x:int64#num = y` (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC S2N_L972SM_PW_BASE THEN
      EXISTS_TAC `(live:H->(int64#num)list) (h':H)` THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `x:int64#num = y` (fun th -> ASM_REWRITE_TAC[th]) THEN
      MATCH_MP_TAC S2N_L972SM_PW_BASE THEN
      EXISTS_TAC `(live:H->(int64#num)list) (h1:H)` THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(SPECL [`bl:(int64#num)list`; `live:H->(int64#num)list`;
                  `h':H`; `x:int64#num`] S2N_HSEE_CARVES_LIVE) THEN
    MP_TAC(SPECL [`bl:(int64#num)list`; `live:H->(int64#num)list`;
                  `h1:H`; `x:int64#num`] S2N_HSEE_CARVES_LIVE) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT]);;

(* a stuffer whose blob is live in the heap of the entry is live in the heap *)
(* of the end when the two heaps have the same blocks                        *)
let S2N_L972SM_STUFFER_LIVE = prove
 (`!(st:int64) (live:H->(int64#num)list) (h1:H) (h':H) (s:armstate).
     s2n_int_stuffer st live h1 s /\
     (!x. MEM x (live h') <=> MEM x (live h1))
     ==> s2n_int_stuffer st live h' s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_L972SM_LEN12 = prove
 (`!t. (t = 35 \/ t = 51) ==> LENGTH (tls13_handshake_gcc13_O2 t) <= 12`,
  GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[S2N_HFR_LEN_35; S2N_HFR_LEN_51] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The block of the initial parameters of the connection (a live block that  *)
(* the glue does not carve) keeps its contents: its address is none of those *)
(* of the carved blocks (the owned blocks of the connection do not overlap)  *)
(* and the glue keeps the contents of the other live blocks.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SM_BIT0_3 = prove
 (`bit 0 (word 3:byte)`, BITBLAST_TAC);;

let S2N_L972SM_PW_NE = prove
 (`!(l:(int64#num)list) (c:int64) (cn:num) (b:int64) (bn:num).
     PAIRWISE (\(p:int64,m:num) (q:int64,n:num). ~(p = q)) l /\
     MEM (c,cn) l /\ MEM (b,bn) l /\ ~(cn = bn) ==> ~(c = b)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:(int64#num)list`; `(c:int64,cn:num)`; `(b:int64,bn:num)`]
           S2N_L972SM_PW_BASE) THEN
  ASM_REWRITE_TAC[FST; PAIR_EQ] THEN ASM_MESON_TAC[]);;

(* ~(ini = x) for the carved blocks, then the facts about the block *)
let l972sm_ini_facts_tac : tactic = fun (asl,w) ->
  if exists (fun (n,_) -> n = "ini_eq2") asl then ALL_TAC (asl,w) else
  let fnd name c = try snd (find (fun (_,t) -> concl t = c) asl)
    with Failure _ -> failwith ("l972fn_ini_facts: no assumption " ^ name) in
  let ini = `read (memory :> bytes64 (word_add conn (word 168))) s` in
  let geqs = hfr_geqs asl in
  let ini_nz = fnd "ini<>0" `~(read (memory :> bytes64 (word_add conn (word
    168))) s = word 0)` in
  let ini_live = fnd "ini live" `MEM (read (memory :> bytes64 (word_add conn
    (word 168))) s,952)
                      ((live:H->(int64#num)list) (h1:H))` in
  let am = fnd "am" `allocator_model (regions:(int64#num)list) align
      (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
      (alloc:H->num->int64#H) (free:H->int64->H)` in
  let hr = fnd "hr" `(heap_repr:H->armstate->bool) h1 s` in
  let pw = CONJUNCT2(CONJUNCT2(MP (SPECL [`h1:H`; `s:armstate`]
      (CONJUNCT1(REWRITE_RULE[allocator_model] am))) hr)) in
  let live_of x n = try fnd "live"
    (mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`, mk_pair(x,n)),
    `(live:H->(int64#num)list) h1`))
    with Failure _ -> failwith "live" in
  (* the sizes of the other blocks differ from 952 *)
  let by_pw x xn arith =
    let th = SPECL [`(live:H->(int64#num)list) h1`; x; xn; ini; `952`]
      S2N_L972SM_PW_NE in
    MP th (end_itlist CONJ [pw; live_of x xn; ini_live; arith]) in
  let ne_conn = by_pw `conn:int64` `4280` (ARITH_RULE `~(4280 = 952)`) in
  let ne_hs = by_pw `hs:int64` `496` (ARITH_RULE `~(496 = 952)`) in
  let ne_cfg = by_pw `config:int64` `552` (ARITH_RULE `~(552 = 952)`) in
  let hs17 = fnd "17413" `17413 <= val (hsize:int32)` in
  let os22 = fnd "22" `22 <= val (osize:int32)` in
  let live_io = fnd "live io" `MEM (iodata,val (hsize:int32))
    ((live:H->(int64#num)list) (h1:H))` in
  let ne_io = MP (SPECL [`(live:H->(int64#num)list) h1`; `iodata:int64`;
                         `val (hsize:int32)`; ini; `952`] S2N_L972SM_PW_NE)
    (end_itlist CONJ [pw; live_io; ini_live;
       TAC_PROOF(([],`~(val (hsize:int32) = 952)`),
         MP_TAC (ASSUME `17413 <= val (hsize:int32)`) THEN ARITH_TAC)
       |> fun th -> PROVE_HYP hs17 th]) in
  (* the out buffer: the owned blocks of the connection do not overlap *)
  let owned = fnd "owned" `PAIRWISE nonoverlapping (s2n_owned conn s)` in
  let cs0 = hfr_conjs (REWRITE_RULE ([s2n_owned; PAIRWISE; ALL; LET_DEF;
    LET_END_DEF] @ geqs) owned) in
  let c34 = find (fun c ->
    let t = concl c in
    can (find_term (fun x -> x = `1752 + 36`)) t &&
    can (find_term (fun x -> x = `word 168:int64`)) t) cs0 in
  let ofl_eq = fnd "ofl" `read (memory :> bytes8 (word_add conn (word 1788))) s
    = ofl` in
  let ofl3 = fnd "ofl3" `ofl = word 3:byte` in
  let obnz = fnd "obdata<>0" `~(obdata = word 0:int64)` in
  let c34' = REWRITE_RULE (geqs @ [s2n_fp_blk; ini_nz; obnz; COND_CLAUSES])
    (REWRITE_RULE [ofl_eq; ofl3; S2N_L972SM_BIT0_3; COND_CLAUSES]
      (CONV_RULE (DEPTH_CONV NUM_ADD_CONV) c34)) in
  let os0 = TAC_PROOF(([],`0 < val (osize:int32)`),
     MP_TAC (ASSUME `22 <= val (osize:int32)`) THEN ARITH_TAC)
     |> fun th -> PROVE_HYP os22 th in
  let ne_ob = MP (SPECL [ini; `952`; `obdata:int64`; `val (osize:int32)`]
                    S2N_L972SA_NOV_NE)
    (end_itlist CONJ [ARITH_RULE `0 < 952`; os0; c34']) in
  (* ini is none of the addresses of the carved blocks *)
  let ne_sec = fnd "sec<>ini" `~(sec = read (memory :> bytes64 (word_add conn
    (word 168))) s)` in
  let sym th = MATCH_MP S2N_HFR_NE_SYM th in
  let nomem = TAC_PROOF((asl,
    `~MEM (read (memory :> bytes64 (word_add conn (word 168))) s)
          (MAP FST [conn:int64,s2n_connection_size;
            hs:int64,s2n_handshake_hashes_size;
                    sec:int64,s2n_crypto_parameters_size;
                      config:int64,s2n_config_size;
                    iodata:int64,val(hsize:int32);
                      obdata:int64,val(osize:int32)])`),
    REWRITE_TAC[MAP; MEM; FST] THEN
    REWRITE_TAC[ne_ob; sym ne_conn; sym ne_hs; sym ne_cfg; sym ne_io; sym
      ne_sec; ne_conn; ne_hs; ne_cfg; ne_io; ne_sec; sym ne_ob; DE_MORGAN_THM;
      NOT_CLAUSES]) in
  (* the contents of the block at the two states *)
  let blkl = `[conn:int64,s2n_connection_size;
    hs:int64,s2n_handshake_hashes_size;
               sec:int64,s2n_crypto_parameters_size;
                 config:int64,s2n_config_size;
               iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)]`
                 in
  let cont_s' = fnd "cont s'"
    (mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        `\blk:int64#num. read (memory :> bytes blk) (s':armstate) = cont blk`),
        mk_comb(mk_comb(mk_comb(`s2n_hsee_carves_live:(H->(int64#num)list)->
          (int64#num)list->H->(int64#num)list`,
          `live:H->(int64#num)list`), blkl), `h1:H`))) in
  let contgeq = fnd "contgeq"
    `(\blk:int64#num. read (memory :> bytes blk) (s:armstate)) = cont` in
  let cont_s = TAC_PROOF((asl,
      `ALL (\blk. read (memory :> bytes blk) (s:armstate) = cont blk)
         ((live:H->(int64#num)list) h1)`),
      REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `x:int64#num` THEN
      DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      ACCEPT_TAC(BETA_RULE (AP_THM contgeq `x:int64#num`))) in
  let kept = MP (SPECL [`live:H->(int64#num)list`; `h1:H`; blkl;
                        `cont:int64#num->num`; ini; `952`; `s:armstate`;
                        `s':armstate`] S2N_L972SM_LIVE_BLOCK_KEPT)
    (end_itlist CONJ [ini_live; nomem; cont_s'; cont_s]) in
  let fld k =
    let th = SPECL [ini; `952`; mk_small_numeral k; `s:armstate`;
                    `s':armstate`] S2N_L972SM_FIELD64_OF_BLOCK in
    MP th (CONJ (EQT_ELIM (NUM_REDUCE_CONV
                  (mk_binop `(<=):num->num->bool`
                     (mk_binop `(+):num->num->num` (mk_small_numeral k) `8`)
                     `952`))) kept) in
  let flds = map fld [0; 8; 16; 24; 32] in
  let pre = MP (SPECL [ini; `952`; `472`; `s:armstate`; `s':armstate`]
                  S2N_L972SM_PREFIX_OF_BLOCK) (CONJ (ARITH_RULE `472 <= 952`)
                    kept) in
  let pre0 = TAC_PROOF((asl,
    `read (memory :> bytes (word_add (read (memory :> bytes64 (word_add conn
        (word 168))) s) (word 0),472)) s' =
     read (memory :> bytes (word_add (read (memory :> bytes64 (word_add conn
        (word 168))) s) (word 0),472)) s`),
    REWRITE_TAC[WORD_ADD_0] THEN ACCEPT_TAC pre) in
  let ths = nomem :: kept :: pre :: flds in
  let ths0 = map (REWRITE_RULE [WORD_ADD_0]) flds in
  (MAP_EVERY (LABEL_TAC "ini_eq2") (kept :: pre :: pre0 :: flds @ ths0) THEN
    ASSUME_TAC nomem) (asl,w);;

(* the keep tactic of the atoms: the reads of the final state outside the    *)
(* frame are those of the entry, and so are the fields of the block of the   *)
(* initial parameters (the facts labelled ini_eq)                            *)
let l972sm_ini_eqs (asl:(string*thm) list) : thm list =
  map snd (filter (fun (n,_) -> n = "ini_eq2") asl);;

(* the equations of the reads outside the frame, proved once: the atoms of  *)
(* the final state share the assumptions                                     *)
let l972sm_agree_memo : (string,thm option) Hashtbl.t = Hashtbl.create 64;;

let l972sm_agree_eq (flem:thm) (fr:thm) (asl:(string*thm) list) (r:term)
    : thm =
  let key = string_of_term r in
  if Hashtbl.mem l972sm_agree_memo key then
    (match Hashtbl.find l972sm_agree_memo key with
       Some th -> th | None -> failwith "l972fn_agree_eq: no")
  else
    (try let th = l972sax_agree_eq flem fr asl r in
         Hashtbl.add l972sm_agree_memo key (Some th); th
     with Failure m -> (Hashtbl.add l972sm_agree_memo key None;
                        failwith m));;

let l972sm_keep_round (flem:thm) : tactic =
  fun (asl,w) ->
    let fr = hfr_find_frame asl in
    let reads = hfr_inner_reads `s':armstate` w in
    let eqs = mapfilter (fun r -> l972sm_agree_eq flem fr asl r) reads in
    if eqs = [] then failwith "l972fn_keep_round: no progress" else
    GEN_REWRITE_TAC DEPTH_CONV (eqs @ hfr_geqs asl) (asl,w);;

let l972sm_keep_dec (flem:thm) : tactic =
  REPEAT (l972sm_keep_round flem) THEN
  (fun (asl,w) ->
    GEN_REWRITE_TAC DEPTH_CONV (hfr_dec_eqs asl @ hfr_geqs asl) (asl,w)) THEN
  (fun (asl,w) ->
    GEN_REWRITE_TAC DEPTH_CONV (l972sm_ini_eqs asl @ hfr_geqs asl) (asl,w));;

(* the keyed MAC state of the initial parameters at the final state *)
let l972sm_keyed_final_thm (flem:thm) (asl:(string*thm) list) : thm =
  let ex = snd (find (fun (_,t) ->
    let c = concl t in
    is_exists c &&
    can (find_term (fun x -> try fst(dest_const x) = "s2n_hmac_keyed_gcc13_O2"
                             with Failure _ -> false)) c &&
    not (can (find_term (fun x -> x = `s':armstate`)) c)) asl) in
  let ex' = REWRITE_RULE[ETA_AX] ex in
  let ag = TAC_PROOF((asl, `s2n_agree (s2n_hfr_fpl_mac (read (memory :> bytes64
    (word_add conn (word 168))) s)) s s'`),
    REWRITE_TAC[s2n_agree; s2n_hfr_fpl_mac; ALL] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    l972sm_keep_dec flem THEN REWRITE_TAC[] THEN NO_TAC) in
  let ini_eq = TAC_PROOF((asl, `read (memory :> bytes64 (word_add conn (word
    168))) s' =
                               read (memory :> bytes64 (word_add conn (word
                                 168))) s`),
    l972saa_keep_dec0 flem THEN REWRITE_TAC[] THEN NO_TAC) in
  let goal = `?ictx ikctx octx okctx mkey.
      s2n_hmac_keyed_gcc13_O2 pc mds mdr (tls_p_H P) m'
        (word_add (read (memory :> bytes64 (word_add conn (word 168))) s')
                  (word 40)) ictx ikctx octx okctx 0 mkey s' /\
      ALL (\q. ~MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))
          [ictx; ikctx; octx; okctx]` in
  TAC_PROOF(((("ag",ag)) :: asl, goal),
    REWRITE_TAC[ini_eq] THEN
    MP_TAC ex' THEN
    DISCH_THEN(X_CHOOSE_THEN `ictx:int64` (X_CHOOSE_THEN `ikctx:int64`
      (X_CHOOSE_THEN `octx:int64` (X_CHOOSE_THEN `okctx:int64`
        (X_CHOOSE_THEN `mkey:byte list` STRIP_ASSUME_TAC))))) THEN
    MAP_EVERY EXISTS_TAC [`ictx:int64`; `ikctx:int64`; `octx:int64`;
                          `okctx:int64`; `mkey:byte list`] THEN
    MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
        `mdr:num->int64->num->byte list->bool`; `tls_p_H P`; `mreg:num`;
        `m':num`; `ctx:num->int64`;
        `read (memory :> bytes64 (word_add conn (word 168))) s`;
        `ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`;
        `mkey:byte list`; `s:armstate`; `s':armstate`] S2N_HFR_B2_FULL) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
              REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)];
      DISCH_THEN ACCEPT_TAC]);;

(* the blocks of the final heap are those of the entry heap *)
let l972sm_liveiff_tac : tactic = fun (asl,w) ->
  let fnd name c = try snd (find (fun (_,t) -> concl t = c) asl)
    with Failure _ -> failwith ("l972fn_liveiff: no assumption " ^ name) in
  let am = fnd "am" `allocator_model (regions:(int64#num)list) align
      (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
      (alloc:H->num->int64#H) (free:H->int64->H)` in
  let hr1 = fnd "hr1" `(heap_repr:H->armstate->bool) h1 s` in
  let hr' = fnd "hr'" `(heap_repr:H->armstate->bool) h' s'` in
  let am1 = CONJUNCT1(REWRITE_RULE[allocator_model] am) in
  let pw h s hr = CONJUNCT2(CONJUNCT2(MP (SPECL [h; s] am1) hr)) in
  let bl = `[conn:int64,s2n_connection_size;
    hs:int64,s2n_handshake_hashes_size;
             sec:int64,s2n_crypto_parameters_size;
               config:int64,s2n_config_size;
             iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)]` in
  let allmem h = TAC_PROOF((asl,
    mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
      mk_abs(`x:int64#num`,
        mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
        `x:int64#num`), mk_comb(`live:H->(int64#num)list`, h)))), bl)),
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  let eq = fnd "carves eq" `s2n_hsee_carves_live (live:H->(int64#num)list)
    [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
             sec:int64,s2n_crypto_parameters_size;
               config:int64,s2n_config_size;
             iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)]
               (h':H) = s2n_hsee_carves_live live [conn,s2n_connection_size;
               hs,s2n_handshake_hashes_size;
             sec,s2n_crypto_parameters_size; config,s2n_config_size;
             iodata,val(hsize:int32); obdata,val(osize:int32)] (h1:H)` in
  let th = MP (SPECL [`live:H->(int64#num)list`; `h1:H`; `h':H`; bl]
                 S2N_L972SM_LIVE_IFF)
    (end_itlist CONJ [pw `h1:H` `s:armstate` hr1; pw `h':H` `s':armstate` hr';
                      allmem `h1:H`; allmem `h':H`; eq]) in
  ASSUME_TAC th (asl,w);;

(* the kept stuffers of the final state: the conjuncts of the kept fact of  *)
(* the buffers (D1b-xv: the kept facts have it folded)                       *)
let l972sm_bufs_keep_tac : tactic = fun (asl,w) ->
  let th = snd (find (fun (_,t) ->
    hfr_is_app "s2n_l972_int_bufs_keep" (concl t) &&
    can (find_term (fun x -> x = `s':armstate`)) (concl t)) asl) in
  MAP_EVERY ASSUME_TAC
    (hfr_conjs (REWRITE_RULE [s2n_l972_int_bufs_keep; LET_DEF; LET_END_DEF;
                              ALL] th)) (asl,w);;

(* the pairwise disequalities of the contexts as separate facts, with their  *)
(* symmetric forms                                                           *)
let l972sm_pairwise_tac : tactic = fun (asl,w) ->
  let sel = filter (fun (_,th) ->
    let c = concl th in
    hfr_is_app "PAIRWISE" c &&
    (try lhand c = `\x:int64 y:int64. ~(x = y)` with Failure _ -> false)) asl
      in
  let ths = List.concat (map (fun (_,th) ->
    let th' = CONV_RULE(DEPTH_CONV BETA_CONV)
                (REWRITE_RULE[PAIRWISE; ALL] th) in
    let cs = hfr_conjs th' in
    cs @ map (fun c -> MATCH_MP S2N_HFR_NE_SYM c) cs) sel) in
  MAP_EVERY ASSUME_TAC ths (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The handshake hashes after the call (copied).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SA_BSS = prove
 (`!P (rq:num->byte) (ms:(byte list)list) (m:byte list) prf.
     (prf = 4 \/ prf = 5) /\
     ALL (\a. ~(rq a = word 0) <=> a = prf) [1; 2; 3; 4; 5; 6; 7] /\
     ~(ms = []) /\ ~(m = []) /\
     (~(tls_hello_retry_request m) \/
      LENGTH ms = 1 /\ tls_hello_retry_request m)
     ==> s2n_hfr_bss1 rq
           (\a. if a = prf /\ ~(ms = []) then
                  s2n_absorbed (tls_p_H P a) ms [EvMsg F m] else [])
           m =
         (\a. if a = prf /\ ~(APPEND ms [m] = []) then
                s2n_absorbed (tls_p_H P a) (APPEND ms [m]) [] else [])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[FUN_EQ_THM; s2n_hfr_bss1] THEN X_GEN_TAC `a:num` THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MP_TAC(SPECL [`rq:num->byte`; `prf:num`; `a:num`] S2N_HFR_HASH_UPDATED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `(a:num) = (prf:num)` THENL
   [ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; S2N_ABSORBED_NIL] THEN
    MATCH_MP_TAC S2N_L972SA_BSS_EQ THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    ASM_REWRITE_TAC[]]);;

let l972sa_bss0t = `(\a. if a = alg /\ ~(ms = [])
                  then s2n_absorbed (tls_p_H (P:tls_prims) a) ms [EvMsg F m]
                  else []):num->byte list`;;

let l972sa_bss1t = `(\a. if a = alg /\ ~(APPEND ms [m:byte list] = [])
                  then s2n_absorbed (tls_p_H (P:tls_prims) a) (APPEND ms [m])
                    []
                  else []):num->byte list`;;

let S2N_L972SA_INT_HASHES = prove
 (`!(pc:num) (mds:num->int64) (mdr:num->int64->num->byte list->bool)
    (ka:int64) (kl:num) (P:tls_prims) (conn:int64) (ms:(byte list)list)
    (m:byte list) (hs:int64) (ctx:num->int64) (cf:bool) (alg:num)
    (rq:num->byte) (wa:num) (wr:bool) (s:armstate).
     (alg = 4 \/ alg = 5) /\
     ~(ms = []) /\ ~(m = []) /\
     (~(tls_hello_retry_request m) \/
      LENGTH ms = 1 /\ tls_hello_retry_request m) /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__hashes))) s = hs /\
     ~(hs = word 0) /\
     read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
     s2n_evp_mds_gcc13_O2 mds /\
     tls_suite_prf (s2n_conn_suite conn s) = alg /\
     ALL (\a. read (memory :> bytes8 (word_add conn
            (word (s2n_connection__handshake__required_hash_algs + a)))) s =
              rq a) [1; 2; 3; 4; 5; 6; 7] /\
     ALL (\a. ~(rq a = word 0) <=> a = alg) [1; 2; 3; 4; 5; 6; 7] /\
     s2n_hfr_fin_hashes pc mds mdr hs ctx cf alg rq
       (\a. if a = alg /\ ~(ms = []) then
              s2n_absorbed (tls_p_H P a) ms [EvMsg F m] else [])
       m wa wr ka kl s /\
     (let ini = read (memory :> bytes64 (word_add conn
                (word s2n_connection__initial))) s in
      ?ictx ikctx octx okctx mkey.
        s2n_hmac_keyed_gcc13_O2 pc mds mdr (tls_p_H P)
          (read (memory :> bytes(ka,kl)) s)
          (word_add ini (word s2n_crypto_parameters__client_record_mac))
          ictx ikctx octx okctx 0 mkey s /\
        ALL (\q. ~MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))
            [ictx; ikctx; octx; okctx])
     ==> s2n_int_hashes pc mds mdr ka kl P conn (APPEND ms [m]) [] s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`P:tls_prims`; `rq:num->byte`; `ms:(byte list)list`;
                `m:byte list`; `alg:num`] S2N_L972SA_BSS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(\a. if a = alg /\ ~(APPEND ms [m:byte list] = [])
         then s2n_absorbed (tls_p_H (P:tls_prims) a) (APPEND ms [m]) []
         else []) 0 = []` ASSUME_TAC THENL
   [CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `~(0 = alg)` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `alg = 4 \/ alg = 5` THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `mds:num->int64`;
            `mdr:num->int64->num->byte list->bool`; `hs:int64`;
            `ctx:num->int64`; `cf:bool`; `alg:num`; `rq:num->byte`;
            l972sa_bss0t; `m:byte list`; `wa:num`; `wr:bool`; `ka:int64`;
              `kl:num`;
            `s:armstate`; l972sa_bss1t] S2N_HFR_FIN_REPR) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `wa':num` (X_CHOOSE_THEN `wr':bool` ASSUME_TAC))
    THEN
  FIRST_ASSUM(fun th ->
    if can (find_term (fun t -> t = `wa':num`)) (concl th)
    then ASSUME_TAC(MATCH_MP S2N_HFR_CTXS_LAMBDA th) else NO_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HFR_HH_INV o check (fun th ->
    can (find_term (fun t -> t = `wa':num`)) (concl th))) THEN
  REWRITE_TAC[s2n_int_hashes; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[s2n_rel_hash_fl] THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
    RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)) THEN
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th ->
      if can (find_term (fun t -> try fst(dest_const t) =
        "s2n_hmac_keyed_gcc13_O2" with _ -> false)) (concl th) then MP_TAC th
        else NO_TAC) THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finding an assumption by its conclusion (copied).                         *)
(* ------------------------------------------------------------------------- *)

let l972sm_fnd (asl:(string*thm) list) (c:term) : thm =
  try snd (find (fun (_,t) -> concl t = c) asl)
  with Failure _ -> failwith ("l972_fnd: " ^ string_of_term c);;

(* ------------------------------------------------------------------------- *)
(* The written parts of the invariant at the final state: out, handshake.io  *)
(* and the ghost wire; transfer lemmas (copied).                             *)
(* ------------------------------------------------------------------------- *)

(* the written parts of the invariant at the final state: out, handshake.io,
   the ghost wire; transfer lemmas (statements as for a message in flight) *)

let S2N_L972SW_OUT_NIL = prove
 (`!P (g:tls_ghost). tls_g_S g = tls_g_wire P g ==> tls_g_out P g = []`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tls_g_out] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[SUB_REFL; SUB_LIST_CLAUSES]);;

let S2N_L972SW_STUFFER = prove
 (`!(st:int64) (live:H->(int64#num)list) (h:H) (s:armstate) (s':armstate).
     s2n_int_stuffer st live h s /\
     read (memory :> bytes64 st) s' = read (memory :> bytes64 st) s /\
     read (memory :> bytes32 (word_add st (word 8))) s' =
       read (memory :> bytes32 (word_add st (word 8))) s /\
     read (memory :> bytes32 (word_add st (word 24))) s' = word 0 /\
     read (memory :> bytes32 (word_add st (word 28))) s' = word 0 /\
     read (memory :> bytes32 (word_add st (word 32))) s' = word 0 /\
     (bit 0 (read (memory :> bytes8 (word_add st (word 36))) s') <=>
      bit 0 (read (memory :> bytes8 (word_add st (word 36))) s))
     ==> s2n_int_stuffer st live h s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VAL_WORD_0; LE_REFL; LE_0] THEN
  ASM_MESON_TAC[]);;

let S2N_L972SW_HIO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms (s:armstate)
    (s':armstate).
     s2n_int_hio conn live h ms s /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s' =
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__handshake__io__blob__data))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__size))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__io__blob__allocated))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__io__blob__growable))) s /\
     (bit 0 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s') <=>
      bit 0 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s)) /\
     (bit 1 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s') <=>
      bit 1 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s))
     ==> s2n_int_hio conn live h ms s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_L972SW_INT_OUT = prove
 (`!pc (conn:int64) (live:H->(int64#num)list) (h:H) g g' (s:armstate)
    (s':armstate).
     s2n_int_out pc conn live h g s /\
     ~(read (memory :> bytes64 (word_add conn
        (word s2n_connection__out))) s = word 0) /\
     read (memory :> bytes64 (word_add conn
        (word s2n_connection__out))) s' =
     read (memory :> bytes64 (word_add conn
        (word s2n_connection__out))) s /\
     read (memory :> bytes32 (word_add (word_add conn
        (word s2n_connection__out)) (word 8))) s' =
     read (memory :> bytes32 (word_add (word_add conn
        (word s2n_connection__out)) (word 8))) s /\
     read (memory :> bytes32 (word_add (word_add conn
        (word s2n_connection__out)) (word 12))) s' =
     read (memory :> bytes32 (word_add (word_add conn
        (word s2n_connection__out)) (word 12))) s /\
     read (memory :> bytes8 (word_add (word_add conn
        (word s2n_connection__out)) (word 16))) s' =
     read (memory :> bytes8 (word_add (word_add conn
        (word s2n_connection__out)) (word 16))) s /\
     read (memory :> bytes16 (word_add conn
        (word s2n_connection__max_outgoing_fragment_length))) s' =
     read (memory :> bytes16 (word_add conn
        (word s2n_connection__max_outgoing_fragment_length))) s /\
     read (memory :> bytes64 (word_add (read (memory :> bytes64
        (word_add conn (word s2n_connection__initial))) s')
        (word s2n_crypto_parameters__cipher_suite))) s' =
     word(pc + data_s2n_null_cipher_suite) /\
     read (memory :> bytes8 (word_add (word_add conn
        (word s2n_connection__out)) (word 36))) s' = word 3
     ==> s2n_int_out pc conn live h g' s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_out; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && is_neg(lhand(concl th)) &&
       can (find_term (fun u -> u = `word 0:int64`)) (lhand(concl th))
    then MATCH_MP_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[]);;

let l972sa_gd = `TlsGhost ss (APPEND tr [EvMsg F m]) [] ri ro R rest S inp`;;

(* the facts about the absorbed ghost state: the wire, nothing to send, no
   handshake bytes left *)
let l972sa_ghost_facts_tac : tactic = fun (asl,w) ->
  let fnd p = snd (find (fun (_,t) -> p (concl t)) asl) in
  let wr = fnd (fun c -> c = `S = tls_g_wire P (TlsGhost ss tr [EvMsg F m] ri
     ro R rest S inp)`) in
  let wr' = REWRITE_RULE[tls_g_wire; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ro]
              wr in
  let wireD2 = TAC_PROOF((asl,
    `S = tls_g_wire P (TlsGhost ss (APPEND tr [EvMsg F m]) [] ri ro R rest S
      inp)`),
    REWRITE_TAC[tls_g_wire; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ro; APPEND_NIL]
    THEN ACCEPT_TAC wr') in
  let lem = SPECL [`P:tls_prims`; l972sa_gd] S2N_L972SW_OUT_NIL in
  let ant = TAC_PROOF((asl, fst(dest_imp(concl lem))),
    REWRITE_TAC[tls_g_S] THEN ACCEPT_TAC wireD2) in
  let outD = MP lem ant in
  let hbD = TAC_PROOF((asl,
    `tls_g_hb (TlsGhost ss (APPEND tr [EvMsg F m]) [] ri ro R rest S inp) =
     []`),
    UNDISCH_TAC `tls_g_hb (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp) =
                 []` THEN
    REWRITE_TAC[tls_g_hb; tls_g_tr; tls_g_ri; TLS_EV_RECV_MSGS_APPEND_SENT]) in
  MAP_EVERY ASSUME_TAC [wireD2; outD; hbD] (asl,w);;

(* the handshake hashes after the call (S2N_L972_INT_HASHES): the premises
   of the lemma at the final state and its conclusion as atoms *)

let l972sm_hash_inst_tm = SPECL
  [`pc:num`; `mds:num->int64`; `mdr:num->int64->num->byte list->bool`;
   `ka:int64`; `kl:num`; `P:tls_prims`; `conn:int64`;
   `tls_ev_msgs tr`; `m:byte list`; `hs:int64`; `ctx:num->int64`; `T`;
   `val (alg:int32)`; `rq:num->byte`; `val (wa32:int32)`;
   `~(wrb:byte = word 0)`; `s':armstate`] S2N_L972SA_INT_HASHES;;

(* the cipher suite of the connection is the same at the two states *)
let l972sm_suite_eq_tac (flem:thm) : tactic = fun (asl,w) ->
  let th = TAC_PROOF((asl, `s2n_conn_suite conn s' = s2n_conn_suite conn s`),
    REWRITE_TAC[s2n_conn_suite; s2n_rd_be16] THEN l972saa_keep_dec0 flem THEN
    REWRITE_TAC[]) in
  ASSUME_TAC th (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The abstract invariant of the state in which the Finished in flight is    *)
(* absorbed into the trace and the incomplete tail of the records is empty.  *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SM_INV_DONE_MSG = prove
 (`!P cfg (g:tls_ghost) (m:byte list).
     tls_inv_abs P cfg g /\ tls_g_fl g = [EvMsg F m] /\
     tls_ro_ok F (tls_items T [] (APPEND (tls_g_tr g) [EvMsg F m]))
       (tls_g_ro g)
     ==> tls_inv_abs P cfg (s2n_imw_done g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_inv_abs P cfg g` THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view; S2N_IMW_DONE_FIELDS;
              APPEND_NIL] THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL; APPEND] THEN
  STRIP_TAC THEN EXISTS_TAC `st:tls_server_state` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`R0:byte list`; `hb:byte list`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972SM_HEAD_DONE = prove
 (`!P cfg ss (tr:tls_ev list) (m:byte list) ri ro R rest S inp.
     tls_g_hb (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp) = []
     ==> tls_head_ok P cfg
           (s2n_imw_done (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC TLS_HEAD_OK_NIL THEN
  REWRITE_TAC[S2N_IMW_DONE_FIELDS; tls_g_fl; NOT_CONS_NIL] THEN
  UNDISCH_TAC `tls_g_hb (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp) = []`
    THEN
  REWRITE_TAC[tls_g_hb; tls_g_tr; tls_g_ri; tls_hb;
    TLS_EV_RECV_MSGS_APPEND_SENT;
              S2N_IMW_DONE_FIELDS; APPEND_NIL]);;

let l972sm_ghost_done_tac : tactic = fun (asl,w) ->
  let fnd name c = try snd (find (fun (_,t) -> concl t = c) asl)
    with Failure _ -> failwith ("l972fn_ghost: no assumption " ^ name) in
  let gS = `TlsGhost (ss:byte list) (tr:tls_ev list) [EvMsg F (m:byte list)]
              (ri:tls_rec list) (ro:tls_rec list) (R:byte list)
              (rest:byte list) (S:byte list) (inp:byte list)` in
  let inv = fnd "inv" `tls_inv_abs P cfg (TlsGhost ss tr [EvMsg F m] ri ro R
                                          rest S inp)` in
  let rook = fnd "ro_ok" `tls_ro_ok F (tls_items T [] (APPEND tr [EvMsg F m]))
                          ro` in
  let hb = fnd "hb" `tls_g_hb (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp)
                     = []` in
  let flth = EQT_ELIM (REWRITE_CONV[tls_g_fl]
    `tls_g_fl (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp) = [EvMsg F m]`)
      in
  let roth = TAC_PROOF((asl,
    `tls_ro_ok F (tls_items T [] (APPEND (tls_g_tr (TlsGhost ss tr [EvMsg F m]
       ri ro R rest S inp)) [EvMsg F m]))
       (tls_g_ro (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp))`),
    REWRITE_TAC[tls_g_tr; tls_g_ro] THEN ACCEPT_TAC rook) in
  let invd = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; gS; `m:byte list`]
                   S2N_L972SM_INV_DONE_MSG) (end_itlist CONJ [inv; flth; roth])
                     in
  let headd = MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                         `tr:tls_ev list`; `m:byte list`; `ri:tls_rec list`;
                         `ro:tls_rec list`; `R:byte list`; `rest:byte list`;
                         `S:byte list`; `inp:byte list`] S2N_L972SM_HEAD_DONE)
                           hb in
  let wire = fnd "wire" `S = tls_g_wire P (TlsGhost ss tr [EvMsg F m] ri ro R
                                          rest S inp)` in
  let wired = TAC_PROOF((asl,
    `S = tls_g_wire P (s2n_imw_done (TlsGhost ss tr [EvMsg F m] ri ro R rest S
                                     inp))`),
    REWRITE_TAC[S2N_IMW_WIRE_DONE] THEN ACCEPT_TAC wire) in
  MAP_EVERY ASSUME_TAC [invd; headd; wired] (asl,w);;

let l972sm_close_tac : tactic =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
         (DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
         (REWRITE_TAC[distinctness "option"] THEN NO_TAC)];;

(* ------------------------------------------------------------------------- *)
(* The stuffers of the connection at the final state: the kept ones are
   those *)
(* of the entry (the heaps have the same blocks), out and handshake.io were *)
(* wiped (the cursors are zero, the other fields as at the entry).           *)
(* ------------------------------------------------------------------------- *)

let l972sm_stuffer_tac (flem:thm) : tactic = fun (asl,w) ->
  if not (hfr_is_app "s2n_int_stuffer" w) then
    failwith "l972fn_stuffer_tac: not a stuffer atom" else
  let (_,args) = strip_comb w in
  let st = el 0 args in
  let written = (st = `word_add (conn:int64) (word 1752)` ||
                 st = `word_add (conn:int64) (word 1872)`) in
  (MATCH_MP_TAC S2N_L972SM_STUFFER_LIVE THEN EXISTS_TAC `h1:H` THEN
   CONJ_TAC THENL
    [(if not written then FIRST_ASSUM ACCEPT_TAC else
      MATCH_MP_TAC S2N_L972SW_STUFFER THEN EXISTS_TAC `s:armstate` THEN
      REPEAT CONJ_TAC THEN
      REWRITE_TAC[S2N_HFR_ADD_ADD] THEN
      CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             (l972sm_keep_dec flem THEN REWRITE_TAC[] THEN NO_TAC);
             (fun (asl,w) ->
                let facts = mapfilter (fun (_,t) ->
                  let c = concl t in
                  if is_eq c &&
                     (lhs c = `read (memory :> bytes8 (word_add conn (word
                       1788))) s'` ||
                      lhs c = `read (memory :> bytes8 (word_add conn (word
                        1908))) s'`)
                  then t else failwith "no") asl in
                REWRITE_TAC (facts @ hfr_geqs asl @ [S2N_HFR_BIT251])
                  (asl,w));
             (l972sm_keep_dec flem THEN
              REWRITE_TAC (hfr_geqs asl @ [S2N_HFR_BIT251]) THEN
              REWRITE_TAC[] THEN NO_TAC)]);
     FIRST_ASSUM ACCEPT_TAC]) (asl,w);;

(* the atoms about the blocks of the final heap: the blocks are those of the *)
(* entry heap (the facts of the kept parts mention the entry heap)           *)
let l972sm_hlive_tac : tactic = fun (asl,w) ->
  if not (can (find_term (fun x -> x = `h':H`)) w) then
    failwith "l972fn_hlive_tac: no final heap" else
  let iff = snd (find (fun (_,t) -> concl t =
    `!x:int64#num. MEM x ((live:H->(int64#num)list) (h':H)) <=>
                   MEM x (live (h1:H))`) asl) in
  (REWRITE_TAC[GSYM EX_MEM] THEN REWRITE_TAC[iff] THEN
   REWRITE_TAC[EX_MEM] THEN
   FIRST [FIRST_ASSUM ACCEPT_TAC;
          (REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
          (DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)])
  (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The messages of a trace without its last message (copied).                *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SM_BUTLAST_MSGS = prove
 (`!(tr:tls_ev list) b (m:byte list).
     BUTLAST (tls_ev_msgs (APPEND tr [EvMsg b m])) = tls_ev_msgs tr`,
  REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; BUTLAST_APPEND; BUTLAST; NOT_CONS_NIL;
              APPEND_NIL]);;

(* ------------------------------------------------------------------------- *)
(* The cursors of out and of handshake.io after the wipes (all zero), the    *)
(* pending bytes of out and the bytes of handshake.io that the ghost state   *)
(* has left: the atoms of the unfolded io state at the final state.          *)
(* ------------------------------------------------------------------------- *)

let l972sm_bits = prove
 (`!f:byte. (bit 0 (word_and f (word 251)) <=> bit 0 f) /\
            (bit 1 (word_and f (word 251)) <=> bit 1 f) /\
            ~bit 2 (word_and f (word 251))`,
  GEN_TAC THEN BITBLAST_TAC);;

let l972sm_written_tac : tactic = fun (asl,w) ->
  let outD = l972sm_fnd asl `tls_g_out P (TlsGhost ss (APPEND tr [EvMsg F m])
     [] ri ro R rest S inp) = []` in
  let hbD = l972sm_fnd asl `tls_g_hb (TlsGhost ss (APPEND tr [EvMsg F m]) []
     ri ro R rest S inp) = []` in
  let posts = map (fun c -> l972sm_fnd asl c)
   [`read (memory :> bytes32 (word_add conn (word 1776))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1780))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1784))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1896))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1900))) s' = word 0:int32`;
    `read (memory :> bytes32 (word_add conn (word 1904))) s' = word 0:int32`]
    in
  let flags = mapfilter (fun c -> l972sm_fnd asl c)
   [`read (memory :> bytes8 (word_add conn (word 1788))) s' =
       word_and ofl (word 251)`;
    `read (memory :> bytes8 (word_add conn (word 1908))) s' =
       word_and flb (word 251)`;
    `ofl = word 3:byte`] in
  (REWRITE_TAC[S2N_WORD_ADD_NEST] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
   REWRITE_TAC (outD :: hbD :: posts @ flags @
     [VAL_WORD_0; SUB_REFL; LE_REFL; S2N_RDLIST; bytelist_of_num;
      distinctness "list"; l972sm_bits; s2n_imw_done; tls_g_ss; tls_g_tr;
      tls_g_fl; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
      tls_g_inp; APPEND_NIL]) THEN
   TRY(CONV_TAC WORD_REDUCE_CONV) THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
   NO_TAC) (asl,w);;

(* the ghost facts of the absorbed state first *)
let l972sm_written2_tac : tactic = l972sa_ghost_facts_tac THEN
  l972sm_written_tac;;

(* ------------------------------------------------------------------------- *)
(* The closers of the atoms of the final state that the facts of the kept    *)
(* parts do not give: the ghost state, the cursors of out and handshake.io,  *)
(* the position fields (copied).                                             *)
(* ------------------------------------------------------------------------- *)

(* the closers of the atoms of the invariant at the final state that the
   facts of the kept parts do not give: the ghost state, the cursors of out
   and handshake.io, the position fields (folded atoms) *)

let l972sa_fnd (asl:(string*thm) list) (c:term) : thm =
  try snd (find (fun (_,t) -> concl t = c) asl)
  with Failure _ -> failwith ("l972_fnd: " ^ string_of_term c);;

let l972sa_bits = prove
 (`!f:byte. (bit 0 (word_and f (word 251)) <=> bit 0 f) /\
            (bit 1 (word_and f (word 251)) <=> bit 1 f) /\
            ~bit 2 (word_and f (word 251))`,
  GEN_TAC THEN BITBLAST_TAC);;

(* the folded atoms of handshake.io and of out at the entry state *)
let l972sa_hio_s : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  (REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
   REWRITE_TAC geqs THEN REPEAT CONJ_TAC THEN
   FIRST [FIRST_ASSUM ACCEPT_TAC;
          (DISJ1_TAC THEN REPEAT CONJ_TAC THEN
           FIRST [FIRST_ASSUM ACCEPT_TAC;
                  (DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC);
                  (DISCH_TAC THEN
                   REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; HD_APPEND] THEN
                   SUBGOAL_THEN `~(tls_ev_msgs (tr:tls_ev list) = [])`
                    (fun th -> REWRITE_TAC[th]) THENL
                    [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC])])])
   (asl,w);;

let l972sa_cl_hio : tactic = fun (asl,w) ->
  let ms = `tls_ev_msgs (APPEND tr [EvMsg F m])` in
  let hio_s = TAC_PROOF((asl, subst [ms,`ms:(byte list)list`]
    `s2n_int_hio conn (live:H->(int64#num)list) (h1:H) ms s`), l972sa_hio_s) in
  let inst = ISPECL [`conn:int64`; `live:H->(int64#num)list`; `h1:H`; ms;
                     `s:armstate`; `s':armstate`] S2N_L972SW_HIO in
  let fl_post = l972sa_fnd asl `read (memory :> bytes8 (word_add conn
     (word 1908))) s' = word_and flb (word 251)` in
  let geqs = hfr_geqs asl in
  (MP_TAC inst THEN ANTS_TAC THENL
    [CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     REPEAT CONJ_TAC THEN
     FIRST [ACCEPT_TAC hio_s;
            (REWRITE_TAC geqs THEN REWRITE_TAC[fl_post; l972sa_bits] THEN
             NO_TAC);
            l972sax_keep_tac S2N_L972SA_FRAME_BYTES_R2];
     DISCH_THEN ACCEPT_TAC]) (asl,w);;

let l972sa_int_out_s : tactic = fun (asl,w) ->
  let geqs = hfr_geqs asl in
  (REWRITE_TAC[s2n_int_out; LET_DEF; LET_END_DEF; tls_g_S; WORD_ADD_0] THEN
   REWRITE_TAC[S2N_WORD_ADD_NEST] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
   REWRITE_TAC geqs THEN REPEAT CONJ_TAC THEN
   FIRST [FIRST_ASSUM ACCEPT_TAC;
          (DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
          (DISCH_TAC THEN
           FIRST_ASSUM(MP_TAC o check (fun th ->
             concl th = `~(obdata = word 0:int64)`)) THEN
           ASM_REWRITE_TAC[])]) (asl,w);;

let l972sa_cl_int_out : tactic = fun (asl,w) ->
  let ios = TAC_PROOF((asl, `s2n_int_out pc conn (live:H->(int64#num)list)
    (h1:H) (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp) s`),
    l972sa_int_out_s) in
  let inst = ISPECL [`pc:num`; `conn:int64`; `live:H->(int64#num)list`;
    `h1:H`; `TlsGhost ss tr [EvMsg F m] ri ro R rest S inp`;
    `TlsGhost ss (APPEND tr [EvMsg F m]) [] ri ro R rest S inp`;
    `s:armstate`; `s':armstate`] S2N_L972SW_INT_OUT in
  let suite = snd (find (fun (_,t) -> hfr_has_head "s2n_int_suite" t &&
    can (find_term (fun x -> x = `s':armstate`)) (concl t)) asl) in
  let suite' = CONJUNCTS (REWRITE_RULE[s2n_int_suite; LET_DEF; LET_END_DEF;
    WORD_ADD_0] suite) in
  let ofl_post = l972sa_fnd asl `read (memory :> bytes8 (word_add conn
     (word 1788))) s' = word_and ofl (word 251)` in
  let ofl3 = l972sa_fnd asl `ofl = word 3:byte` in
  (MP_TAC inst THEN ANTS_TAC THENL
    [REWRITE_TAC[S2N_WORD_ADD_NEST; WORD_ADD_0] THEN
     CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     REPEAT CONJ_TAC THEN
     FIRST [ACCEPT_TAC ios;
            FIRST_ASSUM ACCEPT_TAC;
            FIRST (map ACCEPT_TAC suite');
            (REWRITE_TAC[ofl_post; ofl3] THEN
             CONV_TAC WORD_REDUCE_CONV THEN NO_TAC);
            l972sax_keep_tac S2N_L972SA_FRAME_BYTES_R2];
     DISCH_THEN ACCEPT_TAC]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The atoms of the final state that depend on the heap: the live blocks of  *)
(* the final heap are those of the heap at the entry of the glue.            *)
(* ------------------------------------------------------------------------- *)

(* the blobs of the stuffers: the heap is used only through the membership  *)
(* of a blob in the live blocks                                             *)
let S2N_L972SM_BLOBS_LIVE = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h1:H) (h':H) (s:armstate).
     (!x. MEM x (live h') <=> MEM x (live h1))
     ==> (s2n_int_blobs conn live h' s <=> s2n_int_blobs conn live h1 s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_int_blobs] THEN ASM_REWRITE_TAC[]);;

(* the foreign regions of the connection: contained in a live block (the    *)
(* live blocks of the two heaps are the same)                               *)
let S2N_L972SM_FOREIGN_LIVE = prove
 (`!(live:H->(int64#num)list) (h1:H) (h':H) (k:(int64#num)list)
    (ov:(int64#num)list) (l:(int64#num)list).
     (!x. MEM x (live h') <=> MEM x (live h1))
     ==> (ALL (\r. EX (contained r) k \/
                   EX (contained r) (live h') /\
                   ALL (nonoverlapping r) ov) l <=>
          ALL (\r. EX (contained r) k \/
                   EX (contained r) (live h1) /\
                   ALL (nonoverlapping r) ov) l)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN ASM_REWRITE_TAC[]);;

let S2N_L972SM_INT_OUT_LIVE = prove
 (`!pc (conn:int64) (live:H->(int64#num)list) (h1:H) (h':H) (g:tls_ghost)
    (s:armstate).
     (!x. MEM x (live h') <=> MEM x (live h1))
     ==> (s2n_int_out pc conn live h' g s <=> s2n_int_out pc conn live h1 g
       s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_int_out] THEN ASM_REWRITE_TAC[]);;

let S2N_L972SM_HIO_LIVE = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h1:H) (h':H) (ms:(byte list)list)
    (s:armstate).
     (!x. MEM x (live h') <=> MEM x (live h1))
     ==> (s2n_int_hio conn live h' ms s <=> s2n_int_hio conn live h1 ms s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_int_hio] THEN ASM_REWRITE_TAC[]);;

let l972sm_hiff (asl:(string*thm) list) : thm =
  snd (find (fun (_,t) -> concl t =
    `!(x:int64#num). MEM x ((live:H->(int64#num)list) (h':H)) <=>
                     MEM x (live (h1:H))`) asl);;

let l972sm_end_unfold = l972sa_inv_unfold_defs @
  [S2N_IMW_DONE_FIELDS; APPEND_NIL; ALL; PAIRWISE];;

(* the atom of the blobs: the folded fact for the heap h1 is among the kept *)
let l972sm_cl_blobs : tactic = fun (asl,w) ->
  let iff = l972sm_hiff asl in
  let inst = MP (ISPECL [`conn:int64`; `live:H->(int64#num)list`; `h1:H`;
                         `h':H`; `s':armstate`] S2N_L972SM_BLOBS_LIVE) iff in
  (REWRITE_TAC[inst] THEN FIRST_ASSUM ACCEPT_TAC) (asl,w);;

(* the atom of the foreign regions *)
let l972sm_cl_foreign : tactic = fun (asl,w) ->
  let iff = l972sm_hiff asl in
  let inst0 = MP (ISPECL [`live:H->(int64#num)list`; `h1:H`; `h':H`;
                          `k:(int64#num)list`; `ov:(int64#num)list`;
                          `l:(int64#num)list`] S2N_L972SM_FOREIGN_LIVE) iff in
  let inst = GENL [`k:(int64#num)list`; `ov:(int64#num)list`;
                   `l:(int64#num)list`] inst0 in
  (REWRITE_TAC[inst] THEN FIRST_ASSUM ACCEPT_TAC) (asl,w);;

(* the clauses of int_out for the heap h': from the folded fact for h1 that *)
(* the A0 closer proves, unfolded as the atoms are                          *)
let l972sm_int_out_facts : tactic = fun (asl,w) ->
  let iff = l972sm_hiff asl in
  let gd = `TlsGhost ss (APPEND tr [EvMsg F m]) [] ri ro R rest S inp` in
  let goal1 = subst [gd, `gd:tls_ghost`]
    `s2n_int_out pc conn (live:H->(int64#num)list) (h1:H) (gd:tls_ghost)
       s'` in
  let th1 = TAC_PROOF((asl,goal1), l972sa_cl_int_out) in
  let inst = MP (ISPECL [`pc:num`; `conn:int64`; `live:H->(int64#num)list`;
                         `h1:H`; `h':H`; gd; `s':armstate`]
                   S2N_L972SM_INT_OUT_LIVE) iff in
  let th2 = EQ_MP (SYM inst) th1 in
  let th3 = REWRITE_RULE l972sm_end_unfold th2 in
  MAP_EVERY ASSUME_TAC (CONJUNCTS th3) (asl,w);;

(* the clauses of handshake.io for the heap h' *)
let l972sm_hio_facts : tactic = fun (asl,w) ->
  let iff = l972sm_hiff asl in
  let ms = `tls_ev_msgs (APPEND tr [EvMsg F m])` in
  let goal1 = subst [ms, `ms:(byte list)list`]
    `s2n_int_hio conn (live:H->(int64#num)list) (h1:H) ms s'` in
  let th1 = TAC_PROOF((asl,goal1), l972sa_cl_hio) in
  let inst = MP (ISPECL [`conn:int64`; `live:H->(int64#num)list`; `h1:H`;
                         `h':H`; ms; `s':armstate`] S2N_L972SM_HIO_LIVE) iff in
  let th2 = EQ_MP (SYM inst) th1 in
  let th3 = REWRITE_RULE l972sm_end_unfold th2 in
  MAP_EVERY ASSUME_TAC (CONJUNCTS th3) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The closers of the atoms of the invariant at the final state.             *)
(* ------------------------------------------------------------------------- *)

let l972sm_generic (flem:thm) (facts:thm list) : tactic = fun g ->
  FIRST
   [(hfr_triv_tac facts THEN l972sm_keep_dec flem THEN
     FIRST [FIRST_ASSUM ACCEPT_TAC;
            (REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC)]);
    (l972sm_keep_dec flem THEN FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC])] g;;

(* the atom closed after the sums and the lists of the messages are normal *)
let l972sm_norm_close : tactic =
  REWRITE_TAC[tls_ev_msgs; APPEND_NIL] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC)];;

let l972sm_is_int_out_goal (w:term) : bool =
  is_imp w &&
  (let l = lhand w in
   l = `read (memory :> bytes64 (word_add conn (word 1752))) s' = word 0` ||
   l = `~(read (memory :> bytes64 (word_add conn (word 1752))) s' = word 0)`);;

let l972sm_is_hio_goal (w:term) : bool =
  is_disj w &&
  (try lhand (rand w) =
     `tls_nfin (tls_ev_msgs (APPEND tr [EvMsg F m])) = 2`
   with Failure _ -> false);;

(* the exit at 1040 (a failure of the key schedule) *)
let l972sm_exit1040 : tactic =
  DISJ2_TAC THEN DISJ1_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [l972sa_regs_post_tac; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `h':H` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th))) THEN
  l972sa_ne_tac THEN l972sa_heap_tac THEN
  EXISTS_TAC `h':H` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[s2n_drv_blocked_type] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN (fun th -> REWRITE_TAC[th])) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  l972sa_fail_step_tac;;

(* the exits at 1012 and 1024 (a failure of the secrets update) *)
let l972sm_exit1012 : tactic =
  l972sa_ne_tac THEN DISJ2_TAC THEN DISJ2_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [l972sa_regs_post_tac; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  l972sa_fail_step_tac;;

let l972sm_after_cases : tactic =
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) &&
       can (find_term (fun t -> t = `read X0 s' = word 0`)) (lhand(concl th))
    then (REPEAT_TCL DISJ_CASES_THEN
            (fun th' -> MAP_EVERY ASSUME_TAC (CONJUNCTS th'))) th
    else NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The group of the key object of the server's key and the predicate PA of   *)
(* AWS-LC's region for the contract of the key schedule (the views of the    *)
(* contexts of the entry region and the digest relation), with its closure   *)
(* under the frames of the transcript update and of the secrets update.      *)
(* ------------------------------------------------------------------------- *)

(* the group of the key object (the pair of the server's key) *)
let s2n_l972sh_grp = define
 `(s2n_l972sh_grp (NONE:kex_obj option) = 0) /\
  (s2n_l972sh_grp (SOME(Kex_pkey Evp_pkey_empty)) = 0) /\
  (s2n_l972sh_grp (SOME(Kex_pkey(Evp_pkey_params g))) = 0) /\
  (s2n_l972sh_grp (SOME(Kex_pkey(Evp_pkey_pair g k))) = g) /\
  (s2n_l972sh_grp (SOME(Kex_pkey(Evp_pkey_public g p))) = 0) /\
  (s2n_l972sh_grp (SOME(Kex_ctx c)) = 0) /\
  (s2n_l972sh_grp (SOME(Kex_ec_key n)) = 0) /\
  (s2n_l972sh_grp (SOME(Kex_buffer n)) = 0)`;;

(* the predicate PA of the region of AWS-LC for the key schedule contract:   *)
(* the views of the AEAD contexts, the block ciphers, the cipher contexts    *)
(* and the private keys of the configuration are those of the entry region   *)
(* mreg, and the digest relations of the contexts other than those of the    *)
(* hash states hold as they did at mreg                                      *)
let s2n_l972sh_pa = new_definition
 `s2n_l972sh_pa (mdr:num->int64->num->byte list->bool) (ctx:num->int64)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (pkv:num->int64->num option)
    (mreg:num) (m:num) <=>
    aeadv m = aeadv mreg /\ blkv m = blkv mreg /\ cipv m = cipv mreg /\
    pkv m = pkv mreg /\ s2n_hfr_dm mdr ctx mreg m`;;

let S2N_L972SH_PA_REFL = prove
 (`!mdr ctx (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (pkv:num->int64->num option) mreg.
     s2n_l972sh_pa mdr ctx aeadv blkv cipv pkv mreg mreg`,
  REWRITE_TAC[s2n_l972sh_pa; s2n_hfr_dm] THEN MESON_TAC[]);;

(* closure under the digest frame of the transcript update *)
let S2N_L972SH_PA_TU = prove
 (`!mdr (ko:num->K) (kko:num->M) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (pkv:num->int64->num option) ctx mreg
    m1 m2.
     s2n_l972sh_ties mdr ko kko aeadv blkv cipv kv pkv /\
     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m1
       (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m2 /\
     s2n_l972sh_pa mdr ctx aeadv blkv cipv pkv mreg m1
     ==> s2n_l972sh_pa mdr ctx aeadv blkv cipv pkv mreg m2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_l972sh_ties; s2n_handshake_hashes_frame_gcc13_O2;
              s2n_l972sh_pa; s2n_hfr_dm] THEN
  MESON_TAC[]);;

(* closure under the frame of the secrets update *)
let S2N_L972SH_PA_SU = prove
 (`!mdr (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (pkv:num->int64->num option) ctx mreg
    m1 m2 ks.
     s2n_l972sh_hframe mdr kv aeadv blkv cipv pkv m1 (ctx 0) ks m2 /\
     s2n_l972sh_pa mdr ctx aeadv blkv cipv pkv mreg m1
     ==> s2n_l972sh_pa mdr ctx aeadv blkv cipv pkv mreg m2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_l972sh_hframe; s2n_l972sh_pa; s2n_hfr_dm] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[MEM; S2N_HFR_MEM_CTX0]);;

(* ------------------------------------------------------------------------- *)
(* The Handshake Secret from the Early Secret: the extraction step of the    *)
(* secrets update for the type 2 (the next extract secret of the library     *)
(* from the Early Secret of the zeros, with the shared secret as the input   *)
(* keying material) is the Handshake Secret of RFC 8446.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SH_HSECRET = prove
 (`!(H:num->byte list->byte list) (c:int16) (ss:byte list) alg.
     alg = tls_suite_prf c
     ==> s2n_tes_next_gcc13_O2 H alg
           (tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H alg)
              (s2n_hmac_block_gcc13_O2 alg)
              (REPLICATE (EL alg s2n_hmac_digest_sizes_gcc13_O2) (word 0))
              (REPLICATE (EL alg s2n_hmac_digest_sizes_gcc13_O2) (word 0)))
           ss = tls_handshake_secret H c ss`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  REWRITE_TAC[s2n_tes_next_gcc13_O2; tls_handshake_secret; tls_derived;
              tls_early_secret; tls_zeros; tls_suite_hl; tls_suite_block;
              tls_suite_prf] THEN
  ASM_CASES_TAC `c:int16 = word 0x1302` THEN
  ASM_REWRITE_TAC[s2n_hmac_hash_gcc13_O2; s2n_hmac_block_gcc13_O2;
                  s2n_hmac_digest_sizes_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

(* the handshake traffic secrets and the Finished keys of the library after  *)
(* the secrets update for the type 2 are those of the RFC: the derivation of *)
(* the library is that of the suite, the extract secret is the Handshake     *)
(* Secret (S2N_L972SH_HSECRET), and with the ServerHello last in the        *)
(* messages the prefix of the messages up to it is all of them               *)
let S2N_L972SH_TSU = prove
 (`!H (c:int16) (alg:int32) (ss:byte list) (sb2:byte list)
    (ms:(byte list)list).
     val alg = tls_suite_prf c /\ sb2 = tls_handshake_secret H c ss
     ==> s2n_tsu_ds_gcc13_O2 H (val alg) sb2 "c hs traffic" ms =
         tls_c_hs_secret H c ss ms /\
         s2n_tsu_ds_gcc13_O2 H (val alg) sb2 "s hs traffic" ms =
         tls_s_hs_secret H c ss ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = `val (alg:int32) = tls_suite_prf (c:int16)`
    then REWRITE_TAC[MATCH_MP S2N_HFR_TSU_DS th] else NO_TAC) THEN
  ASM_REWRITE_TAC[tls_c_hs_secret; tls_s_hs_secret]);;

(* ------------------------------------------------------------------------- *)
(* No ServerHello has been sent when the ServerHello is in flight: the       *)
(* messages of the trace are ClientHellos and HelloRetryRequests.            *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SH_HRR_DEC = prove
 (`!m (sh:tls_server_hello).
     tls_hello_retry_request m /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello m = SOME sh
     ==> tls_sh_is_hrr sh`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TLS_HELLO_RETRY_REQUEST_DECODE] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `tls_dec_typed tls_msg_server_hello tls_get_server_hello m =
               SOME sh` THEN
  REWRITE_TAC[tls_dec_typed] THEN ASM_REWRITE_TAC[tls_dec_typed_aux] THEN
  REWRITE_TAC[option_INJ] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[tls_sh_is_hrr] THEN ASM_REWRITE_TAC[]);;

let S2N_L972SH_SH_NE_CH = prove
 (`~(tls_msg_server_hello = tls_msg_client_hello)`,
  REWRITE_TAC[tls_msg_server_hello; tls_msg_client_hello] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_L972SH_LAST_DEC = prove
 (`!(ms:(byte list)list).
     ALL (\m. ~(m = []) /\ HD m = tls_msg_client_hello \/
              tls_hello_retry_request m) ms
     ==> tls_ms_sh ms = NONE \/
         ?sh. tls_ms_sh ms = SOME sh /\ tls_sh_is_hrr sh`,
  REWRITE_TAC[tls_ms_sh] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; tls_last_dec] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun ih ->
    if is_imp(concl ih) then
      FIRST_X_ASSUM(fun al ->
        if aconv (concl al) (lhand(concl ih)) then MP_TAC(MP ih al)
        else NO_TAC)
    else NO_TAC) THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[tls_orelse] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC ASSUME_TAC) THENL
     [DISJ1_TAC THEN MATCH_MP_TAC TLS_DEC_TYPED_OTHER THEN
      ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[S2N_L972SH_SH_NE_CH];
      MP_TAC(ISPEC `tls_dec_typed tls_msg_server_hello tls_get_server_hello h`
        (cases "option")) THEN
      DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `sh:tls_server_hello` ASSUME_TAC)) THEN
      ASM_REWRITE_TAC[option_DISTINCT; option_INJ] THEN
      ASM_MESON_TAC[S2N_L972SH_HRR_DEC]];
    DISJ2_TAC THEN EXISTS_TAC `sh:tls_server_hello` THEN
    ASM_REWRITE_TAC[tls_orelse]]);;

let S2N_L972SH_NOT_SENT_GEN = prove
 (`!(ms:(byte list)list).
     ALL (\m. ~(m = []) /\ HD m = tls_msg_client_hello \/
              tls_hello_retry_request m) ms
     ==> ~tls_sent_sh ms`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_L972SH_LAST_DEC) THEN
  REWRITE_TAC[tls_sent_sh] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[option_DISTINCT; option_INJ] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The events of the records of the trace and the messages of the trace when *)
(* the ServerHello is in flight.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SH_PROG_EVS = prove
 (`!tr m rs rc0 X.
     MAP tls_ev_event (APPEND tr [EvMsg F m]) = MAP SOME rs /\
     tls_no_rccs (MAP tls_ev_event tr) = tls_no_rccs (MAP SOME rc0) /\
     tls_no_rccs (MAP tls_ev_event (APPEND tr [EvMsg F m])) =
       tls_no_rccs (MAP SOME (APPEND rc0 [HandshakeEvent X]))
     ==> LENGTH (tls_ev_msgs tr) = LENGTH (tls_server_handshake_events rc0) /\
         !i. i < LENGTH (tls_ev_msgs tr)
             ==> ?r. tls_server_event_of r (EL i (tls_ev_msgs tr)) =
                     SOME (EL i (tls_server_handshake_events rc0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tr:tls_ev list`; `EvMsg F m`;
                 `rc0:tls_server_record_event list`;
                 `HandshakeEvent X`] S2N_L972SA_PROG_LAST) THEN
  ASM_REWRITE_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr:tls_ev list`; `EvMsg F m`;
                 `rs:tls_server_record_event list`; `HandshakeEvent X`]
                TLS_MAP_SNOC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                 `rc0:tls_server_record_event list`] S2N_L972SA_HEVS_OF_PROG)
                   THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`]
         S2N_L972SA_MSG_EVENTS) THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972SH_EVMSGS = prove
 (`!(ms:(byte list)list) (hl:tls_server_event list).
     LENGTH ms = LENGTH hl /\
     (!i. i < LENGTH ms
          ==> ?r. tls_server_event_of r (EL i ms) = SOME (EL i hl)) /\
     ALL (\e. e = RecvClientHello \/ e = SendHelloRetryRequest) hl
     ==> ALL (\m. ~(m = []) /\ HD m = tls_msg_client_hello \/
                  tls_hello_retry_request m) ms`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_EL] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th -> is_forall(concl th)))
    THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `r:bool`) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[GSYM ALL_EL] o
    check (fun th -> can (find_term (fun t -> t = `RecvClientHello`)) (concl
      th) && is_comb(concl th) &&
                     fst(dest_const(fst(strip_comb(concl th)))) = "ALL")) THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC S2N_L972SA_EV_RECV_CH THEN
    EXISTS_TAC `r:bool` THEN ASM_REWRITE_TAC[];
    DISJ2_TAC THEN
    DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `r:bool` BOOL_CASES_AX) THENL
     [MP_TAC(SPECL [`EL i (ms:(byte list)list)`; `SendHelloRetryRequest`]
              S2N_L972SA_EV_RECV_NOT_SEND) THEN
      ASM_REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT] THEN NO_TAC;
      MATCH_MP_TAC S2N_L972SA_EV_HRR THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The positions of the ServerHello in the tables of the state machine: the  *)
(* entry 1 of the row 35 and the entry 5 of the row 51 (no ServerHello has   *)
(* been sent, the message in flight is the ServerHello).                     *)
(* ------------------------------------------------------------------------- *)

(* the position (t, mn): the message in flight is the ServerHello, the trace *)
(* has no ServerHello                                                        *)
let s2n_l972sh_notsent_thm t mn =
  let th0 = s2n_l972sa_rfc t mn and th1 = s2n_l972sa_rfc t (mn+1) in
  let rc0 = rand(rand(concl th0)) and rc1 = rand(rand(concl th1)) in
  let r = last (dest_list rc1) in
  let x = rand r in
  let tt = mk_small_numeral t and m0 = mk_small_numeral mn
  and m1 = mk_small_numeral (mn+1) in
  let hl = s2n_l972sa_hev_conv (mk_comb(`tls_server_handshake_events`, rc0)) in
  let hl_tm = rhs (concl hl) in
  let stmt = subst [tt,`t:num`; m0,`mn0:num`; m1,`mn1:num`]
   `!tr m rs. MAP tls_ev_event (APPEND tr [EvMsg F m]) = MAP SOME rs /\
      s2n_rel_progress 2 t mn0 tr /\
      s2n_rel_progress 2 t mn1 (APPEND tr [EvMsg F m])
      ==> ~tls_sent_sh (tls_ev_msgs tr)` in
  let pe = REWRITE_RULE[APPEND] (ISPECL [`tr:tls_ev list`; `m:byte list`;
              `rs:tls_server_record_event list`; rc0; x] S2N_L972SH_PROG_EVS)
                in
  prove(stmt,
    REPEAT GEN_TAC THEN
    REWRITE_TAC[s2n_rel_progress; th0; th1; tls_opt_all] THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC pe THEN ASM_REWRITE_TAC[hl] THEN STRIP_TAC THEN
    MATCH_MP_TAC S2N_L972SH_NOT_SENT_GEN THEN
    MATCH_MP_TAC S2N_L972SH_EVMSGS THEN EXISTS_TAC hl_tm THEN
    ASM_REWRITE_TAC[ALL; TLS_SERVER_EVENT_DISTINCT]);;

let s2n_l972sh_ns_ths =
  map (fun (t,mn) -> (t,mn,s2n_l972sh_notsent_thm t mn)) [35,1; 51,5];;

let s2n_l972sh_pos_ths =
  map (fun (t,mn,nsth) ->
    let (_,_,posth) = find (fun (a,b,_) -> a = t && b = mn) s2n_l972sa_pos_ths
      in
    let th = SPEC_ALL posth and ns = SPEC_ALL nsth in
    let a = lhand (concl th) in
    (t,mn,GENL [`tr:tls_ev list`; `m:byte list`;
                `rs:tls_server_record_event list`]
       (DISCH a (CONJ (CONJUNCT1 (UNDISCH th)) (UNDISCH ns)))))
    s2n_l972sh_ns_ths;;

let S2N_L972SH_POS_STMT =
 `!t mn (tr:tls_ev list) (m:byte list) (rs:tls_server_record_event list).
    (t = 35 \/ t = 51) /\ mn < LENGTH (tls13_handshake_gcc13_O2 t) /\
    EL mn (tls13_handshake_row_gcc13_O2 t) = 1 /\
    MAP tls_ev_event (APPEND tr [EvMsg F m]) = MAP SOME rs /\
    s2n_rel_progress 2 t mn tr /\
    s2n_rel_progress 2 t (mn + 1) (APPEND tr [EvMsg F m])
    ==> tls_server_event_of F m = SOME SendServerHello /\
        ~tls_sent_sh (tls_ev_msgs tr)`;;

let S2N_L972SH_POS = prove(S2N_L972SH_POS_STMT,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    ASSUME_TAC(SPECL [`t:num`; `mn:num`] S2N_L972SA_POSITIONS) THEN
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
      [FIRST_X_ASSUM(fun th ->
         if is_disj(concl th) || is_eq(concl th) then
           if can (find_term (fun x -> x = `tls13_handshake_row_gcc13_O2`))
                (concl th) then
             MP_TAC(CONV_RULE S2N_L972SA_ROW_CONV th) THEN REWRITE_TAC[] THEN
             NO_TAC
           else NO_TAC
         else NO_TAC)] @
      map (fun (_,_,th) ->
        MATCH_MP_TAC th THEN EXISTS_TAC `rs:tls_server_record_event list` THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) s2n_l972sh_pos_ths));;

(* the ServerHello in flight decodes, and is not a HelloRetryRequest *)
let S2N_L972SH_DEC = prove
 (`!m. tls_server_event_of F m = SOME SendServerHello
       ==> ?sh. tls_dec_typed tls_msg_server_hello tls_get_server_hello m =
                SOME sh /\ ~tls_sh_is_hrr sh`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:byte list`; `SendServerHello`] S2N_L972SA_EV_SH_CASES) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `body:byte list` (X_CHOOSE_THEN
    `sh:tls_server_hello`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `sh:tls_server_hello` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tls_dec_typed] THEN ASM_REWRITE_TAC[tls_dec_typed_aux];
    MP_TAC(CONJUNCT2(SPEC `sh:tls_server_hello` S2N_L972SA_SH_EVENT)) THEN
    ASM_REWRITE_TAC[tls_sh_is_hrr]]);;

(* the trace with the ServerHello has sent it *)
let S2N_L972SH_SENT = prove
 (`!(ms:(byte list)list) (m:byte list) sh.
     tls_dec_typed tls_msg_server_hello tls_get_server_hello m = SOME sh /\
     ~tls_sh_is_hrr sh
     ==> tls_sent_sh (APPEND ms [m]) /\
         tls_ms_sh (APPEND ms [m]) = SOME sh`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tls_ms_sh (APPEND ms [m:byte list]) = SOME sh`
    ASSUME_TAC THENL
   [REWRITE_TAC[tls_ms_sh; TLS_LAST_DEC_APPEND; tls_last_dec; tls_orelse] THEN
    ASM_REWRITE_TAC[tls_orelse];
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[tls_sent_sh] THEN
    EXISTS_TAC `sh:tls_server_hello` THEN ASM_REWRITE_TAC[]]);;

(* the messages up to the ServerHello: all of them *)
let S2N_L972SH_SHPREFIX = prove
 (`!(ms:(byte list)list) (m:byte list).
     (LENGTH ms = 1 /\ ~(tls_hello_retry_request m) \/
      LENGTH ms = 3 /\ tls_has_hrr ms)
     ==> tls_sh_prefix (APPEND ms [m]) = APPEND ms [m]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_sh_prefix] THENL
   [SUBGOAL_THEN `~(tls_has_hrr (APPEND ms [m:byte list]))` ASSUME_TAC THENL
     [REWRITE_TAC[tls_has_hrr; LENGTH_APPEND; LENGTH] THEN
      ASM_REWRITE_TAC[ARITH_EQ] THEN
      SUBGOAL_THEN `EL 1 (APPEND ms [m:byte list]) = m` SUBST1_TAC THENL
       [REWRITE_TAC[EL_APPEND] THEN ASM_REWRITE_TAC[ARITH_EQ; ARITH] THEN
        REWRITE_TAC[EL; HD; ARITH_RULE `1 - 1 = 0`];
        ASM_REWRITE_TAC[]];
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_L972SA_SUB_LIST_ALL THEN
      ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ARITH]];
    SUBGOAL_THEN `tls_has_hrr (APPEND ms [m:byte list])` ASSUME_TAC THENL
     [UNDISCH_TAC `tls_has_hrr (ms:(byte list)list)` THEN
      REWRITE_TAC[tls_has_hrr; LENGTH_APPEND; LENGTH] THEN
      ASM_REWRITE_TAC[ARITH_EQ; ARITH] THEN
      SUBGOAL_THEN `EL 1 (APPEND ms [m:byte list]) = EL 1 ms` SUBST1_TAC THENL
       [REWRITE_TAC[EL_APPEND] THEN ASM_REWRITE_TAC[ARITH_EQ; ARITH];
        REWRITE_TAC[]];
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_L972SA_SUB_LIST_ALL THEN
      ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; ARITH]]]);;

(* ------------------------------------------------------------------------- *)
(* The prefix of the trace up to the ServerHello: the messages from which    *)
(* the handshake secrets are derived.                                        *)
(* ------------------------------------------------------------------------- *)

(* the messages up to the ServerHello are all the messages of the trace and *)
(* the ServerHello: the prefix of the handshake secrets                      *)
let s2n_l972sh_prefix_thm t mn pos_th =
  let tt = mk_small_numeral t and m0 = mk_small_numeral mn
  and m1 = mk_small_numeral (mn+1) in
  let stmt = subst [tt,`t:num`; m0,`mn0:num`; m1,`mn1:num`]
   `!tr m rs. MAP tls_ev_event (APPEND tr [EvMsg F m]) = MAP SOME rs /\
      s2n_rel_progress 2 t mn0 tr /\
      s2n_rel_progress 2 t mn1 (APPEND tr [EvMsg F m])
      ==> tls_sh_prefix (APPEND (tls_ev_msgs tr) [m]) =
          APPEND (tls_ev_msgs tr) [m]` in
  prove(stmt,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun h ->
      STRIP_ASSUME_TAC(MP (SPECL [`tr:tls_ev list`; `m:byte list`;
        `rs:tls_server_record_event list`] pos_th) h)) THEN
    MATCH_MP_TAC S2N_L972SH_SHPREFIX THEN
    FIRST_ASSUM(fun ev ->
      if concl ev = `tls_server_event_of F (m:byte list) = SOME
        SendServerHello`
      then ASSUME_TAC(MATCH_MP S2N_L972SA_EV_SH ev) else NO_TAC) THEN
    ASM_REWRITE_TAC[tls_has_hrr; ARITH_EQ] THEN
    FIRST [DISJ1_TAC THEN ASM_REWRITE_TAC[]; DISJ2_TAC THEN
      ASM_REWRITE_TAC[]]);;

let s2n_l972sh_prefix_ths =
  map (fun (t,mn) ->
    let (_,_,pth) = find (fun (a,b,_) -> a = t && b = mn) s2n_l972sa_pos_ths in
    (t,mn,s2n_l972sh_prefix_thm t mn pth)) [35,1; 51,5];;

let S2N_L972SH_PFX_STMT =
 `!t mn (tr:tls_ev list) (m:byte list) (rs:tls_server_record_event list).
    (t = 35 \/ t = 51) /\ mn < LENGTH (tls13_handshake_gcc13_O2 t) /\
    EL mn (tls13_handshake_row_gcc13_O2 t) = 1 /\
    MAP tls_ev_event (APPEND tr [EvMsg F m]) = MAP SOME rs /\
    s2n_rel_progress 2 t mn tr /\
    s2n_rel_progress 2 t (mn + 1) (APPEND tr [EvMsg F m])
    ==> tls_sh_prefix (APPEND (tls_ev_msgs tr) [m]) =
        APPEND (tls_ev_msgs tr) [m]`;;

let S2N_L972SH_PFX = prove(S2N_L972SH_PFX_STMT,
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    ASSUME_TAC(SPECL [`t:num`; `mn:num`] S2N_L972SA_POSITIONS) THEN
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
      [FIRST_X_ASSUM(fun th ->
         if is_disj(concl th) || is_eq(concl th) then
           if can (find_term (fun x -> x = `tls13_handshake_row_gcc13_O2`))
                (concl th) then
             MP_TAC(CONV_RULE S2N_L972SA_ROW_CONV th) THEN REWRITE_TAC[] THEN
             NO_TAC
           else NO_TAC
         else NO_TAC)] @
      map (fun (_,_,th) ->
        MATCH_MP_TAC th THEN EXISTS_TAC `rs:tls_server_record_event list` THEN
        ASM_REWRITE_TAC[] THEN NO_TAC) s2n_l972sh_prefix_ths));;

(* ------------------------------------------------------------------------- *)
(* The contract of the key schedule for the ServerHello: the key (2,0), the  *)
(* server's handshake traffic key; at the call the extract secret type is 2  *)
(* (the secrets update has run) and the secret of the key is the server's    *)
(* handshake traffic secret of the transcript up to the ServerHello.         *)
(* ------------------------------------------------------------------------- *)

let l972sh_keys = `[(word 2:int32,word 0:int32)]`;;

let l972sh_secret =
 `\(ty:int32) (d:int32).
    tls_s_hs_secret (H:tls_hashf) cst (ss:byte list)
      (tls_sh_prefix (tls_ev_msgs (APPEND (tr:tls_ev list)
                                           [EvMsg F (m:byte list)])))`;;

let l972sh_ws_tm (mterm:term) (n:string) : term = match n with
  | "keys" -> l972sh_keys
  | "est" -> `word 2:int32`
  | "secret" -> l972sh_secret
  | _ -> hfr_ws_tm false mterm n;;

let l972sh_ws_args (stmt:term) (mterm:term) =
  let (vs,_) = strip_forall stmt in
  map (fun v ->
    let t = l972sh_ws_tm mterm (fst(dest_var v)) in
    if type_of t <> type_of v then
      failwith ("l972sh_ws_args type: " ^ fst(dest_var v))
    else t) vs;;

(* the instance of the contract of the key schedule at the region mreg *)
let l972sh_ws_inst =
  let th = SPECL (l972sh_ws_args S2N_HFR_KSWS_CONTRACT_STMT `mreg:num`)
                 S2N_HFR_KSWS_CONTRACT in
  concl th;;

let l972sh_ct =
  let (hyps1, ct1) = dest_imp l972sh_ws_inst in
  (hyps1, snd(strip_comb ct1));;

(* Ik: the precondition P of the contract without the region fact, the type  *)
(* of the extract secret (2: the secrets update before the call writes it)   *)
(* and the secrets of the key (2,0), which the secrets update writes (the    *)
(* glue states them as its own secrets conjunct)                             *)
let l972sh_ik =
  let (_,args) = l972sh_ct in
  let pP = el 6 args in
  let (sv,pb) = dest_abs pP in
  let regfact = `read (memory :> bytes(ka:int64,kl:num)) (s:armstate) =
                 (mreg:num)` in
  let pb1 = subst [`T`,regfact] pb in
  let nk = `~([(word 2:int32,word 0:int32)] = ([]:(int32#int32)list))` in
  let pb2 = subst [`T`,nk] pb1 in
  let estf = `read (memory :> bytes32 (word_add conn
                (word s2n_connection__secrets__extract_secret_type)))
                (s:armstate) = word 2:int32` in
  let pb3 = subst [`T`,estf] pb2 in
  let is_all_keys t =
    (match t with
       Comb(Comb(Const("ALL",_),_),k) -> k = l972sh_keys
     | _ -> false) in
  let all20 = hd(find_terms is_all_keys pb3) in
  let new20 = mk_comb(rator all20,`[]:(int32#int32)list`) in
  let pb4 = subst [new20,all20] pb3 in
  mk_abs(sv,hfr_simp_imp pb4);;

let l972sh_nl =
  let (_,args) = l972sh_ct in
  rhs(concl(DEPTH_CONV BETA_CONV (el 4 args)));;

let l972sh_nl2 =
  match l972sh_nl with
    Comb(Comb(Const("APPEND",_),l),rest) ->
      mk_comb(mk_comb(`APPEND:(int64#num)list->
        (int64#num)list->(int64#num)list`,
                      mk_list(dest_list l @ [hfr_hs496],`:int64#num`)),
              rest)
  | _ -> failwith "l972sh_nl2";;

let l972sh_ws = let (_,args) = l972sh_ct in el 5 args;;

let l972sh_ik2 =
  let (sv,b) = dest_abs l972sh_ik in
  let pure = mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
                             mk_comb(`nonoverlapping:int64#num->
                               int64#num->bool`,
                                     hfr_hs496)),
                     l972sh_ws) in
  mk_abs(sv, mk_conj(b,pure));;

(* Q: the success disjunct of the postcondition, with the region content at  *)
(* the call as a witness, and the relation of the region of AWS-LC           *)
let l972sh_q =
  let (_,args) = l972sh_ct in
  let qQ = el 7 args in
  let (rv, qb1) = dest_abs qQ in
  let (sv2, qb) = dest_abs qb1 in
  let (_,(thn,els)) = dest_cond qb in
  let (_,(thn2,els2)) = dest_cond els in
  let mm = `mc:num` in
  let body = vsubst [mm,`mreg:num`] els2 in
  let pa = `s2n_l972sh_pa (mdr:num->int64->num->byte list->bool)
              (ctx:num->int64) (aeadv:num->int64->(num#byte list)option)
              (blkv:num->int64->num option) (cipv:num->int64->C option)
              (pkv:num->int64->num option) (mreg:num) (mc:num)` in
  mk_abs(rv,mk_abs(sv2,mk_exists(mm,mk_conj(pa,body))));;

let l972sh_sb2 =
 `s2n_tes_next_gcc13_O2 (H:tls_hashf) (val(alg:int32))
    (tls_hkdf_extract (s2n_hmac_hash_gcc13_O2 H (val(alg:int32)))
       (s2n_hmac_block_gcc13_O2 (val(alg:int32)))
       (REPLICATE (EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2)
                  (word 0:byte))
       (REPLICATE (EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2)
                  (word 0:byte)))
    (ss:byte list)`;;

let l972sh_pa_tm =
 `s2n_l972sh_pa (mdr:num->int64->num->byte list->bool) (ctx:num->int64)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (pkv:num->int64->num option) (mreg:num)`;;

(* the extra variables of the glue after eloc: the key exchange *)
let l972sh_extra =
 [`override:int64`; `cpolicy:int64`; `policy:int64`; `prefs:int64`;
  `scurve:int64`; `spkey:int64`; `ccurve:int64`; `cpkey:int64`; `iana:int16`;
  `s2n_l972sh_grp ((kv:num->int64->kex_obj option) mreg spkey)`;
  `s2n_kex_priv ((kv:num->int64->kex_obj option) mreg spkey)`;
  `s2n_kex_pub ((kv:num->int64->kex_obj option) mreg cpkey)`;
  `ss:byte list`; `ad:int64`; `asz:int32`; `aal:int32`; `ag:byte`; `es:int32`;
  `imp "EVP_PKEY_get1_EC_KEY":int64`; `imp "EC_KEY_check_fips":int64`;
  `imp "EC_KEY_check_key":int64`; `imp "EC_KEY_free":int64`;
  `imp "EVP_PKEY_CTX_new":int64`; `imp "EVP_PKEY_derive_init":int64`;
  `imp "EVP_PKEY_derive_set_peer":int64`; `imp "EVP_PKEY_derive":int64`;
  `imp "EVP_PKEY_CTX_free":int64`; `imp "EVP_PKEY_free":int64`;
  `kv:num->int64->kex_obj option`; `kko:num->M`;
  `dh:num->num->byte list->byte list`;
  `aeadv:num->int64->(num#byte list)option`;
  `blkv:num->int64->num option`; `cipv:num->int64->C option`;
  `pkv:num->int64->num option`];;

let l972sh_inst_terms ik pa q nl wsl =
  let l = l972sa_inst_terms ik pa q nl wsl in
  let (a,b) = chop_list 12 l in
  let (a1,a2) = chop_list 5 a in
  a1 @ [`word 2:int32`] @ tl a2 @ [l972sh_sb2] @ b @ l972sh_extra;;

let l972sh_gth () =
  SPECL (l972sh_inst_terms l972sh_ik2 l972sh_pa_tm l972sh_q l972sh_nl2
           l972sh_ws) S2N_L972_GLUE2;;

(* the ghosts of the key exchange: the policy, the curve, the keys, the      *)
(* pre-shared keys list                                                      *)
let l972sh_ghost_pairs1 =
  [`override:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_connection__security_policy_override)))`;
   `cpolicy:int64`, `read (memory :> bytes64 (word_add config
     (word s2n_config__security_policy)))`];;

let l972sh_ghost_pairs2 =
  [`prefs:int64`, `read (memory :> bytes64 (word_add policy
     (word s2n_security_policy__ecc_preferences)))`;
   `scurve:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_ecdhe_server_curve)))`;
   `spkey:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_ecdhe_server_pkey)))`;
   `ccurve:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_ecdhe_client_curve)))`;
   `cpkey:int64`, `read (memory :> bytes64 (word_add conn
     (word s2n_ecdhe_client_pkey)))`;
   `iana:int16`, `read (memory :> bytes16 scurve)`;
   `ad:int64`, `read (memory :> bytes64 (word_add conn
     (word (s2n_connection__psk_params +
            s2n_psk_parameters__psk_list__mem__data))))`;
   `asz:int32`, `read (memory :> bytes32 (word_add conn
     (word (s2n_connection__psk_params +
            s2n_psk_parameters__psk_list__mem__size))))`;
   `aal:int32`, `read (memory :> bytes32 (word_add conn
     (word (s2n_connection__psk_params +
            s2n_psk_parameters__psk_list__mem__allocated))))`;
   `ag:byte`, `read (memory :> bytes8 (word_add conn
     (word (s2n_connection__psk_params +
            s2n_psk_parameters__psk_list__mem__growable))))`;
   `es:int32`, `read (memory :> bytes32 (word_add conn
     (word (s2n_connection__psk_params +
            s2n_psk_parameters__psk_list__element_size))))`];;

let l972sh_ghost_tac : tactic =
  l972sa_ghost_tac THEN
  MAP_EVERY (fun (v,f) -> GHOST_INTRO_TAC v f) l972sh_ghost_pairs1 THEN
  ABBREV_TAC `policy:int64 = if override = word 0 then cpolicy else override`
  THEN
  MAP_EVERY (fun (v,f) -> GHOST_INTRO_TAC v f) l972sh_ghost_pairs2;;

(* ------------------------------------------------------------------------- *)
(* The facts derived at the entry state for the ServerHello: the position in *)
(* the table (the TLS 1.3 machine, the row 35 or 51, the entry 1), the       *)
(* events of the trace and the facts of the position (S2N_L972_A2_FACTS).    *)
(* ------------------------------------------------------------------------- *)

let l972sh_derive_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972sh_derive: no assumption " ^ name) in
  let step name f = try f () with Failure s ->
    failwith ("l972sh_derive " ^ name ^ ": " ^ s) in
  let smw = fnd "sm" (fun c -> c = `sm = word 2:int32`) in
  let sm2 = MP (SPEC `sm:int32` S2N_L972SA_VAL2) smw in
  let htw = fnd "htype" (fun c -> c = `htype = word t0:int32`) in
  let mnw = fnd "mn" (fun c -> c = `mn = word m0:int32`) in
  let fields = step "fields" (fun () ->
    CONJUNCTS (MP (fnd "fields" (fun c -> is_imp c &&
         lhand c = `val (sm:int32) = 2` &&
         can (find_term (fun x -> x = `35`)) c)) sm2)) in
  let tdisj = el 0 fields and lt = el 4 fields in
  let entry = step "entry" (fun () ->
    REWRITE_RULE [s2n_l972_entry; GSYM htw; GSYM mnw]
      (fnd "entry" (fun c -> c = `s2n_l972_entry t0 m0 = 1`))) in
  let prog0 = fnd "prog0" (fun c -> c = `s2n_rel_progress (val (sm:int32))
     (val (htype:int32)) (val (mn:int32)) (tr:tls_ev list)`) in
  let flpos_full = step "flpos" (fun () ->
    REWRITE_RULE [NOT_CONS_NIL]
      (fnd "flpos" (fun c -> is_imp c &&
         lhand c = `~([EvMsg F (m:byte list)] = [])`))) in
  let flpos,flnc =
    if is_conj (concl flpos_full)
    then CONJUNCT1 flpos_full, [CONJUNCT2 flpos_full]
    else flpos_full, [] in
  let prog0' = REWRITE_RULE [sm2] prog0 and flpos' = REWRITE_RULE [sm2] flpos
    in
  let mapev = fnd "mapev" (fun c -> c = `MAP tls_ev_event (APPEND tr
     [EvMsg F (m:byte list)]) = MAP SOME (rs:tls_server_record_event list)`) in
  let hyp = CONJ tdisj (CONJ lt (CONJ entry (CONJ mapev (CONJ prog0' flpos'))))
    in
  let facts = step "A2_FACTS" (fun () ->
    MP (SPECL [`val (htype:int32)`; `val (mn:int32)`; `tr:tls_ev list`;
               `m:byte list`; `rs:tls_server_record_event list`]
         S2N_L972SA_A2_FACTS) hyp) in
  let fs = CONJUNCTS facts in
  let mne = el 0 fs and hdsh = el 1 fs and nohrr = el 2 fs in
  let nfin = el 4 fs in
  let nfin2 = MP (SPEC `tls_nfin (tls_ev_msgs (tr:tls_ev list))`
    (ARITH_RULE `!x. x = 0 ==> ~(x = 2)`)) nfin in
  let msgsne = SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972SA_MSGS_NE in
  ignore mne; ignore hdsh; ignore nohrr;
  MAP_EVERY ASSUME_TAC (sm2 :: fields @ [entry; prog0'; flpos'] @ flnc @ fs @
                        [nfin2; msgsne]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The kind of the message at the entry: the ServerHello is in flight, no    *)
(* ServerHello has been sent, the trace has no Finished.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SH_SH_NE_FIN = prove
 (`~(tls_msg_server_hello = tls_msg_finished)`,
  REWRITE_TAC[tls_msg_server_hello; tls_msg_finished] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let l972sh_pos_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972sh_pos: no assumption " ^ name) in
  let tdisj = fnd "tdisj" (fun c -> c =
    `val (htype:int32) = 35 \/ val (htype:int32) = 51`) in
  let lt = fnd "lt" (fun c -> c =
    `val (mn:int32) < LENGTH (tls13_handshake_gcc13_O2 (val (htype:int32)))`)
      in
  let entry = fnd "entry" (fun c -> c =
    `EL (val (mn:int32)) (tls13_handshake_row_gcc13_O2 (val (htype:int32))) =
     1`) in
  let mapev = fnd "mapev" (fun c -> c =
    `MAP tls_ev_event (APPEND tr [EvMsg F (m:byte list)]) =
     MAP SOME (rs:tls_server_record_event list)`) in
  let prog0 = fnd "prog0" (fun c -> c =
    `s2n_rel_progress 2 (val (htype:int32)) (val (mn:int32)) (tr:tls_ev list)`)
      in
  let flpos = fnd "flpos" (fun c -> c =
    `s2n_rel_progress 2 (val (htype:int32)) (val (mn:int32) + 1)
       (APPEND tr [EvMsg F (m:byte list)])`) in
  let pos = MP (SPECL [`val (htype:int32)`; `val (mn:int32)`;
                       `tr:tls_ev list`; `m:byte list`;
                       `rs:tls_server_record_event list`] S2N_L972SH_POS)
    (CONJ tdisj (CONJ lt (CONJ entry (CONJ mapev (CONJ prog0 flpos))))) in
  let ev = CONJUNCT1 pos and ns = CONJUNCT2 pos in
  let dec = MP (SPEC `m:byte list` S2N_L972SH_DEC) ev in
  let pfx = MP (SPECL [`val (htype:int32)`; `val (mn:int32)`;
                       `tr:tls_ev list`; `m:byte list`;
                       `rs:tls_server_record_event list`] S2N_L972SH_PFX)
    (CONJ tdisj (CONJ lt (CONJ entry (CONJ mapev (CONJ prog0 flpos))))) in
  let app = SPECL [`tr:tls_ev list`; `F`; `m:byte list`]
              TLS_EV_MSGS_APPEND_MSG in
  let pfx' = REWRITE_RULE [GSYM app] pfx in
  (ASSUME_TAC ev THEN ASSUME_TAC ns THEN ASSUME_TAC pfx' THEN
   X_CHOOSE_THEN `sh0:tls_server_hello` STRIP_ASSUME_TAC dec) (asl,w);;

let l972sh_kind_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972sh_kind: no assumption " ^ name) in
  let msgs' = `tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg F (m:byte list)])`
    in
  let ns = fnd "ns" (fun c -> c = `~tls_sent_sh (tls_ev_msgs (tr:tls_ev
    list))`) in
  let dec = fnd "dec" (fun c -> c =
    `tls_dec_typed tls_msg_server_hello tls_get_server_hello (m:byte list) =
     SOME (sh0:tls_server_hello)`) in
  let nohrr = (try fnd "nohrr" (fun c -> c = `~tls_sh_is_hrr
    (sh0:tls_server_hello)`)
      with Failure _ -> EQF_ELIM(fnd "nohrr2" (fun c -> c = `tls_sh_is_hrr
        (sh0:tls_server_hello) = F`))) in
  let hdsh = fnd "hdsh" (fun c -> c =
    `HD (m:byte list) = tls_msg_server_hello`) in
  let nfin0 = fnd "nfin0" (fun c -> c =
    `tls_nfin (tls_ev_msgs (tr:tls_ev list)) = 0`) in
  let app = SPECL [`tr:tls_ev list`; `F`; `m:byte list`] TLS_EV_MSGS_APPEND_MSG
    in
  let s1 = SPECL [`tls_ev_msgs (tr:tls_ev list)`; `m:byte list`;
                  `sh0:tls_server_hello`] S2N_L972SH_SENT in
  let sent1 = REWRITE_RULE [GSYM app] (CONJUNCT1 (MP s1 (CONJ dec nohrr))) in
  let nfin1 = TAC_PROOF((asl,
    `tls_nfin (tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg F (m:byte list)])) =
     0`),
    REWRITE_TAC[app; S2N_HFR_NFIN_APPEND] THEN
    ASM_REWRITE_TAC[S2N_L972SH_SH_NE_FIN; AND_CLAUSES; ADD_CLAUSES]) in
  let butlast = TAC_PROOF((asl,
    `BUTLAST (tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg F (m:byte list)])) =
     tls_ev_msgs tr`),
    REWRITE_TAC[app; BUTLAST_APPEND; NOT_CONS_NIL; BUTLAST; APPEND_NIL]) in
  let last' = TAC_PROOF((asl,
    `LAST (tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg F (m:byte list)])) =
     m`),
    REWRITE_TAC[app; LAST_APPEND; NOT_CONS_NIL; LAST]) in
  let notch = TAC_PROOF((asl, `~(HD (m:byte list) = tls_msg_client_hello)`),
    ASM_REWRITE_TAC[] THEN MP_TAC S2N_L972SH_SH_NE_CH THEN MESON_TAC[]) in
  let flmsg = TAC_PROOF((asl, `s2n_fl_msg [EvMsg F (m:byte list)] = m`),
    REWRITE_TAC[s2n_fl_msg]) in
  let nohrr' = EQF_INTRO nohrr in
  let pfx = fnd "pfx" (fun c -> c =
    `tls_sh_prefix (tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg F (m:byte
      list)])) =
     tls_ev_msgs (APPEND tr [EvMsg F m])`) in
  let ths = [EQF_INTRO ns; EQT_INTRO sent1; nfin1; butlast; last'; flmsg; dec;
             nohrr'; EQF_INTRO notch; nfin0; pfx] in
  ignore hdsh;
  (hfr_rewrite_with ths) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The ClientHello of the trace and the version of the connection.           *)
(* ------------------------------------------------------------------------- *)

(* the ClientHello of the trace, the version of the connection *)
let l972sh_ch_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972sh_ch: no assumption " ^ name) in
  let chne = fnd "chne" (fun c -> c =
    `~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
        (tls_ev_msgs (tr:tls_ev list)) = [])`) in
  let chne2 = MP (SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972SA_CH_NE)
                 chne in
  let imp34 = fnd "actual34" (fun c -> is_imp c && rand c = `actual = word
    34:byte` &&
    can (find_term (fun x -> is_const x && fst (dest_const x) = "FILTER")) c)
      in
  let a34 = MP imp34 chne2 in
  MAP_EVERY ASSUME_TAC [chne2; a34] (asl,w);;

(* the message type of the position: SERVER_HELLO, 1 *)
let l972sh_mt_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972sh_mt: no assumption " ^ name) in
  let smw = fnd "sm" (fun c -> c = `sm = word 2:int32`) in
  let entry = fnd "entry" (fun c -> c =
    `EL (val (mn:int32)) (tls13_handshake_row_gcc13_O2 (val (htype:int32))) =
     1`) in
  let mty = `s2n_conn_message_type_gcc13_O2` in
  let mk smt = TAC_PROOF((asl,
    mk_eq(mk_comb(mk_comb(mk_comb(mk_comb(mty,smt),
      `hs12:num`),`val (htype:int32)`),`val (mn:int32)`), `1`)),
    REWRITE_TAC[s2n_conn_message_type_gcc13_O2; smw] THEN ACCEPT_TAC entry) in
  MAP_EVERY ASSUME_TAC [mk `sm:int32`; mk `word 2:int32`] (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The suite of the connection is that of the ServerHello in flight.         *)
(* ------------------------------------------------------------------------- *)

(* the suite of the connection is that of the ServerHello in flight *)
let l972sh_suite_tac : tactic =
  fun (asl,w) ->
    let fnd name p =
      try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("l972sh_suite: no assumption " ^ name) in
    let ch = fnd "choice" (fun c -> hfr_is_app "EX" c &&
               can (find_term (fun x -> hfr_is_app "s2n_rel_choice" x)) c) in
    let ne = SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972SA_MSGS_NE in
    let chs = CONJUNCTS (MATCH_MP S2N_HFR_CHOICE (CONJ ch ne)) in
    let known = el 0 chs and shs = el 1 chs in
    let dec = fnd "dec" (fun c -> c =
      `tls_dec_typed tls_msg_server_hello tls_get_server_hello (m:byte list) =
       SOME (sh0:tls_server_hello)`) in
    let nohrr = (try fnd "nohrr" (fun c -> c = `~tls_sh_is_hrr
      (sh0:tls_server_hello)`)
      with Failure _ -> EQF_ELIM(fnd "nohrr2" (fun c -> c = `tls_sh_is_hrr
        (sh0:tls_server_hello) = F`))) in
    let app = SPECL [`tr:tls_ev list`; `F`; `m:byte list`]
                TLS_EV_MSGS_APPEND_MSG in
    let s1 = SPECL [`tls_ev_msgs (tr:tls_ev list)`; `m:byte list`;
                    `sh0:tls_server_hello`] S2N_L972SH_SENT in
    let msh = REWRITE_RULE [GSYM app] (CONJUNCT2 (MP s1 (CONJ dec nohrr))) in
    let suite0 = MP (SPEC `sh0:tls_server_hello` shs) msh in
    let msuite = TAC_PROOF((asl,
      `tls_ms_suite (tls_ev_msgs (APPEND (tr:tls_ev list)
                         [EvMsg F (m:byte list)])) = cst`),
      REWRITE_TAC[tls_ms_suite; msh; tls_opt_suite] THEN ACCEPT_TAC suite0) in
    let pvf = fnd "prf" (fun c -> c = `val (alg:int32) = tls_suite_prf cst`) in
    let hl2 = MATCH_MP S2N_HFR_HL2 pvf in
    (hfr_rewrite_with [msuite; hl2; msh] THEN MAP_EVERY ASSUME_TAC [known])
      (asl,w);;

(* ------------------------------------------------------------------------- *)
(* Lemmas of the entry state: the ties of the decoders of the secrets        *)
(* update, the fields of a blob of zeros, the static policy and the curve of *)
(* the server.                                                               *)
(* ------------------------------------------------------------------------- *)

(* the ties of the environment give those of the secrets update *)
let S2N_L972SH_TIES_OF = prove
 (`!(mdr:num->int64->num->byte list->bool) (mo:num->K)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
    (kv:num->int64->kex_obj option) (kko:num->M)
    (pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (sko:num->N) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q).
     s2n_lib_ties mdr mo aeadv blkv cipv ao kv kko pkv scv sko xv xo dhv dho
       rko ro
     ==> s2n_l972sh_ties mdr mo kko aeadv blkv cipv kv pkv`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_lib_ties; s2n_l972sh_ties] THEN
  MESON_TAC[]);;

(* three blobs of 24 bytes in 72 zero bytes *)
let S2N_L972SH_ZERO72 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes(a,72)) s = 0
     ==> read (memory :> bytes(a,24)) s = 0 /\
         read (memory :> bytes(word_add a (word 24),24)) s = 0 /\
         read (memory :> bytes(word_add a (word 48),24)) s = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!m:int64->byte.
      read (bytes(a,24)) m = read (bytes(a,72)) m MOD 2 EXP (8 * 24) /\
      read (bytes(word_add a (word 24),24)) m =
        (read (bytes(a,72)) m DIV 2 EXP (8 * 24)) MOD 2 EXP (8 * 24) /\
      read (bytes(word_add a (word 48),24)) m =
        (read (bytes(a,72)) m DIV 2 EXP (8 * 48)) MOD 2 EXP (8 * 24)`
   ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
    REPEAT CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[MIN] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV);;

(* the first 12 bytes of a blob of zeros *)
let S2N_L972SH_BLOB_FIELDS = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes(a,24)) s = 0
     ==> read (memory :> bytes64 a) s = word 0 /\
         read (memory :> bytes32 (word_add a (word 8))) s = word 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[bytes64; bytes32; READ_COMPONENT_COMPOSE; asword; through;
              read] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `read (bytes(a:int64,8)) (read memory (s:armstate)) = 0`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:int64`; `24`; `8`; `read memory (s:armstate)`]
      READ_BYTES_MOD) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[MOD_0] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `read (bytes(word_add a (word 8):int64,16))
                  (read memory (s:armstate)) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:int64`; `24`; `8`; `read memory (s:armstate)`]
      READ_BYTES_DIV) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[DIV_0] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN `read (bytes(word_add a (word 8):int64,4))
                  (read memory (s:armstate)) = 0` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`word_add a (word 8):int64`; `16`; `4`;
                   `read memory (s:armstate)`] READ_BYTES_MOD) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[MOD_0] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* the policy of the connection is a static object: not NULL, and inside    *)
(* the image or inside the data of the image                                *)
let S2N_L972SH_POL_HD = prove
 (`!(conn:int64) (s:armstate).
     ?rest. s2n_pol_regions conn s =
            CONS (s2n_policy_of conn s,s2n_security_policy_size) rest`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; APPEND; CONS_11] THEN
  MESON_TAC[]);;

let S2N_L972SH_POL_FACTS = prove
 (`!pc (conn:int64) (s:armstate).
     s2n_pol_static pc conn s
     ==> ~(s2n_policy_of conn s = word 0) /\
         (contained (s2n_policy_of conn s,s2n_security_policy_size)
            (word pc,libs2n_size) \/
          contained (s2n_policy_of conn s,s2n_security_policy_size)
            (word(pc + libs2n_data),libs2n_data_size))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_pol_static] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`] S2N_L972SH_POL_HD) THEN
  DISCH_THEN(X_CHOOSE_THEN `rest:(int64#num)list`
    (fun th -> REWRITE_TAC[th])) THEN
  REWRITE_TAC[ALL; EX] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[SND; FST] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[] THEN MESON_TAC[]);;

(* a region inside a static region is apart from what is apart from both *)
let S2N_L972SH_CONT_APART = prove
 (`!(r:int64#num) (x:int64#num) (r1:int64#num) (r2:int64#num).
     (contained r r1 \/ contained r r2) /\
     nonoverlapping x r1 /\ nonoverlapping x r2
     ==> nonoverlapping r x`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `r1:int64#num` THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `r2:int64#num` THEN ASM_REWRITE_TAC[]]);;

let S2N_L972SH_CURVE_MEM = prove
 (`!(conn:int64) (s:armstate) (cu:int64).
     ~(cu = word 0) /\ MEM cu (s2n_pol_curve_list conn s)
     ==> MEM (cu,8) (s2n_pol_regions conn s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x. MEM x (s2n_pol_curve_list conn s) /\
                    (cu:int64,8) = s2n_fp_blk x 8` ASSUME_TAC THENL
   [EXISTS_TAC `cu:int64` THEN ASM_REWRITE_TAC[s2n_fp_blk; PAIR_EQ]; ALL_TAC]
     THEN
  REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM_MAP] THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972SH_CURVE_FACTS = prove
 (`!pc (conn:int64) (s:armstate) (cu:int64).
     s2n_pol_static pc conn s /\ ~(cu = word 0) /\
     MEM cu (s2n_pol_curve_list conn s)
     ==> contained (cu,2) (word pc,libs2n_size) \/
         contained (cu,2) (word(pc + libs2n_data),libs2n_data_size)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_pol_static] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if hfr_is_app "ALL" (concl th) &&
       can (find_term (fun x -> is_const x &&
                                fst(dest_const x) = "s2n_pol_regions"))
         (concl th)
    then MP_TAC(REWRITE_RULE[GSYM ALL_MEM] th) else NO_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `(cu:int64,8)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC S2N_L972SH_CURVE_MEM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[SND; FST; EX] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`cu:int64`; `8`] THEN
    CONJ_TAC THENL [hfr_cont_leaf; ASM_REWRITE_TAC[]];
    DISJ2_TAC THEN MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`cu:int64`; `8`] THEN
    CONJ_TAC THENL [hfr_cont_leaf; ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The key exchange facts of the invariant at the ServerHello in flight.     *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SH_OPT_ALL = prove
 (`!(q:A->bool) (x:A option). tls_opt_all q x ==> ?y. x = SOME y /\ q y`,
  GEN_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:A option` (cases "option")) THEN
  REWRITE_TAC[tls_opt_all; option_DISTINCT; option_INJ] THEN MESON_TAC[]);;

let S2N_L972SH_GRP_OF = prove
 (`!(ob:kex_obj option) g k.
     ob = SOME(Kex_pkey(Evp_pkey_pair g k)) ==> s2n_l972sh_grp ob = g`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[s2n_l972sh_grp]);;

let l972sh_kex_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972sh_kex: no assumption " ^ name) in
  let nohrr = (try fnd "nohrr" (fun c -> c = `~tls_sh_is_hrr
    (sh0:tls_server_hello)`)
      with Failure _ -> EQF_ELIM(fnd "nohrr2" (fun c -> c = `tls_sh_is_hrr
        (sh0:tls_server_hello) = F`))) in
  let ant = `tls_opt_all (\sh. ~tls_sh_is_hrr sh) (SOME
    (sh0:tls_server_hello))` in
  let kex1 = fnd "kex1" (fun c -> is_imp c && aconv (lhand c) ant &&
    can (find_term (fun x -> x = `s2n_kex_priv`)) c) in
  let antth = TAC_PROOF((asl,ant),
    REWRITE_TAC[tls_opt_all] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    ACCEPT_TAC nohrr) in
  let cs = CONJUNCTS (MP kex1 antth) in
  let c3 = el 2 cs in
  let c3' = CONV_RULE(DEPTH_CONV BETA_CONV) (REWRITE_RULE[tls_opt_all] c3) in
  let ex = MATCH_MP S2N_L972SH_OPT_ALL c3' in
  let (yv,_) = dest_exists (concl ex) in
  let (ty1,ty2) = (match snd(dest_type (type_of yv)) with [a;b] -> (a,b) | _ ->
    failwith "prod") in
  let grp = mk_var("grp",ty1) and kx = mk_var("kx",ty2) in
  (MAP_EVERY ASSUME_TAC [el 0 cs; el 1 cs] THEN
   X_CHOOSE_THEN yv STRIP_ASSUME_TAC ex THEN
   MP_TAC(ISPEC yv PAIR_SURJECTIVE) THEN
   DISCH_THEN(X_CHOOSE_THEN grp (X_CHOOSE_THEN kx SUBST_ALL_TAC)) THEN
   RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV GEN_BETA_CONV)) THEN
   hfr_split_tac) (asl,w);;

(* the group of the server's key object, in the form of the glue *)
let l972sh_grp_tac : tactic = fun (asl,w) ->
  let f1 = snd (find (fun (_,t) -> let c = concl t in
    is_eq c && lhand c = `(kv:num->int64->kex_obj option) mreg spkey` &&
    can (find_term (fun x -> x = `Evp_pkey_pair`)) c) asl) in
  ASSUME_TAC (MATCH_MP S2N_L972SH_GRP_OF f1) (asl,w);;

(* the key exchange facts of the glue *)
let l972sh_cl_kexf : tactic = fun (asl,w) ->
  if not (can (find_term (fun x -> is_const x &&
                           fst(dest_const x) = "s2n_l972sh_grp")) w)
  then failwith "l972sh_cl_kexf: not a key exchange goal" else
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972sh_cl_kexf: no assumption " ^ name) in
  let grpeq = fnd "grp" (fun c -> is_eq c &&
    lhand c = `s2n_l972sh_grp ((kv:num->int64->kex_obj option) mreg spkey)`) in
  if is_eq w && lhs w = `ss:byte list` then failwith "not here" else
  if is_eq w && can (find_term (fun x -> x = `dh:num->num->byte list->byte
    list`)) w
  then begin
    let pdef = fnd "P" (fun c -> is_eq c && lhs c = `P:tls_prims`) in
    let sseq = fnd "ss" (fun c -> is_eq c && lhs c = `ss:byte list` &&
      can (find_term (fun x -> x = `tls_p_dh`)) c) in
    (REWRITE_TAC[grpeq] THEN
     MP_TAC(REWRITE_RULE[pdef; s2n_prims_of; tls_p_dh] sseq) THEN
     DISCH_THEN(ACCEPT_TAC o SYM)) (asl,w)
  end else
    (REWRITE_TAC[grpeq] THEN FIRST_ASSUM ACCEPT_TAC) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The static facts (S2N_L972_STATICS): before the environment is unfolded,  *)
(* the lemma at the environment of the goal, for every state s that has the  *)
(* code and s2n_srv_env.                                                     *)
(* ------------------------------------------------------------------------- *)

let l972sh_statics0_tac : tactic = fun (asl,w) ->
  let th0 = SPEC_ALL S2N_L972_STATICS in
  let cs0 = conjuncts (lhand (concl th0)) in
  let c0 = hd cs0 in
  let a = snd(find (fun (_,t) ->
    try ignore(term_match [] c0 (concl t)); true with Failure _ -> false)
    asl) in
  let th1 = INSTANTIATE (term_match [] c0 (concl a)) th0 in
  let cs = conjuncts (lhand (concl th1)) in
  let b = list_mk_conj (tl cs) in
  let th2 = DISCH b (MP th1 (end_itlist CONJ (a :: CONJUNCTS (ASSUME b)))) in
  ASSUME_TAC (GEN `s:armstate` th2) (asl,w);;

let l972sh_cl_statics : tactic = fun (asl,w) ->
  let imp = snd (find (fun (_,t) -> is_forall(concl t) &&
    can (find_term (fun x -> is_const x &&
      fst(dest_const x) = "s2n_tls13_empty_digests_gcc13_O2")) (concl t))
    asl) in
  let loaded = snd (find (fun (_,t) -> concl t =
    `aligned_bytes_loaded (s:armstate) (word pc:int64)
       s2n_tls_libs2n_gcc13_O2_mc`) asl) in
  let env = snd (find (fun (_,t) -> concl t =
    `s2n_srv_env pc imp (hs12:num) (sm12:num) (s:armstate)`) asl) in
  let th = MP (SPEC `s:armstate` imp) (CONJ loaded env) in
  ACCEPT_TAC (find (fun t -> concl t = w) (CONJUNCTS th)) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The closers of the entry conjuncts that are specific to the ServerHello   *)
(* (the secrets of the type 2, the key exchange).                            *)
(* ------------------------------------------------------------------------- *)

(* the contracts of the key exchange functions of the library *)
let l972sh_cl_kexc : tactic = fun (asl,w) ->
  let kex = snd (find (fun (_,t) -> hfr_is_app "s2n_lib_kex" (concl t)) asl) in
  let cs = CONJUNCTS (REWRITE_RULE[s2n_lib_kex] kex) in
  ACCEPT_TAC (find (fun t -> concl t = w) cs) (asl,w);;

(* the ties of the decoders of the secrets update *)
let l972sh_cl_ties : tactic = fun (asl,w) ->
  let ties = snd (find (fun (_,t) -> hfr_is_app "s2n_lib_ties" (concl t)) asl)
    in
  ACCEPT_TAC (MATCH_MP S2N_L972SH_TIES_OF ties) (asl,w);;

(* the type of the secrets of the message: the message type is 1 *)
let l972sh_cl_stype : tactic =
  FIRST_ASSUM(fun mt ->
    if concl mt = `s2n_conn_message_type_gcc13_O2 sm hs12 (val (htype:int32))
                    (val (mn:int32)) = 1` then
      REWRITE_TAC[mt; s2n_tsu_stype_gcc13_O2] THEN CONV_TAC NUM_REDUCE_CONV
    else NO_TAC);;

let l972sh_cl_pa_refl : tactic = MATCH_ACCEPT_TAC S2N_L972SH_PA_REFL;;

(* ------------------------------------------------------------------------- *)
(* The facts of the static policy and the closers of the conjuncts of the    *)
(* entry goal about the policy and the curve.                                *)
(* ------------------------------------------------------------------------- *)

(* the facts of the static policy: not NULL, in the image or in its data,
   and *)
(* the same for the curve of the server *)
let l972sh_pol_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972sh_pol: no assumption " ^ name) in
  let geqs = hfr_geqs asl in
  let ps = fnd "static" (fun c -> c = `s2n_pol_static pc conn s`) in
  let polasm = fnd "policy" (fun c -> c =
    `(if override = word 0 then cpolicy else override) = (policy:int64)`) in
  let pf = MATCH_MP S2N_L972SH_POL_FACTS ps in
  let pf' = REWRITE_RULE (geqs @ [s2n_policy_of; LET_DEF; LET_END_DEF; polasm])
              pf in
  let scnz = fnd "scurve" (fun c -> c = `~(scurve = word 0:int64)`) in
  let scm = fnd "scurve mem" (fun c -> c =
    `scurve = word 0 \/ MEM scurve (s2n_pol_curve_list conn s)`) in
  let scm' = CONV_RULE(REWRITE_CONV[scnz]) scm in
  let cf = MATCH_MP S2N_L972SH_CURVE_FACTS (CONJ ps (CONJ scnz scm')) in
  MAP_EVERY ASSUME_TAC (CONJUNCTS pf' @ [cf]) (asl,w);;

(* ~(override = 0 /\ cpolicy = 0) *)
let l972sh_cl_polz : tactic = fun (asl,w) ->
  if w <> `~(override = word 0:int64 /\ cpolicy = word 0:int64)`
  then failwith "l972sh_cl_polz: not the goal" else
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972sh_cl_polz: no assumption " ^ name) in
  let polnz = fnd "polnz" (fun c -> c = `~(policy = word 0:int64)`) in
  let polasm = fnd "policy" (fun c -> c =
    `(if override = word 0 then cpolicy else override) = (policy:int64)`) in
  (DISCH_THEN(CONJUNCTS_THEN2 (fun o0 -> ASSUME_TAC o0) (fun c0 ->
     ASSUME_TAC c0)) THEN
   FIRST_ASSUM(fun o0 -> if concl o0 = `override = word 0:int64` then
     FIRST_ASSUM(fun c0 -> if concl c0 = `cpolicy = word 0:int64` then
       MP_TAC(REWRITE_RULE[o0; c0; COND_CLAUSES] polasm) THEN
       DISCH_THEN(fun th -> MP_TAC(REWRITE_RULE[GSYM th] polnz)) THEN
       REWRITE_TAC[]
     else NO_TAC) else NO_TAC)) (asl,w);;

(* the policy and the curve are apart from the regions of the glue *)
let l972sh_cl_polnov : tactic = fun (asl,w) ->
  (match w with
     Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_) ->
       if r <> `(policy:int64,72)` && r <> `(scurve:int64,2)` then
         failwith "l972sh_cl_polnov: not the goal"
   | _ -> failwith "l972sh_cl_polnov: not the goal");
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972sh_cl_polnov: no assumption " ^ name) in
  let (_,args) = strip_comb w in
  let r = (match args with
      [Comb(_,r);_] -> r | _ -> failwith "polnov goal") in
  let pcont = fnd "cont" (fun c -> is_disj c &&
    (try fst(dest_const(fst(strip_comb(lhand c)))) = "contained" with _ ->
      false) &&
    can (find_term (fun x -> x = r)) c) in
  (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
   REPEAT CONJ_TAC THEN
   (MATCH_MP_TAC S2N_L972SH_CONT_APART THEN
    MAP_EVERY EXISTS_TAC [`(word pc:int64,libs2n_size)`;
                          `(word (pc + libs2n_data):int64,libs2n_data_size)`]
                            THEN
    (CONJ_TAC THENL [ACCEPT_TAC pcont; ALL_TAC]) THEN
    CONJ_TAC THEN l972sax_nov_close)) (asl,w);;

let l972sh_entry_close : tactic =
  FIRST [FIRST_ASSUM ACCEPT_TAC THEN NO_TAC;
         l972sh_cl_kexc THEN NO_TAC;
         l972sh_cl_ties THEN NO_TAC;
         l972sh_cl_pa_refl THEN NO_TAC;
         l972sh_cl_kexf THEN NO_TAC;
         l972sh_cl_polz THEN NO_TAC;
         l972sh_cl_polnov THEN NO_TAC;
         l972sh_cl_statics THEN NO_TAC;
         l972sh_cl_stype THEN NO_TAC;
         l972sa_entry_close];;

(* ------------------------------------------------------------------------- *)
(* The blobs of the KEM groups are zero at the entry.                        *)
(* ------------------------------------------------------------------------- *)

(* the six blobs of the KEM parameters are zero, from the two ranges of 72   *)
(* bytes of the freshness part                                               *)
let l972sh_blob_tac : tactic = fun (asl,w) ->
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972sh_blob: no assumption " ^ name) in
  let z1 = fnd "z1" (fun c -> c =
    `read (memory :> bytes (word_add conn (word 680),72)) s = 0`) in
  let z2 = fnd "z2" (fun c -> c =
    `read (memory :> bytes (word_add conn (word 784),72)) s = 0`) in
  let norm th = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                  (REWRITE_RULE[S2N_WORD_ADD_NEST] th) in
  let zs th = CONJUNCTS (MATCH_MP S2N_L972SH_ZERO72 th) in
  let blobs = map norm (zs z1 @ zs z2) in
  let b832 = find (fun th -> can (find_term (fun x -> x = `832`)) (concl th))
               blobs in
  let flds = map norm (CONJUNCTS (MATCH_MP S2N_L972SH_BLOB_FIELDS b832)) in
  MAP_EVERY ASSUME_TAC (blobs @ flds) (asl,w);;

(* ---- the contract of the key schedule for the ServerHello ---- *)

(* the lemma of the key schedule contract with the secret of the type 2 *)
let S2N_L972SH_NOEARLY = prove
 (`!htype:int32. (val htype = 35 \/ val htype = 51)
                 ==> word_and (word 64:int32) htype = word 0`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `htype:int32` WORD_VAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC WORD_REDUCE_CONV);;

let l972sh_wsc_mc =
  let th = SPECL (l972sh_ws_args S2N_HFR_KSWS_CONTRACT_STMT `mc:num`)
                 S2N_HFR_KSWS_CONTRACT in
  REWRITE_RULE[ASSUME `~(conn = word 0:int64)`; NOT_CONS_NIL; COND_CLAUSES]
    th;;

let l972sh_wsc_parts =
  let (hy,ct) = dest_imp (concl l972sh_wsc_mc) in
  (hy, snd(strip_comb ct));;

let l972sh_cl_ks_start : tactic =
  fun (asl,w) ->
    let (hd,args) = strip_comb w in
    (match args with
      [f;n;pc;conn;nl2;ws;pm;qm] ->
        let (hy,wargs) = l972sh_wsc_parts in
        let mc = `mc:num` in
        let nl = el 4 wargs in
        let pw = mk_abs(mc, el 6 wargs) and qw = mk_abs(mc, el 7 wargs) in
        let hh = `s2n_l972sh_pa (mdr:num->int64->num->byte list->bool)
                    (ctx:num->int64)
                    (aeadv:num->int64->(num#byte list)option)
                    (blkv:num->int64->num option) (cipv:num->int64->C option)
                    (pkv:num->int64->num option) (mreg:num)` in
        let th = ISPECL [f; n; pc; conn; nl; nl2; ws; pm; qm; pw; qw; hh;
                         `ka:int64`; `kl:num`] S2N_HFR_CONTRACT_MONO2 in
        (MATCH_MP_TAC th THEN REPEAT CONJ_TAC) (asl,w)
    | _ -> failwith "l972sh_cl_ks_start");;

let l972sh_sg k1 k2 =
  CONV_RULE(DEPTH_CONV NUM_RED_CONV)
    (REWRITE_RULE[VAL_WORD; DIMINDEX_32]
      (SPECL [`pc:num`; `conn:int64`; k1; k2;
              `imp "__tls_get_addr":int64`; `tlsb:int64`; `ea:int64`;
              `el:num`; `ev:num`] S2N_HFR_SECRETS_GET));;

let l972sh_sg20 = l972sh_sg `word 2:int32` `word 0:int32`;;

(* the AEAD context of the server at the region mc is not NONE: the views   *)
(* of the region mc are those of the entry region (PA), and the context of   *)
(* the server at the entry is the zeroed one (no ServerHello sent)           *)
let l972sh_aead_tac : tactic = fun (asl,w) ->
  let fnd name p =
    try snd (find (fun (_,th) -> p (concl th)) asl)
    with Failure _ -> failwith ("l972sh_aead_tac: no assumption " ^ name) in
  let pa = fnd "pa" (fun c -> hfr_is_app "s2n_l972sh_pa" c && rand c =
    `mc:num`)
    in
  let a_eq = CONJUNCT1 (REWRITE_RULE[s2n_l972sh_pa] pa) in
  let g32 = fnd "g32" (fun c -> c = `read (memory :> bytes64 (word_add sec
    (word 32))) s = actxs`) in
  let is_some c = is_eq c &&
    (match rand c with Comb(Const("SOME",_),_) -> true | _ -> false) &&
    hfr_has_var "aeadv" (lhand c) && free_in `mreg:num` (lhand c) in
  let somes = mapfilter (fun (_,th) ->
    if is_some (concl th) then REWRITE_RULE[g32] th else failwith "no")
    asl in
  REWRITE_TAC (a_eq :: somes @ [distinctness "option"]) (asl,w);;

let l972sh_all_tac : tactic =
  REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV)
    THEN
  REWRITE_TAC[COND_CLAUSES] THEN
  REPEAT CONJ_TAC THEN
  FIRST (map (fun t -> t THEN NO_TAC)
   [ACCEPT_TAC l972sh_sg20;
    l972sh_aead_tac; l972sax_nov_all]);;

let l972sh_keys_tac : tactic =
  FIRST_ASSUM(fun th ->
    if concl th = `val (htype:int32) = 35 \/ val (htype:int32) = 51`
    then ASSUME_TAC (MP (SPEC `htype:int32` S2N_L972SH_NOEARLY) th)
    else NO_TAC) THEN
  REWRITE_TAC[s2n_server_key_schedule_keys_gcc13_O2] THEN
  hfr_rw [`sm = word 2:int32`] THEN
  hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
    (val (mn:int32)) = 1`] THEN
  hfr_rw [`cmode = word 0:int32`] THEN
  hfr_rw [`word_and (word 64:int32) (htype:int32) = word 0`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[VAL_WORD_0] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN CONV_TAC(DEPTH_CONV WORD_RED_CONV)
    THEN REWRITE_TAC[];;

let l972sh_ks_close : tactic =
  FIRST (map (fun t -> t THEN NO_TAC)
    [FIRST_ASSUM ACCEPT_TAC; l972sh_keys_tac; hfr_cf_cmode; l972sh_all_tac;
     l972sax_entry_close_base]);;

let l972sh_p1 : tactic =
  X_GEN_TAC `mc:num` THEN DISCH_TAC THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  MATCH_MP_TAC l972sh_wsc_mc THEN REPEAT CONJ_TAC THEN l972sh_ks_close;;

(* ----- p3 ----- *)
(* copy of l972x_cf_p3 with the message type 15 *)
let l972sh_p3 : tactic =
  MAP_EVERY X_GEN_TAC [`sp:int64`; `u0:armstate`; `u1:armstate`; `rr:int32`]
    THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "nv")
    (CONJUNCTS_THEN2 (LABEL_TAC "pm")
      (CONJUNCTS_THEN2 (LABEL_TAC "qw") (LABEL_TAC "fr")))) THEN
  USE_THEN "pm" STRIP_ASSUME_TAC THEN
  USE_THEN "nv" (fun th ->
    MAP_EVERY ASSUME_TAC
      (CONJUNCTS (CONV_RULE(DEPTH_CONV NUM_RED_CONV)
        (CONV_RULE(DEPTH_CONV GEN_BETA_CONV)
          (REWRITE_RULE[ALL_APPEND; ALL; MAP; s2n_tls13_secret_slot_gcc13_O2;
                        VAL_WORD; DIMINDEX_32] th))))) THEN
  REWRITE_TAC[s2n_hfr_q] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `read (memory :> bytes(ka:int64,kl:num)) u0` THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; USE_THEN "qw" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  USE_THEN "qw" (X_CHOOSE_THEN `m':num` STRIP_ASSUME_TAC) THEN
  hfr_rw [`sm = word 2:int32`] THEN
  hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
    (val (mn:int32)) = 1`] THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  REWRITE_TAC hfr_cf_fin_defs THEN REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  (fun (asl,w) ->
    let fnd p = snd (find (fun (_,th) -> p (concl th)) asl) in
    let th_sm = fnd (fun c -> c = `sm = word 2:int32`) in
    let th_mt = fnd (fun c -> c = `s2n_conn_message_type_gcc13_O2 (word 2) hs12
      (val (htype:int32)) (val (mn:int32)) = 1`) in
    FIRST_X_ASSUM(fun th ->
      if hfr_is_app "s2n_hfr_fin_hashes" (concl th) then
        MAP_EVERY ASSUME_TAC
          (CONJUNCTS (REWRITE_RULE ([th_sm; th_mt] @ hfr_cf_fin_defs @
                                    [ARITH_EQ; COND_CLAUSES]) th))
      else NO_TAC) (asl,w)) THEN
  l972sax_keep_rw_ks_tac2 S2N_HFR_FRAME_BYTES_KS THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  FIRST_X_ASSUM(fun th ->
    if (try lhand(concl th) = `read (memory :> bytes(ka:int64,kl:num)) u1` with
      Failure _ -> false)
    then REWRITE_TAC[th] else NO_TAC) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         FIRST_ASSUM(fun clause ->
           if is_forall(concl clause) &&
              (try is_imp(snd(strip_forall(concl clause))) with Failure _ ->
                false) &&
              hfr_has_var "mdr" (concl clause)
           then MATCH_MP_TAC clause THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC
           else NO_TAC)];;

(* ----- kept ----- *)
(* the frame of the kept hypotheses of my glue has two lists of regions, the *)
(* explicit ones and those of the allocator: the sequence of the two is the  *)
(* frame of the concatenation                                                *)
let S2N_L972SH_MC_APPEND = prove
 (`!(l1:((armstate,num)component)list) l2.
     MAYCHANGE l1 ,, MAYCHANGE l2 = MAYCHANGE (APPEND l1 l2)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_L972SH_MC_MAP_APPEND = prove
 (`!l1 l2. MAYCHANGE (MAP (\r. memory :> bytes r) l1) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) l2) =
           MAYCHANGE (MAP (\r. memory :> bytes r) (APPEND l1 l2))`,
  REWRITE_TAC[MAP_APPEND; S2N_L972SH_MC_APPEND]);;

(* the disjointness of the carved allocator regions from the fixed regions   *)
(* of the environment, as ALL facts the keep closers find by assumption *)
let l972sh_carves_apart_tac : tactic = fun (asl,w) ->
  let regions = `regions:(int64#num)list` in
  let carves = `s2n_hsee_carves
    [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
     sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
     iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)] regions` in
  let blk = rand (rator carves) in
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972sh_carves_apart: no assumption " ^ name)
    in
  let ok = fnd "ok" (fun c -> c = mk_comb(`s2n_hsee_carves_ok`,blk)) in
  let z = fnd "z" (fun c -> c =
    `ALL (nonoverlapping (word 0:int64,1)) (regions:(int64#num)list)`) in
  let have = mapfilter (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),x)),r)
        when r = carves -> x
    | _ -> failwith "no") asl in
  let ths = mapfilter (fun (_,th) ->
    match concl th with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),x)),r)
        when r = regions && not (mem x have) ->
          let (c,k) = dest_pair x in
          MP (SPECL [blk; regions; c; k] S2N_HSEE_CARVES_APART)
             (CONJ z (CONJ ok th))
    | _ -> failwith "no") asl in
  MAP_EVERY ASSUME_TAC ths (asl,w);;

(* ----- all ----- *)
(* the closers of the entry conjuncts of the lift of the server's Finished *)

let l972sh_keep_part (flem:thm) : tactic =
  RULE_ASSUM_TAC(fun th ->
    if free_in `u1:armstate` (concl th) && is_comb (concl th) &&
       (try fst(dest_const(fst(strip_comb(rator(rator(concl th)))))) = ",,"
        with Failure _ -> false)
    then REWRITE_RULE[S2N_L972SH_MC_MAP_APPEND] th else th) THEN
  hfr_expand_all_tac THEN l972sax_keep_tac flem;;

let l972sh_cl_kept2 (flem:thm) : tactic =
  hfr_rw [`sm = word 2:int32`] THEN
  hfr_rw [`s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
            (val (mn:int32)) = 1`] THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  (fun (asl,w) ->
    let (vs,_) = strip_forall w in
    (match vs with
       [_;_] -> MAP_EVERY X_GEN_TAC [`u0:armstate`; `u1:armstate`]
     | [_;_;_] -> MAP_EVERY X_GEN_TAC [`rr:int32`; `u0:armstate`;
                                       `u1:armstate`]
     | _ -> failwith "l972sh_cl_kept2: variables") (asl,w)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  l972sh_keep_part flem;;

(* the secrets that the secrets update leaves, in the forms of the RFC, at   *)
(* the state u0 of the contract                                              *)
let S2N_L972SH_FK = prove
 (`!H (c:int16) (alg:int32) (sb2:byte list) (label:string)
    (ms:(byte list)list).
     val alg = tls_suite_prf c
     ==> s2n_tsu_fk_gcc13_O2 H (val alg) sb2 label ms =
         tls_finished_key H c (s2n_tsu_ds_gcc13_O2 H (val alg) sb2 label ms)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_tsu_fk_gcc13_O2; tls_finished_key; s2n_hmac_hash_gcc13_O2;
              s2n_hmac_block_gcc13_O2; tls_suite_hl; tls_suite_block;
              s2n_hmac_digest_sizes_gcc13_O2] THEN
  UNDISCH_TAC `val (alg:int32) = tls_suite_prf c` THEN
  REWRITE_TAC[tls_suite_prf] THEN COND_CASES_TAC THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC(DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV);;

let l972sh_tsu_rfc (asl:(string*thm) list) (st:term) : thm list =
  let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
    with Failure _ -> failwith ("l972sh_tsu_rfc: no assumption " ^ name) in
  let tsu = fnd "tsu" (fun c -> hfr_is_app "s2n_tsu_secrets_gcc13_O2" c &&
                                rand c = st) in
  let valalg = fnd "valalg" (fun c -> c = `val (alg:int32) = tls_suite_prf
    cst`) in
  let hs' = MP (SPECL [`H:tls_hashf`; `cst:int16`; `ss:byte list`;
                       `val (alg:int32)`] S2N_L972SH_HSECRET) valalg in
  let hsec = `tls_handshake_secret (H:tls_hashf) cst (ss:byte list)` in
  let ms1 = `tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg F (m:byte list)])` in
  let tsuth = MP (SPECL [`H:tls_hashf`; `cst:int16`; `alg:int32`;
                         `ss:byte list`; hsec; ms1] S2N_L972SH_TSU)
                 (CONJ valalg (REFL hsec)) in
  let fk lab = MP (SPECL [`H:tls_hashf`; `cst:int16`; `alg:int32`; hsec;
                          lab; ms1] S2N_L972SH_FK) valalg in
  let facts = REWRITE_RULE [s2n_tsu_secrets_gcc13_O2; ARITH_EQ] tsu in
  let facts' = REWRITE_RULE (hs' :: fk `"c hs traffic"` :: fk `"s hs traffic"`
                             :: CONJUNCTS tsuth) facts in
  CONJUNCTS facts';;

let l972sh_tsu_facts_tac : tactic = fun (asl,w) ->
  MAP_EVERY ASSUME_TAC (l972sh_tsu_rfc asl `u0:armstate`) (asl,w);;

let l972sh_pfx_tm =
  `tls_sh_prefix (tls_ev_msgs (APPEND (tr:tls_ev list)
                                      [EvMsg F (m:byte list)])) =
   tls_ev_msgs (APPEND tr [EvMsg F m])`;;

let l972sh_pfx_tac : tactic = fun (asl,w) ->
  let pfx = snd (find (fun (_,t) -> concl t = l972sh_pfx_tm) asl) in
  REWRITE_TAC[pfx] (asl,w);;

let l972sh_slots_tac : tactic =
  REWRITE_TAC[ALL; s2n_tls13_secret_slot_gcc13_O2; VAL_WORD; DIMINDEX_32] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV)
    THEN
  REWRITE_TAC[COND_CLAUSES] THEN l972sh_pfx_tac THEN
  FIRST_ASSUM ACCEPT_TAC;;

let l972sh_p2 : tactic =
  X_GEN_TAC `u0:armstate` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC
    THEN
  l972sh_tsu_facts_tac THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp (concl th) && lhand (concl th) = `~(conn = word 0:int64)` then
      MAP_EVERY ASSUME_TAC (CONJUNCTS (MP th (ASSUME `~(conn = word
        0:int64)`)))
    else NO_TAC) THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC(DEPTH_CONV NUM_ADD_CONV)) THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC; l972sh_slots_tac];;

let l972sh_cl_ks : tactic =
  l972sh_cl_ks_start THENL [hfr_cf_p0; l972sh_p1; l972sh_p2; l972sh_p3];;

(* the closure of PA under the digest frame of the transcript update, and   *)
(* under the frame of the secrets update                                    *)
let l972sh_cl_pa_tu : tactic =
  MAP_EVERY X_GEN_TAC [`m1:num`; `m2:num`] THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_L972SH_PA_TU THEN
  MAP_EVERY EXISTS_TAC [`mo:num->K`; `kko:num->M`;
    `kv:num->int64->kex_obj option`; `m1:num`] THEN
  ASM_REWRITE_TAC[] THEN l972sh_cl_ties;;

let l972sh_cl_pa_su : tactic =
  MAP_EVERY X_GEN_TAC [`m1:num`; `m2:num`] THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_L972SH_PA_SU THEN
  MAP_EVERY EXISTS_TAC [`kv:num->int64->kex_obj option`; `m1:num`;
    `[spkey; cpkey; word 0:int64; word 0:int64]`] THEN
  ASM_REWRITE_TAC[];;

let l972sh_cl_h4 : tactic = fun (asl,w) ->
  let (vs,b) = strip_forall w in
  let hd = hfr_head_name b in
  if hd = "s2n_key_schedule_contract_gcc13_O2" then l972sh_cl_ks (asl,w)
  else if hd = "s2n_l972sh_pa" then l972sh_cl_pa_refl (asl,w)
  else if hd = "s2n_key_schedule_update_kept_gcc13_O2" then
    (l972sh_carves_apart_tac THEN
     (if vs = [] then l972sax_cl_kept S2N_HFR_FRAME_BYTES_R4
      else l972sax_cl_kept3 S2N_HFR_FRAME_BYTES_R4)) (asl,w)
  else if vs <> [] && is_imp b then begin
    let (a,_) = dest_imp b in
    if hfr_head_name a = "s2n_handshake_hashes_frame_gcc13_O2" then
      l972sh_cl_pa_tu (asl,w)
    else if hfr_head_name a = "s2n_l972sh_hframe" then
      l972sh_cl_pa_su (asl,w)
    else (l972sh_carves_apart_tac THEN
          l972sh_cl_kept2 S2N_HFR_FRAME_BYTES_R6) (asl,w)
  end
  else failwith "l972sh_cl_h4";;

(* ------------------------------------------------------------------------- *)
(* The goal after the call: the position after the ServerHello.              *)
(* ------------------------------------------------------------------------- *)

(* the positions of the entry 1: the ServerHello of the rows 35 and 51 *)
let S2N_L972SH_POSITIONS = prove
 (`!t mn. (t = 35 \/ t = 51) /\ mn < LENGTH (tls13_handshake_gcc13_O2 t) /\
          EL mn (tls13_handshake_row_gcc13_O2 t) = 1
          ==> t = 35 /\ mn = 1 \/ t = 51 /\ mn = 5`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN
    DISJ_CASES_THEN SUBST_ALL_TAC (CONJUNCT1 th)) THENL
   [REWRITE_TAC[S2N_L972SA_LEN_35; IMP_CONJ] THEN
    SPEC_TAC(`mn:num`,`mn:num`) THEN
    CONV_TAC(EXPAND_CASES_CONV THENC S2N_L972SA_ROW_CONV);
    REWRITE_TAC[S2N_L972SA_LEN_51; IMP_CONJ] THEN
    SPEC_TAC(`mn:num`,`mn:num`) THEN
    CONV_TAC(EXPAND_CASES_CONV THENC S2N_L972SA_ROW_CONV)]);;

let s2n_l972sh_next35 = S2N_L972SA_ROW_CONV
 `s2n_advance_message_next_gcc13_O2 (word 2) (word 0) 35 1`;;

let s2n_l972sh_next51 = S2N_L972SA_ROW_CONV
 `s2n_advance_message_next_gcc13_O2 (word 2) (word 0) 51 5`;;

(* the advance of the message number after the ServerHello is by one *)
let S2N_L972SH_NEXT = prove
 (`!t mn. (t = 35 \/ t = 51) /\ mn < LENGTH (tls13_handshake_gcc13_O2 t) /\
          EL mn (tls13_handshake_row_gcc13_O2 t) = 1
          ==> mn < s2n_advance_message_next_gcc13_O2 (word 2) (word 0) t mn /\
              s2n_advance_message_next_gcc13_O2 (word 2) (word 0) t mn <= mn +
                2`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP S2N_L972SH_POSITIONS th)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
    (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC)) THEN
  REWRITE_TAC[s2n_l972sh_next35; s2n_l972sh_next51] THEN ARITH_TAC);;

(* the success exit: the measure decreases *)
let l972sh_d0_measure : tactic =
  fun (asl,w) ->
    let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("l972sh_d0_measure: no assumption " ^ name)
        in
    let nx = `s2n_advance_message_next_gcc13_O2 (word 2) (word 0)
                (val (htype:int32)) (val (mn:int32))` in
    let t35 = fnd "t" (fun c -> c = `val (htype:int32) = 35 \/
                                     val (htype:int32) = 51`) in
    let ltl = fnd "lt" (fun c -> c = `val (mn:int32) <
       LENGTH (tls13_handshake_gcc13_O2 (val (htype:int32)))`) in
    let ent = fnd "ent" (fun c -> c = `EL (val (mn:int32))
       (tls13_handshake_row_gcc13_O2 (val (htype:int32))) = 1`) in
    let nxth = MP (SPECL [`val (htype:int32)`; `val (mn:int32)`]
                     S2N_L972SH_NEXT) (CONJ t35 (CONJ ltl ent)) in
    let a0 = fnd "mn s'" (fun c -> try lhs c = `read (memory :> bytes32
        (word_add conn (word 2032))) s'` &&
        can (find_term (fun x -> is_const x && fst(dest_const x) =
         "s2n_advance_message_next_gcc13_O2")) (rhs c) with Failure _ -> false)
           in
    let smw = fnd "sm" (fun c -> c = `sm = word 2:int32`) in
    let cmw = fnd "cmode" (fun c -> c = `cmode = word 0:int32`) in
    let a1 = REWRITE_RULE [smw; cmw] a0 in
    let me = fnd "measure" (fun c -> try
      lhs c = `s2n_drv_measure conn (TlsGhost ss tr [EvMsg F m] ri ro R rest S
        inp) s` with Failure _ -> false) in
    let me1 = REWRITE_RULE [s2n_drv_measure; tls_g_inp] me in
    let geqs = hfr_geqs asl in
    let me2 = REWRITE_RULE geqs me1 in
    let mlt = fnd "mn<30" (fun c -> c = `val (mn:int32) < 30`) in
    let th = MP (SPECL [`inp:byte list`; `mn:int32`; nx; `n:num`]
                       S2N_L972SM_MEASURE)
      (CONJ mlt (CONJ (CONJUNCT1 nxth) (CONJ (CONJUNCT2 nxth) me2))) in
    (REWRITE_TAC[s2n_drv_measure; S2N_IMW_DONE_FIELDS; tls_g_inp; a1] THEN
     ACCEPT_TAC th) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The success exit: the facts of the final state.                           *)
(* ------------------------------------------------------------------------- *)

(* the postcondition Q of the glue: the region in the middle (after the      *)
(* secrets update) mc, with the views of the entry region, and the final     *)
(* region m'                                                                 *)
let l972sh_after_q_tac : tactic = fun (asl,w) ->
  let find_head nm = snd (find (fun (_,th) -> hfr_has_head nm th) asl) in
  let q' = CONV_RULE(DEPTH_CONV BETA_CONV)
             (REWRITE_RULE[s2n_hfr_q] (find_head "s2n_hfr_q")) in
  let norm = REWRITE_RULE[ALL; VAL_WORD; DIMINDEX_32; COND_CLAUSES] in
  (MAP_EVERY ASSUME_TAC (CONJUNCTS (CONJUNCT2 q')) THEN
   X_CHOOSE_THEN `mc:num` (fun mth ->
     let pa = REWRITE_RULE[s2n_l972sh_pa] (CONJUNCT1 mth) in
     MAP_EVERY ASSUME_TAC (CONJUNCTS pa) THEN
     X_CHOOSE_THEN `m':num` (fun rth ->
       let rth' = CONV_RULE(DEPTH_CONV GEN_BETA_CONV) (norm rth) in
       let rth'' = CONV_RULE(DEPTH_CONV NUM_RED_CONV) rth' in
       MAP_EVERY ASSUME_TAC (hfr_conjs rth''))
       (CONJUNCT2 mth)) (CONJUNCT1 q')) (asl,w);;

(* the views of the final region are those of the entry region (except the   *)
(* AEAD context of the server, and the key objects: the secrets update      *)
(* freed the key pairs), the relation of the digests composes                *)
let l972sh_dec_compose_tac : tactic = fun (asl,w) ->
  let fnd c = snd (find (fun (_,t) -> concl t = c) asl) in
  let comp f =
    let a = fnd (mk_eq(mk_comb(f,`m':num`),mk_comb(f,`mc:num`)))
    and b = fnd (mk_eq(mk_comb(f,`mc:num`),mk_comb(f,`mreg:num`))) in
    TRANS a b in
  let ths = map comp [`blkv:num->int64->num option`;
                      `cipv:num->int64->C option`;
                      `pkv:num->int64->num option`] in
  let dm0 = snd (find (fun (_,t) -> hfr_has_head "s2n_hfr_dm" t) asl) in
  let step = snd (find (fun (_,t) ->
    concl t = `!q a bs. ~(q = word 0:int64) /\ (mdr:num->int64->num->byte
      list->bool) mc q a bs ==> mdr m' q a bs`) asl) in
  let dm = MP (SPECL [`mdr:num->int64->num->byte list->bool`;
                      `ctx:num->int64`; `mreg:num`; `mc:num`; `m':num`]
                     S2N_HFR_DM_COMPOSE) (CONJ dm0 step) in
  MAP_EVERY ASSUME_TAC (dm :: ths) (asl,w);;

(* the kept parts of the invariant at the final state, from the blindness *)
(* lemma of the regions of the ServerHello tail *)
let l972sh_kblind_gen_tac (lem:thm) : tactic =
  fun (asl,w) ->
    let kb = SPECL l972sa_kblind_args lem in
    let (ant,_) = dest_imp (concl kb) in
    let ag_kind = l972sa_ag_thm asl in
    let geqs = hfr_geqs asl in
    let fnd name p = try snd (find (fun (_,t) -> p (concl t)) asl)
      with Failure _ -> failwith ("l972sh_kblind: no assumption " ^ name) in
    let carves = `s2n_hsee_carves
      [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
       sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
       iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)]
      regions` in
    let blk = rand (rator carves) in
    let ok = fnd "ok" (fun c -> c = mk_comb(`s2n_hsee_carves_ok`,blk)) in
    let z = fnd "z" (fun c -> c =
      `ALL (nonoverlapping (word 0:int64,1)) (regions:(int64#num)list)`) in
    let cont_s' = fnd "cont s'" (fun c -> c =
      mk_comb(mk_comb(`ALL:(int64#num->bool)->(int64#num)list->bool`,
        `\blk:int64#num. read (memory :> bytes blk) (s':armstate) = cont blk`),
        `s2n_hsee_carves_live (live:H->(int64#num)list)
           [conn:int64,s2n_connection_size; hs:int64,s2n_handshake_hashes_size;
            sec:int64,s2n_crypto_parameters_size; config:int64,s2n_config_size;
            iodata:int64,val(hsize:int32); obdata:int64,val(osize:int32)]
           (h1:H)`)) in
    let contgeq = fnd "contgeq" (fun c -> c =
      `(\blk:int64#num. read (memory :> bytes blk) (s:armstate)) = cont`) in
    let cont_s = TAC_PROOF((asl,
      `ALL (\blk. read (memory :> bytes blk) (s:armstate) = cont blk)
         ((live:H->(int64#num)list) h1)`),
      REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `x:int64#num` THEN
      DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      ACCEPT_TAC(BETA_RULE (AP_THM contgeq `x:int64#num`))) in
    let am = fnd "am" (fun c -> c = `allocator_model (regions:(int64#num)list)
      align (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
      (alloc:H->num->int64#H) (free:H->int64->H)`) in
    let hr = fnd "hr" (fun c -> c = `(heap_repr:H->armstate->bool) h1 s`) in
    let pw = CONJUNCT2(CONJUNCT2(MP (SPECL [`h1:H`; `s:armstate`]
      (CONJUNCT1(REWRITE_RULE[allocator_model] am))) hr)) in
    let carves_all a = mk_comb(mk_comb(`ALL:(int64#num->bool)->
        (int64#num)list->bool`,
        mk_comb(`nonoverlapping:int64#num->int64#num->bool`,
                mk_pair(a,`1`))), carves) in
    let frame_arg : tactic =
      MP_TAC(SPEC `a:int64` ag_kind) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM(fun th ->
          if hfr_is_app "ALL" (concl th) &&
             can (find_term (fun t -> t = `s2n_l972sh_W2`)) (concl th)
          then
            MP_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                    (REWRITE_RULE (geqs @ [s2n_l972sh_W2; s2n_l972_W;
                                           ALL_APPEND; ALL]) th))
          else NO_TAC) THEN
        REWRITE_TAC[ALL_APPEND; ALL] THEN
        REPEAT STRIP_TAC THEN REPEAT CONJ_TAC THEN
        FIRST [FIRST_ASSUM ACCEPT_TAC;
               (FIRST_ASSUM(fun th ->
                  if hfr_is_app "nonoverlapping" (concl th) &&
                     can (find_term (fun t -> t = `sk + 130960`)) (concl th)
                  then
                    (ONCE_REWRITE_TAC[S2N_HFR_NOV_SYM] THEN
                     MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
                     EXISTS_TAC (rand(concl th)) THEN
                     CONJ_TAC THENL
                      [REWRITE_TAC[S2N_L972SA_SUBSUB] THEN
                       CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
                       MATCH_MP_TAC S2N_HFR_MIDWIN2 THEN
                       CONJ_TAC THEN ARITH_TAC;
                       ACCEPT_TAC th])
                  else NO_TAC))];
        DISCH_THEN ACCEPT_TAC] in
    let prove_premise c =
      try snd (find (fun (_,t) -> concl t = c) asl)
      with Failure _ ->
        if is_forall c then
          TAC_PROOF((asl,c),
            X_GEN_TAC `a:int64` THEN
            DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
              (DISJ_CASES_THEN ASSUME_TAC)) THENL
             [SUBGOAL_THEN (carves_all `a:int64`) ASSUME_TAC THENL
               [MP_TAC(SPECL [blk; `regions:(int64#num)list`; `a:int64`;
                              `1`] S2N_HSEE_CARVES_APART) THEN
                ANTS_TAC THENL
                 [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  DISCH_THEN ACCEPT_TAC];
                ALL_TAC] THEN
              frame_arg;
              MP_TAC(ISPECL [`live:H->(int64#num)list`; `h1:H`; blk;
                             `regions:(int64#num)list`;
                             `cont:int64#num->num`; `a:int64`;
                             `s:armstate`; `s':armstate`]
                       S2N_L972SM_LIVE_AGREE2) THEN
              ANTS_TAC THENL
               [REPEAT CONJ_TAC THENL
                 [FIRST_ASSUM ACCEPT_TAC;
                  ACCEPT_TAC pw;
                  REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
                  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
                  ACCEPT_TAC z; ACCEPT_TAC ok; ACCEPT_TAC cont_s';
                  ACCEPT_TAC cont_s];
                DISCH_THEN(DISJ_CASES_THEN2 ACCEPT_TAC
                  (fun th -> ASSUME_TAC th THEN frame_arg))]])
        else
          TAC_PROOF((asl,c),
            FIRST [(is_eq c |> fun b -> if b then ALL_TAC else NO_TAC) THEN
                   REWRITE_TAC[] THEN
                   FIRST [FIRST_ASSUM ACCEPT_TAC;
                          (MAP_EVERY (fun th -> ASSUME_TAC th) [] THEN
                           ASM_REWRITE_TAC[] THEN NO_TAC)];
                   (REWRITE_TAC[s2n_srv_apart_fixed; s2n_srv_apart_stack;
                                ALLPAIRS; ALL; ALL_APPEND] THEN
                    REPEAT CONJ_TAC THEN
                    FIRST [FIRST_ASSUM ACCEPT_TAC; l972sax_nov_close;
                           l972sax_nov_all])]) in
    let cnt = ref 0 in
    let rec prove_conj c =
      if is_conj c then
        (let l = prove_conj (lhand c) in CONJ l (prove_conj (rand c)))
      else (incr cnt;
            try prove_premise c
            with Failure m ->
              failwith ("l972sh_kblind_gen_tac: premise " ^ string_of_int !cnt
                ^
                        ": " ^ m)) in
    ASSUME_TAC (MP kb (prove_conj ant)) (asl,w);;

(* the folded conjuncts of kept2 at the final state *)
let l972sh_kept_facts_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if hfr_is_app "s2n_l972sh_kept2" (concl th) &&
       can (find_term (fun x -> x = `s':armstate`)) (concl th) then
      MAP_EVERY ASSUME_TAC
        (hfr_conjs (REWRITE_RULE ([s2n_l972sh_kept2; LET_DEF; LET_END_DEF] @
                                  [APPEND_NIL; ALL]) th))
    else NO_TAC);;

(* the kept parts of the invariant at the final state unfolded like the     *)
(* atoms of the goal (the freshness part is the one of this lift)            *)
let l972sh_unfold_defs = l972sa_inv_unfold_defs @ [s2n_l972sh_fresh_core];;

let l972sh_unfold_kept_tac : tactic = fun (asl,w) ->
  let heads = ["s2n_cfg_ok"; "s2n_int_sid"; "s2n_int_ch"; "s2n_int_choice";
               "s2n_int_heap"; "s2n_l972sh_fresh_core"; "s2n_int_suite";
               "s2n_int_scheme"; "s2n_int_map"; "s2n_srv_cb"; "s2n_srv_heap"]
                 in
  let has_s' c = can (find_term (fun x -> x = `s':armstate`)) c in
  let has_gproj c = can (find_term (fun x -> is_const x &&
      mem (fst(dest_const x)) ["tls_g_rest"; "tls_g_inp"; "tls_g_S"])) c in
  let sel = filter (fun (_,th) -> let c = concl th in
      has_s' c &&
      (exists (fun h -> hfr_has_head h th) heads ||
       (is_eq c && has_gproj c))) asl in
  let ths = map (fun (_,th) ->
    REWRITE_RULE (l972sh_unfold_defs @ [APPEND_NIL; ALL]) th) sel in
  MAP_EVERY ASSUME_TAC (List.concat (map hfr_conjs ths)) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The fields of the connection and the position after the ServerHello.      *)
(* ------------------------------------------------------------------------- *)

(* the advance after the ServerHello is by one, to an entry of the row *)
let S2N_L972SH_FACTS = prove
 (`!t mn. (t = 35 \/ t = 51) /\ mn < LENGTH (tls13_handshake_gcc13_O2 t) /\
          EL mn (tls13_handshake_row_gcc13_O2 t) = 1
          ==> s2n_advance_message_next_gcc13_O2 (word 2) (word 0) t mn =
              mn + 1 /\
              mn + 1 < LENGTH (tls13_handshake_gcc13_O2 t)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP S2N_L972SH_POSITIONS th)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
    (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC)) THEN
  REWRITE_TAC[s2n_l972sh_next35; s2n_l972sh_next51; S2N_L972SA_LEN_35;
              S2N_L972SA_LEN_51] THEN CONV_TAC NUM_REDUCE_CONV);;

let s2n_l972sh_fields_stmt =
 `!(conn:int64) (tr:tls_ev list) (m:byte list) (nx:num) (s:armstate)
   (s':armstate).
     s2n_srv_fields_in conn tr s /\
     ~(m = []) /\ HD m = tls_msg_server_hello /\
     ~(tls_hello_retry_request m) /\
     nx < 30 /\ 1 <= nx /\
     (val(read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__state_machine))) s) = 2
      ==> nx < LENGTH (tls13_handshake_gcc13_O2
            (val(read (memory :> bytes32 (word_add conn
              (word s2n_connection__handshake__handshake_type))) s)))) /\
     s2n_rel_progress
       (val(read (memory :> bytes32 (word_add conn
          (word s2n_connection__handshake__state_machine))) s))
       (val(read (memory :> bytes32 (word_add conn
          (word s2n_connection__handshake__handshake_type))) s))
       nx (APPEND tr [EvMsg F m]) /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__mode))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__mode))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__negotiate_in_use))) s' =
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__negotiate_in_use))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__state_machine))) s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s' =
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__handshake_type))) s /\
     read (memory :> bytes8 (word_add conn
       (word s2n_connection__actual_protocol_version))) s' = word 34 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__handshake__message_number))) s' = word nx
     ==> s2n_srv_fields_in conn (APPEND tr [EvMsg F m]) s' /\
         s2n_srv_pos_ok conn s'`;;

let S2N_L972SH_FIELDS = prove(s2n_l972sh_fields_stmt,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_fields_in; s2n_srv_pos_ok; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `val(word nx:int32) = nx` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG] THEN
  MP_TAC(SPECL [`tls_ev_msgs tr`; `m:byte list`] S2N_HFR_HRR_NOCOOKIE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(ASM_ARITH_TAC) THEN
  TRY(REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
      NO_TAC) THEN
  TRY(DISCH_TAC THEN
      (fun (asl,w) ->
         let prem = `val (read (memory :> bytes32 (word_add conn
                       (word s2n_connection__handshake__state_machine)))
                       (s:armstate)) = 2` in
         let premth = ASSUME prem in
         (RULE_ASSUM_TAC(fun th ->
            if is_imp (concl th) && lhand (concl th) = prem
            then MP th premth else th) THEN
          RULE_ASSUM_TAC(fun th -> th)) (asl,w)) THEN
      REPEAT(FIRST_X_ASSUM(fun th ->
        if is_conj (concl th) then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
        else NO_TAC)) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));;

let l972sh_nx_tm = `val (mn:int32) + 1`;;

let l972sh_fields_facts_tac (flem:thm) : tactic = fun (asl,w) ->
  let fnd name c = try snd (find (fun (_,t) -> concl t = c) asl)
    with Failure _ -> failwith ("l972sh_fields: no assumption " ^ name) in
  let geqs = hfr_geqs asl in
  let sm_eq = fnd "sm" `sm = word 2:int32` in
  let nx = l972sh_nx_tm in
  let t35 = fnd "t35" `val (htype:int32) = 35 \/ val (htype:int32) = 51` in
  let ltl = fnd "ltl" `val (mn:int32) <
       LENGTH (tls13_handshake_gcc13_O2 (val (htype:int32)))` in
  let ent = fnd "ent" `EL (val (mn:int32))
       (tls13_handshake_row_gcc13_O2 (val (htype:int32))) = 1` in
  let nxth = MP (SPECL [`val (htype:int32)`; `val (mn:int32)`]
                   S2N_L972SH_FACTS) (CONJ t35 (CONJ ltl ent)) in
  let nxeq = CONJUNCT1 nxth and nxlt = CONJUNCT2 nxth in
  let len12 = MATCH_MP S2N_L972SM_LEN12 t35 in
  let hdsh = fnd "hdsh" `HD (m:byte list) = tls_msg_server_hello` in
  let ev = fnd "ev" `tls_server_event_of F (m:byte list) = SOME
    SendServerHello`
    in
  let nohrr = MATCH_MP S2N_L972SA_EV_SH ev in
  let mne = fnd "mne" `~(m:byte list = [])` in
  let a0 = snd (find (fun (_,t) -> try lhs (concl t) = `read (memory :> bytes32
     (word_add conn (word 2032))) s'` &&
     can (find_term (fun x -> is_const x && fst(dest_const x) =
       "s2n_advance_message_next_gcc13_O2")) (rhs (concl t)) with Failure _
       -> false) asl) in
  let cmw = fnd "cmode" `cmode = word 0:int32` in
  let a1 = REWRITE_RULE [sm_eq; cmw; nxeq] a0 in
  let th = ISPECL [`conn:int64`; `tr:tls_ev list`; `m:byte list`; nx;
                   `s:armstate`; `s':armstate`] S2N_L972SH_FIELDS in
  let (ant,_) = dest_imp (concl th) in
  let prove_c c =
    if c = concl hdsh then hdsh else
    if c = concl mne then mne else
    if c = concl nohrr then nohrr else
    if c = concl a1 then a1 else
    if c = mk_binop `(<=):num->num->bool` `1` nx then
      TAC_PROOF((asl,c), ARITH_TAC)
    else
    if c = mk_binop `(<):num->num->bool` nx `30` then
      TAC_PROOF((asl,c), MP_TAC nxlt THEN MP_TAC len12 THEN ARITH_TAC)
    else
    if is_imp c &&
       lhand c = `val (read (memory :> bytes32 (word_add conn (word 2060))) s)
                  = 2` then
      TAC_PROOF((asl,c), DISCH_TAC THEN
        REWRITE_TAC geqs THEN
        FIRST_ASSUM(fun th -> if concl th = `val (htype:int32) = val
          (htype:int32)`
          then NO_TAC else ACCEPT_TAC nxlt))
    else
    if hfr_has_head "s2n_rel_progress" (ASSUME c) then
      TAC_PROOF((asl,c),
        REWRITE_TAC (geqs @ [sm_eq; S2N_L972SA_VAL_WORD2]) THEN
        FIRST_ASSUM ACCEPT_TAC)
    else
    TAC_PROOF((asl,c),
      REWRITE_TAC (hfr_inv_defs @ geqs @ [WORD_ADD_0]) THEN
      REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC; hfr_cl_imp;
             (l972saa_keep_iter_tac flem THEN
              (fun (asl',w') ->
                 GEN_REWRITE_TAC DEPTH_CONV (hfr_geqs asl') (asl',w')) THEN
              FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC])]) in
  let ths = map (fun c -> try prove_c c with Failure m ->
    failwith ("l972sh_fields_facts_tac: " ^ string_of_term c)) (conjuncts ant)
      in
  let conc = MP th (end_itlist CONJ ths) in
  let conc' = REWRITE_RULE (hfr_inv_mid_defs @ [APPEND_NIL; ALL]) conc in
  MAP_EVERY ASSUME_TAC (hfr_conjs conc') (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The handshake hashes after the call for the ServerHello.                  *)
(* ------------------------------------------------------------------------- *)

let l972sh_hashes_facts_gen_tac (extra:thm list) (flem:thm) (facts:thm list)
   : tactic = fun (asl,w) ->
  let th = l972sm_hash_inst_tm in
  let (ant,_) = dest_imp (concl th) in
  let keyed = l972sm_keyed_final_thm flem asl in
  let eqm = snd (find (fun (_,t) ->
    concl t = `read (memory :> bytes(ka,kl)) s' = m'`) asl) in
  let prims = snd (find (fun (_,t) ->
    concl t = `P = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps`) asl) in
  let qr = snd (find (fun (_,t) ->
    hfr_has_head "s2n_hfr_fin_hashes" t &&
    can (find_term (fun x -> x = `s':armstate`)) (concl t)) asl) in
  let valalg = snd (find (fun (_,t) ->
    concl t = `val (alg:int32) = tls_suite_prf cst`) asl) in
  let nohrr_m = MATCH_MP S2N_L972SA_EV_SH (snd (find (fun (_,t) ->
    concl t = `tls_server_event_of F (m:byte list) = SOME SendServerHello`)
    asl)) in
  let prove_c c =
    let tac =
      FIRST
       [FIRST_ASSUM ACCEPT_TAC;
        (REWRITE_TAC[] THEN FIRST_ASSUM ACCEPT_TAC);
        (* the message is not a HelloRetryRequest *)
        ACCEPT_TAC nohrr_m;
        (DISJ1_TAC THEN ACCEPT_TAC nohrr_m);
        (* the lists of the required algorithms *)
        (REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
         REPEAT CONJ_TAC THEN
         FIRST [FIRST_ASSUM ACCEPT_TAC;
                (l972saa_keep_dec0 flem THEN REWRITE_TAC[] THEN NO_TAC);
                (l972saa_keep_dec0 flem THEN FIRST_ASSUM ACCEPT_TAC)]);
        (REWRITE_TAC[ALL; valalg] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
         REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);
        (* reads that the call keeps *)
        (l972saa_keep_dec0 flem THEN REWRITE_TAC[] THEN FIRST_ASSUM
          ACCEPT_TAC);
        (l972saa_keep_dec0 flem THEN FIRST_ASSUM ACCEPT_TAC);
        (l972saa_keep_dec0 flem THEN ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
         FIRST_ASSUM ACCEPT_TAC);
        (* the representation after the call *)
        (MP_TAC qr THEN
         REWRITE_TAC ([S2N_ABSORBED_RECV; prims; s2n_prims_of; tls_p_H] @
                      extra) THEN NO_TAC);
        (* the keyed state *)
        (REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
         CONV_TAC(DEPTH_CONV BETA_CONV) THEN
         REWRITE_TAC[eqm] THEN ACCEPT_TAC keyed)] in
    try TAC_PROOF((asl,c), tac)
    with Failure _ -> failwith "l972fn_hashes_facts_tac" in
  let ths = map prove_c (conjuncts ant) in
  let conc = MP th (end_itlist CONJ ths) in
  let app = SPECL [`tr:tls_ev list`; `F`; `m:byte list`]
              TLS_EV_MSGS_APPEND_MSG in
  let conc1 = REWRITE_RULE [GSYM app; s2n_int_hashes; LET_DEF; LET_END_DEF;
                            APPEND_NIL; tls_ev_msgs; ALL] conc in
  let conc' = REWRITE_RULE (facts @ hfr_arith_lite @ [s2n_fl_msg]) conc1 in
  MAP_EVERY ASSUME_TAC (hfr_conjs conc') (asl,w);;

let l972sh_hashes_facts_tac (flem:thm) (facts:thm list) : tactic =
  l972sh_hashes_facts_gen_tac [] flem facts;;

(* ------------------------------------------------------------------------- *)
(* The facts of the final state for the key that the key schedule sets (the  *)
(* server's handshake key): the conjuncts of the postcondition (the failure  *)
(* case removed), the traffic key and IV in the form of the invariant, and   *)
(* the sequence number as a byte list.                                       *)
(* ------------------------------------------------------------------------- *)

let l972sh_ks_post (asl:(string*thm) list) : thm list =
  let th = hfrcf_find "ks post" asl (fun c ->
    is_disj c && is_conj (lhand c) &&
    can (find_term (fun x -> x = `actxs:int64`)) c &&
    can (find_term (fun x -> x = `read (memory :> bytes64
          (word_add conn (word 584))) s'`)) c) in
  let th' = CONV_RULE(DEPTH_CONV WORD_RED_CONV) th in
  hfr_conjs (REWRITE_RULE[OR_CLAUSES] th');;

let l972sh_ks_facts (asl:(string*thm) list) : thm list =
  let fnd = hfrcf_find in
  let valalg = fnd "valalg" asl (hfrcf_eqc
    `val (alg:int32) = tls_suite_prf (cst:int16)`) in
  let hl2 = fnd "hl2" asl (hfrcf_eqc
    `tls_suite_hl (cst:int16) =
     EL (val (alg:int32)) s2n_hmac_digest_sizes_gcc13_O2`) in
  let klen = fnd "klen" asl (hfrcf_eqc
    `val (kms:byte) = tls_suite_klen (cst:int16)`) in
  let ph = fnd "ph" asl (hfrcf_eqc `tls_p_H P = (H:tls_hashf)`) in
  let hp = SYM ph in
  let ks = l972sh_ks_post asl in
  if length ks <> 4 then failwith ("l972sh_ks_facts: ks post "
    ^ string_of_int (length ks)) else
  let [k1;k2;k3;k4] = ks in
  let tk = MATCH_MP S2N_HFRCF_TK (CONJ valalg (CONJ hl2 klen))
  and tiv = MATCH_MP S2N_HFRCF_TIV (CONJ valalg hl2) in
  let conv_k th = REWRITE_RULE[tk] (REWRITE_RULE[hp] th)
  and conv_iv th = REWRITE_RULE[tiv] (REWRITE_RULE[hp] th) in
  let seq th = REWRITE_RULE[GSYM S2N_HFRCF_SEQ0] th in
  [conv_k k1; k2; conv_iv k3; seq k4];;

let l972sh_ks_facts_tac : tactic = fun (asl,w) ->
  MAP_EVERY ASSUME_TAC (l972sh_ks_facts asl) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The secrets of the final state: the handshake secret and the handshake    *)
(* traffic secrets of the ServerHello.                                       *)
(* ------------------------------------------------------------------------- *)

(* the secrets of the final state: the handshake secret and the handshake  *)
(* traffic secrets of the ServerHello                                     *)

let l972sh_cl_secrets (flem:thm) (facts:thm list) : tactic = fun (asl,w) ->
  if not (hfr_is_secrets_atom w) then failwith "l972sh_cl_secrets: not the \
    secrets atom"
  else
  let fnd c = snd (find (fun (_,t) -> concl t = c) asl) in
  let hl2 = fnd `tls_suite_hl cst = EL (val (alg:int32))
    s2n_hmac_digest_sizes_gcc13_O2` in
  let ph = fnd `tls_p_H P = (H:tls_hashf)` in
  (DISJ1_TAC THEN
   REWRITE_TAC (facts @ [s2n_rel_secrets; LET_DEF; LET_END_DEF; hl2]) THEN
   CONV_TAC(DEPTH_CONV BETA_CONV) THEN
   CONV_TAC (DEPTH_CONV hfr_slot_tm_conv) THEN
   REWRITE_TAC (facts @ [hl2; ARITH_EQ] @ hfr_arith_lite) THEN
   REPEAT CONJ_TAC THEN
   FIRST [FIRST_ASSUM ACCEPT_TAC;
          (l972sm_keep_dec flem THEN FIRST_ASSUM ACCEPT_TAC);
          (l972sm_keep_dec flem THEN REWRITE_TAC[ph] THEN
           FIRST_ASSUM ACCEPT_TAC);
          (FIRST_ASSUM(fun th ->
             if concl th = `read (memory :> bytes32 (word_add conn
                  (word 572))) s' = word 2` then
               REWRITE_TAC[th; VAL_WORD; DIMINDEX_32] THEN
               CONV_TAC NUM_REDUCE_CONV
             else NO_TAC))])
  (asl,w);;

(* ------------------------------------------------------------------------- *)
(* No protected record has been written before the ServerHello: the sent     *)
(* messages of the trace of the two positions of the ServerHello are         *)
(* ServerHello-type messages, so the runs of its items are unprotected and   *)
(* so are the records that carry them.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_L972SH_SENT_UNPROT = prove
 (`!(tr:tls_ev list) (rs0:tls_server_record_event list).
     tls_no_rccs (MAP tls_ev_event tr) = tls_no_rccs (MAP SOME rs0) /\
     ALL (\x. x = HandshakeEvent RecvClientHello \/
              x = HandshakeEvent SendHelloRetryRequest \/
              x = SendChangeCipherSpec \/ x = RecvChangeCipherSpec) rs0
     ==> !m'. MEM (EvMsg F m') tr ==> ~(tls_msg_prot m')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m':byte list` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `MEM (tls_ev_event (EvMsg F m')) (MAP tls_ev_event tr)`
    ASSUME_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `EvMsg F m'` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:tls_server_record_event option.
     MEM x (MAP tls_ev_event tr) /\ ~(x = SOME RecvChangeCipherSpec)
     ==> MEM x (MAP SOME rs0)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `MEM (x:tls_server_record_event option)
                    (tls_no_rccs (MAP tls_ev_event tr))` MP_TAC THENL
     [REWRITE_TAC[tls_no_rccs; MEM_FILTER] THEN ASM_REWRITE_TAC[]; ALL_TAC]
       THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[tls_no_rccs; MEM_FILTER] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(tls_ev_event (EvMsg F m') = SOME RecvChangeCipherSpec)`
    ASSUME_TAC THENL
   [REWRITE_TAC[tls_ev_event] THEN
    ASM_CASES_TAC `tls_server_event_of F m' = NONE` THEN
    ASM_REWRITE_TAC[tls_opt_map; option_DISTINCT] THEN
    FIRST_X_ASSUM(fun th -> if is_neg(concl th) &&
        (try rand(rand(concl th)) = `NONE:tls_server_event option`
         with _ -> false) then
       MP_TAC(MATCH_MP (MESON[cases "option"]
         `~(x = NONE) ==> ?y. x = SOME y`) th) else NO_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `e:tls_server_event` ASSUME_TAC) THEN
    ASM_REWRITE_TAC[tls_opt_map; option_INJ; option_DISTINCT;
                    TLS_SERVER_RECORD_EVENT_DISTINCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (tls_ev_event (EvMsg F m')) (MAP SOME rs0)` ASSUME_TAC
   THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th))) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `tls_server_event_of F m' = NONE` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `MEM (tls_ev_event (EvMsg F m')) (MAP SOME rs0)`)) THEN
    ASM_REWRITE_TAC[tls_ev_event; tls_opt_map; MEM_MAP; option_DISTINCT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_neg(concl th) &&
      (try rand(rand(concl th)) = `NONE:tls_server_event option`
       with _ -> false) then
     MP_TAC(MATCH_MP (MESON[cases "option"]
       `~(x = NONE) ==> ?y. x = SOME y`) th) else NO_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:tls_server_event` ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
      `MEM (tls_ev_event (EvMsg F m')) (MAP SOME rs0)`)) THEN
  ASM_REWRITE_TAC[tls_ev_event; tls_opt_map; MEM_MAP; option_INJ] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:tls_server_record_event` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> concl th =
      `HandshakeEvent e = y`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "ALL"
      with _ -> false)) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `HandshakeEvent e`) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_L972SA_EV_TYPE o check (fun th ->
      concl th = `tls_server_event_of F m' = SOME e`)) THEN
  REWRITE_TAC[tls_msg_prot; TLS_SERVER_RECORD_EVENT_DISTINCT;
              TLS_SERVER_RECORD_EVENT_INJECTIVE; TLS_SERVER_EVENT_DISTINCT;
              TLS_SERVER_EVENT_INJECTIVE] THEN
  REPEAT STRIP_TAC THEN
  TRY(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
        lhand(concl th) = `e:tls_server_event`))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TLS_SERVER_EVENT_DISTINCT;
                              TLS_SERVER_EVENT_INJECTIVE]) THEN
  FIRST [FIRST_ASSUM CONTR_TAC; ASM_REWRITE_TAC[]]);;

(* the runs of the items of a trace whose sent messages are all             *)
(* ServerHello-type messages are unprotected                                 *)
let l972sh_split_tac = DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC);;

let l972sh_flush_ok_tac =
  REWRITE_TAC[tls_flush] THEN COND_CASES_TAC THEN REWRITE_TAC[ALL] THEN
  SUBGOAL_THEN `b = F` SUBST1_TAC THENL [ASM_MESON_TAC[]; MESON_TAC[]];;

(* the induction hypothesis at (b', d') for the tail t *)
let l972sh_ih_at (b':term) (d':term) : tactic =
  FIRST_X_ASSUM(MP_TAC o SPECL [b'; d'] o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun x -> x = `tls_items`)) (concl th))) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th =
        `!m':byte list. MEM (EvMsg F m') t ==> ~(tls_msg_prot m')`
        then ACCEPT_TAC th else NO_TAC);
      ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC];;

let S2N_L972SH_ITEMS_UNPROT = prove
 (`!(tr:tls_ev list) (b:bool) (d:byte list).
     (!m'. MEM (EvMsg F m') tr ==> ~(tls_msg_prot m')) /\ (d = [] \/ ~b)
     ==> ALL (\it. it = ItCcs \/ ?d'. it = ItRun F d') (tls_items b d tr)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN l972sh_split_tac THEN REWRITE_TAC[tls_items] THEN
    l972sh_flush_ok_tac;
    REPEAT GEN_TAC THEN l972sh_split_tac THEN
    SUBGOAL_THEN `!m':byte list. MEM (EvMsg F m') t ==> ~(tls_msg_prot m')`
      ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `m':byte list` o check (fun th ->
        can (find_term (fun x ->
              x = `CONS:tls_ev->(tls_ev)list->(tls_ev)list`)) (concl th) &&
        not (can (find_term (fun x -> x = `tls_items`)) (concl th)))) THEN
      ASM_REWRITE_TAC[MEM];
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> if concl th =
        `!m':byte list. MEM (EvMsg F m') (CONS h t) ==> ~(tls_msg_prot m')`
        then MP_TAC th else NO_TAC) THEN
    STRUCT_CASES_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
    REWRITE_TAC[tls_items] THENL
     [BOOL_CASES_TAC `a0:bool` THEN REWRITE_TAC[] THEN DISCH_TAC THENL
       [REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
         [l972sh_flush_ok_tac; l972sh_ih_at `b:bool` `[]:byte list`];
        SUBGOAL_THEN `~(tls_msg_prot a1)` ASSUME_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SPEC `a1:byte list` o check (fun th ->
            can (find_term (fun x ->
                  x = `CONS:tls_ev->(tls_ev)list->(tls_ev)list`))
              (concl th) &&
            not (can (find_term (fun x -> x = `tls_items`)) (concl th)))) THEN
          REWRITE_TAC[MEM];
          ALL_TAC] THEN
        FIRST_X_ASSUM(fun th -> if concl th = `~(tls_msg_prot a1)` then
           REWRITE_TAC[EQF_INTRO th] else NO_TAC) THEN
        ASM_CASES_TAC `d:byte list = []` THENL
         [FIRST_ASSUM(fun th -> if concl th = `d:byte list = []` then
            REWRITE_TAC[th] else NO_TAC) THEN
          l972sh_ih_at `F` `a1:byte list`;
          FIRST_ASSUM(fun th -> if concl th = `~(d:byte list = [])` then
            REWRITE_TAC[EQF_INTRO th] else NO_TAC) THEN
          SUBGOAL_THEN `~b` ASSUME_TAC THENL
           [FIRST_X_ASSUM(fun th -> if concl th = `d:byte list = [] \/ ~b`
              then MP_TAC th else NO_TAC) THEN
            FIRST_ASSUM(fun th -> if concl th = `~(d:byte list = [])` then
              REWRITE_TAC[EQF_INTRO th] else NO_TAC) THEN
            REWRITE_TAC[];
            ALL_TAC] THEN
          SUBGOAL_THEN `b = F` SUBST_ALL_TAC THENL
           [FIRST_ASSUM(fun th -> if concl th = `~b` then
              ACCEPT_TAC(EQF_INTRO th) else NO_TAC);
            ALL_TAC] THEN
          REWRITE_TAC[] THEN
          l972sh_ih_at `F` `APPEND (d:byte list) (a1:byte list)`]];
      BOOL_CASES_TAC `a:bool` THEN REWRITE_TAC[] THEN DISCH_TAC THENL
       [REWRITE_TAC[ALL_APPEND] THEN CONJ_TAC THENL
         [l972sh_flush_ok_tac; l972sh_ih_at `b:bool` `[]:byte list`];
        REWRITE_TAC[ALL_APPEND; ALL] THEN CONJ_TAC THENL
         [l972sh_flush_ok_tac; l972sh_ih_at `b:bool` `[]:byte list`]]]]);;

(* the records that carry unprotected items are unprotected *)
let S2N_L972SH_RO_UNPROT = prove
 (`!(ro:tls_rec list) (its:tls_item list).
     tls_ro_ok F its ro /\ ALL (\it. it = ItCcs \/ ?d. it = ItRun F d) its
     ==> FILTER tls_rec_prot ro = []`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FILTER];
    GEN_TAC THEN
    STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
    STRUCT_CASES_TAC(ISPEC `its:tls_item list` list_CASES) THEN
    REWRITE_TAC[tls_ro_ok] THEN
    STRUCT_CASES_TAC(SPEC `h:tls_item` (cases "tls_item")) THEN
    REWRITE_TAC[tls_ro_ok; ALL; FILTER; tls_rec_prot] THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th))) THEN
      EXISTS_TAC `t':tls_item list` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(fun th ->
        let (a,rest) = CONJ_PAIR th in let (dd,al) = CONJ_PAIR rest in
        MAP_EVERY ASSUME_TAC (CONJUNCTS a @ [dd; al])) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th))) THEN
      REWRITE_TAC[distinctness "tls_item"; injectivity "tls_item"] THEN
      DISCH_THEN(X_CHOOSE_THEN `d0:byte list` MP_TAC) THEN
      REWRITE_TAC[injectivity "tls_item"] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_conj(concl th) then
        MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
      SUBGOAL_THEN `a0' = F` SUBST_ALL_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `a2 = F` SUBST_ALL_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun x ->
        is_const x && fst(dest_const x) = "tls_opt_all")) (concl th))) THEN
      STRUCT_CASES_TAC(ISPEC `tls_strip a1 a1'` (cases "option")) THEN
      REWRITE_TAC[tls_opt_all] THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th))) THEN
      EXISTS_TAC `if a = [] then t' else CONS (ItRun F a) t'` THEN
      ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[ALL] THEN
      FIRST [(DISJ2_TAC THEN EXISTS_TAC `a:byte list` THEN REFL_TAC);
             (EXISTS_TAC `a:byte list` THEN REFL_TAC); ALL_TAC]]]);;

(* no protected record is among the records of the trace at the position of  *)
(* the ServerHello, with the ServerHello in flight *)
let S2N_L972SH_NOPROT_RO = prove
 (`!(tr:tls_ev list) (m:byte list) (ro:tls_rec list)
    (rs0:tls_server_record_event list).
     tls_no_rccs (MAP tls_ev_event tr) = tls_no_rccs (MAP SOME rs0) /\
     ALL (\x. x = HandshakeEvent RecvClientHello \/
              x = HandshakeEvent SendHelloRetryRequest \/
              x = SendChangeCipherSpec \/ x = RecvChangeCipherSpec) rs0 /\
     HD m = tls_msg_server_hello /\
     tls_ro_ok F (tls_items T [] (APPEND tr [EvMsg F m])) ro
     ==> FILTER tls_rec_prot ro = []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_L972SH_RO_UNPROT THEN
  EXISTS_TAC `tls_items T [] (APPEND (tr:tls_ev list)
                               [EvMsg F (m:byte list)])` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`APPEND (tr:tls_ev list) [EvMsg F (m:byte list)]`; `T`;
                 `[]:byte list`] S2N_L972SH_ITEMS_UNPROT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `m':byte list` THEN
      REWRITE_TAC[MEM_APPEND; MEM; injectivity "tls_ev"] THEN STRIP_TAC THENL
       [MP_TAC(SPECL [`tr:tls_ev list`; `rs0:tls_server_record_event list`]
                S2N_L972SH_SENT_UNPROT) THEN ASM_REWRITE_TAC[] THEN
        DISCH_THEN(MP_TAC o SPEC `m':byte list`) THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[tls_msg_prot]];
      REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

(* the two positions of the ServerHello: no protected record has been        *)
(* written                                                                   *)
let S2N_L972SH_NOPROT = prove
 (`!t mn (tr:tls_ev list) (m:byte list) (ro:tls_rec list).
     (t = 35 \/ t = 51) /\ mn < LENGTH (tls13_handshake_gcc13_O2 t) /\
     EL mn (tls13_handshake_row_gcc13_O2 t) = 1 /\
     s2n_rel_progress 2 t mn tr /\ HD m = tls_msg_server_hello /\
     tls_ro_ok F (tls_items T [] (APPEND tr [EvMsg F m])) ro
     ==> FILTER tls_rec_prot ro = []`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`t:num`; `mn:num`] S2N_L972SH_POSITIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
    (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC)) THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> hfr_has_head "s2n_rel_progress"
     th))
    THEN REWRITE_TAC[s2n_rel_progress; s2n_l972sa_rfc 35 1; tls_opt_all] THEN
    DISCH_TAC THEN MATCH_MP_TAC S2N_L972SH_NOPROT_RO THEN
    MAP_EVERY EXISTS_TAC [`tr:tls_ev list`; `m:byte list`;
                          `[HandshakeEvent RecvClientHello]`] THEN
    ASM_REWRITE_TAC[ALL; distinctness "tls_server_record_event"];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> hfr_has_head "s2n_rel_progress"
      th))
    THEN REWRITE_TAC[s2n_rel_progress; s2n_l972sa_rfc 51 5; tls_opt_all] THEN
    DISCH_TAC THEN MATCH_MP_TAC S2N_L972SH_NOPROT_RO THEN
    MAP_EVERY EXISTS_TAC [`tr:tls_ev list`; `m:byte list`;
      `[HandshakeEvent RecvClientHello; HandshakeEvent SendHelloRetryRequest;
        SendChangeCipherSpec; RecvChangeCipherSpec;
        HandshakeEvent RecvClientHello]`] THEN
    ASM_REWRITE_TAC[ALL; distinctness "tls_server_record_event"]]);;

(* ------------------------------------------------------------------------- *)
(* The facts about the trace of the final state, carried to the atoms of the *)
(* invariant, and the loops that run a closer over the atoms.                *)
(* ------------------------------------------------------------------------- *)

(* the facts about the trace of the final state, carried to the atoms *)
let l972sh_tf : thm list ref = ref [];;

let l972sh_tfacts_of (asl:(string*thm) list) : thm list =
  let ms1 = `tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg F (m:byte list)])` in
  let want = [mk_comb(`tls_sent_sh`,ms1);
              mk_eq(mk_comb(`tls_nfin`,ms1),`0`);
              mk_eq(mk_comb(`tls_ms_suite`,ms1),`cst:int16`);
              mk_eq(mk_comb(`tls_sh_prefix`,ms1),ms1);
              `FILTER tls_rec_prot (ro:tls_rec list) = []`] in
  mapfilter (fun c -> snd (find (fun (_,t) -> concl t = c) asl)) want;;

let l972sh_set_tf : tactic = fun (asl,w) ->
  l972sh_tf := l972sh_tfacts_of asl;
  ALL_TAC (asl,w);;

(* the atoms of the invariant at the final state *)
let l972sh_atoms_unfold : tactic =
  l972sm_bufs_keep_tac THEN
  REWRITE_TAC (l972sa_inv_unfold_defs @
    [S2N_IMW_DONE_FIELDS; APPEND_NIL; ALL; PAIRWISE]) THEN
  REPEAT CONJ_TAC;;

(* no protected record has been written before the ServerHello (the sequence *)
(* number of the new key of the server is 0 and the invariant says that it   *)
(* is the number of the protected records written) *)
let l972sh_noprot_ro_tac : tactic = fun (asl,w) ->
  let fnd name c = try snd (find (fun (_,t) -> concl t = c) asl)
    with Failure _ -> failwith ("l972sh_noprot_ro: no assumption " ^ name) in
  let t35 = fnd "t35" `val (htype:int32) = 35 \/ val (htype:int32) = 51` in
  let lt = fnd "lt" `val (mn:int32) <
       LENGTH (tls13_handshake_gcc13_O2 (val (htype:int32)))` in
  let ent = fnd "ent" `EL (val (mn:int32))
       (tls13_handshake_row_gcc13_O2 (val (htype:int32))) = 1` in
  let prog = fnd "prog" `s2n_rel_progress 2 (val (htype:int32))
       (val (mn:int32)) (tr:tls_ev list)` in
  let hdsh = fnd "hdsh" `HD (m:byte list) = tls_msg_server_hello` in
  let rook = fnd "rook" `tls_ro_ok F (tls_items T [] (APPEND (tr:tls_ev list)
       [EvMsg F (m:byte list)])) (ro:tls_rec list)` in
  let th = MP (SPECL [`val (htype:int32)`; `val (mn:int32)`;
                      `tr:tls_ev list`; `m:byte list`; `ro:tls_rec list`]
                 S2N_L972SH_NOPROT)
               (end_itlist CONJ [t35; lt; ent; prog; hdsh; rook]) in
  ASSUME_TAC th (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The closers of the atoms of the final state that concern the AEAD         *)
(* contexts, the IVs and sequence numbers of the record layer and the        *)
(* pointers of the parameters (the ServerHello: the key schedule sets the    *)
(* server's handshake key).                                                  *)
(* ------------------------------------------------------------------------- *)

(* aeadv m' x = aeadv mreg x for the contexts x other than the server's new *)
(* one that occur in the goal                                                *)
let l972sh_aead_insts (asl:(string*thm) list) (w:term) : thm list =
  let aeadv = `aeadv:num->int64->(num#byte list)option` in
  let frame = hfrcf_find "aead frame" asl (fun c ->
    is_forall c &&
    (try let (v,b) = dest_forall c in
         is_imp b && is_eq (rand b) &&
         lhand(rand b) = mk_comb(mk_comb(aeadv,`m':num`),v) &&
         rand(rand b) = mk_comb(mk_comb(aeadv,`mc:num`),v)
     with Failure _ -> false)) in
  let tie = hfrcf_find "aeadv tie" asl (hfrcf_eqc
    `(aeadv:num->int64->(num#byte list)option) mc = aeadv mreg`) in
  let xs = setify (mapfilter (fun t ->
    if is_comb t && is_comb (rator t) && rator (rator t) = aeadv &&
       rand (rator t) = `m':num` && rand t <> `actxs:int64`
    then rand t else failwith "no") (find_terms (fun t -> true) w)) in
  map (fun x ->
    let n1 = hfrcf_neq asl x `actxs:int64` in
    TRANS (MP (SPEC x frame) n1) (AP_THM tie x)) xs;;

(* the reads that the key schedule keeps, as the entry values: the pointer   *)
(* of the client, its IV and its sequence number (the ghosts of the glue)    *)
let l972sh_kept_ptrs (asl:(string*thm) list) : thm list =
  mapfilter (fun (_,th) ->
    let c = concl th in
    if is_eq c && is_var (rand c) &&
       mem (fst(dest_var (rand c))) ["cptr0"; "civ0"; "cseq0"; "sptr0";
                                      "siv0"; "sseq0"] &&
       can (find_term (fun x -> x = `s':armstate`)) (lhand c)
    then th else failwith "no") asl;;

let l972sh_norm_tac (flem:thm) (facts:thm list) : tactic = fun (asl,w) ->
  let k1 = hfrcf_find "k1" asl (fun c -> is_eq c &&
    lhs c = `(aeadv:num->int64->(num#byte list)option) m' actxs`) in
  (l972sm_keep_dec flem THEN
   (fun (asl,w) ->
      GEN_REWRITE_TAC DEPTH_CONV
        (k1 :: l972sh_kept_ptrs asl @ hfrcf_ties asl @
         l972sh_aead_insts asl w) (asl,w)) THEN
   (fun (asl,w) ->
      let np = mapfilter (fun (_,t) ->
        if concl t = `FILTER tls_rec_prot (ri:tls_rec list) = []` then t
        else failwith "no") asl in
      REWRITE_TAC (facts @ hfr_arith_lite @ np @
        [tls_c_hs_iv; tls_s_hs_iv; LENGTH]) (asl,w))) (asl,w);;

let l972sh_is_ks_atom (w:term) : bool =
  exists (fun nm -> hfrcf_mentions_var nm w) ["aeadv"; "cipv"; "blkv"; "kv"] ||
  hfrcf_has_const "tls_traffic_iv" w || hfrcf_has_const "tls_s_hs_iv" w ||
  (let (l,r) = (try dest_eq w with Failure _ -> (w,w)) in
   exists (fun a -> l = a) [
     `read (memory :> bytes64 (word_add conn (word 584))) s'`;
     `read (memory :> bytes64 (word_add conn (word 576))) s'`]);;

let l972sh_ks_atom_close (flem:thm) (facts:thm list) : tactic = fun (asl,w) ->
  if not (l972sh_is_ks_atom w) then failwith "l972sh_ks_atom_close: not a key \
    atom"
  else (l972sh_norm_tac flem facts THEN l972sm_close_tac) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The freshness part at the final state, and the key exchange part.         *)
(* ------------------------------------------------------------------------- *)

(* a blob of 72 bytes made of three zero blobs of 24 bytes, and the 8 bytes *)
(* of a pointer that is NULL, as reads of bytes                              *)
let S2N_L972SH_ZJOIN72 = prove
 (`!(a:int64) (s:armstate).
     read (memory :> bytes(a,24)) s = 0 /\
     read (memory :> bytes(word_add a (word 24),24)) s = 0 /\
     read (memory :> bytes(word_add a (word 48),24)) s = 0
     ==> read (memory :> bytes(a,72)) s = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `24`; `48`; `read memory (s:armstate)`]
    READ_BYTES_COMBINE) THEN
  MP_TAC(ISPECL [`word_add a (word 24):int64`; `24`; `24`;
    `read memory (s:armstate)`] READ_BYTES_COMBINE) THEN
  REWRITE_TAC[WORD_ADD_ASSOC_CONSTS] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* the agreement of the states s and s' on the footprint of the freshness    *)
(* part without the slot of the key of the client: the regions outside the  *)
(* frame by the frame lemma, the blobs and the slots of the key exchange    *)
(* that the secrets update zeroes (they are zero at both states)            *)
let l972sh_zeros_norm : tactic =
  REWRITE_TAC[S2N_WORD_ADD_NEST] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV);;

(* ------------------------------------------------------------------------- *)
(* The closers of the atoms of the final state that are specific to the      *)
(* ServerHello: the key exchange part (the keys of the exchange are freed),  *)
(* the freshness clauses that read the slots and the blobs that the secrets  *)
(* update zeroes, and the dispatcher of the atoms.                           *)
(* ------------------------------------------------------------------------- *)

(* the key exchange part: nothing is in flight and the ServerHello is in the *)
(* trace, the two keys of the exchange are NULL                              *)
let l972sh_kex_atom_tac (flem:thm) (facts:thm list) : tactic =
  REWRITE_TAC[s2n_fl_msg; TLS_DEC_TYPED_NIL; tls_opt_all; NOT_CLAUSES] THEN
  l972sm_keep_dec flem THEN REWRITE_TAC (facts @ hfr_arith_lite) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;;

(* the last clause of the freshness part: the blobs of the KEM groups and    *)
(* their key slots are zero (the glue zeroes them; the premise holds: the    *)
(* ServerHello is the last message and not yet in the trace of the premise)  *)
let l972sh_kem_close (facts:thm list) : tactic =
  DISCH_TAC THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (MATCH_MP_TAC S2N_L972SH_ZJOIN72 THEN l972sh_zeros_norm THEN
          REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)];;

let l972sh_is_kem_atom (w:term) : bool =
  is_imp w &&
  (match lhand w with
     Comb(Const("~",_),a) ->
       (match a with
          Comb(Const("tls_sent_sh",_),b) ->
            (match b with
               Comb(Const("BUTLAST",_),_) -> true
             | _ -> false)
        | _ -> false)
   | _ -> false);;

let l972sh_fresh_kem_tac (facts:thm list) : tactic = fun (asl,w) ->
  if not (l972sh_is_kem_atom w) then failwith "l972sh_fresh_kem_tac" else
  (REWRITE_TAC (facts @ [S2N_L972SM_BUTLAST_MSGS]) THEN
   FIRST [l972sh_kem_close facts;
          (REPEAT STRIP_TAC THEN
           REPEAT CONJ_TAC THEN
           FIRST [FIRST_ASSUM ACCEPT_TAC;
                  (MATCH_MP_TAC S2N_L972SH_ZJOIN72 THEN l972sh_zeros_norm THEN
                   REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC)])]) (asl,w);;

(* the dispatcher of the atoms of the ServerHello *)
let l972sh_atom_all (flem:thm) (facts:thm list) : tactic = fun g ->
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    l972sm_hlive_tac;
    l972sm_stuffer_tac flem;
    l972sh_ks_atom_close flem facts;
    l972sh_fresh_kem_tac facts;
    l972sm_generic flem facts;
    l972sh_cl_secrets flem facts;
    l972sm_written2_tac;
    l972sm_norm_close;
    l972sh_kex_atom_tac flem facts;
    l972sm_cl_blobs;
    l972sm_cl_foreign;
    (if l972sm_is_int_out_goal (snd g)
     then l972sm_int_out_facts THEN FIRST_ASSUM ACCEPT_TAC else NO_TAC);
    (if l972sm_is_hio_goal (snd g)
     then l972sm_hio_facts THEN FIRST_ASSUM ACCEPT_TAC else NO_TAC)] g;;

(* the facts of the trace: the ClientHello is in it and it does not have     *)
(* exactly one with a HelloRetryRequest (the clauses of the freshness part   *)
(* for the first hello and for the second hello have false premises)         *)
let l972sh_trace_extra : tactic = fun (asl,w) ->
  let ms1 = `tls_ev_msgs (APPEND (tr:tls_ev list) [EvMsg F (m:byte list)])` in
  let pch = `\m:byte list. ~(m = []) /\ HD m = tls_msg_client_hello` in
  let chs = mk_comb(mk_comb(`FILTER:(byte list->bool)->(byte list)list->
                                (byte list)list`,pch),ms1) in
  let fnd name c = try snd (find (fun (_,t) -> concl t = c) asl)
    with Failure _ -> failwith ("l972sh_trace_extra: no assumption " ^ name) in
  let nch = fnd "nch" (mk_neg(mk_eq(chs,`[]:(byte list)list`))) in
  let prem = mk_conj(mk_comb(`tls_has_hrr`,ms1),
                     mk_eq(mk_comb(`LENGTH:(byte list)list->num`,chs),`1`)) in
  let nhr = TAC_PROOF((asl,mk_neg prem),
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun imp ->
      if is_imp (concl imp) && lhand (concl imp) = prem then
        let cs = CONJUNCTS (MP imp (ASSUME prem)) in
        let z = find (fun t -> concl t = `read (memory :> bytes64
          (word_add conn (word 656))) s = word 0`) cs in
        MP_TAC z THEN ASM_REWRITE_TAC[]
      else NO_TAC)) in
  l972sh_tf := !l972sh_tf @ [nch; nhr];
  ALL_TAC (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The tactics of the lift: the preparation shared by the entry goal and the *)
(* goal after the call, the closing of the entry goal, and the goal after    *)
(* the call (the frame, the three exits of the glue, and for the success     *)
(* exit the invariant at the final state).                                   *)
(* ------------------------------------------------------------------------- *)

let l972sh_set_entry : tactic = fun g ->
  hfr_frame_states := (`u0:armstate`,`u1:armstate`);
  hfr_blk_extra := [];
  ALL_TAC g;;

let l972sh_set_after : tactic = fun g ->
  hfr_frame_states := (`s:armstate`,`s':armstate`);
  hfr_blk_extra := [];
  ALL_TAC g;;

let l972sh_msgs_ne : tactic =
  MAP_EVERY ASSUME_TAC
   [SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972SA_MSGS_NE;
    SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972SA_MSGS_NE2];;

(* the facts of the invariant at the state, the position in the tables, the  *)
(* kind of the message (the ServerHello at entry 1), the blocks of the       *)
(* connection and the secrets of the handshake (first part)                  *)
let l972sh_prep1 : tactic =
  l972sm_facts_tac THEN hfr_prims_tac THEN hfr_env_tac THEN hfr_flags_tac THEN
  hfr_ghostvals_tac THEN l972sa_abs_unfold_tac THEN l972sh_derive_tac THEN
  hfr_nfin2_tac THEN hfr_split_tac THEN hfr_resolve_tac THEN
  hfr_split_tac THEN l972sh_msgs_ne THEN hfr_resolve_tac THEN
  hfr_split_tac THEN hfr_resolve_tac THEN hfr_split_tac THEN
  l972sa_regs_tac THEN l972sh_pos_tac THEN l972sh_kind_tac THEN
  hfr_misc_tac THEN l972sa_out_facts_tac THEN l972sa_obnz_tac THEN
  hfr_split_tac THEN hfr_resolve_tac THEN hfr_split_tac THEN
  l972sa_nest_norm_tac THEN hfr_geq_norm_asl_tac THEN l972sa_blocks_tac THEN
  l972sa_carve_tac THEN hfr_pairwise_tac THEN hfr_block_fixed_tac THEN
  l972sa_stuffer_tac THEN l972sa_bounds_tac THEN l972sh_ch_tac THEN
  l972sa_bit8_tac THEN l972sa_upd_tac THEN l972sa_trace_tac THEN
  l972sa_bounds7_tac THEN l972sh_mt_tac THEN l972sa_secrets_tac;;

(* the suite, the cipher, the callbacks, the key exchange, the policy and    *)
(* the blobs of the KEM groups (second part)                                 *)
let l972sh_prep2 : tactic =
  l972sh_suite_tac THEN l972sax_cipher_tac THEN hfr_cbs_tac THEN
  hfr_cf_prep2_tac THEN l972sh_kex_tac THEN l972sh_grp_tac THEN
  l972sh_pol_tac THEN l972sh_blob_tac;;

(* the closers of the conjuncts of the entry goal *)
let l972sh_entry_closer : tactic =
  FIRST [l972sh_entry_close THEN NO_TAC; l972sh_cl_h4 THEN NO_TAC];;

(* the entry goal: the conjuncts of the precondition of the glue and the     *)
(* facts that the callees need                                               *)
let l972sh_entry_tac : tactic =
  l972sh_set_entry THEN hfr_entry_start_tac THEN l972sh_prep1 THEN
  l972sh_kind_tac THEN l972sh_prep2 THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REPEAT CONJ_TAC THEN
  l972sh_entry_closer;;

(* ------------------------------------------------------------------------- *)
(* The goal after the call.                                                  *)
(* ------------------------------------------------------------------------- *)

let l972sh_flem = S2N_L972SA_FRAME_BYTES_R2;;

(* the exit at 1040 (a failure of the key schedule) *)
let l972sh_exit1040 : tactic = l972sm_exit1040;;

(* the exits at 1012 and 1024 (a failure of the secrets update) *)
let l972sh_exit1012 : tactic = l972sm_exit1012;;

(* the success exit: the final state and the heap *)
let l972sh_success_head : tactic =
  DISJ1_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [l972sa_regs_post_tac; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `h':H` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
      can (find_term (fun t -> t = `live:H->(int64#num)list`)) (concl th)))
        THEN
  l972sa_ne_tac THEN l972sa_heap_tac THEN
  EXISTS_TAC `h':H` THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [l972sax_keep_tac l972sh_flem; ALL_TAC] THEN
  CONJ_TAC THENL [l972sm_d0_mn; ALL_TAC] THEN
  CONJ_TAC THENL [l972sax_keep_tac l972sh_flem; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; l972sh_d0_measure];;

(* the facts of the kept parts of the final state, from the blindness       *)
(* lemmas of the regions of the tail                                        *)
let l972sh_success_kept : tactic =
  l972sh_after_q_tac THEN hfr_expand_lists_tac THEN
  l972sh_dec_compose_tac THEN l972sa_oflags_tac THEN
  l972sh_kblind_gen_tac S2N_L972SH_BLIND2 THEN l972sh_kept_facts_tac THEN
  l972sh_kblind_gen_tac S2N_L972SH_BLIND2_CFG THEN l972sa_cfg_facts_tac;;

(* the facts of the written parts of the final state *)
let l972sh_success_facts : tactic =
  l972sh_unfold_kept_tac THEN l972sm_ghost_done_tac THEN
  l972sm_ini_facts_tac THEN l972sm_suite_eq_tac l972sh_flem THEN
  hfrcf_klen_fact_tac THEN l972sm_pairwise_tac THEN l972sm_liveiff_tac THEN
  l972sh_set_tf THEN l972sh_fields_facts_tac l972sh_flem THEN
  (fun (asl,w) ->
     MAP_EVERY ASSUME_TAC (l972sh_tsu_rfc asl `s':armstate`) (asl,w)) THEN
  (fun g -> l972sh_hashes_facts_tac l972sh_flem !l972sh_tf g) THEN
  l972sh_ks_facts_tac THEN l972sh_noprot_ro_tac THEN l972sh_set_tf THEN
  l972sh_trace_extra;;

(* the atoms of the invariant at the final state *)
let l972sh_success_atoms : tactic =
  l972sh_atoms_unfold THEN
  (fun g -> l972sh_atom_all l972sh_flem
              (!l972sh_tf @ [S2N_L972SM_BUTLAST_MSGS]) g);;

let l972sh_success : tactic =
  l972sh_success_head THEN l972sh_success_kept THEN l972sh_success_facts THEN
  l972sh_success_atoms;;

(* the three exits of the glue are told apart by the program counter and by  *)
(* the result of the secrets update                                          *)
let l972sh_by_exit : tactic = fun (asl,w) ->
  let has c = exists (fun (_,th) -> concl th = c) asl in
  if has `read PC s' = word (pc + 437968)` then l972sh_exit1040 (asl,w)
  else if has `read PC s' = word (pc + 437940) \/
               read PC s' = word (pc + 437952)` then l972sh_exit1012 (asl,w)
  else if has `read X0 s' = word 0` then l972sh_success (asl,w)
  else failwith "l972sh_by_exit";;

let l972sh_after_tac : tactic =
  l972sh_set_after THEN l972sm_after_start_tac THEN l972sh_prep1 THEN
  l972sh_prep2 THEN
  l972sm_frame_merge_tac THEN l972sm_ex_tac THEN l972sm_live_tac THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [l972sax_keep_tac l972sh_flem;
      l972sa_inv_abs_tac THEN l972sm_after_cases THEN
      l972sm_carves_apart_tac THEN l972sm_drop_empty_tac THEN
      l972sh_by_exit];
    l972sm_frame_goal_tac];;
