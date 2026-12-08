(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Lemmas about a legal trace of the server and the state of the machine of  *)
(* RFC 8446, A.2 after it, for the lemmas of the drivers that the tables of  *)
(* the state machine of TLS 1.3 decide (s2n_entry_flight_proof.ml,           *)
(* s2n_entry_reads_proof.ml; s2n_entry_event_lib.ml has the core):           *)
(*                                                                           *)
(*  - S2N_ENT_RUN_OF_TRACE and S2N_ENT_TRACE_DET: the state of a legal trace *)
(*    is that of the run of the machine on the events of the trace without   *)
(*    the client's change_cipher_spec records, and it is unique;             *)
(*    S2N_ENT_DONE_IFF: the trace is complete exactly in the state           *)
(*    CONNECTED;                                                             *)
(*  - S2N_ENT_ALIGN: the handshake messages of a trace and the handshake     *)
(*    events of its run correspond one to one (the event of the k-th message *)
(*    is the k-th handshake event, for the direction of some record);        *)
(*  - S2N_ENT_OWED: a trace whose events (without the client's records) are  *)
(*    a ClientHello and a HelloRetryRequest owes the change_cipher_spec      *)
(*    record of the server (tls_hrr_ccs_owed: the second message is a        *)
(*    HelloRetryRequest and the server's record is not in the trace);        *)
(*    S2N_ENT_NOT_OWED_A and S2N_ENT_NOT_OWED_B: the record is not owed if   *)
(*    the events have the server's record, or have a number of handshake     *)
(*    events other than 2;                                                   *)
(*  - S2N_ENT_NOT_READS: the server does not read in a state that does not   *)
(*    wait for the client, or while the record is owed; S2N_ENT_HB_GEN: the  *)
(*    incomplete tail of the bytes read is empty then (the invariant of the  *)
(*    head, outside the exit classes).                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_msg.ml";;
needs "common/tls13_server_nfin.ml";;

(* ------------------------------------------------------------------------- *)
(* The state and the events of a trace.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_ENT_RUN_OF_TRACE = prove
 (`!P cfg ss tr st es.
     tls_srv_trace P cfg ss tr st /\
     tls_no_rccs (MAP tls_ev_event tr) = MAP SOME es
     ==> tls_server_run S_START (tls_server_handshake_events es) st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (X_CHOOSE_THEN `rs:tls_server_record_event list`
        STRIP_ASSUME_TAC)) MP_TAC) THEN
  ASM_REWRITE_TAC[S2N_ENT_NO_RCCS_SOME] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_ENT_MAP_SOME_INJ) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[S2N_ENT_EVENTS_FILTER]);;

let S2N_ENT_TRACE_DET = prove
 (`!P cfg ss tr st st'.
     tls_srv_trace P cfg ss tr st /\ tls_srv_trace P cfg ss tr st'
     ==> st = st'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC))
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (X_CHOOSE_THEN `rs':tls_server_record_event list`
        STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `rs':tls_server_record_event list = rs` SUBST_ALL_TAC THENL
   [MATCH_MP_TAC S2N_ENT_MAP_SOME_INJ THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[TLS_SERVER_RUN_DETERMINISTIC]);;

let S2N_ENT_DONE_IFF = prove
 (`!P cfg ss tr st.
     tls_srv_trace P cfg ss tr st
     ==> (tls_srv_trace P cfg ss tr S_CONNECTED <=> st = S_CONNECTED)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC S2N_ENT_TRACE_DET THEN
    MAP_EVERY EXISTS_TAC [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                          `tr:tls_ev list`] THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The handshake messages of a trace and its events; the owed record.        *)
(* ------------------------------------------------------------------------- *)

let S2N_ENT_ALIGN = prove
 (`!tr rs.
     MAP tls_ev_event tr = MAP SOME rs
     ==> LENGTH (tls_ev_msgs tr) = LENGTH (tls_server_handshake_events rs) /\
         (!k. k < LENGTH (tls_ev_msgs tr)
              ==> ?b. tls_server_event_of b (EL k (tls_ev_msgs tr)) =
                      SOME (EL k (tls_server_handshake_events rs)))`,
  LIST_INDUCT_TAC THEN GEN_TAC THENL
   [STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; tls_ev_msgs; LENGTH; S2N_ENT_EVENTS_NIL;
                LT];
    ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t':tls_server_record_event list`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_ev_event h = SOME h'` THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THENL
   [REWRITE_TAC[tls_ev_event] THEN
    DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `x:tls_server_event` ASSUME_TAC)
      (ISPEC `tls_server_event_of a0 a1` (cases "option")) THEN
    ASM_REWRITE_TAC[tls_opt_map; option_DISTINCT; option_INJ] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS; tls_server_record_handshake;
                APPEND; LENGTH] THEN
    ASM_REWRITE_TAC[] THEN
    INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; LT_SUC; LT_0] THENL
     [EXISTS_TAC `a0:bool` THEN ASM_REWRITE_TAC[]; ASM_MESON_TAC[]];
    BOOL_CASES_TAC `a:bool` THEN
    REWRITE_TAC[tls_ev_event; option_INJ] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS; tls_server_record_handshake;
                APPEND] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_ENT_CCS_NOT_MEM = prove
 (`!tr rs. MAP tls_ev_event tr = MAP SOME rs /\
           ~MEM SendChangeCipherSpec rs
           ==> ~MEM (EvCcs F) tr`,
  LIST_INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[MEM]; ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11; MEM; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t':tls_server_record_event list`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `h = EvCcs F` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `tls_ev_event (EvCcs F) = SOME h'` THEN
    REWRITE_TAC[tls_ev_event; option_INJ] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_ENT_MEM_CCS_FILTER = prove
 (`!rs. MEM SendChangeCipherSpec rs
        ==> MEM SendChangeCipherSpec
              (FILTER (\r. ~(r = RecvChangeCipherSpec)) rs)`,
  REWRITE_TAC[MEM_FILTER; TLS_SERVER_RECORD_EVENT_DISTINCT]);;

(* a ClientHello and a HelloRetryRequest, and the server's change_cipher_    *)
(* spec record not yet sent: the image owes it                               *)

let S2N_ENT_OWED = prove
 (`!P cfg ss tr st.
     tls_srv_trace P cfg ss tr st /\
     tls_no_rccs (MAP tls_ev_event tr) =
       MAP SOME [HandshakeEvent RecvClientHello;
                 HandshakeEvent SendHelloRetryRequest]
     ==> tls_hrr_ccs_owed tr`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC))
    ASSUME_TAC) THEN
  SUBGOAL_THEN `FILTER (\r. ~(r = RecvChangeCipherSpec)) rs =
                [HandshakeEvent RecvClientHello;
                 HandshakeEvent SendHelloRetryRequest]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ENT_MAP_SOME_INJ THEN
    REWRITE_TAC[GSYM S2N_ENT_NO_RCCS_SOME] THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) = `tls_no_rccs (MAP tls_ev_event tr)`
      then SUBST1_TAC(SYM th) else NO_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_server_handshake_events rs =
                [RecvClientHello; SendHelloRetryRequest]` ASSUME_TAC THENL
   [MP_TAC(SPEC `rs:tls_server_record_event list` S2N_ENT_EVENTS_FILTER) THEN
    ASM_REWRITE_TAC[S2N_ENT_EVENTS_NIL; TLS_HEVS_CONS;
                    tls_server_record_handshake; APPEND] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs:tls_server_record_event list`]
                S2N_ENT_ALIGN) THEN
  ASM_REWRITE_TAC[LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `tls_hello_retry_request (EL 1 (tls_ev_msgs tr))`
    ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `1` o
                  check (fun th -> is_forall(concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    DISCH_THEN(X_CHOOSE_THEN `b:bool` (MP_TAC o MATCH_MP TLS_EVENT_OF_SH)) THEN
    REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT] THEN
    REWRITE_TAC[TLS_HRR_EVAL; tls_sh_is_hrr] THEN
    DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[tls_opt_all];
    ALL_TAC] THEN
  SUBGOAL_THEN `~MEM (EvCcs F) tr` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ENT_CCS_NOT_MEM THEN
    EXISTS_TAC `rs:tls_server_record_event list` THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP S2N_ENT_MEM_CCS_FILTER) THEN
    ASM_REWRITE_TAC[MEM; TLS_SERVER_RECORD_EVENT_DISTINCT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tls_hrr_ccs_owed; tls_has_hrr] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* a state that does not wait for the client, or the owed record: the        *)
(* server does not read                                                      *)

let S2N_ENT_NOT_READS = prove
 (`!P cfg (g:tls_ghost) st.
     tls_srv_trace P cfg (tls_g_ss g) (tls_g_tr g) st /\
     (~tls_srv_waits st \/ tls_hrr_ccs_owed (tls_g_tr g))
     ==> ~tls_srv_reads P cfg g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_srv_reads; tls_in_wait] THEN
  STRIP_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `st':tls_server_state` STRIP_ASSUME_TAC)
      ASSUME_TAC)) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g`; `tls_g_tr g`;
                `st:tls_server_state`; `st':tls_server_state`]
               S2N_ENT_TRACE_DET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]);;

let S2N_ENT_HB_GEN = prove
 (`!P cfg (g:tls_ghost).
     tls_head_ok P cfg g /\ ~tls_srv_exit P cfg (tls_g_R g) (tls_g_S g) /\
     ~tls_srv_reads P cfg g
     ==> tls_g_hb g = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_head_ok; tls_g_hb; GSYM tls_hb] THEN
  ASM_MESON_TAC[]);;

let S2N_ENT_OPT_MAP_CCS = prove
 (`!w. ~(tls_opt_map HandshakeEvent w = SOME SendChangeCipherSpec) /\
       ~(tls_opt_map HandshakeEvent w = SOME RecvChangeCipherSpec)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `w:tls_server_event option` (cases "option")) THEN
  REWRITE_TAC[tls_opt_map; option_DISTINCT; option_INJ;
              TLS_SERVER_RECORD_EVENT_DISTINCT]);;

(* the record is not owed: the trace has the server's record, or the number  *)
(* of its handshake messages is not 2                                        *)

let S2N_ENT_EV_SENDCCS = prove
 (`!x. tls_ev_event x = SOME SendChangeCipherSpec ==> x = EvCcs F`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:tls_ev` (cases "tls_ev")) THENL
   [REWRITE_TAC[tls_ev_event; S2N_ENT_OPT_MAP_CCS];
    BOOL_CASES_TAC `a:bool` THEN
    REWRITE_TAC[tls_ev_event; option_INJ;
                TLS_SERVER_RECORD_EVENT_DISTINCT]]);;

let S2N_ENT_NOT_OWED_A = prove
 (`!tr es. tls_no_rccs (MAP tls_ev_event tr) = MAP SOME es /\
           MEM SendChangeCipherSpec es
           ==> ~tls_hrr_ccs_owed tr`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_hrr_ccs_owed] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (SOME SendChangeCipherSpec)
                 (tls_no_rccs (MAP tls_ev_event tr))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MEM_MAP; option_INJ] THEN
    EXISTS_TAC `SendChangeCipherSpec` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (EvCcs F) tr` ASSUME_TAC THENL
   [UNDISCH_TAC `MEM (SOME SendChangeCipherSpec)
                  (tls_no_rccs (MAP tls_ev_event tr))` THEN
    REWRITE_TAC[tls_no_rccs; MEM_FILTER; MEM_MAP] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:tls_ev` STRIP_ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `x:tls_ev = EvCcs F` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC S2N_ENT_EV_SENDCCS THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

let S2N_ENT_NOT_OWED_B = prove
 (`!P cfg ss tr st es.
     tls_srv_trace P cfg ss tr st /\
     tls_no_rccs (MAP tls_ev_event tr) = MAP SOME es /\
     ~(LENGTH (tls_server_handshake_events es) = 2)
     ==> ~tls_hrr_ccs_owed tr`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC))
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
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
  MP_TAC(SPECL [`tr:tls_ev list`; `rs:tls_server_record_event list`]
                S2N_ENT_ALIGN) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_ENT_EVENTS_FILTER]) THEN
  REWRITE_TAC[tls_hrr_ccs_owed] THEN ASM_REWRITE_TAC[]);;
