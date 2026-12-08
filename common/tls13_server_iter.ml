(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The iterations of the drivers of the handshake (the loop of               *)
(* s2n_negotiate_impl: a write step or a read step; the loop of              *)
(* s2n_handshake_message_process over the messages of a record) as steps of  *)
(* the ghost state of tls13_server_machine.ml, and their composition into    *)
(* the step of one call of s2n_negotiate (tls_step), with no reference to    *)
(* the machine code or to memory:                                            *)
(*  - tls_adv: what every step of the ghost state does (the bytes read are   *)
(*    those of the old state followed by a prefix of what the callback had   *)
(*    to deliver; the trace, the records read and written and the bytes sent *)
(*    only grow; the shared secret does not change once the ServerHello is   *)
(*    sent): tls_step is tls_adv and the outcome (TLS_STEP_ADV), and tls_adv *)
(*    is reflexive and transitive (TLS_ADV_REFL, TLS_ADV_TRANS);             *)
(*  - tls_cont: the ghost state at the next head of a loop, with nothing in  *)
(*    flight and the abstract invariant: a continuation followed by a step   *)
(*    of the call is a step of the call (TLS_CONT_STEP), the continuations   *)
(*    compose (TLS_CONT_TRANS), which needs that a ServerHello that has been *)
(*    sent stays the last one in a legal trace (TLS_SENT_SH_MONO: after a    *)
(*    ServerHello the state machine of RFC 8446, A.2 is past the states in   *)
(*    which a ServerHello or a HelloRetryRequest can be sent);               *)
(*  - TLS_LOOP_STEP: the induction of the loop of the driver on a measure:   *)
(*    if every head ends the call in an outcome of a set Q or continues to a *)
(*    head of a smaller measure, every head of a bounded measure ends the    *)
(*    call in a step with an outcome of Q;                                   *)
(*  - tls_wrap_oc and TLS_WRAP_STEP: the wrapper s2n_negotiate, which calls  *)
(*    the driver and then reads the clock, frees the dynamic buffers and     *)
(*    sends events, can only turn the outcome of the driver into a failure   *)
(*    (TLS_OC_POST_FAILED: a state of the invariant, done or blocked, is     *)
(*    also a failed state; an exit stays an exit);                           *)
(*  - the shapes of one iteration (tls_rd_shape: one record is read and the  *)
(*    messages that it completes go to the trace; tls_mp_shape: the messages *)
(*    of the bytes not yet processed; tls_wr_shape: one message or          *)
(*    change_cipher_spec record of the server is sent in full), with the     *)
(*    messages of a stream of bytes (tls_hs_parse) and the view with         *)
(*    unprocessed bytes of the inside of a driver (tls_view_mid, defined in  *)
(*    tls13_server_machine.ml with the class of exit X9);                    *)
(*  - tls_in_wait, tls_in_done: the state of A.2 after the trace is one in   *)
(*    which the server waits for the client, or CONNECTED;                   *)
(*  - tls_head_ok (with tls_srv_reads, tls_hrr_ccs_owed): the ghost part of  *)
(*    the invariants of the drivers beyond tls_inv_abs (what is in flight;   *)
(*    the handshake bytes of the client that no message has used are there   *)
(*    only while the server reads, or in a class of exit);                   *)
(*  - the pure lemmas of the drivers' proofs about the head invariant and   *)
(*    the exit classes at the end of the file (TLS_MP_HEAD_OK, TLS_RD_OF_MP, *)
(*    TLS_RD_SHAPE_HEAD_OK, TLS_WR_SHAPE_HEAD_OK);                           *)
(*  - the messages of a stream of bytes, one at a time (TLS_HS_PARSE_CLAUSE, *)
(*    TLS_HS_PARSE_APPEND_MSG, TLS_MP_SHAPE_COMPOSE), for the loop of        *)
(*    s2n_handshake_message_process.                                         *)
(* ========================================================================= *)

needs "common/tls13_server_machine.ml";;
needs "common/tls13_server_lemmas.ml";;

(* ------------------------------------------------------------------------- *)
(* The step of the ghost state without its outcome, and its composition.     *)
(* ------------------------------------------------------------------------- *)

let tls_adv = new_definition
 `tls_adv (g:tls_ghost) (g':tls_ghost) <=>
    (?k. k <= LENGTH (tls_g_inp g) /\
         tls_g_R g' = APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g)) /\
         tls_g_inp g' = SUB_LIST(k,LENGTH (tls_g_inp g) - k) (tls_g_inp g)) /\
    tls_is_prefix (APPEND (tls_g_tr g) (tls_g_fl g))
                  (APPEND (tls_g_tr g') (tls_g_fl g')) /\
    tls_is_prefix (tls_g_ri g) (tls_g_ri g') /\
    tls_is_prefix (tls_g_ro g) (tls_g_ro g') /\
    tls_is_prefix (tls_g_S g) (tls_g_S g') /\
    (tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
     ==> tls_g_ss g' = tls_g_ss g)`;;

let TLS_STEP_ADV = prove
 (`!P cfg fr fw g g' oc.
     tls_step P cfg fr fw g g' oc <=>
     tls_adv g g' /\ tls_oc_post P cfg fr fw oc g'`,
  REWRITE_TAC[tls_step; tls_adv; CONJ_ASSOC]);;

let TLS_IS_PREFIX_REFL = prove
 (`!l:A list. tls_is_prefix l l`,
  GEN_TAC THEN REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `[]:A list` THEN
  REWRITE_TAC[APPEND_NIL]);;

let TLS_IS_PREFIX_TRANS = prove
  (`!a b c:A list.
     tls_is_prefix a b /\ tls_is_prefix b c ==> tls_is_prefix a c`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_is_prefix] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `x:A list`)
    (X_CHOOSE_TAC `y:A list`)) THEN
  EXISTS_TAC `APPEND x y:A list` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[APPEND_ASSOC]);;

let TLS_SUB_LIST_SUB_LIST = prove
 (`!(l:A list) c d a b.
     SUB_LIST(a,b) (SUB_LIST(c,d) l) = SUB_LIST(c + a,MIN b (d - a)) l`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[SUB_LIST_CLAUSES]; ALL_TAC] THEN
  X_GEN_TAC `c:num` THEN STRUCT_CASES_TAC (SPEC `c:num` num_CASES) THENL
   [ALL_TAC;
    REWRITE_TAC[ADD_CLAUSES; SUB_LIST_CLAUSES] THEN ASM_REWRITE_TAC[]] THEN
  X_GEN_TAC `d:num` THEN STRUCT_CASES_TAC (SPEC `d:num` num_CASES) THENL
   [REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; SUB_0; ARITH_RULE `0 - a = 0`;
                ARITH_RULE `MIN b 0 = 0`];
    ALL_TAC] THEN
  X_GEN_TAC `a:num` THEN STRUCT_CASES_TAC (SPEC `a:num` num_CASES) THENL
   [X_GEN_TAC `b:num` THEN STRUCT_CASES_TAC (SPEC `b:num` num_CASES) THENL
     [REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; ARITH_RULE `MIN 0 d = 0`];
      REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; SUB_0] THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; SUB_0] THEN
      REWRITE_TAC[ARITH_RULE `MIN (SUC b) (SUC d) = SUC(MIN b d)`;
                  SUB_LIST_CLAUSES]];
    X_GEN_TAC `b:num` THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; ADD_CLAUSES; SUB_SUC] THEN
    ASM_REWRITE_TAC[ADD_CLAUSES]]);;

let TLS_ADV_REFL = prove
 (`!g. tls_adv g g`,
  GEN_TAC THEN REWRITE_TAC[tls_adv; TLS_IS_PREFIX_REFL] THEN
  EXISTS_TAC `0` THEN
  REWRITE_TAC[LE_0; SUB_LIST_CLAUSES; APPEND_NIL; SUB_0; SUB_LIST_LENGTH]);;

let TLS_ADV_TRANS = prove
 (`!g g1 g2.
     tls_adv g g1 /\ tls_adv g1 g2 /\
     (tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      ==> tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g1) (tls_g_fl g1))))
     ==> tls_adv g g2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_adv] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `k + k'` THEN
    SUBGOAL_THEN `LENGTH(tls_g_inp g1) = LENGTH(tls_g_inp g) - k`
      ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LENGTH_SUB_LIST] THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `SUB_LIST(0,k') (tls_g_inp g1) =
                  SUB_LIST(k,k') (tls_g_inp g)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[TLS_SUB_LIST_SUB_LIST; ADD_CLAUSES; SUB_0] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `SUB_LIST(k',LENGTH(tls_g_inp g1) - k') (tls_g_inp g1) =
                  SUB_LIST(k + k',LENGTH(tls_g_inp g) - (k + k'))
                          (tls_g_inp g)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[TLS_SUB_LIST_SUB_LIST] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[SUB_LIST_SPLIT; APPEND_ASSOC; ADD_CLAUSES];
      ASM_REWRITE_TAC[]];
    ASM_MESON_TAC[TLS_IS_PREFIX_TRANS];
    ASM_MESON_TAC[TLS_IS_PREFIX_TRANS];
    ASM_MESON_TAC[TLS_IS_PREFIX_TRANS];
    ASM_MESON_TAC[TLS_IS_PREFIX_TRANS];
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A ServerHello that has been sent stays the last one: after it the state   *)
(* of RFC 8446, A.2 is not START or RECVD_CH, in which a ServerHello or a    *)
(* HelloRetryRequest is sent, so that a legal trace has no later ServerHello *)
(* or HelloRetryRequest (the shared secret of a step is then that of the     *)
(* steps before it).                                                         *)
(* ------------------------------------------------------------------------- *)

let TLS_FIN_LATE = prove
 (`(!e r. ~(tls_server_finished e r = S_START) /\
          ~(tls_server_finished e r = S_RECVD_CH) /\
          ~(S_START = tls_server_finished e r) /\
          ~(S_RECVD_CH = tls_server_finished e r)) /\
   (!r. ~(tls_server_flight2 r = S_START) /\
        ~(tls_server_flight2 r = S_RECVD_CH) /\
        ~(S_START = tls_server_flight2 r) /\
        ~(S_RECVD_CH = tls_server_flight2 r))`,
  CONJ_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_server_finished; tls_server_flight2] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[TLS_SERVER_STATE_DISTINCT]);;

let TLS_LATE_STEP = prove
 (`!s e s'. tls_server_step s e s' /\ ~(s = S_START) /\ ~(s = S_RECVD_CH)
            ==> ~(s' = S_START) /\ ~(s' = S_RECVD_CH) /\
                ~(e = SendServerHello) /\ ~(e = SendHelloRetryRequest)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM; TLS_SERVER_STATE_DISTINCT] THEN
  REPEAT GEN_TAC THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_var(lhand(concl th))
    then SUBST_ALL_TAC th else NO_TAC)) THEN
  REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_STATE_DISTINCT;
              TLS_FIN_LATE] THEN
  REPEAT(POP_ASSUM MP_TAC THEN
    REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_STATE_DISTINCT;
                TLS_FIN_LATE]));;

(* a run that starts in a late state stays late and has no ServerHello or    *)
(* HelloRetryRequest event                                                   *)

let TLS_LATE_RUN = prove
 (`!es s s'. tls_server_run s es s' /\ ~(s = S_START) /\ ~(s = S_RECVD_CH)
             ==> ~(s' = S_START) /\ ~(s' = S_RECVD_CH) /\
                 ~MEM SendServerHello es /\ ~MEM SendHelloRetryRequest es`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; MEM; NOT_CONS_NIL] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s1:tls_server_state` STRIP_ASSUME_TAC) MP_TAC) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`s:tls_server_state`; `h:tls_server_event`;
                `s1:tls_server_state`] TLS_LATE_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s1:tls_server_state`;
                                `s':tls_server_state`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* a run with a ServerHello event ends in a late state                       *)

let TLS_SH_STEP = prove
 (`!s s1. tls_server_step s SendServerHello s1
          ==> ~(s1 = S_START) /\ ~(s1 = S_RECVD_CH)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM; TLS_SERVER_STATE_DISTINCT] THEN
  REPEAT GEN_TAC THEN
  REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE;
              TLS_SERVER_STATE_DISTINCT] THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_var(lhand(concl th))
    then SUBST_ALL_TAC th else NO_TAC)) THEN
  REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_STATE_DISTINCT;
              TLS_FIN_LATE] THEN
  REPEAT(POP_ASSUM MP_TAC THEN
    REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_STATE_DISTINCT;
                TLS_FIN_LATE]));;

let TLS_SH_RUN = prove
 (`!es s s'. tls_server_run s es s' /\ MEM SendServerHello es
             ==> ~(s' = S_START) /\ ~(s' = S_RECVD_CH)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; MEM] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s1:tls_server_state` STRIP_ASSUME_TAC) MP_TAC) THEN
  STRIP_TAC THENL
   [(* the head is the ServerHello: s1 is late *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    MP_TAC(SPECL [`s:tls_server_state`; `s1:tls_server_state`]
                 TLS_SH_STEP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`t:tls_server_event list`; `s1:tls_server_state`;
                  `s':tls_server_state`] TLS_LATE_RUN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`s1:tls_server_state`;
                                  `s':tls_server_state`]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The ServerHello of a legal trace: events and messages.                    *)
(* ------------------------------------------------------------------------- *)

let TLS_SH_EVENT_SOME = prove
 (`!sh. tls_server_hello_event (SOME sh) =
        SOME (if tls_sh_is_hrr sh then SendHelloRetryRequest
              else SendServerHello)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `sh:tls_server_hello` (cases "tls_server_hello")) THEN
   REWRITE_TAC[tls_server_hello_event; tls_sh_is_hrr;
               tls_server_hello_random]);;

let TLS_SH_EVENT = prove
 (`!m sh. tls_dec_typed tls_msg_server_hello tls_get_server_hello m = SOME sh
          ==> tls_server_event_of F m =
              SOME (if tls_sh_is_hrr sh then SendHelloRetryRequest
                    else SendServerHello) /\
              tls_server_event_of T m = NONE`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_dec_typed; tls_server_event_of] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:byte#byte list` ASSUME_TAC)
    (ISPEC `tls_decode tls_get_handshake m` (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_dec_typed_aux; option_DISTINCT];
    MP_TAC(ISPEC `a:byte#byte list` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:byte` (X_CHOOSE_THEN `body:byte list`
      ASSUME_TAC)) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `a:byte#byte list`
      then SUBST_ALL_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[tls_dec_typed_aux] THEN
    ASM_CASES_TAC `u = tls_msg_server_hello` THEN
    ASM_REWRITE_TAC[option_DISTINCT] THEN
    DISCH_TAC THEN
    REWRITE_TAC[tls_server_handshake_event; tls_msg_server_hello;
                tls_msg_client_hello; tls_msg_end_of_early_data;
                tls_msg_certificate; tls_msg_certificate_verify;
                tls_msg_finished] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    ASM_REWRITE_TAC[tls_msg_server_hello; TLS_SH_EVENT_SOME]]);;

let TLS_EV_MSGS_APPEND = prove
 (`!a c. tls_ev_msgs (APPEND a c) = APPEND (tls_ev_msgs a) (tls_ev_msgs c)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ev_msgs] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[tls_ev_msgs; APPEND]);;

let TLS_MEM_EV_MSGS = prove
 (`!a m. MEM m (tls_ev_msgs a) ==> ?r. MEM (EvMsg r m) a`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[tls_ev_msgs; MEM] THEN
  X_GEN_TAC `m:byte list` THEN
  STRUCT_CASES_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[tls_ev_msgs; MEM; injectivity "tls_ev"] THEN
  ASM_MESON_TAC[]);;

let TLS_HEVS_APPEND = prove
 (`!x y. tls_server_handshake_events (APPEND x y) =
          APPEND (tls_server_handshake_events x)
                 (tls_server_handshake_events y)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; TLS_HEVS_CONS] THEN
  REWRITE_TAC[tls_server_handshake_events; MAP; ITLIST; APPEND] THEN
  REWRITE_TAC[GSYM tls_server_handshake_events] THEN
  ASM_REWRITE_TAC[APPEND_ASSOC]);;

let TLS_HEVS_MEM_REV = prove
  (`!rs e. MEM (HandshakeEvent e) rs
           ==> MEM e (tls_server_handshake_events rs)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MEM]; ALL_TAC] THEN
  X_GEN_TAC `e:tls_server_event` THEN
  STRUCT_CASES_TAC(SPEC `h:tls_server_record_event`
                        (cases "tls_server_record_event")) THEN
  REWRITE_TAC[TLS_HEVS_CONS; tls_server_record_handshake; APPEND; MEM;
              TLS_SERVER_RECORD_EVENT_INJECTIVE;
              TLS_SERVER_RECORD_EVENT_DISTINCT] THEN
  ASM_MESON_TAC[]);;

let TLS_MAP_SPLIT = prove
 (`!(f:A->B) x rs y. MAP f rs = APPEND x y
        ==> ?ra rc. rs = APPEND ra rc /\ MAP f ra = x /\ MAP f rc = y`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`[]:A list`; `rs:A list`] THEN
    ASM_REWRITE_TAC[MAP; APPEND];
    ALL_TAC] THEN
  X_GEN_TAC `rs:A list` THEN
  STRUCT_CASES_TAC(SPEC `rs:A list` list_CASES) THENL
   [REWRITE_TAC[APPEND; MAP; NOT_CONS_NIL];
    X_GEN_TAC `y:B list` THEN
    REWRITE_TAC[APPEND; MAP; CONS_11] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':A list`; `y:B list`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `ra:A list` (X_CHOOSE_THEN `rc:A list`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`CONS (h':A) ra`; `rc:A list`] THEN
    ASM_REWRITE_TAC[APPEND; MAP]]);;

(* the last decodable message of a list *)

let TLS_ORELSE_NONE = prove
 (`!x:A option. tls_orelse x NONE = x`,
  GEN_TAC THEN STRUCT_CASES_TAC(SPEC `x:A option` (cases "option")) THEN
  REWRITE_TAC[tls_orelse]);;

let TLS_ORELSE_ASSOC = prove
 (`!x y z:A option.
     tls_orelse (tls_orelse x y) z = tls_orelse x (tls_orelse y z)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `x:A option` (cases "option")) THEN
  REWRITE_TAC[tls_orelse]);;

let TLS_LAST_DEC_APPEND = prove
 (`!(f:byte list->A option) a b.
     tls_last_dec f (APPEND a b) =
     tls_orelse (tls_last_dec f b) (tls_last_dec f a)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; tls_last_dec; TLS_ORELSE_NONE] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[TLS_ORELSE_ASSOC]);;

let TLS_LAST_DEC_NONE = prove
 (`!(f:byte list->A option) b.
     (!m. MEM m b ==> f m = NONE) ==> tls_last_dec f b = NONE`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[tls_last_dec; MEM] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `tls_last_dec (f:byte list->A option) t = NONE` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(f:byte list->A option) h = NONE` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; REWRITE_TAC[tls_orelse]]);;

let TLS_LAST_DEC_SOME = prove
 (`!(f:byte list->A option) b x. tls_last_dec f b = SOME x
     ==> ?m. MEM m b /\ f m = SOME x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[tls_last_dec; MEM; option_DISTINCT] THEN
  X_GEN_TAC `x:A` THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:A` ASSUME_TAC)
    (ISPEC `tls_last_dec (f:byte list->A option) t` (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_orelse] THEN DISCH_TAC THEN
    EXISTS_TAC `h:byte list` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[tls_orelse; injectivity "option"] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:A`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN EXISTS_TAC `m:byte list` THEN ASM_REWRITE_TAC[]]);;

let TLS_EVENT_IN = prove
 (`!tr ra e. MAP tls_ev_event tr = MAP SOME ra /\ MEM e tr
             ==> ?y. tls_ev_event e = SOME y /\ MEM y ra`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM (tls_ev_event e) (MAP tls_ev_event tr)` MP_TAC THENL
   [REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `e:tls_ev` THEN ASM_REWRITE_TAC[];
    ONCE_ASM_REWRITE_TAC[] THEN REWRITE_TAC[MEM_MAP] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:tls_server_record_event` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `y:tls_server_record_event` THEN ASM_REWRITE_TAC[]]);;

let TLS_TRACE_SH_EVENT_F = prove
 (`!tr ra m sh.
     MAP tls_ev_event tr = MAP SOME ra /\ MEM (EvMsg F m) tr /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello m = SOME sh
     ==> MEM (HandshakeEvent (if tls_sh_is_hrr sh then SendHelloRetryRequest
                              else SendServerHello)) ra`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `ra:tls_server_record_event list`;
                `EvMsg F m`] TLS_EVENT_IN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:tls_server_record_event` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`m:byte list`; `sh:tls_server_hello`] TLS_SH_EVENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_ev_event (EvMsg F m) = SOME y` THEN
  ASM_REWRITE_TAC[tls_ev_event; tls_opt_map; injectivity "option"] THEN
  DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[]);;

let TLS_TRACE_SH_EVENT_T = prove
 (`!tr ra m sh.
     MAP tls_ev_event tr = MAP SOME ra /\ MEM (EvMsg T m) tr /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello m = SOME sh
     ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `ra:tls_server_record_event list`;
                `EvMsg T m`] TLS_EVENT_IN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:tls_server_record_event` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`m:byte list`; `sh:tls_server_hello`] TLS_SH_EVENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_ev_event (EvMsg T m) = SOME y` THEN
  ASM_REWRITE_TAC[tls_ev_event; tls_opt_map; option_DISTINCT]);;

let TLS_TRACE_SH_EVENT = prove
 (`!tr ra r m sh.
     MAP tls_ev_event tr = MAP SOME ra /\ MEM (EvMsg r m) tr /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello m = SOME sh
     ==> r = F /\
         MEM (HandshakeEvent (if tls_sh_is_hrr sh then SendHelloRetryRequest
                              else SendServerHello)) ra`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `r:bool` THEN STRIP_TAC THENL
   [MP_TAC(SPECL [`tr:tls_ev list`; `ra:tls_server_record_event list`;
                  `m:byte list`; `sh:tls_server_hello`]
                 TLS_TRACE_SH_EVENT_T) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`tr:tls_ev list`; `ra:tls_server_record_event list`;
                  `m:byte list`; `sh:tls_server_hello`]
                 TLS_TRACE_SH_EVENT_F) THEN ASM_REWRITE_TAC[]]);;

let TLS_SENT_SH_MONO = prove
 (`!P cfg ss st a c.
     tls_srv_trace P cfg ss (APPEND a c) st /\ tls_sent_sh (tls_ev_msgs a)
     ==> tls_sent_sh (tls_ev_msgs (APPEND a c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> MP_TAC(CONJUNCT2 th)) ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `rs:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
   MP_TAC(ISPECL [`SOME:tls_server_record_event->
                    (tls_server_record_event)option`;
                 `MAP tls_ev_event a`; `rs:tls_server_record_event list`;
                 `MAP tls_ev_event c`] TLS_MAP_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM MAP_APPEND] THEN
    FIRST_X_ASSUM(fun th ->
      if lhand(concl th) = `MAP tls_ev_event (APPEND a c)`
      then ACCEPT_TAC(SYM th) else NO_TAC);
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `ra:tls_server_record_event list`
    (X_CHOOSE_THEN `rc:tls_server_record_event list` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `tls_server_run S_START (tls_server_handshake_events rs) st` THEN
  ASM_REWRITE_TAC[TLS_HEVS_APPEND; TLS_SERVER_RUN_APPEND] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:tls_server_state` STRIP_ASSUME_TAC) THEN
  (* the ServerHello of a *)
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    concl th = `tls_sent_sh (tls_ev_msgs a)`)) THEN
  REWRITE_TAC[tls_sent_sh; tls_ms_sh] THEN
  DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tls_dec_typed tls_msg_server_hello tls_get_server_hello`;
                  `tls_ev_msgs a`; `sh:tls_server_hello`]
                 TLS_LAST_DEC_SOME) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:byte list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`a:tls_ev list`; `m:byte list`] TLS_MEM_EV_MSGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:bool` ASSUME_TAC) THEN
  MP_TAC(SPECL [`a:tls_ev list`; `ra:tls_server_record_event list`;
                `r:bool`; `m:byte list`; `sh:tls_server_hello`]
               TLS_TRACE_SH_EVENT) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  (* the event of the ServerHello is in the handshake events of ra *)
  SUBGOAL_THEN `MEM SendServerHello (tls_server_handshake_events ra)`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`ra:tls_server_record_event list`; `SendServerHello`]
                 TLS_HEVS_MEM_REV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`tls_server_handshake_events ra`; `S_START`;
                `s0:tls_server_state`] TLS_SH_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`tls_server_handshake_events rc`; `s0:tls_server_state`;
                `st:tls_server_state`] TLS_LATE_RUN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* no ServerHello among the messages of c *)
  SUBGOAL_THEN `!m':byte list. MEM m' (tls_ev_msgs c)
       ==> tls_dec_typed tls_msg_server_hello tls_get_server_hello m' = NONE`
    ASSUME_TAC THENL
   [X_GEN_TAC `m':byte list` THEN DISCH_TAC THEN
     DISJ_CASES_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `sh':tls_server_hello` ASSUME_TAC)
      (ISPEC `tls_dec_typed tls_msg_server_hello tls_get_server_hello m'`
             (cases "option")) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:tls_ev list`; `m':byte list`] TLS_MEM_EV_MSGS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r':bool` ASSUME_TAC) THEN
    MP_TAC(SPECL [`c:tls_ev list`; `rc:tls_server_record_event list`;
                  `r':bool`; `m':byte list`; `sh':tls_server_hello`]
                 TLS_TRACE_SH_EVENT) THEN
    ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`rc:tls_server_record_event list`;
                  `if tls_sh_is_hrr sh' then SendHelloRetryRequest
                   else SendServerHello`] TLS_HEVS_MEM_REV) THEN
    ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* conclude *)
   REWRITE_TAC[tls_sent_sh; tls_ms_sh] THEN
   EXISTS_TAC `sh:tls_server_hello` THEN
  ASM_REWRITE_TAC[TLS_EV_MSGS_APPEND; TLS_LAST_DEC_APPEND] THEN
  MP_TAC(ISPECL [`tls_dec_typed tls_msg_server_hello tls_get_server_hello`;
                 `tls_ev_msgs c`] TLS_LAST_DEC_NONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[tls_orelse]);;

(* ------------------------------------------------------------------------- *)
(* The continuation: the ghost state g1 at the next head of a loop.          *)
(* ------------------------------------------------------------------------- *)

let TLS_ADV_SENT_SH = prove
 (`!P cfg g g1.
     tls_adv g g1 /\ tls_inv_abs P cfg g1
     ==> (tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
          ==> tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g1) (tls_g_fl g1))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_adv; tls_inv_abs; tls_inv_st] THEN
  REWRITE_TAC[tls_srv_view] THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_is_prefix (APPEND (tls_g_tr g) (tls_g_fl g))
                 (APPEND (tls_g_tr g1) (tls_g_fl g1))` THEN
  REWRITE_TAC[tls_is_prefix] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:tls_ev list` MP_TAC) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g1`;
                  `st:tls_server_state`;
                  `APPEND (tls_g_tr g) (tls_g_fl g)`; `c:tls_ev list`]
                 TLS_SENT_SH_MONO) THEN
    REWRITE_TAC[th] THEN ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[]);;

let tls_cont = new_definition
 `tls_cont P cfg (g:tls_ghost) (g1:tls_ghost) <=>
    tls_adv g g1 /\ tls_g_fl g1 = [] /\ tls_inv_abs P cfg g1`;;

let TLS_CONT_MONO = prove
 (`!P cfg g g1.
     tls_adv g g1 /\ tls_inv_abs P cfg g1
     ==> (tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
          ==> tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g1) (tls_g_fl g1))))`,
  ACCEPT_TAC TLS_ADV_SENT_SH);;

let TLS_CONT_STEP = prove
 (`!P cfg fr fw g g1 g' oc.
     tls_cont P cfg g g1 /\ tls_step P cfg fr fw g1 g' oc
     ==> tls_step P cfg fr fw g g' oc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_cont; TLS_STEP_ADV] THEN
  STRIP_TAC THEN CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  MATCH_MP_TAC TLS_ADV_TRANS THEN EXISTS_TAC `g1:tls_ghost` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                  `g1:tls_ghost`] TLS_ADV_SENT_SH) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC]);;

let TLS_CONT_TRANS = prove
 (`!P cfg g g1 g2. tls_cont P cfg g g1 /\ tls_cont P cfg g1 g2
                   ==> tls_cont P cfg g g2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_cont] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TLS_ADV_TRANS THEN EXISTS_TAC `g1:tls_ghost` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                  `g1:tls_ghost`] TLS_ADV_SENT_SH) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The failed outcome of a state of the invariant, and the wrapper's outcome *)
(* ------------------------------------------------------------------------- *)

let TLS_FAILED_OF_INV = prove
 (`!P cfg fr fw g. tls_inv_abs P cfg g ==> tls_oc_post P cfg fr fw OcFailed g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_oc_post] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`[]:byte list`; `st:tls_server_state`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `tls_rec_incomplete (tls_g_rest g)` THEN
  REWRITE_TAC[tls_rec_incomplete; tls_rec_atmost_one] THEN
  MESON_TAC[LT_IMP_LE]);;

let tls_wrap_oc = new_definition
 `tls_wrap_oc (oc:tls_oc) (oc':tls_oc) <=>
    oc' = oc \/ (oc' = OcFailed /\ ~(oc = OcExit))`;;

let TLS_OC_POST_FAILED = prove
 (`!P cfg fr fw g oc.
     tls_oc_post P cfg fr fw oc g /\ ~(oc = OcExit)
     ==> tls_oc_post P cfg fr fw OcFailed g`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `oc:tls_oc` (cases "tls_oc")) THEN
  REWRITE_TAC[TLS_OC_DISTINCT] THEN
  TRY(STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
  STRIP_TAC THEN MATCH_MP_TAC TLS_FAILED_OF_INV THEN
  MATCH_MP_TAC TLS_OC_POST_INV THEN
  MAP_EVERY EXISTS_TAC [`fr:bool`; `fw:bool`] THENL
   [EXISTS_TAC `OcDone`; EXISTS_TAC `OcBlockedRead`;
    EXISTS_TAC `OcBlockedWrite`] THEN
  ASM_REWRITE_TAC[]);;

let TLS_WRAP_STEP = prove
 (`!P cfg fr fw g g' oc oc'.
     tls_step P cfg fr fw g g' oc /\ tls_wrap_oc oc oc'
     ==> tls_step P cfg fr fw g g' oc'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_wrap_oc; TLS_STEP_ADV] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM SUBST_ALL_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC TLS_OC_POST_FAILED THEN EXISTS_TAC `oc:tls_oc` THEN
    ASM_REWRITE_TAC[]]);;

(* THE ABSTRACT LOOP: if each head g (of a predicate H with a measure) ends  *)
(* in a terminal outcome of the set Q, or goes on to a head g1 that is a     *)
(* continuation of g with a smaller measure, then every head leads to a      *)
(* step of the call with an outcome of Q.                                    *)

let TLS_LOOP_STEP = prove
 (`!P cfg fr fw (H:tls_ghost->bool) (mu:tls_ghost->num) (Q:tls_oc->bool).
     (!g. H g
          ==> (?g' oc. tls_step P cfg fr fw g g' oc /\ Q oc) \/
              (?g1. tls_cont P cfg g g1 /\ H g1 /\ mu g1 < mu g))
     ==> !n g. H g /\ mu g <= n
               ==> ?g' oc. tls_step P cfg fr fw g g' oc /\ Q oc`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [X_GEN_TAC `g:tls_ghost` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `g:tls_ghost`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THENL [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    X_GEN_TAC `g:tls_ghost` THEN STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if not(is_conj(lhand(snd(dest_forall(concl th)))))
      then MP_TAC(SPEC `g:tls_ghost` th) else NO_TAC) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    STRIP_TAC THENL
     [ASM_MESON_TAC[];
      FIRST_X_ASSUM(fun th ->
        if is_conj(lhand(snd(dest_forall(concl th))))
        then MP_TAC(SPEC `g1:tls_ghost` th) else NO_TAC) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      STRIP_TAC THEN
      MAP_EVERY EXISTS_TAC [`g':tls_ghost`; `oc:tls_oc`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TLS_CONT_STEP THEN
      EXISTS_TAC `g1:tls_ghost` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The handshake messages of a stream of bytes, and what a record does.      *)
(* ------------------------------------------------------------------------- *)

let tls_hs_msgs = define
 `(tls_hs_msgs 0 (u:byte list) = ([]:(byte list)list)) /\
  (tls_hs_msgs (SUC n) u =
     if LENGTH u < 4 then []
     else if LENGTH u < 4 + tls_num [EL 1 u; EL 2 u; EL 3 u] then []
     else CONS (SUB_LIST(0,4 + tls_num [EL 1 u; EL 2 u; EL 3 u]) u)
               (tls_hs_msgs n
                 (SUB_LIST(4 + tls_num [EL 1 u; EL 2 u; EL 3 u],
                           LENGTH u - (4 + tls_num [EL 1 u; EL 2 u; EL 3 u]))
                          u)))`;;

let tls_hs_parse = new_definition
 `tls_hs_parse (u:byte list) = tls_hs_msgs (LENGTH u) u`;;

(* the handshake bytes of the records read that are not yet in a message of *)
(* the trace: the incomplete tail hb of s2n_srv_io_state, when no message is *)
(* pending                                                                   *)

let tls_hb = new_definition
 `tls_hb (tr:tls_ev list) (ri:tls_rec list) =
    SUB_LIST(LENGTH (ITLIST APPEND (tls_ev_recv_msgs tr) []),
             LENGTH (tls_in_hs ri) -
             LENGTH (ITLIST APPEND (tls_ev_recv_msgs tr) []))
            (tls_in_hs ri)`;;

(* the events that a record carries, after the incomplete tail hb of the     *)
(* records before it: its complete messages (handshake, type 22), the        *)
(* change_cipher_spec record of the client (type 20), nothing (an alert)     *)

let tls_rec_evs = define
 `tls_rec_evs (hb:byte list) (TlsRec t d p) =
    if t = word 22 then MAP (EvMsg T) (tls_hs_parse (APPEND hb d))
    else if t = word 20 then [EvCcs T] else ([]:tls_ev list)`;;

(* THE READ STEP: one record is read and processed. ri grows by the record,  *)
(* tr by the events it carries; the shared secret, the records written and   *)
(* the bytes sent are those of g, no message is in flight, and at least a    *)
(* byte of the input has been consumed.                                      *)

let tls_rd_shape = new_definition
 `tls_rd_shape (g:tls_ghost) (g1:tls_ghost) <=>
    tls_g_fl g = [] /\ tls_g_fl g1 = [] /\ tls_g_ss g1 = tls_g_ss g /\
    tls_g_ro g1 = tls_g_ro g /\ tls_g_S g1 = tls_g_S g /\
    LENGTH (tls_g_inp g1) < LENGTH (tls_g_inp g) /\
    (?rc. tls_g_ri g1 = APPEND (tls_g_ri g) [rc] /\
          tls_g_tr g1 = APPEND (tls_g_tr g)
                           (tls_rec_evs (tls_hb (tls_g_tr g) (tls_g_ri g))
                                        rc))`;;

(* THE MESSAGES OF A RECORD: the unprocessed handshake bytes u (the tail in  *)
(* handshake.io and the fragment in `in`) give their complete messages to    *)
(* the trace; nothing else changes.                                          *)

let tls_mp_shape = new_definition
 `tls_mp_shape (g:tls_ghost) (u:byte list) (g1:tls_ghost) <=>
    tls_g_fl g = [] /\ tls_g_fl g1 = [] /\ tls_g_ss g1 = tls_g_ss g /\
    tls_g_ri g1 = tls_g_ri g /\ tls_g_ro g1 = tls_g_ro g /\
    tls_g_R g1 = tls_g_R g /\ tls_g_rest g1 = tls_g_rest g /\
    tls_g_S g1 = tls_g_S g /\ tls_g_inp g1 = tls_g_inp g /\
    tls_g_tr g1 = APPEND (tls_g_tr g) (MAP (EvMsg T) (tls_hs_parse u))`;;

(* THE WRITE STEP: a message or a change_cipher_spec record of the server    *)
(* (the event e: the one in flight if there is one, else the one that the    *)
(* handler of the position makes) is sent in full: it is in the trace, all   *)
(* the bytes of the records written have been given to the send callback,    *)
(* and nothing is read.                                                      *)

let tls_wr_shape = new_definition
 `tls_wr_shape P (g:tls_ghost) (g1:tls_ghost) <=>
    tls_g_fl g1 = [] /\ tls_g_ri g1 = tls_g_ri g /\ tls_g_R g1 = tls_g_R g /\
    tls_g_rest g1 = tls_g_rest g /\ tls_g_inp g1 = tls_g_inp g /\
    tls_g_S g1 = tls_g_wire P g1 /\
    (?e. (tls_g_fl g = [] \/ tls_g_fl g = [e]) /\
         ((?m. e = EvMsg F m) \/ e = EvCcs F) /\
         tls_g_tr g1 = APPEND (tls_g_tr g) [e])`;;

let TLS_VIEW_OF_MID = prove
 (`!P cfg ss tr ri ro R rest S u st part.
     tls_view_mid P cfg ss tr ri ro R rest S u st part /\ tls_hs_incomplete u
     ==> tls_srv_view P cfg ss tr ri ro R rest S [] st part`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_view_mid; tls_srv_view] THEN
  STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`R0:byte list`; `u:byte list`] THEN
  ASM_REWRITE_TAC[APPEND]);;

let TLS_MID_OF_VIEW = prove
 (`!P cfg ss tr ri ro R rest S pend st part.
     tls_srv_view P cfg ss tr ri ro R rest S pend st part
      ==> ?hb. tls_view_mid P cfg ss tr ri ro R rest S (APPEND pend hb) st
                part`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_view_mid; tls_srv_view] THEN
  STRIP_TAC THEN EXISTS_TAC `hb:byte list` THEN
  EXISTS_TAC `R0:byte list` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Where the exchange stands: the state of RFC 8446, A.2 after the trace    *)
(* (not the messages in flight) is one in which the server waits for the    *)
(* client (the driver reads), or CONNECTED (the handshake is complete: the   *)
(* driver leaves its loop), or one in which it owes a message (the driver    *)
(* writes).                                                                  *)
(* ------------------------------------------------------------------------- *)

let tls_in_wait = new_definition
 `tls_in_wait P cfg (g:tls_ghost) <=>
    ?st. tls_srv_trace P cfg (tls_g_ss g) (tls_g_tr g) st /\
         tls_srv_waits st`;;

let tls_in_done = new_definition
 `tls_in_done P cfg (g:tls_ghost) <=>
    tls_srv_trace P cfg (tls_g_ss g) (tls_g_tr g) S_CONNECTED`;;

(* an advance to a state of the invariant followed by a continuation is a    *)
(* continuation                                                              *)

let TLS_ADV_CONT = prove
 (`!P cfg g gf g1.
     tls_adv g gf /\ tls_inv_abs P cfg gf /\ tls_cont P cfg gf g1
     ==> tls_cont P cfg g g1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_cont] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TLS_ADV_TRANS THEN EXISTS_TAC `gf:tls_ghost` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                  `gf:tls_ghost`] TLS_ADV_SENT_SH) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC]);;

(* the sanity of the outcomes: a state of the invariant is a failed state    *)
(* without a step, a state that waits with everything sent is blocked on     *)
(* read, and a complete one with everything sent is done                     *)

let TLS_STEP_FAILED_REFL = prove
 (`!P cfg fr fw g. tls_inv_abs P cfg g ==> tls_step P cfg fr fw g g OcFailed`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[TLS_STEP_ADV; TLS_ADV_REFL] THEN
  MATCH_MP_TAC TLS_FAILED_OF_INV THEN FIRST_ASSUM ACCEPT_TAC);;

let TLS_STEP_DONE_REFL = prove
 (`!P cfg fr fw g.
     tls_g_fl g = [] /\ tls_inv_st P cfg g S_CONNECTED /\
     tls_g_S g = tls_g_wire P g
     ==> tls_step P cfg fr fw g g OcDone`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TLS_STEP_ADV; TLS_ADV_REFL; tls_oc_post] THEN
  ASM_REWRITE_TAC[]);;

let TLS_STEP_BLOCKED_READ_REFL = prove
 (`!P cfg fr fw g.
     tls_g_fl g = [] /\ (?st. tls_inv_st P cfg g st /\ tls_srv_waits st) /\
     tls_g_S g = tls_g_wire P g /\ (fr ==> tls_g_inp g = [])
     ==> tls_step P cfg fr fw g g OcBlockedRead`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[TLS_STEP_ADV; TLS_ADV_REFL; tls_oc_post] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* tls_head_ok: the ghost part of the invariants of the drivers beyond      *)
(* tls_inv_abs: what is in flight is one message or change_cipher_spec       *)
(* record of the server, and the handshake bytes of the client beyond the    *)
(* messages of the trace are only there while the server reads (or are an    *)
(* exit class).                                                              *)
(*                                                                           *)
(* The handshake data that the client has sent beyond the messages of the    *)
(* trace (the incomplete tail hb, tls_hb) is there only while the server     *)
(* waits for the client: if the server owes a message (or is in flight with  *)
(* one) the loop of the driver would send those bytes as the message that it *)
(* is sending (the image does so when handshake.io is not empty: the echo of *)
(* the class X7), and if the exchange is complete the call would fail. The   *)
(* invariants of the driver (toplevel_stmt.ml, toplevel_drivers.ml) have it  *)
(* as a conjunct: such bytes are an exit class, or the server reads.         *)
(* tls_srv_reads: the server reads at the next iteration: it waits (the A.2  *)
(* state), nothing is in flight, and the change_cipher_spec record that the  *)
(* image always sends after a HelloRetryRequest (its tables have the entry:  *)
(* the handshake type of every handshake has the middlebox compatibility     *)
(* flag) has been sent: the A.2 state after a HelloRetryRequest is the one   *)
(* before the ClientHello, but the image has not finished writing then.      *)
(* ------------------------------------------------------------------------- *)

let tls_hrr_ccs_owed = new_definition
 `tls_hrr_ccs_owed (tr:tls_ev list) <=>
    LENGTH (tls_ev_msgs tr) = 2 /\ tls_has_hrr (tls_ev_msgs tr) /\
    ~(MEM (EvCcs F) tr)`;;

let tls_srv_reads = new_definition
 `tls_srv_reads P cfg (g:tls_ghost) <=>
    tls_g_fl g = [] /\ tls_in_wait P cfg g /\ ~tls_hrr_ccs_owed (tls_g_tr g)`;;

let tls_head_ok = new_definition
 `tls_head_ok P cfg (g:tls_ghost) <=>
    (tls_g_fl g = [] \/
     ?e. tls_g_fl g = [e] /\ ((?m. e = EvMsg F m) \/ e = EvCcs F)) /\
    (~(tls_hb (tls_g_tr g) (tls_g_ri g) = [])
     ==> tls_srv_reads P cfg g \/
         tls_srv_exit P cfg (tls_g_R g) (tls_g_S g))`;;

(* the incomplete tail of the empty trace and records is empty *)

let TLS_HB_NIL = prove
 (`tls_hb [] [] = []`,
  REWRITE_TAC[tls_hb; tls_ev_recv_msgs; tls_in_hs; ITLIST; LENGTH;
              SUB_LIST_CLAUSES; SUB_0]);;

let TLS_HEAD_OK_INIT = prove
 (`!P cfg ss inp. tls_head_ok P cfg (TlsGhost ss [] [] [] [] [] [] [] inp)`,
  REWRITE_TAC[tls_head_ok; tls_g_tr; tls_g_ri; tls_g_fl; TLS_HB_NIL]);;

(* the three ways of establishing tls_head_ok at a head: nothing is pending, *)
(* the server reads, or the state is in a class of exit                      *)

let TLS_HEAD_OK_NIL = prove
 (`!P cfg g.
     (tls_g_fl g = [] \/
      ?e. tls_g_fl g = [e] /\ ((?m. e = EvMsg F m) \/ e = EvCcs F)) /\
     tls_hb (tls_g_tr g) (tls_g_ri g) = []
     ==> tls_head_ok P cfg g`,
  REWRITE_TAC[tls_head_ok] THEN MESON_TAC[]);;

let TLS_HEAD_OK_READS = prove
 (`!P cfg g. tls_srv_reads P cfg g ==> tls_head_ok P cfg g`,
  REWRITE_TAC[tls_head_ok; tls_srv_reads] THEN MESON_TAC[]);;

let TLS_HEAD_OK_EXIT = prove
 (`!P cfg g.
     (tls_g_fl g = [] \/
      ?e. tls_g_fl g = [e] /\ ((?m. e = EvMsg F m) \/ e = EvCcs F)) /\
     tls_srv_exit P cfg (tls_g_R g) (tls_g_S g)
     ==> tls_head_ok P cfg g`,
  REWRITE_TAC[tls_head_ok] THEN MESON_TAC[]);;

(* a change of the world (more bytes for the client to send) leaves it      *)

let TLS_HEAD_OK_WORLD = prove
 (`!P cfg g g'.
     tls_world g g' ==> (tls_head_ok P cfg g' <=> tls_head_ok P cfg g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_world] THEN
  DISCH_THEN(X_CHOOSE_THEN `more:byte list` SUBST1_TAC) THEN
  REWRITE_TAC[tls_head_ok; tls_srv_reads; tls_in_wait; tls_g_ss; tls_g_tr;
              tls_g_fl; tls_g_ri; tls_g_R; tls_g_S]);;

(* ------------------------------------------------------------------------- *)
(* The messages of a stream of bytes, one at a time: the loop of             *)
(* s2n_handshake_message_process takes a message from the bytes u and goes   *)
(* on with the rest, so that the shape of the whole is the shape of the      *)
(* first message followed by the shape of the rest.                          *)
(* ------------------------------------------------------------------------- *)

(* the fuel of tls_hs_msgs does not matter once it covers the bytes *)

let TLS_HS_MSGS_FUEL = prove
 (`!n m (u:byte list).
     LENGTH u <= n /\ LENGTH u <= m ==> tls_hs_msgs n u = tls_hs_msgs m u`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `u:byte list = []` SUBST_ALL_TAC THENL
     [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THEN
    REWRITE_TAC[tls_hs_msgs; LENGTH; ARITH_RULE `0 < 4`];
    X_GEN_TAC `m:num` THEN GEN_TAC THEN
    STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THEN STRIP_TAC THENL
     [SUBGOAL_THEN `u:byte list = []` SUBST_ALL_TAC THENL
       [REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[tls_hs_msgs; LENGTH; ARITH_RULE `0 < 4`];
      ALL_TAC] THEN
    REWRITE_TAC[tls_hs_msgs] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    AP_TERM_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC]);;

let TLS_SUB_LIST_APPEND_RIGHT = prove
 (`!(l:A list) m n k.
     SUB_LIST(LENGTH l + n,k) (APPEND l m) = SUB_LIST(n,k) m`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

(* the clause of tls_hs_parse: nothing if the first message is incomplete,   *)
(* else the first message and the messages of the rest                       *)

let TLS_HS_PARSE_CLAUSE = prove
 (`!u:byte list.
     tls_hs_parse u =
       if LENGTH u < 4 then []
       else if LENGTH u < 4 + tls_num [EL 1 u; EL 2 u; EL 3 u] then []
       else CONS (SUB_LIST(0,4 + tls_num [EL 1 u; EL 2 u; EL 3 u]) u)
                 (tls_hs_parse
                   (SUB_LIST(4 + tls_num [EL 1 u; EL 2 u; EL 3 u],
                             LENGTH u - (4 + tls_num [EL 1 u; EL 2 u; EL 3 u]))
                            u))`,
  GEN_TAC THEN REWRITE_TAC[tls_hs_parse] THEN
  ASM_CASES_TAC `LENGTH(u:byte list) < 4` THENL
   [ASM_REWRITE_TAC[] THEN
    STRUCT_CASES_TAC(SPEC `LENGTH(u:byte list)` num_CASES) THEN
    ASM_REWRITE_TAC[tls_hs_msgs];
    ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(u:byte list) < 4 + tls_num [EL 1 u; EL 2 u; EL 3 u]`
  THENL
   [ASM_REWRITE_TAC[] THEN
    STRUCT_CASES_TAC(SPEC `LENGTH(u:byte list)` num_CASES) THEN
    ASM_REWRITE_TAC[tls_hs_msgs];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `tls_hs_msgs (LENGTH(u:byte list)) u = tls_hs_msgs (SUC(LENGTH u - 1)) u`
   SUBST1_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tls_hs_msgs] THEN ASM_REWRITE_TAC[] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC TLS_HS_MSGS_FUEL THEN
  REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC);;

(* an incomplete tail has no message *)

let TLS_HS_PARSE_INCOMPLETE = prove
 (`!u. tls_hs_incomplete u ==> tls_hs_parse u = []`,
  GEN_TAC THEN REWRITE_TAC[tls_hs_incomplete] THEN
  ONCE_REWRITE_TAC[TLS_HS_PARSE_CLAUSE] THEN DISCH_TAC THEN
  ASM_CASES_TAC `LENGTH(u:byte list) < 4` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `LENGTH(u:byte list) < 4 + tls_num [EL 1 u; EL 2 u; EL 3 u]`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

(* a complete message in front of other bytes is the first message of them *)

let TLS_HS_PARSE_APPEND_MSG = prove
 (`!m (u:byte list).
     4 <= LENGTH m /\ LENGTH m = 4 + tls_num [EL 1 m; EL 2 m; EL 3 m]
     ==> tls_hs_parse (APPEND m u) = CONS m (tls_hs_parse u)`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [TLS_HS_PARSE_CLAUSE] THEN
  SUBGOAL_THEN `!i. i < LENGTH(m:byte list)
                    ==> EL i (APPEND m (u:byte list)) = EL i m`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[EL_APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `EL 1 (APPEND m (u:byte list)) = EL 1 m /\
                EL 2 (APPEND m u) = EL 2 m /\ EL 3 (APPEND m u) = EL 3 m`
    (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LENGTH_APPEND] THEN
  SUBGOAL_THEN `~(LENGTH(m:byte list) + LENGTH(u:byte list) < 4)`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(LENGTH(m:byte list) + LENGTH(u:byte list) <
      4 + tls_num [EL 1 m; EL 2 m; EL 3 m])`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
                   lhand(concl th) = `LENGTH(m:byte list)`
                   then REWRITE_TAC[GSYM th] else NO_TAC) THEN
  SUBGOAL_THEN `SUB_LIST(0,LENGTH(m:byte list)) (APPEND m (u:byte list)) = m`
   SUBST1_TAC THENL
   [ASM_SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_LENGTH]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(a + b) - a = b`] THEN
  MP_TAC(ISPECL [`m:byte list`; `u:byte list`; `0`;
                 `LENGTH(u:byte list)`] TLS_SUB_LIST_APPEND_RIGHT) THEN
  REWRITE_TAC[ADD_CLAUSES; SUB_LIST_LENGTH] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* one message of the record is processed (the first of the bytes u), the   *)
(* rest of the bytes has shape g1 -> g': the whole has shape g -> g'         *)

let TLS_MP_SHAPE_COMPOSE = prove
 (`!g g1 g' m (u1:byte list).
     tls_mp_shape g1 u1 g' /\
     tls_g_fl g = [] /\ tls_g_fl g1 = [] /\ tls_g_ss g1 = tls_g_ss g /\
     tls_g_ri g1 = tls_g_ri g /\ tls_g_ro g1 = tls_g_ro g /\
     tls_g_R g1 = tls_g_R g /\ tls_g_rest g1 = tls_g_rest g /\
     tls_g_S g1 = tls_g_S g /\ tls_g_inp g1 = tls_g_inp g /\
     tls_g_tr g1 = APPEND (tls_g_tr g) [EvMsg T m] /\
     4 <= LENGTH m /\ LENGTH m = 4 + tls_num [EL 1 m; EL 2 m; EL 3 m]
     ==> tls_mp_shape g (APPEND m u1) g'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_mp_shape] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`m:byte list`; `u1:byte list`] TLS_HS_PARSE_APPEND_MSG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[MAP; APPEND; GSYM APPEND_ASSOC]);;

(* an empty or incomplete stream of bytes has the shape of no change of the *)
(* trace: nothing is added *)

let TLS_MP_SHAPE_INCOMPLETE = prove
 (`!g g' u.
     tls_hs_incomplete u /\
     tls_g_fl g = [] /\ tls_g_fl g' = [] /\ tls_g_ss g' = tls_g_ss g /\
     tls_g_ri g' = tls_g_ri g /\ tls_g_ro g' = tls_g_ro g /\
     tls_g_R g' = tls_g_R g /\ tls_g_rest g' = tls_g_rest g /\
     tls_g_S g' = tls_g_S g /\ tls_g_inp g' = tls_g_inp g /\
     tls_g_tr g' = tls_g_tr g
     ==> tls_mp_shape g u g'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_mp_shape] THEN STRIP_TAC THEN
  MP_TAC(SPEC `u:byte list` TLS_HS_PARSE_INCOMPLETE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[MAP; APPEND_NIL]);;

(* ------------------------------------------------------------------------- *)
(* THE PURE LEMMAS OF THE EXIT CLASSES AND THE ITERATIONS (the proofs of the *)
(* drivers use them by name). The handshake bytes that no message has used   *)
(* (tls_hb) of a trace extended by an event and of records extended by a     *)
(* record, the state of a trace, and the head invariant tls_head_ok through  *)
(* an iteration of the drivers: the bytes of the client beyond the messages  *)
(* of the trace are only there while the server reads or in a class of exit  *)
(* (X9 of tls13_server_machine.ml for the first message of a record followed *)
(* by more bytes; X7 is the same bytes seen from the later states, with the  *)
(* ClientHello in the trace).                                                *)
(* ------------------------------------------------------------------------- *)

let TLS_EV_RECV_MSGS_APPEND = prove
 (`!a c. tls_ev_recv_msgs (APPEND a c) =
         APPEND (tls_ev_recv_msgs a) (tls_ev_recv_msgs c)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ev_recv_msgs] THEN
  X_GEN_TAC `c:tls_ev list` THEN
  STRUCT_CASES_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[tls_ev_recv_msgs; APPEND] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[APPEND]);;

let TLS_IN_HS_APPEND = prove
 (`!ri t d p. tls_in_hs (APPEND ri [TlsRec t d p]) =
              APPEND (tls_in_hs ri) (if t = word 22 then d else [])`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_in_hs; APPEND_NIL] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_in_hs] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[APPEND_ASSOC]);;

let TLS_HB_APPEND_EVS = prove
 (`!tr c ri. tls_ev_recv_msgs c = []
             ==> tls_hb (APPEND tr c) ri = tls_hb tr ri`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[tls_hb; TLS_EV_RECV_MSGS_APPEND; APPEND_NIL]);;

let TLS_HB_APPEND_REC = prove
 (`!tr ri t d p. ~(t = word 22)
                 ==> tls_hb tr (APPEND ri [TlsRec t d p]) = tls_hb tr ri`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[tls_hb; TLS_IN_HS_APPEND; APPEND_NIL]);;

let TLS_MAP_SOME_INJ = prove
 (`!(l1:A list) l2. MAP SOME l1 = MAP SOME l2 ==> l1 = l2`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `l2:A list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11; option_INJ] THEN
  ASM_MESON_TAC[]);;

let TLS_SRV_TRACE_DET = prove
 (`!P cfg ss tr st1 st2.
     tls_srv_trace P cfg ss tr st1 /\ tls_srv_trace P cfg ss tr st2
     ==> st1 = st2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`rs:tls_server_record_event list`;
                 `rs':tls_server_record_event list`] TLS_MAP_SOME_INJ) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  ASM_MESON_TAC[TLS_SERVER_RUN_DETERMINISTIC]);;

let TLS_SRV_TRACE_CCS = prove
 (`!P cfg ss tr r st st1.
     tls_srv_trace P cfg ss tr st /\
     tls_srv_trace P cfg ss (APPEND tr [EvCcs r]) st1
     ==> st1 = st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MAP SOME (rs':tls_server_record_event list) =
                APPEND (MAP SOME rs) [tls_ev_event (EvCcs r)]` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if lhand(concl th) = `MAP tls_ev_event (APPEND tr [EvCcs r])`
      then MP_TAC(SYM th) else NO_TAC) THEN
    REWRITE_TAC[MAP_APPEND; MAP] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`SOME:tls_server_record_event->
                       (tls_server_record_event)option`;
                 `MAP SOME (rs:tls_server_record_event list)`;
                 `rs':tls_server_record_event list`;
                 `[tls_ev_event (EvCcs r)]`] TLS_MAP_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ra:tls_server_record_event list`
    (X_CHOOSE_THEN `rc:tls_server_record_event list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`ra:tls_server_record_event list`;
                 `rs:tls_server_record_event list`] TLS_MAP_SOME_INJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `rs' = APPEND (rs:tls_server_record_event list) rc`
    then SUBST_ALL_TAC th else NO_TAC) THEN
  SUBGOAL_THEN `tls_server_handshake_events (rc:tls_server_record_event list)
                = []` ASSUME_TAC THENL
   [DISJ_CASES_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC
      (SPEC `r:bool` BOOL_CASES_AX) THENL
     [SUBGOAL_THEN `rc = [RecvChangeCipherSpec]` SUBST_ALL_TAC THENL
       [MATCH_MP_TAC TLS_MAP_SOME_INJ THEN
        ASM_REWRITE_TAC[MAP; tls_ev_event];
        ALL_TAC];
      SUBGOAL_THEN `rc = [SendChangeCipherSpec]` SUBST_ALL_TAC THENL
       [MATCH_MP_TAC TLS_MAP_SOME_INJ THEN
        ASM_REWRITE_TAC[MAP; tls_ev_event];
        ALL_TAC]] THEN
    REWRITE_TAC[TLS_HEVS_CONS; tls_server_record_handshake;
                tls_server_handshake_events; MAP; ITLIST; APPEND];
    ALL_TAC] THEN
  UNDISCH_TAC `tls_server_run S_START (tls_server_handshake_events
                (APPEND (rs:tls_server_record_event list) rc)) st1` THEN
  ASM_REWRITE_TAC[TLS_HEVS_APPEND; APPEND_NIL] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`tls_server_handshake_events (rs:tls_server_record_event
                  list)`; `S_START`; `st1:tls_server_state`;
                `st:tls_server_state`] TLS_SERVER_RUN_DETERMINISTIC) THEN
  ASM_REWRITE_TAC[]);;

let TLS_HB_OF_SPLIT = prove
 (`!tr ri hb.
     tls_in_hs ri = APPEND (ITLIST APPEND (tls_ev_recv_msgs tr) []) hb
     ==> tls_hb tr ri = hb`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tls_hb] THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; ARITH_RULE `(a + b) - a = b`] THEN
  MP_TAC(ISPECL [`ITLIST APPEND (tls_ev_recv_msgs tr) []:byte list`;
                 `hb:byte list`; `0`; `LENGTH(hb:byte list)`]
                TLS_SUB_LIST_APPEND_RIGHT) THEN
  REWRITE_TAC[ADD_CLAUSES; SUB_LIST_LENGTH] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let TLS_ITLIST_APPEND_SNOC = prove
 (`!l (m:byte list).
     ITLIST APPEND (APPEND l [m]) [] = APPEND (ITLIST APPEND l []) m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ITLIST_APPEND; ITLIST; APPEND_NIL] THEN
  MATCH_ACCEPT_TAC TLS_ITLIST_APPEND_SHIFT);;

let TLS_HB_OF_VIEW = prove
 (`!P cfg g.
     tls_inv_abs P cfg g /\ tls_g_fl g = []
     ==> tls_hs_incomplete (tls_hb (tls_g_tr g) (tls_g_ri g)) /\
         tls_in_hs (tls_g_ri g) =
           APPEND (ITLIST APPEND (tls_ev_recv_msgs (tls_g_tr g)) [])
                  (tls_hb (tls_g_tr g) (tls_g_ri g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `tls_in_hs (tls_g_ri g) =
               APPEND (ITLIST APPEND (tls_ev_recv_msgs
                         (APPEND (tls_g_tr g) (tls_g_fl g))) [])
                      (APPEND [] hb)` THEN
  ASM_REWRITE_TAC[APPEND_NIL; APPEND] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`tls_g_tr g`; `tls_g_ri g`; `hb:byte list`]
               TLS_HB_OF_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* THE LOOP OF s2n_handshake_message_process. From the ghost state gm at its *)
(* entry (the record is in the records read, the unprocessed bytes are hb ++ *)
(* d, the server waits with everything sent) the shape of its messages       *)
(* (tls_mp_shape) has the head invariant at the exit: nothing is left over,  *)
(* or the server still reads (no message completed), or the first message is *)
(* followed by more bytes of the same record, which is the class X9          *)
(* (TLS_X9_OF_MID).                                                          *)
(*                                                                           *)
(* Where the hypotheses come from, for the proof of s2n_handshake_read_io,   *)
(* which applies this lemma after the call of message_process returns 0: gm  *)
(* is the ghost state at the entry of message_process, g1 the one that       *)
(* tls_mp_shape (s2n_drv_mp_post) gives. tls_srv_reads P cfg gm and tls_g_S  *)
(* gm = tls_g_wire P gm are NOT in s2n_drv_inv_mid (the invariant at the     *)
(* entry of message_process, whose statement does not repeat them): rio      *)
(* supplies them from its own precondition (tls_in_wait, tls_g_S g =         *)
(* tls_g_wire P g, fl empty from s2n_drv_head) and from the position of the  *)
(* loop (the peer writes: s2n_drv_peer_writes, nothing owed). The record     *)
(* last in tls_g_ri gm, hb incomplete and the view tls_view_mid of the       *)
(* unprocessed bytes hb ++ d are in s2n_drv_inv_mid.                         *)
(* ------------------------------------------------------------------------- *)

let TLS_MP_HEAD_OK = prove
 (`!P cfg gm g1 hb ri' d p.
     tls_srv_reads P cfg gm /\ tls_g_S gm = tls_g_wire P gm /\
     tls_g_ri gm = APPEND ri' [TlsRec (word 22) d p] /\
     tls_hs_incomplete hb /\
     (?st. tls_view_mid P cfg (tls_g_ss gm) (tls_g_tr gm) (tls_g_ri gm)
             (tls_g_ro gm) (tls_g_R gm) (tls_g_rest gm) (tls_g_S gm)
             (APPEND hb d) st F) /\
     tls_mp_shape gm (APPEND hb d) g1
     ==> tls_head_ok P cfg g1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_mp_shape gm (APPEND hb d) g1` THEN
  REWRITE_TAC[tls_mp_shape] THEN STRIP_TAC THEN
  REWRITE_TAC[tls_head_ok] THEN
  CONJ_TAC THENL [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `tls_hs_parse (APPEND hb d:byte list) = []` THENL
   [DISJ1_TAC THEN UNDISCH_TAC `tls_srv_reads P cfg gm` THEN
    REWRITE_TAC[tls_srv_reads; tls_in_wait] THEN
    ASM_REWRITE_TAC[MAP; APPEND_NIL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~tls_hs_incomplete (APPEND hb d:byte list)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(SPEC `APPEND hb d:byte list` TLS_HS_PARSE_INCOMPLETE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `APPEND hb d:byte list` TLS_HS_SPLIT) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:byte list`
    (X_CHOOSE_THEN `junk:byte list` STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `junk:byte list = []` THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `junk:byte list = []` then SUBST_ALL_TAC th
      else NO_TAC) THEN
    SUBGOAL_THEN `tls_hs_parse (APPEND hb d:byte list) = [m]` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if concl th = `APPEND hb d = APPEND m ([]:byte list)`
        then REWRITE_TAC[th; APPEND_NIL] else NO_TAC) THEN
      MP_TAC(SPECL [`m:byte list`; `[]:byte list`]
                   TLS_HS_PARSE_APPEND_MSG) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `tls_hs_complete m` THEN REWRITE_TAC[tls_hs_complete];
        ALL_TAC] THEN
      REWRITE_TAC[APPEND_NIL] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN `tls_hs_parse ([]:byte list) = []` SUBST1_TAC THENL
       [MATCH_MP_TAC TLS_HS_PARSE_INCOMPLETE THEN
        REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
        REFL_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `tls_hb (tls_g_tr g1) (tls_g_ri g1) = []` MP_TAC THENL
     [MATCH_MP_TAC TLS_HB_OF_SPLIT THEN
      UNDISCH_TAC `tls_view_mid P cfg (tls_g_ss gm) (tls_g_tr gm)
        (tls_g_ri gm) (tls_g_ro gm) (tls_g_R gm) (tls_g_rest gm)
        (tls_g_S gm) (APPEND hb d) st F` THEN
      REWRITE_TAC[tls_view_mid] THEN STRIP_TAC THEN
      REWRITE_TAC[ASSUME `tls_g_ri g1 = tls_g_ri gm`;
        ASSUME `tls_g_tr g1 =
          APPEND (tls_g_tr gm)
            (MAP (EvMsg true) (tls_hs_parse (APPEND hb d)))`;
        ASSUME `tls_hs_parse (APPEND hb d:byte list) = [m]`;
        ASSUME `tls_in_hs (tls_g_ri gm) =
          APPEND (ITLIST APPEND (tls_ev_recv_msgs (tls_g_tr gm)) [])
                 (APPEND hb d)`;
        ASSUME `APPEND hb d = APPEND m ([]:byte list)`;
        TLS_EV_RECV_MSGS_APPEND; MAP; tls_ev_recv_msgs; COND_CLAUSES;
        TLS_ITLIST_APPEND_SNOC; APPEND_NIL];
      ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `~(tls_hb (tls_g_tr g1) (tls_g_ri g1) = [])`
      then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISJ2_TAC THEN
  REWRITE_TAC[ASSUME `tls_g_R g1 = tls_g_R gm`;
              ASSUME `tls_g_S g1 = tls_g_S gm`] THEN
  SUBGOAL_THEN `tls_srv_waits st` ASSUME_TAC THENL
   [MP_TAC(ASSUME `tls_srv_reads P cfg gm`) THEN
    REWRITE_TAC[tls_srv_reads; tls_in_wait] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
      (CONJUNCTS_THEN2 (X_CHOOSE_THEN `st0:tls_server_state`
         STRIP_ASSUME_TAC) (K ALL_TAC))) THEN
    MP_TAC(ASSUME `tls_view_mid P cfg (tls_g_ss gm) (tls_g_tr gm)
      (tls_g_ri gm) (tls_g_ro gm) (tls_g_R gm) (tls_g_rest gm)
      (tls_g_S gm) (APPEND hb d) st F`) THEN
    REWRITE_TAC[tls_view_mid] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss gm`;
                  `tls_g_tr gm`; `st:tls_server_state`;
                  `st0:tls_server_state`] TLS_SRV_TRACE_DET) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss gm`; `tls_g_tr gm`;
                `ri':tls_rec list`; `d:byte list`; `p:bool`; `tls_g_ro gm`;
                `tls_g_R gm`; `tls_g_rest gm`; `tls_g_S gm`; `hb:byte list`;
                `st:tls_server_state`; `m:byte list`; `junk:byte list`]
               TLS_X9_OF_MID) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ASSUME `tls_view_mid P cfg (tls_g_ss gm) (tls_g_tr gm)
        (tls_g_ri gm) (tls_g_ro gm) (tls_g_R gm) (tls_g_rest gm)
        (tls_g_S gm) (APPEND hb d) st F`) THEN
      REWRITE_TAC[ASSUME `tls_g_ri gm = APPEND ri' [TlsRec (word 22) d p]`];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(ASSUME `tls_g_S gm = tls_g_wire P gm`) THEN
      REWRITE_TAC[tls_g_wire; ASSUME `tls_g_fl gm = []`; APPEND_NIL];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE ITERATIONS. tls_rd_shape from the shape of the messages of the record *)
(* (TLS_RD_OF_MP); tls_head_ok through a read iteration                      *)
(* (TLS_RD_SHAPE_HEAD_OK: a handshake record, for which the view before its  *)
(* messages is given, a change_cipher_spec record, or another record: the    *)
(* trace changes by the messages, by the event of the change_cipher_spec     *)
(* record, or not at all) and through a write iteration                      *)
(* (TLS_WR_SHAPE_HEAD_OK: the bytes read are the same, the exit predicate is *)
(* monotone in the bytes sent).                                              *)
(*                                                                           *)
(* Where the hypotheses come from (the proof of s2n_handshake_read_io):      *)
(* TLS_RD_OF_MP: tls_mp_shape from s2n_drv_mp_post of message_process; the   *)
(* equations between gm and g are how rio builds gm (g with the record       *)
(* appended to the records read and its bytes consumed), hb = tls_hb of the  *)
(* trace and records of g. TLS_RD_SHAPE_HEAD_OK: tls_srv_reads g and S =     *)
(* wire as for TLS_MP_HEAD_OK, tls_inv_abs g1 from the invariant at the new  *)
(* head, the tls_view_mid of the record read from s2n_drv_inv_mid at the     *)
(* entry of message_process. TLS_WR_SHAPE_HEAD_OK (the proof of the write    *)
(* iteration): tls_head_ok g and ~tls_srv_reads g from the head invariant    *)
(* and the position (this side writes), tls_adv and tls_wr_shape from the    *)
(* postcondition of the write iteration.                                     *)
(* ------------------------------------------------------------------------- *)

let TLS_RD_OF_MP = prove
 (`!g gm g1 hb d p.
     tls_mp_shape gm (APPEND hb d) g1 /\
     tls_g_fl g = [] /\ tls_g_ss gm = tls_g_ss g /\
     tls_g_tr gm = tls_g_tr g /\
     tls_g_ri gm = APPEND (tls_g_ri g) [TlsRec (word 22) d p] /\
     tls_g_ro gm = tls_g_ro g /\ tls_g_S gm = tls_g_S g /\
     LENGTH (tls_g_inp gm) < LENGTH (tls_g_inp g) /\
     hb = tls_hb (tls_g_tr g) (tls_g_ri g)
     ==> tls_rd_shape g g1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_mp_shape; tls_rd_shape] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `TlsRec (word 22) d p` THEN
  ASM_REWRITE_TAC[tls_rec_evs]);;

let TLS_WR_SHAPE_FIELDS = prove
 (`!P g g1.
     tls_wr_shape P g g1
     ==> tls_g_fl g1 = [] /\ tls_g_ri g1 = tls_g_ri g /\
         tls_g_R g1 = tls_g_R g /\
         (?c. tls_g_tr g1 = APPEND (tls_g_tr g) c /\
              tls_ev_recv_msgs c = [])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_wr_shape] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `[e:tls_ev]` THEN
  ASM_REWRITE_TAC[tls_ev_recv_msgs]);;

let TLS_WR_SHAPE_HEAD_OK = prove
 (`!P cfg g g1.
     tls_head_ok P cfg g /\ ~tls_srv_reads P cfg g /\
     tls_adv g g1 /\ tls_wr_shape P g g1
     ==> tls_head_ok P cfg g1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_WR_SHAPE_FIELDS) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `c:tls_ev list`
       STRIP_ASSUME_TAC)))) THEN
  REWRITE_TAC[tls_head_ok] THEN
  CONJ_TAC THENL [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `tls_hb (tls_g_tr g1) (tls_g_ri g1) =
                tls_hb (tls_g_tr g) (tls_g_ri g)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TLS_HB_APPEND_EVS THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISJ2_TAC THEN
  UNDISCH_TAC `tls_head_ok P cfg g` THEN REWRITE_TAC[tls_head_ok] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `~(tls_hb (tls_g_tr g1) (tls_g_ri g1) = [])` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC TLS_SRV_EXIT_MONO_PREFIX THEN
  MAP_EVERY EXISTS_TAC [`tls_g_R g`; `tls_g_S g`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `[]:byte list` THEN
    REWRITE_TAC[APPEND_NIL];
    UNDISCH_TAC `tls_adv g g1` THEN REWRITE_TAC[tls_adv] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let TLS_W20_NE_W22 = prove
 (`~(word 20:byte = word 22)`, CONV_TAC WORD_REDUCE_CONV);;

let TLS_SRV_READS_EQ = prove
 (`!P cfg g g1.
     tls_g_fl g1 = tls_g_fl g /\ tls_g_ss g1 = tls_g_ss g /\
     tls_g_tr g1 = tls_g_tr g
     ==> (tls_srv_reads P cfg g1 <=> tls_srv_reads P cfg g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_srv_reads; tls_in_wait] THEN ASM_REWRITE_TAC[]);;

let TLS_RD_SHAPE_HEAD_OK_NOEV = prove
 (`!P cfg g g1 t d p.
     tls_srv_reads P cfg g /\ tls_g_fl g = [] /\
     tls_g_fl g1 = [] /\ tls_g_ss g1 = tls_g_ss g /\
     tls_g_ri g1 = APPEND (tls_g_ri g) [TlsRec t d p] /\
     tls_g_tr g1 = tls_g_tr g /\ ~(t = word 22)
     ==> tls_head_ok P cfg g1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_head_ok] THEN
  CONJ_TAC THENL [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN DISJ1_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `g1:tls_ghost`]
               TLS_SRV_READS_EQ) THEN
  ASM_REWRITE_TAC[]);;

let TLS_RD_SHAPE_HEAD_OK_CCS = prove
 (`!P cfg g g1 d p.
     tls_srv_reads P cfg g /\ tls_inv_abs P cfg g1 /\
     tls_g_fl g1 = [] /\ tls_g_ss g1 = tls_g_ss g /\
     tls_g_ri g1 = APPEND (tls_g_ri g) [TlsRec (word 20) d p] /\
     tls_g_tr g1 = APPEND (tls_g_tr g) [EvCcs T]
     ==> tls_head_ok P cfg g1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_head_ok] THEN
  CONJ_TAC THENL [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN DISJ1_TAC THEN
  MP_TAC(ASSUME `tls_srv_reads P cfg g`) THEN
  REWRITE_TAC[tls_srv_reads; tls_in_wait] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `st0:tls_server_state` STRIP_ASSUME_TAC) ASSUME_TAC)) THEN
  MP_TAC(ASSUME `tls_inv_abs P cfg g1`) THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `st1:tls_server_state`
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `R0:byte list`
      (X_CHOOSE_THEN `hb1:byte list` STRIP_ASSUME_TAC)) (K ALL_TAC))) THEN
  SUBGOAL_THEN `tls_srv_trace P cfg (tls_g_ss g)
      (APPEND (tls_g_tr g) [EvCcs T]) st1` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_srv_trace P cfg (tls_g_ss g1)
      (APPEND (tls_g_tr g1) (tls_g_fl g1)) st1` THEN
    ASM_REWRITE_TAC[APPEND_NIL];
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g`; `tls_g_tr g`;
                `T`; `st0:tls_server_state`; `st1:tls_server_state`]
               TLS_SRV_TRACE_CCS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `st0:tls_server_state` THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `~tls_hrr_ccs_owed (tls_g_tr g)` THEN
    REWRITE_TAC[tls_hrr_ccs_owed; TLS_EV_MSGS_APPEND; tls_ev_msgs;
                APPEND_NIL; MEM_APPEND; MEM; injectivity "tls_ev"] THEN
    CONV_TAC TAUT]);;

let TLS_RD_SHAPE_HEAD_OK = prove
 (`!P cfg g g1.
     tls_inv_abs P cfg g /\ tls_srv_reads P cfg g /\
     tls_g_S g = tls_g_wire P g /\
     tls_rd_shape g g1 /\ tls_inv_abs P cfg g1 /\
     (!d p. tls_g_ri g1 = APPEND (tls_g_ri g) [TlsRec (word 22) d p]
            ==> ?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g)
                       (tls_g_ri g1) (tls_g_ro g) (tls_g_R g1)
                       (tls_g_rest g1) (tls_g_S g)
                       (APPEND (tls_hb (tls_g_tr g) (tls_g_ri g)) d) st F)
     ==> tls_head_ok P cfg g1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_rd_shape g g1` THEN REWRITE_TAC[tls_rd_shape] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `rc:tls_rec` (cases "tls_rec")) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `d:byte list`
    (X_CHOOSE_THEN `p:bool` SUBST_ALL_TAC))) THEN
  ASM_CASES_TAC `t = word 22:byte` THENL
   [FIRST_X_ASSUM(fun th -> if concl th = `t = word 22:byte`
                            then SUBST_ALL_TAC th else NO_TAC) THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
                 TLS_HB_OF_VIEW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`d:byte list`; `p:bool`]
      (ASSUME `!d p. tls_g_ri g1 = APPEND (tls_g_ri g) [TlsRec (word 22) d p]
              ==> ?st. tls_view_mid P cfg (tls_g_ss g) (tls_g_tr g)
                         (tls_g_ri g1) (tls_g_ro g) (tls_g_R g1)
                         (tls_g_rest g1) (tls_g_S g)
                         (APPEND (tls_hb (tls_g_tr g) (tls_g_ri g)) d)
                         st F`)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` ASSUME_TAC) THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`;
       `TlsGhost (tls_g_ss g) (tls_g_tr g) [] (tls_g_ri g1) (tls_g_ro g)
          (tls_g_R g1) (tls_g_rest g1) (tls_g_S g) (tls_g_inp g1)`;
       `g1:tls_ghost`; `tls_hb (tls_g_tr g) (tls_g_ri g)`; `tls_g_ri g`;
       `d:byte list`; `p:bool`] TLS_MP_HEAD_OK) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
          `TlsGhost (tls_g_ss g) (tls_g_tr g) [] (tls_g_ri g1) (tls_g_ro g)
            (tls_g_R g1) (tls_g_rest g1) (tls_g_S g) (tls_g_inp g1)`]
          TLS_SRV_READS_EQ) THEN
        REWRITE_TAC[tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro;
                    tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
        ASM_REWRITE_TAC[];
        UNDISCH_TAC `tls_g_S g = tls_g_wire P g` THEN
        REWRITE_TAC[tls_g_wire; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri;
                    tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
        ASM_REWRITE_TAC[APPEND_NIL];
        REWRITE_TAC[tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro;
                    tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC;
        EXISTS_TAC `st:tls_server_state` THEN
        REWRITE_TAC[tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro;
                    tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
        FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[tls_mp_shape; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri;
                    tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
        ASM_REWRITE_TAC[tls_rec_evs]];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `t = word 20:byte` THENL
   [FIRST_X_ASSUM(fun th -> if concl th = `t = word 20:byte`
                            then SUBST_ALL_TAC th else NO_TAC) THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                  `g1:tls_ghost`; `d:byte list`; `p:bool`]
                 TLS_RD_SHAPE_HEAD_OK_CCS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `tls_g_tr g1 = APPEND (tls_g_tr g)
        (tls_rec_evs (tls_hb (tls_g_tr g) (tls_g_ri g))
           (TlsRec (word 20) d p))` THEN
      REWRITE_TAC[tls_rec_evs; TLS_W20_NE_W22];
      DISCH_THEN ACCEPT_TAC];
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                  `g1:tls_ghost`; `t:byte`; `d:byte list`; `p:bool`]
                 TLS_RD_SHAPE_HEAD_OK_NOEV) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `tls_g_tr g1 = APPEND (tls_g_tr g)
        (tls_rec_evs (tls_hb (tls_g_tr g) (tls_g_ri g))
           (TlsRec t d p))` THEN
      ASM_REWRITE_TAC[tls_rec_evs; APPEND_NIL];
      DISCH_THEN ACCEPT_TAC]]);;
