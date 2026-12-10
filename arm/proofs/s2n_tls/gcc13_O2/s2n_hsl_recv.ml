(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The messages received by the server, for the lifts of the handlers of     *)
(* the receive side (s2n_tls13_client_finished_recv) to the contracts of     *)
(* s2n_hsl_defs.ml: the invariant with a message pending (split into the     *)
(* parts of the send side), the abstract machine when the pending message is *)
(* in flight (the view of the trace with the received message appended, the  *)
(* events after the ServerHello, the legality of the client's Finished with  *)
(* the relaxation of its length), the parts of the internal invariant for a  *)
(* message received in flight, the client's finished key, and the footprint  *)
(* of the handler s2n_tls13_client_finished_recv (the parameter foot of the  *)
(* contract s2n_hs_recv_contract_rep).                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finsend.ml";;

(* ------------------------------------------------------------------------- *)
(* The invariant with a message pending, in the parts that the lifts use.    *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_PEND_SPLIT = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (m:byte list)
    (s:armstate).
     s2n_srv_inv_pend_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
       kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g m s <=>
     tls_g_fl g = [] /\ tls_rec_incomplete (tls_g_rest g) /\
     (?st. tls_srv_view P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
             (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g) m st F) /\
     s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     s2n_int_stuffer (word_add conn (word s2n_connection__handshake__io))
                     live h s /\
     s2n_int_hio conn live h (tls_ev_msgs (tls_g_tr g)) s`,
  REWRITE_TAC[s2n_srv_inv_pend_in; s2n_hsl_rest; S2N_HSL_INT_CORE_SPLIT] THEN
  CONV_TAC TAUT);;


(* ------------------------------------------------------------------------- *)
(* The view of a trace to which a received message is appended: the events   *)
(* of the trace, the received messages and the items of the records written. *)
(* ------------------------------------------------------------------------- *)

let TLS_EV_RECV_MSGS_APPEND_RECV = prove
 (`!tr m. tls_ev_recv_msgs (APPEND tr [EvMsg T m]) =
          APPEND (tls_ev_recv_msgs tr) [m]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ev_recv_msgs] THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[APPEND; tls_ev_recv_msgs] THEN COND_CASES_TAC THEN
  REWRITE_TAC[APPEND]);;

let TLS_EV_CCS_OFF_APPEND_RECV = prove
 (`!tr n m. tls_ev_ccs_off n (APPEND tr [EvMsg T m]) = tls_ev_ccs_off n tr`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ev_ccs_off] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[APPEND; tls_ev_ccs_off]);;

let TLS_ITEMS_APPEND_RECV = prove
 (`!tr b d m. tls_items b d (APPEND tr [EvMsg T m]) = tls_items b d tr`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_items] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[APPEND; tls_items; APPEND_NIL; tls_flush]);;


(* a record of the records written that are as the items demand, with a      *)
(* message in flight allowed to be partly written, if it is not              *)

let TLS_ITEM_CASES = prove
 (`!i. i = ItCcs \/ ?b d. i = ItRun b d`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `i:tls_item` (cases "tls_item")) THEN
  MESON_TAC[]);;

let TLS_REC_CASES = prove
 (`!r. ?t x p. r = TlsRec t x p`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `r:tls_rec` (cases "tls_rec")) THEN
  MESON_TAC[]);;

let TLS_RO_OK_PART_MONO = prove
 (`!ro L. tls_ro_ok F L ro ==> tls_ro_ok T L ro`,
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN
    LIST_CASES_NAMED_TAC `L:tls_item list` `i:tls_item`
                         `its:tls_item list` THENL
     [REWRITE_TAC[tls_ro_ok]; ALL_TAC] THEN
    DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `d:byte list` SUBST1_TAC))
      (SPEC `i:tls_item` TLS_ITEM_CASES) THEN
    REWRITE_TAC[tls_ro_ok];
    GEN_TAC THEN
    LIST_CASES_NAMED_TAC `L:tls_item list` `i:tls_item`
                         `its:tls_item list` THENL
     [REWRITE_TAC[tls_ro_ok]; ALL_TAC] THEN
    X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `x:byte list`
      (X_CHOOSE_THEN `p:bool` SUBST1_TAC))
      (SPEC `h:tls_rec` TLS_REC_CASES) THEN
    DISJ_CASES_THEN2 SUBST1_TAC
      (X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `d:byte list` SUBST1_TAC))
      (SPEC `i:tls_item` TLS_ITEM_CASES) THEN
    REWRITE_TAC[tls_ro_ok] THENL
     [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d':byte list` ASSUME_TAC)
        (ISPEC `tls_strip x d` (cases "option")) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        has_const_named "tls_opt_all" (concl th))) THEN
      ASM_REWRITE_TAC[tls_opt_all] THEN
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
        `if d':byte list = [] then its else CONS (ItRun b d') its`) THEN
      ASM_REWRITE_TAC[]]]);;


(* the view with the pending message m becomes the view with m in flight     *)

let TLS_ITLIST_APPEND_SNOC = prove
 (`!(xs:(byte list)list) (m:byte list).
     ITLIST APPEND (APPEND xs [m]) [] = APPEND (ITLIST APPEND xs []) m`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; ITLIST; APPEND_NIL; APPEND_ASSOC]);;

let TLS_VIEW_RECV_FLIGHT = prove
 (`!P cfg ss tr ri ro R rest S st m r.
     tls_srv_view P cfg ss tr ri ro R rest S m st F /\
     tls_srv_next_event tr r /\ tls_ev_event (EvMsg T m) = SOME r /\
     tls_nonhello_msg m /\ tls_prefix_len (tls_ev_msgs tr) /\
     tls_srv_ok P cfg ss (tls_ev_msgs tr) T m
     ==> ?st'. tls_srv_view P cfg ss (APPEND tr [EvMsg T m]) ri ro R rest S []
                 st' T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `R0:byte list`
     (X_CHOOSE_THEN `hb:byte list` STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `EvMsg T m` o
                REWRITE_RULE[tls_srv_next_event]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `st':tls_server_state`) THEN
  EXISTS_TAC `st':tls_server_state` THEN
  MAP_EVERY EXISTS_TAC [`R0:byte list`; `hb:byte list`] THEN
  SUBGOAL_THEN `tls_sh_prefix (APPEND (tls_ev_msgs tr) [m]) =
                tls_sh_prefix (tls_ev_msgs tr)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC TLS_SH_PREFIX_APPEND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[TLS_EV_MSGS_APPEND_MSG; TLS_MS_SUITE_APPEND;
               TLS_SENT_SH_APPEND; TLS_EV_RECV_MSGS_APPEND_RECV;
               TLS_EV_CCS_OFF_APPEND_RECV; TLS_ITEMS_APPEND_RECV;
               TLS_ITLIST_APPEND_SNOC; tls_srv_wire; APPEND_NIL] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TLS_SRV_TRACE_ORDER; TLS_SRV_LEGAL_APPEND_MSG; APPEND] THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th ->
          has_const_named "tls_srv_trace" (concl th))) THEN
        REWRITE_TAC[TLS_SRV_TRACE_ORDER] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[APPEND; APPEND_NIL; APPEND_ASSOC];
    MATCH_MP_TAC TLS_RO_OK_PART_MONO THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      has_const_named "tls_is_prefix" (concl th))) THEN
    REWRITE_TAC[tls_srv_wire]]);;


(* the abstract invariant when the pending message is received               *)

let TLS_INV_ABS_RECV_FLIGHT = prove
 (`!P cfg ss tr ri ro R rest S inp m r.
     (?st. tls_srv_view P cfg ss tr ri ro R rest S m st F) /\
     tls_rec_incomplete rest /\
     tls_srv_next_event tr r /\ tls_ev_event (EvMsg T m) = SOME r /\
     tls_nonhello_msg m /\ tls_prefix_len (tls_ev_msgs tr) /\
     tls_srv_ok P cfg ss (tls_ev_msgs tr) T m
     ==> tls_inv_abs P cfg (TlsGhost ss tr [EvMsg T m] ri ro R rest S inp)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              NOT_CONS_NIL] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                `R:byte list`; `rest:byte list`; `S:byte list`;
                `st:tls_server_state`; `m:byte list`;
                `r:tls_server_record_event`]
               TLS_VIEW_RECV_FLIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM] THEN MESON_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* After the ServerHello the machine never has a hello again, and its run to *)
(* a state after the ServerHello (a flight of the server, or waiting for the *)
(* client) is that of the ServerHello preceded by the first flight; so the   *)
(* trace before the client's Finished has the ServerHello, which is not a    *)
(* HelloRetryRequest, as its last hello.                                     *)
(* ------------------------------------------------------------------------- *)

let tls_post_sh_state = new_definition
 `tls_post_sh_state (s:tls_server_state) <=>
    ~(s = S_START) /\ ~(s = S_RECVD_CH)`;;

let TLS_STEP_AFTER_SH_STATE = prove
 (`!s e s1. tls_post_sh_state s /\ tls_server_step s e s1
            ==> tls_post_sh_state s1 /\ tls_nonhello_events [e]`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[tls_post_sh_state; TLS_SERVER_STEP_FROM;
              TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE;
              tls_nonhello_events; ALL; TLS_SERVER_EVENT_DISTINCT;
              tls_server_finished; tls_server_flight2] THEN
  DISCH_THEN(REPEAT_TCL STRIP_THM_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE;
              TLS_SERVER_EVENT_DISTINCT] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE;
              TLS_SERVER_EVENT_DISTINCT]);;

let TLS_RUN_POST_SH_NONHELLO = prove
 (`!es s s'. tls_server_run s es s' /\ tls_post_sh_state s
             ==> tls_nonhello_events es`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_nonhello_events; ALL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[TLS_SERVER_RUN_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s1:tls_server_state` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  MP_TAC(SPECL [`s:tls_server_state`; `h:tls_server_event`;
                `s1:tls_server_state`] TLS_STEP_AFTER_SH_STATE) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s1:tls_server_state`;
                                `s':tls_server_state`]) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `tls_nonhello_events [h]` THEN
  REWRITE_TAC[tls_nonhello_events; ALL] THEN MESON_TAC[]);;

let TLS_RUN_START_POST_AUX = prove
 (`!es. (!s'. tls_server_run S_START es s' /\ tls_post_sh_state s'
              ==> tls_run_shape1 es) /\
        (!s'. tls_server_run S_RECVD_CH es s' /\ tls_post_sh_state s'
              ==> tls_run_shape2 es)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[TLS_SERVER_RUN_CLAUSES] THEN CONJ_TAC THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      has_const_named "tls_post_sh_state" (concl th))) THEN
    ASM_REWRITE_TAC[tls_post_sh_state];
    CONJ_TAC THEN X_GEN_TAC `s':tls_server_state` THEN
    REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM] THEN
    STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s':tls_server_state` o CONJUNCT2) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[tls_run_shape1; tls_run_shape2] THEN STRIP_TAC THENL
       [MAP_EVERY EXISTS_TAC [`0`; `hs2:tls_server_event list`] THEN
        ASM_REWRITE_TAC[TLS_SERVER_RETRIES; APPEND];
        MAP_EVERY EXISTS_TAC [`SUC n`; `hs2:tls_server_event list`] THEN
        ASM_REWRITE_TAC[TLS_SERVER_RETRIES; APPEND]];
      FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s':tls_server_state` o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      REWRITE_TAC[tls_run_shape2] THEN DISJ2_TAC THEN
      EXISTS_TAC `t:tls_server_event list` THEN ASM_REWRITE_TAC[CONS_11];
      FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REWRITE_TAC[tls_run_shape2] THEN DISJ1_TAC THEN
      EXISTS_TAC `t:tls_server_event list` THEN REWRITE_TAC[CONS_11] THEN
      MATCH_MP_TAC(SPECL [`t:tls_server_event list`; `S_SENT_SH`;
                          `s':tls_server_state`] TLS_RUN_POST_SH_NONHELLO) THEN
      ASM_REWRITE_TAC[tls_post_sh_state; TLS_SERVER_STATE_DISTINCT]]]);;

let TLS_RUN_START_POST = prove
 (`!es s'. tls_server_run S_START es s' /\ tls_post_sh_state s'
           ==> ?n hs2. es = APPEND (tls_server_retries n)
                         (CONS RecvClientHello (CONS SendServerHello hs2)) /\
                       tls_nonhello_events hs2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(CONJUNCT1(SPEC `es:tls_server_event list`
                        TLS_RUN_START_POST_AUX)) THEN
  DISCH_THEN(MP_TAC o SPEC `s':tls_server_state`) THEN
  ASM_REWRITE_TAC[tls_run_shape1]);;

let TLS_STEP_RECVFIN_FROM = prove
 (`!s s'. tls_server_step s RecvFinished s' ==> s = S_WAIT_FINISHED`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM; TLS_SERVER_STATE_DISTINCT;
              TLS_SERVER_STATE_INJECTIVE; TLS_SERVER_EVENT_DISTINCT] THEN
  DISCH_THEN(REPEAT_TCL STRIP_THM_THEN MP_TAC) THEN
  REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]);;

let TLS_NEXT_RECVFIN_A = prove
 (`!tr e0.
     tls_srv_next_event tr (HandshakeEvent RecvFinished) /\
     tls_ev_event e0 = SOME (HandshakeEvent RecvFinished)
     ==> ?rs1 n hs2. MAP tls_ev_event tr = MAP SOME rs1 /\
           tls_server_handshake_events rs1 =
             APPEND (tls_server_retries n)
                    (CONS RecvClientHello (CONS SendServerHello hs2)) /\
           tls_nonhello_events hs2`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e0:tls_ev` o
                REWRITE_RULE[tls_srv_next_event]) THEN
  ASM_REWRITE_TAC[tls_srv_order] THEN
  DISCH_THEN(X_CHOOSE_THEN `st':tls_server_state`
    (X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && has_const_named "MAP" (lhs(concl th)) &&
    has_const_named "APPEND" (lhs(concl th)))) THEN
  REWRITE_TAC[MAP_APPEND; MAP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr:tls_ev list`; `e0:tls_ev`;
                 `rs:tls_server_record_event list`;
                 `HandshakeEvent RecvFinished`] TLS_MAP_SNOC) THEN
  REWRITE_TAC[MAP_APPEND; MAP] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `rs:tls_server_record_event list`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    has_const_named "tls_server_run" (concl th))) THEN
  REWRITE_TAC[TLS_HEVS_APPEND; TLS_HEVS_CONS_L; tls_server_record_handshake;
              APPEND; TLS_SERVER_RUN_APPEND; TLS_SERVER_RUN_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:tls_server_state` (CONJUNCTS_THEN2
    ASSUME_TAC (X_CHOOSE_THEN `s2:tls_server_state` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `tls_post_sh_state s1` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP TLS_STEP_RECVFIN_FROM o check (fun th ->
      has_const_named "tls_server_step" (concl th))) THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[tls_post_sh_state; TLS_SERVER_STATE_DISTINCT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`tls_server_handshake_events rs1`; `s1:tls_server_state`]
               TLS_RUN_START_POST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `hs2:tls_server_event list`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`rs1:tls_server_record_event list`; `n:num`;
                        `hs2:tls_server_event list`] THEN
  ASM_REWRITE_TAC[]);;


(* the event of the message type 20 that the receiver consumes, and the      *)
(* facts of the trace before it                                              *)

let S2N_HSL_RECV_EV_FIN = prove
 (`s2n_hsl_recv_ev (word 20) = HandshakeEvent RecvFinished`,
  REWRITE_TAC[s2n_hsl_recv_ev; tls_msg_client_hello;
              tls_msg_end_of_early_data; tls_msg_certificate;
              tls_msg_certificate_verify; tls_msg_finished] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let TLS_EV_EVENT_CFINISHED = prove
 (`!body. LENGTH body < 2 EXP 24
          ==> tls_ev_event (EvMsg T (tls_handshake (tls_msg_finished,body))) =
              SOME (HandshakeEvent RecvFinished)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(tls_msg_finished = tls_msg_end_of_early_data)`
    ASSUME_TAC THENL
   [REWRITE_TAC[tls_msg_finished; tls_msg_end_of_early_data] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV);
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_DECODE_FINISHED_MSG) THEN
  DISCH_THEN(fun th ->
    ASM_REWRITE_TAC[tls_ev_event; tls_server_event_of; th;
                    tls_server_handshake_event; TLS_FIN_TYPE_NE; COND_CLAUSES;
                    tls_opt_map]));;

let TLS_NEXT_RECVFIN_FACTS = prove
 (`!tr. tls_srv_next_event tr (s2n_hsl_recv_ev (word 20))
        ==> ~(tls_ev_msgs tr = []) /\ tls_sent_sh (tls_ev_msgs tr) /\
            tls_prefix_len (tls_ev_msgs tr)`,
  GEN_TAC THEN REWRITE_TAC[S2N_HSL_RECV_EV_FIN] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`tr:tls_ev list`;
                `EvMsg T (tls_handshake (tls_msg_finished,[]))`]
               TLS_NEXT_RECVFIN_A) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TLS_EV_EVENT_CFINISHED THEN
    REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `hs2:tls_server_event list`
      STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                `n:num`; `hs2:tls_server_event list`]
               TLS_NEXT_AFTER_SH_B) THEN
  ASM_REWRITE_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The parts of the internal invariant for a received message in flight.     *)
(* ------------------------------------------------------------------------- *)

let TLS_SRV_WIRE_APPEND_RECV = prove
 (`!P tr ss ro m.
     tls_nonhello_msg m /\ tls_prefix_len (tls_ev_msgs tr)
     ==> tls_srv_wire P (APPEND tr [EvMsg T m]) ss ro =
         tls_srv_wire P tr ss ro`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tls_srv_wire; TLS_EV_MSGS_APPEND_MSG; TLS_MS_SUITE_APPEND;
               TLS_SH_PREFIX_APPEND]);;

let S2N_INT_MISC_RECV = prove
 (`!conn ss tr ri ro R rest S inp m s.
     tls_nonhello_msg m /\ ~(tls_ev_msgs tr = [])
     ==> (s2n_int_misc conn
            (TlsGhost ss tr [EvMsg T m] ri ro R rest S inp) s <=>
          s2n_int_misc conn (TlsGhost ss tr [] ri ro R rest S inp) s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_int_misc; s2n_int_noprot; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp;
              APPEND_NIL; TLS_EV_MSGS_APPEND_MSG; LET_DEF; LET_END_DEF] THEN
  ASM_SIMP_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; TLS_SENT_SH_APPEND]);;

let S2N_INT_HASHES_RECV = prove
 (`!pc mds mdr ka kl P conn ms m s.
     tls_nonhello_msg m /\ ~(ms = [])
     ==> (s2n_int_hashes pc mds mdr ka kl P conn ms [EvMsg T m] s <=>
          s2n_int_hashes pc mds mdr ka kl P conn ms [] s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_int_hashes; s2n_rel_hash_fl; LET_DEF; LET_END_DEF] THEN
  ASM_SIMP_TAC[S2N_ABSORBED_RECV; S2N_ABSORBED_NIL; tls_ev_msgs; APPEND_NIL;
               APPEND_EQ_NIL; NOT_CONS_NIL]);;

let S2N_INT_KEX_RECV = prove
 (`!P ka kl kv conn ms m ss s.
     tls_nonhello_msg m /\ ~(ms = []) /\ tls_sent_sh ms
     ==> (s2n_int_kex P ka kl kv conn (APPEND ms [m]) [EvMsg T m] ss s <=>
          s2n_int_kex P ka kl kv conn ms [] ss s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_int_kex; s2n_fl_msg; LET_DEF; LET_END_DEF; OR_CLAUSES;
              NOT_CLAUSES; COND_CLAUSES; TLS_DEC_TYPED_NIL] THEN
  ASM_SIMP_TAC[TLS_NONHELLO_SH; TLS_SENT_SH_APPEND; APPEND_EQ_NIL;
               NOT_CONS_NIL; LAST_APPEND; tls_opt_all] THEN
  UNDISCH_TAC `tls_nonhello_msg m` THEN REWRITE_TAC[tls_nonhello_msg] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LAST]);;

let S2N_HSL_REST_RECV = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H)
    (ss:byte list) (tr:tls_ev list) (ri:tls_rec list) (ro:tls_rec list)
    (R:byte list) (rest:byte list) (S:byte list) (inp:byte list)
    (m:byte list) (s:armstate).
     tls_nonhello_msg m /\ tls_prefix_len (tls_ev_msgs tr) /\
     tls_sent_sh (tls_ev_msgs tr) /\ ~(HD m = tls_msg_certificate)
     ==> (s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv
            P cfg conn recvf sendf rctx sctx io iol inpf outpf live h
            (TlsGhost ss tr [] ri ro R rest S inp) s
          ==> s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv
            cipv kv
            P cfg conn recvf sendf rctx sctx io iol inpf outpf live h
            (TlsGhost ss tr [EvMsg T m] ri ro R rest S inp) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TLS_MS_NONNIL_OF_SENT_SH) THEN
  FIRST_X_ASSUM(fun th ->
    if has_const_named "s2n_hsl_rest" (concl th) then
      MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[s2n_hsl_rest;
        s2n_hsl_int_core_nohio; s2n_int_out; tls_g_tr; tls_g_ri; tls_g_rest;
        tls_g_inp; tls_g_S; tls_g_fl; tls_g_ss; tls_g_ro; tls_g_R; APPEND_NIL;
        tls_g_out; tls_g_wire] th))
    else NO_TAC) THEN
  REWRITE_TAC[s2n_hsl_rest; s2n_hsl_int_core_nohio; s2n_int_out; tls_g_tr;
              tls_g_ri; tls_g_rest; tls_g_inp; tls_g_S; tls_g_fl; tls_g_ss;
              tls_g_ro; tls_g_R; APPEND_NIL; TLS_EV_MSGS_APPEND_MSG;
              tls_g_out; tls_g_wire] THEN
  ASM_SIMP_TAC[TLS_SRV_WIRE_APPEND_RECV; S2N_INT_SID_APPEND;
               S2N_INT_CH_APPEND; S2N_INT_MISC_RECV; S2N_INT_HASHES_RECV;
               S2N_INT_CHOICE_APPEND; S2N_INT_KEX_RECV; S2N_INT_HEAP_APPEND;
               S2N_INT_FRESH_APPEND; S2N_INT_SCHEME_APPEND]);;


(* ------------------------------------------------------------------------- *)
(* The client's Finished: legal for the abstract machine if the length of    *)
(* the body is that of the verify_data modulo 256 and the verify_data are    *)
(* its first bytes (as the library takes it), and the invariant with it in   *)
(* flight.                                                                   *)
(* ------------------------------------------------------------------------- *)

let TLS_SRV_OK_CFINISHED = prove
 (`!P cfg ss ms body.
     LENGTH body < 2 EXP 24
     ==> (tls_srv_ok P cfg ss ms T (tls_handshake (tls_msg_finished,body)) <=>
          tls_srv_cfin_ok P ss ms body)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_DECODE_FINISHED_MSG) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[tls_srv_ok; th; tls_opt_all]) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[TLS_FIN_TYPE_NE; COND_CLAUSES]);;

let S2N_HSL_FINR_ABS = prove
 (`!P cfg ss tr ri ro R rest S inp (body:byte list).
     (?st. tls_srv_view P cfg ss tr ri ro R rest S
             (tls_handshake (word 20,body)) st F) /\
     tls_rec_incomplete rest /\
     tls_srv_next_event tr (s2n_hsl_recv_ev (word 20)) /\
     LENGTH body < 2 EXP 24 /\
     tls_srv_cfin_ok P ss (tls_ev_msgs tr) body
     ==> tls_inv_abs P cfg
           (TlsGhost ss tr [EvMsg T (tls_handshake (word 20,body))]
                     ri ro R rest S inp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TLS_NEXT_RECVFIN_FACTS o
    check (fun th ->
      try hslf_is_app "tls_srv_next_event" th with _ -> false)) THEN
  MP_TAC(ISPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                 `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                 `R:byte list`; `rest:byte list`; `S:byte list`;
                 `inp:byte list`;
                 `tls_handshake (tls_msg_finished,body)`;
                 `HandshakeEvent RecvFinished`]
                TLS_INV_ABS_RECV_FLIGHT) THEN
  REWRITE_TAC[tls_msg_finished] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXISTS_TAC `st:tls_server_state` THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th -> if hslf_is_app "tls_srv_next_event" th then
        MP_TAC th else NO_TAC) THEN REWRITE_TAC[S2N_HSL_RECV_EV_FIN];
      FIRST_ASSUM(MP_TAC o MATCH_MP TLS_EV_EVENT_CFINISHED) THEN
      REWRITE_TAC[tls_msg_finished];
      MP_TAC(SPEC `body:byte list` TLS_NONHELLO_FINISHED) THEN
      REWRITE_TAC[tls_msg_finished];
      FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                    `tls_ev_msgs tr`; `body:byte list`]
                   TLS_SRV_OK_CFINISHED) THEN
      ASM_REWRITE_TAC[tls_msg_finished]];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_HSL_CFIN_OK = prove
 (`!P ss ms (body:byte list).
     tls_suite_hl (tls_ms_suite ms) <= LENGTH body /\
     LENGTH body MOD 256 = tls_suite_hl (tls_ms_suite ms) /\
     SUB_LIST(0,tls_suite_hl (tls_ms_suite ms)) body =
       tls_verify_data (tls_p_H P) (tls_ms_suite ms)
         (tls_c_hs_secret (tls_p_H P) (tls_ms_suite ms) ss
            (tls_sh_prefix ms)) ms
     ==> tls_srv_cfin_ok P ss ms body`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_srv_cfin_ok] THEN
  MAP_EVERY EXISTS_TAC
   [`SUB_LIST(0,tls_suite_hl (tls_ms_suite ms)) (body:byte list)`;
    `SUB_LIST(tls_suite_hl (tls_ms_suite ms),
              LENGTH body - tls_suite_hl (tls_ms_suite ms))
      (body:byte list)`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUB_LIST_TOPSPLIT];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[tls_srv_fin_ok; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[COND_CLAUSES] THEN
    FIRST_ASSUM ACCEPT_TAC]);;


(* the finished key of the client at its slot of the connection              *)

let S2N_HSL_SECRETS_CFIN = prove
 (`!P (conn:int64) ss ms (s:armstate).
     s2n_int_secrets P conn ss ms s /\ tls_sent_sh ms
     ==> read (memory :> bytelist
            (word_add conn (word s2n_connection__handshake__client_finished),
             tls_suite_hl (tls_ms_suite ms))) s =
         tls_finished_key (tls_p_H P) (tls_ms_suite ms)
           (tls_c_hs_secret (tls_p_H P) (tls_ms_suite ms) ss
              (tls_sh_prefix ms))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_secrets; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN ASM_MESON_TAC[]);;


(* the first bytes of a list that is read, the length modulo 256 of a word   *)

let S2N_HSL_BYTELIST_PREFIX = prove
 (`!(a:int64) n (l:byte list) m (s:armstate).
     read (memory :> bytelist(a,n)) s = l /\ m <= n
     ==> read (memory :> bytelist(a,m)) s = SUB_LIST(0,m) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HSL_BYTELIST_LENGTH) THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(0,m) (l:byte list)) = m` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(SUB_LIST(m,n - m) (l:byte list)) = n - m`
    ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `APPEND (SUB_LIST(0,m) (l:byte list)) (SUB_LIST(m,n - m) l) = l`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:byte list`; `m:num`] SUB_LIST_TOPSPLIT) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:int64`; `SUB_LIST(0,m) (l:byte list)`;
                 `SUB_LIST(m,n - m) (l:byte list)`; `s:armstate`]
                S2N_HSL_BYTELIST_APPEND) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `m + (n - m) = n` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSL_LEN8 = prove
 (`!(w:int32). val(word_and w (word 255)) = val w MOD 256`,
  GEN_TAC THEN MP_TAC(ISPECL [`w:int32`; `8`] VAL_WORD_AND_MASK_WORD) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* The footprint of s2n_tls13_client_finished_recv: the suite, the library   *)
(* state, the blob of handshake.io apart from the hashes, the body of the    *)
(* message at the read cursor (as the code reads it) and its length, the     *)
(* suite structure apart from the connection, and the blindness of the rest  *)
(* of the invariant to the regions that the handler writes.                  *)

let s2n_hsl_finr_foot = new_definition
 `s2n_hsl_finr_foot (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (mo:num->K)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (sk:num) (n:num) (tlsb:int64)
    (sp:int64) (h:H) (g:tls_ghost) (body:byte list) (s:armstate) <=>
    s2n_hsl_suite_ok pc mds conn sp sk n tlsb ka kl s /\
    (let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s in
     let cs = read (memory :> bytes64
                (word_add sec (word s2n_crypto_parameters__cipher_suite))) s in
     nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4)
                    (conn,s2n_connection_size)) /\
    LENGTH body < 2 EXP 24 /\
    (let m = read (memory :> bytes(ka,kl)) s in
     let hs = read (memory :> bytes64
                (word_add conn (word s2n_connection__handshake__hashes))) s in
     let tctx = read (memory :> bytes64
                (word_add hs (word(s2n_handshake_hashes__hash_workspace +
                   s2n_hash_state__digest__high_level__evp__ctx)))) s in
     let bdata = read (memory :> bytes64
          (word_add conn
            (word s2n_connection__handshake__io__blob__data))) s in
     let rc = read (memory :> bytes32
          (word_add conn (word s2n_connection__handshake__io__read_cursor)))
          s in
     ~(bdata = hs) /\
     read (memory :> bytelist
            (word_add bdata (word(val rc)),LENGTH body)) s = body /\
     s2n_hsl_blind2
      (\s'. s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
              kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g
              s')
      [word_sub sp (word(sk + n)),sk + n; tlsb,libs2n_tls_size; ka,kl;
       word_add hs (word s2n_handshake_hashes__hash_workspace),24;
       word_add conn (word s2n_connection__handshake__io__read_cursor),4;
       word_add conn (word s2n_connection__handshake__io__growable),1]
      (\s'. s2n_hsl_digest_rel mdr mo tctx m
              (read (memory :> bytes(ka,kl)) s') /\
            s2n_hash_state_gcc13_O2 pc mds mdr
              (read (memory :> bytes(ka,kl)) s')
              (word_add hs (word s2n_handshake_hashes__hash_workspace))
              tctx (tls_suite_prf (s2n_conn_suite conn s)) F [] s')
      s)`;;

(* the bit alloced of the flags is kept when the bit tainted is set *)

let S2N_HSL_BIT0_OR4 = prove
 (`!x:byte. bit 0 (word_or x (word 4)) <=> bit 0 x`,
  GEN_TAC THEN BITBLAST_TAC);;
