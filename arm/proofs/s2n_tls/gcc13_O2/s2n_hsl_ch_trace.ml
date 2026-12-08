(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TRACE AT THE ENTRY OF A CLIENTHELLO HANDLER (package D1 of the lift   *)
(* of the handler of the ClientHello, s2n_establish_session): what the order *)
(* of the events (tls_srv_next_event of the event RecvClientHello) and the   *)
(* legality of the trace say of the messages before it. The machine of RFC   *)
(* 8446, A.2 can be at its start state only before the first ClientHello or  *)
(* after a HelloRetryRequest; the legality of the HelloRetryRequest          *)
(* (tls_srv_hrr_ok) allows it after exactly one message, so the second      *)
(* HelloRetryRequest is illegal:                                             *)
(*                                                                           *)
(*  S2N_HSL_CH_NEXT_CH: the messages of the trace are none, or a ClientHello *)
(*    and a HelloRetryRequest;                                               *)
(*  S2N_HSL_CH_NEXT_CHS: the ClientHellos of the trace are none, or the      *)
(*    trace has a HelloRetryRequest and one ClientHello (the two cases of    *)
(*    the invariant, s2n_int_fresh);                                         *)
(*  S2N_HSL_CH_NEXT_CHS2: the same from the view of the invariant (the       *)
(*    existential of tls_srv_view) and the event of the message type 1.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_msg.ml";;


let S2N_HSL_CH_STEP_POST = prove
 (`!s e s1. ~(s = S_START) /\ ~(s = S_RECVD_CH) /\ tls_server_step s e s1
            ==> ~(s1 = S_START) /\ ~(s1 = S_RECVD_CH)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM; TLS_SERVER_STATE_DISTINCT;
              TLS_SERVER_STATE_INJECTIVE; TLS_SERVER_EVENT_DISTINCT;
              tls_server_finished; tls_server_flight2] THEN
  DISCH_THEN(REPEAT_TCL STRIP_THM_THEN SUBST_ALL_TAC) THEN
  REWRITE_TAC[TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE;
              TLS_SERVER_EVENT_DISTINCT] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE;
              TLS_SERVER_EVENT_DISTINCT]);;

let S2N_HSL_CH_RUN_POST_SH = prove
 (`!es s s'. tls_server_run s es s' /\ ~(s = S_START) /\ ~(s = S_RECVD_CH)
             ==> ~(s' = S_START) /\ ~(s' = S_RECVD_CH)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[TLS_SERVER_RUN_CLAUSES] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[TLS_SERVER_RUN_CLAUSES] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `s1:tls_server_state` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    MP_TAC(SPECL [`s:tls_server_state`; `h:tls_server_event`;
                  `s1:tls_server_state`] S2N_HSL_CH_STEP_POST) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s1:tls_server_state`;
                                  `s':tls_server_state`]) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HSL_CH_RUN_RETRIES_AUX = prove
 (`!es. (tls_server_run S_START es S_START
         ==> ?n. es = tls_server_retries n) /\
        (tls_server_run S_RECVD_CH es S_START
         ==> ?n. es = CONS SendHelloRetryRequest (tls_server_retries n))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STATE_DISTINCT] THEN
    EXISTS_TAC `0` THEN REWRITE_TAC[TLS_SERVER_RETRIES];
    CONJ_TAC THEN
    REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM] THEN
    STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` ASSUME_TAC) THEN
      EXISTS_TAC `SUC n` THEN ASM_REWRITE_TAC[TLS_SERVER_RETRIES];
      FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      FIRST_X_ASSUM(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `n:num` ASSUME_TAC) THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM SUBST_ALL_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(SPECL [`t:tls_server_event list`; `S_SENT_SH`; `S_START`]
                   S2N_HSL_CH_RUN_POST_SH) THEN
      ASM_REWRITE_TAC[TLS_SERVER_STATE_DISTINCT]]]);;

let S2N_HSL_CH_STEP_RECVCH_FROM = prove
 (`!s s'. tls_server_step s RecvClientHello s' ==> s = S_START`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM; TLS_SERVER_STATE_DISTINCT;
              TLS_SERVER_STATE_INJECTIVE; TLS_SERVER_EVENT_DISTINCT] THEN
  DISCH_THEN(REPEAT_TCL STRIP_THM_THEN MP_TAC) THEN
  REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]);;

let S2N_HSL_CH_DECODE_CH = prove
 (`tls_decode tls_get_handshake
     (tls_handshake (tls_msg_client_hello,[])) =
   SOME (tls_msg_client_hello,[])`,
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
  REWRITE_TAC[tls_handshake_wf; tls_bounded; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HSL_CH_EV_CH = prove
 (`tls_ev_event (EvMsg T (tls_handshake (tls_msg_client_hello,[]))) =
   SOME (HandshakeEvent RecvClientHello)`,
  REWRITE_TAC[tls_ev_event; tls_server_event_of; S2N_HSL_CH_DECODE_CH;
              tls_server_handshake_event; COND_CLAUSES; tls_opt_map]);;

let S2N_HSL_CH_NEXT_A = prove
 (`!tr. tls_srv_next_event tr (HandshakeEvent RecvClientHello)
        ==> ?rs1 n. MAP tls_ev_event tr = MAP SOME rs1 /\
                    tls_server_handshake_events rs1 = tls_server_retries n`,
  GEN_TAC THEN
  REWRITE_TAC[tls_srv_next_event] THEN
  DISCH_THEN(MP_TAC o SPEC
    `EvMsg T (tls_handshake (tls_msg_client_hello,[]))`) THEN
  REWRITE_TAC[S2N_HSL_CH_EV_CH; tls_srv_order] THEN
  DISCH_THEN(X_CHOOSE_THEN `st':tls_server_state`
    (X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && has_const_named "MAP" (lhs(concl th)) &&
    has_const_named "APPEND" (lhs(concl th)))) THEN
  REWRITE_TAC[MAP_APPEND; MAP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr:tls_ev list`;
                 `EvMsg T (tls_handshake (tls_msg_client_hello,[]))`;
                 `rs:tls_server_record_event list`;
                 `HandshakeEvent RecvClientHello`] TLS_MAP_SNOC) THEN
  REWRITE_TAC[MAP_APPEND; MAP] THEN ASM_REWRITE_TAC[S2N_HSL_CH_EV_CH] THEN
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
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HSL_CH_STEP_RECVCH_FROM o
    check (fun th -> has_const_named "tls_server_step" (concl th))) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPEC `tls_server_handshake_events rs1`
              S2N_HSL_CH_RUN_RETRIES_AUX) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`rs1:tls_server_record_event list`; `n:num`] THEN
  ASM_REWRITE_TAC[]);;


let S2N_HSL_CH_LEGAL_INDEX = prove
 (`!tr P cfg ss ms0 k.
     tls_srv_legal P cfg ss ms0 tr /\ k < LENGTH (tls_ev_msgs tr)
     ==> ?r. tls_srv_ok P cfg ss
               (APPEND ms0 (SUB_LIST(0,k) (tls_ev_msgs tr)))
               r (EL k (tls_ev_msgs tr))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_ev_msgs; LENGTH; LT]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[tls_srv_legal; tls_ev_msgs; LENGTH] THENL
   [STRUCT_CASES_TAC(ISPEC `k:num` num_CASES) THENL
     [STRIP_TAC THEN EXISTS_TAC `a0:bool` THEN
      ASM_REWRITE_TAC[SUB_LIST_CLAUSES; APPEND_NIL; EL; HD];
      STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[LT_SUC]) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`P:tls_prims`; `cfg:tls_cfg`;
        `ss:byte list`; `APPEND ms0 [a1:byte list]`; `n:num`]) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM APPEND_ASSOC; APPEND; SUB_LIST_CLAUSES; EL; TL]];
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`P:tls_prims`; `cfg:tls_cfg`;
        `ss:byte list`; `ms0:(byte list)list`; `k:num`]) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HSL_CH_SH_EVENT_NOT_CH = prove
 (`!x. ~(tls_server_hello_event x = SOME RecvClientHello)`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_server_hello_event; option_DISTINCT] THEN
  MATCH_MP_TAC tls_server_hello_INDUCT THEN
  REWRITE_TAC[tls_server_hello_event] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_INJ; TLS_SERVER_EVENT_DISTINCT]);;

let S2N_HSL_CH_EE_EVENT_NOT_CH = prove
 (`!x. ~(tls_server_ee_event x = SOME RecvClientHello)`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_server_ee_event; option_DISTINCT;
              option_INJ; TLS_SERVER_EVENT_DISTINCT]);;

let S2N_HSL_CH_CERT_EVENT_NOT_CH = prove
 (`!x. ~(tls_server_certificate_event x = SOME RecvClientHello)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM;
              tls_server_certificate_event; option_DISTINCT; option_INJ;
              TLS_SERVER_EVENT_DISTINCT]);;

let S2N_HSL_CH_EVENT_CH = prove
 (`!b m. tls_server_event_of b m = SOME RecvClientHello
         ==> ~(m = []) /\ HD m = tls_msg_client_hello`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_server_event_of] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:byte#byte list` ASSUME_TAC)
   (ISPEC `tls_decode tls_get_handshake m` (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_server_handshake_event; option_DISTINCT];
    MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:byte` (X_CHOOSE_THEN `body:byte list`
      ASSUME_TAC)) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `x:byte#byte list`
      then SUBST_ALL_TAC th else NO_TAC) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TLS_DEC_HD) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(m:byte list = []) /\ HD m = u` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[tls_handshake; NOT_CONS_NIL; HD]; ALL_TAC] THEN
    ASM_REWRITE_TAC[tls_server_handshake_event] THEN
    BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[] THEN
    REPEAT COND_CASES_TAC THEN
    REWRITE_TAC[option_INJ; option_DISTINCT; TLS_SERVER_EVENT_DISTINCT;
                S2N_HSL_CH_SH_EVENT_NOT_CH; S2N_HSL_CH_EE_EVENT_NOT_CH;
                S2N_HSL_CH_CERT_EVENT_NOT_CH] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HSL_CH_EVENT_HRR = prove
 (`!b m. tls_server_event_of b m = SOME SendHelloRetryRequest
         ==> tls_hello_retry_request m`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP TLS_EVENT_OF_SH) THEN
  REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT] THEN
  DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[TLS_HRR_EVAL] THEN
  ASM_REWRITE_TAC[tls_opt_all] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    has_const_named "tls_sh_is_hrr" (concl th))) THEN
  REWRITE_TAC[tls_sh_is_hrr]);;


let S2N_HSL_CH_SH_EE_NE = prove
 (`~(tls_msg_server_hello = tls_msg_encrypted_extensions)`,
  REWRITE_TAC[tls_msg_server_hello; tls_msg_encrypted_extensions] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV));;

let S2N_HSL_CH_HRR_NOT_OK = prove
 (`!P cfg ss a b rest r m.
     tls_hello_retry_request m
     ==> ~tls_srv_ok P cfg ss (CONS a (CONS b rest)) r m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_hello_retry_request] THEN
  DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `tls_decode tls_get_handshake
      (tls_handshake (tls_msg_server_hello,tls_server_hello sh)) =
    SOME(tls_msg_server_hello,tls_server_hello sh)` ASSUME_TAC THENL
   [REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `tls_decode tls_get_server_hello (tls_server_hello sh) = SOME sh`
  ASSUME_TAC THENL
   [REWRITE_TAC[TLS_DECODE_SERVER_HELLO] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tls_srv_ok] THEN ASM_REWRITE_TAC[tls_opt_all] THEN
  BOOL_CASES_TAC `r:bool` THEN
  REWRITE_TAC[TLS_SH_TYPE_NE; S2N_HSL_CH_SH_EE_NE; tls_srv_hrr_ok;
              tls_srv_sh_ok; tls_sh_is_hrr] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSL_CH_LEN2 = prove
 (`!l:A list. LENGTH l = 2 ==> ?a b. l = [a;b]`,
  GEN_TAC THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let S2N_HSL_CH_HRR_NOT_OK2 = prove
 (`!P cfg ss ms r m.
     tls_hello_retry_request m /\ 2 <= LENGTH ms
     ==> ~tls_srv_ok P cfg ss ms r m`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ms:(byte list)list` list_CASES) THEN
  REWRITE_TAC[LENGTH] THENL
   [ARITH_TAC; ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `t:(byte list)list` list_CASES) THEN
  REWRITE_TAC[LENGTH] THENL
   [ARITH_TAC; ALL_TAC] THEN
  MESON_TAC[S2N_HSL_CH_HRR_NOT_OK]);;

let S2N_HSL_CH_NEXT_CH = prove
 (`!P cfg ss tr st.
     tls_srv_trace P cfg ss tr st /\
     tls_srv_next_event tr (HandshakeEvent RecvClientHello)
     ==> tls_ev_msgs tr = [] \/
         ?m1 m2. tls_ev_msgs tr = [m1; m2] /\ ~(m1 = []) /\
                 HD m1 = tls_msg_client_hello /\ tls_hello_retry_request m2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_HSL_CH_NEXT_A) THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`]
               TLS_EV_LENGTHS) THEN
  ASM_REWRITE_TAC[TLS_LENGTH_RETRIES] THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [DISJ1_TAC THEN REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `n = 1` THENL
   [DISJ2_TAC THEN
    MP_TAC(ISPEC `tls_ev_msgs tr` S2N_HSL_CH_LEN2) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:byte list` (X_CHOOSE_THEN `m2:byte list`
      ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`m1:byte list`; `m2:byte list`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `tls_server_handshake_events rs1 =
                  [RecvClientHello; SendHelloRetryRequest]` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[num_CONV `1`; TLS_SERVER_RETRIES]; ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th =
      `tls_server_handshake_events rs1 = tls_server_retries n`)) THEN
    SUBGOAL_THEN `?b0. tls_server_event_of b0 m1 = SOME RecvClientHello`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                    `0`] TLS_EV_INDEX) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_ARITH_TAC]; ALL_TAC] THEN
      ASM_REWRITE_TAC[EL; HD; TL];
      ALL_TAC] THEN
    SUBGOAL_THEN `?b1. tls_server_event_of b1 m2 = SOME SendHelloRetryRequest`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                    `1`] TLS_EV_INDEX) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [ASM_REWRITE_TAC[]; ASM_ARITH_TAC]; ALL_TAC] THEN
      ASM_REWRITE_TAC[num_CONV `1`; EL; HD; TL];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HSL_CH_EVENT_CH) THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_HSL_CH_EVENT_HRR) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* n >= 2: the second HelloRetryRequest is not legal *)
  SUBGOAL_THEN `?n':num. n = SUC (SUC n')` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `n - 2` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `3 < LENGTH (tls_ev_msgs tr)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. tls_server_event_of b (EL 3 (tls_ev_msgs tr)) =
        SOME SendHelloRetryRequest` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                  `3`] TLS_EV_INDEX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[TLS_SERVER_RETRIES; num_CONV `3`; num_CONV `2`;
                    num_CONV `1`; EL; HD; TL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP S2N_HSL_CH_EVENT_HRR th)) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `tls_srv_legal P cfg ss [] tr` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_srv_trace P cfg ss tr st` THEN
    REWRITE_TAC[tls_srv_trace] THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `P:tls_prims`; `cfg:tls_cfg`;
                `ss:byte list`; `[]:(byte list)list`; `3`]
               S2N_HSL_CH_LEGAL_INDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:bool` ASSUME_TAC) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `APPEND [] (SUB_LIST(0,3) (tls_ev_msgs tr))`; `r:bool`;
                `EL 3 (tls_ev_msgs tr)`] S2N_HSL_CH_HRR_NOT_OK2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[APPEND; LENGTH_SUB_LIST] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;



(* the case split of the invariant on the hellos *)
let S2N_HSL_CH_CHS_CASES = prove
 (`!ms:(byte list)list.
     ms = [] \/
     (?m1 m2. ms = [m1; m2] /\ ~(m1 = []) /\ HD m1 = tls_msg_client_hello /\
              tls_hello_retry_request m2)
     ==> FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = [] \/
         (tls_has_hrr ms /\
          LENGTH (FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms)
          = 1)`,
  GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `m1:byte list` (X_CHOOSE_THEN `m2:byte list`
      (CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC)))) THENL
   [REWRITE_TAC[FILTER]; ALL_TAC] THEN
  DISJ2_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_HRR_HD) THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(HD (m2:byte list) = tls_msg_client_hello)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[tls_msg_server_hello; tls_msg_client_hello] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FILTER; LENGTH; tls_has_hrr; EL_1_CONS; NOT_CONS_NIL] THEN
  ARITH_TAC);;

(* the facts of the trace at the entry of a ClientHello handler *)
let S2N_HSL_CH_NEXT_CHS = prove
 (`!P cfg ss tr st.
     tls_srv_trace P cfg ss tr st /\
     tls_srv_next_event tr (HandshakeEvent RecvClientHello)
     ==> FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                (tls_ev_msgs tr) = [] \/
         (tls_has_hrr (tls_ev_msgs tr) /\
          LENGTH (FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                         (tls_ev_msgs tr)) = 1)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP S2N_HSL_CH_NEXT_CH) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (SPEC_ALL S2N_HSL_CH_CHS_CASES)) THEN
  SIMP_TAC[]);;

let S2N_HSL_CH_VIEW_TRACE = prove
 (`!P cfg ss tr ri ro R rest S pend st part.
     tls_srv_view P cfg ss tr ri ro R rest S pend st part
     ==> tls_srv_trace P cfg ss tr st`,
  REWRITE_TAC[tls_srv_view] THEN MESON_TAC[]);;

let S2N_HSL_CH_RECV_EV_CH = prove
 (`s2n_hsl_recv_ev (word 1) = HandshakeEvent RecvClientHello`,
  REWRITE_TAC[s2n_hsl_recv_ev; tls_msg_client_hello] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_HSL_CH_NEXT_CHS2 = prove
 (`!P cfg ss tr ri ro R rest S pend part.
     (?st. tls_srv_view P cfg ss tr ri ro R rest S pend st part) /\
     tls_srv_next_event tr (s2n_hsl_recv_ev (word 1))
     ==> FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                (tls_ev_msgs tr) = [] \/
         (tls_has_hrr (tls_ev_msgs tr) /\
          LENGTH (FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                         (tls_ev_msgs tr)) = 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_HSL_CH_RECV_EV_CH] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `st:tls_server_state` ASSUME_TAC) ASSUME_TAC) THEN
  MATCH_MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                      `tr:tls_ev list`; `st:tls_server_state`]
                     S2N_HSL_CH_NEXT_CHS) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HSL_CH_VIEW_TRACE THEN
  MAP_EVERY EXISTS_TAC [`ri:tls_rec list`; `ro:tls_rec list`;
    `R:byte list`; `rest:byte list`; `S:byte list`; `pend:byte list`;
    `part:bool`] THEN ASM_REWRITE_TAC[]);;
