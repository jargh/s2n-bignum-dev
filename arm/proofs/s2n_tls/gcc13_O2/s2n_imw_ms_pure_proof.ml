(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PURE FACTS OF THE MESSAGE SEND OF THE WRITE ITERATION of              *)
(* s2n_negotiate_impl: proofs, with no hypothesis, of the four statements    *)
(* that s2n_imw_ms_spec.ml assumes for the lift S2N_IMW_MESSAGE_SEND (the    *)
(* case proof of the protected message and the proof of the lift,            *)
(* s2n_imw_ms_obb_proof.ml and s2n_imw_ms_proof.ml, need this file, whose    *)
(* theorems replace the assumed ones), and of the two lemmas about the table *)
(* that the lift of the change_cipher_spec record uses. They are facts of    *)
(* the abstract machine of RFC 8446 (common/tls13_server*.ml) and of the     *)
(* tables of the image; no code is run.                                      *)
(*                                                                           *)
(* S2N_IMS_RO_BOUND. At most 2^40 protected records have been written: the   *)
(* records written carry the items of the trace (tls_items: the runs of      *)
(* messages of one protection and the change_cipher_spec records), a         *)
(* protected record carries at least one byte of a protected run, so that    *)
(* their number is at most the number of the bytes of the protected runs,    *)
(* which is at most the number of the messages (13 at most:                  *)
(* TLS_BND_TRACE_COUNT) times the length of a legal message (2^24 + 3 at     *)
(* most: TLS_BND_LEGAL_MSGS).                                                *)
(*                                                                           *)
(* S2N_IMS_FLIGHT_FACTS. With a message or a change_cipher_spec record of    *)
(* the server in flight, the number of Finished messages of the trace is not *)
(* 2 (the handshake is not over) and the messages of the trace and the       *)
(* flight include a ClientHello. A message that the server sends is the      *)
(* event of a step of the machine from a state in which no Finished is       *)
(* counted and which is not START (the server speaks after the ClientHello), *)
(* and the Finished messages of the trace are those that the state counts; a *)
(* change_cipher_spec record of the server is in a window of the records     *)
(* (tls_srv_ccs_ok) that needs a ClientHello received and no Finished sent,  *)
(* and a Finished counted needs the Finished of the server among the events. *)
(*                                                                           *)
(* S2N_IMS_PROT_STATE. A message of the server in flight after the           *)
(* ServerHello of the trace is a protected message that is not a hello, the  *)
(* messages of the trace are a prefix of the flight of the server and no     *)
(* Finished is counted: the machine is in a state past START and RECVD_CH    *)
(* (S2N_IMP_LATE), the step of the message is one of the rest of the flight  *)
(* (TLS_STEP_AFTER_SH) and the events of those steps are those of messages   *)
(* that are not hellos (S2N_IMP_EVENT_KIND).                                 *)
(*                                                                           *)
(* S2N_IMS_OUT_NONNIL. If the output buffer of the connection is empty and   *)
(* nothing has been sent, the items of the trace with the event in flight    *)
(* are at most one (a record carries bytes, so that no record has been       *)
(* written, and only the last item can be carried in part:                   *)
(* S2N_IMP_OUT_EMPTY). A message of the server after its ServerHello is      *)
(* protected and so makes an item of its own protection after the            *)
(* unprotected run of the ServerHello (at least two items, or one run that   *)
(* holds both), a contradiction; a change_cipher_spec record of the server   *)
(* that follows a message of the server in the trace is an item after the    *)
(* items of the messages (the messages are not empty: they decode), again at *)
(* least two. Thus the bytes S that remain to be sent are not empty (the     *)
(* statement of the lift needs the output buffer allocated).                 *)
(*                                                                           *)
(* S2N_IMS_CCS_AFTER_MSG. At every position of the rows 35 and 51 of the     *)
(* table (the two handshake types of the scope), if the events of the trace  *)
(* with the change_cipher_spec record of the server appended are those of    *)
(* the first mn + 1 entries of the row (s2n_rel_progress), the trace has a   *)
(* message of the server: the entries before the record of the server have   *)
(* the event of a ServerHello or a HelloRetryRequest. It is a finite check   *)
(* as in s2n_entry_event_proof.ml (the positions are evaluated with the      *)
(* machinery of s2n_entry_event_lib.ml) after the general lemma              *)
(* S2N_IMS_CCS_GEN, which says that the events of the trace with the record  *)
(* appended end in the record of the server, and that the event of a         *)
(* ServerHello or of a HelloRetryRequest among the events before it is that  *)
(* of a message that the server sent (S2N_IMS_SENT_OF_EVENT: a message       *)
(* received has no such event).                                              *)
(*                                                                           *)
(* S2N_IMS_CCS_MSG_OF_INV. In the invariant of the drivers the fields of the *)
(* connection (s2n_srv_fields_in) and the position with a change_cipher_spec *)
(* record in flight (s2n_srv_fl_pos) give the trace a message of the server: *)
(* the state machine is the one of TLS 1.3 (the relation of the other has no *)
(* events for a record), and the position is one of the rows 35 and 51.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_ms_lib.ml";;
needs "common/tls13_server_bound.ml";;
needs "common/tls13_server_nfin.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib.ml";;

(* ------------------------------------------------------------------------- *)
(* The statements of the two lemmas about the table.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_IMS_CCS_AFTER_MSG_STMT =
 `!(t:num) (mn:num) (tr:tls_ev list).
    (t = 35 \/ t = 51) /\ mn < LENGTH (tls13_handshake_gcc13_O2 t) /\
    s2n_rel_progress 2 t (mn + 1) (APPEND tr [EvCcs F])
    ==> ?m. MEM (EvMsg F m) tr`;;

let S2N_IMS_CCS_MSG_OF_INV_STMT =
 `!(conn:int64) (tr:tls_ev list) (s:armstate).
    s2n_srv_fields_in conn tr s /\ s2n_srv_fl_pos conn tr [EvCcs F] s
    ==> ?m. MEM (EvMsg F m) tr`;;

(* ------------------------------------------------------------------------- *)
(* S2N_IMS_RO_BOUND: the protected records written are few.                  *)
(* ------------------------------------------------------------------------- *)

let s2n_imp_w = define
 `s2n_imp_w ([]:tls_item list) = 0 /\
  s2n_imp_w (CONS ItCcs its) = s2n_imp_w its /\
  s2n_imp_w (CONS (ItRun b d) its) =
    (if b then LENGTH d else 0) + s2n_imp_w its`;;

let S2N_IMP_W_APPEND = prove
 (`!l1 l2. s2n_imp_w (APPEND l1 l2) = s2n_imp_w l1 + s2n_imp_w l2`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; s2n_imp_w; ADD_CLAUSES] THEN
  GEN_TAC THEN
  MP_TAC(ISPEC `h:tls_item` (cases "tls_item")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `d:byte list` SUBST_ALL_TAC))) THEN
  ASM_REWRITE_TAC[APPEND; s2n_imp_w; ADD_CLAUSES; ADD_ASSOC]);;

let S2N_IMP_W_FLUSH = prove
 (`!b d. s2n_imp_w (tls_flush b d) <= LENGTH d`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_flush] THEN COND_CASES_TAC THENL
   [REWRITE_TAC[s2n_imp_w; LE_0];
    REWRITE_TAC[s2n_imp_w] THEN COND_CASES_TAC THEN
    REWRITE_TAC[ADD_CLAUSES; LE_REFL; LE_0]]);;

let S2N_IMP_STRIP_LENGTH = prove
 (`!x d d'. tls_strip x d = SOME d' ==> LENGTH d = LENGTH x + LENGTH d'`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_strip; option_INJ; LENGTH; ADD_CLAUSES] THEN
    REPEAT GEN_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[];
    REPEAT GEN_TAC THEN
    LIST_CASES_NAMED_TAC `d:byte list` `b:byte` `dd:byte list` THEN
    REWRITE_TAC[tls_strip; option_DISTINCT; LENGTH; ADD_CLAUSES] THEN
    COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`dd:byte list`; `d':byte list`]) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* the protected records of the records that carry items are at most the     *)
(* bytes of the protected runs                                               *)
let S2N_IMP_RO_W = prove
 (`!ro part its. tls_ro_ok part its ro
                 ==> LENGTH (FILTER tls_rec_prot ro) <= s2n_imp_w its`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[FILTER; LENGTH; LE_0]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:byte` (X_CHOOSE_THEN `x:byte list`
    (X_CHOOSE_THEN `p:bool` SUBST_ALL_TAC))) THEN
  LIST_CASES_NAMED_TAC `its:tls_item list` `it:tls_item`
    `its':tls_item list` THENL
   [REWRITE_TAC[tls_ro_ok]; ALL_TAC] THEN
  MP_TAC(ISPEC `it:tls_item` (cases "tls_item")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `d:byte list` SUBST_ALL_TAC))) THENL
   [REWRITE_TAC[tls_ro_ok] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`part:bool`; `its':tls_item list`]) THEN
    ASM_REWRITE_TAC[FILTER; tls_rec_prot; s2n_imp_w];
    REWRITE_TAC[tls_ro_ok] THEN STRIP_TAC THEN
    DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `d':byte list` ASSUME_TAC)
      (ISPEC `tls_strip x d` (cases "option")) THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        has_const_named "tls_opt_all" (concl th))) THEN
      ASM_REWRITE_TAC[tls_opt_all];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IMP_STRIP_LENGTH) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      has_const_named "tls_opt_all" (concl th))) THEN
    ASM_REWRITE_TAC[tls_opt_all] THEN BETA_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`part:bool`;
      `if d' = ([]:byte list) then its' else CONS (ItRun b d') its'`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
    ASM_CASES_TAC `d' = ([]:byte list)` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[s2n_imp_w]);
      FIRST_X_ASSUM(fun th ->
        RULE_ASSUM_TAC(REWRITE_RULE[th; s2n_imp_w]) THEN ASSUME_TAC th)] THEN
    DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `b:bool` BOOL_CASES_AX) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[COND_CLAUSES]) THEN
    ASM_REWRITE_TAC[FILTER; tls_rec_prot; s2n_imp_w; LENGTH] THEN
    ASM_ARITH_TAC]);;

let S2N_IMP_ITEMS_W = prove
 (`!B tr b d. ALL (\m. LENGTH m <= B) (tls_ev_msgs tr)
              ==> s2n_imp_w (tls_items b d tr) <=
                  LENGTH d + B * LENGTH (tls_ev_msgs tr)`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_items; tls_ev_msgs; LENGTH; MULT_CLAUSES; ADD_CLAUSES] THEN
    REPEAT STRIP_TAC THEN MATCH_ACCEPT_TAC S2N_IMP_W_FLUSH;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:bool`; `d:byte list`] THEN
  MP_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `r:bool` (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC))
    (X_CHOOSE_THEN `r:bool` SUBST_ALL_TAC)) THENL
   [REWRITE_TAC[tls_ev_msgs; ALL; LENGTH; MULT_CLAUSES] THEN BETA_TAC THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(fun ih ->
      let allth = ASSUME `ALL (\m. LENGTH m <= B) (tls_ev_msgs t)` in
      MAP_EVERY (fun (bb,dd) ->
        ASSUME_TAC(REWRITE_RULE[LENGTH; ADD_CLAUSES; LENGTH_APPEND]
                     (MP (SPECL [bb;dd] ih) allth)))
       [`b:bool`,`[]:byte list`; `b:bool`,`APPEND (d:byte list) m`;
        `tls_msg_prot m`,`m:byte list`]) THEN
    DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `r:bool` BOOL_CASES_AX) THEN
    REWRITE_TAC[tls_items; COND_CLAUSES] THENL
     [REWRITE_TAC[S2N_IMP_W_APPEND] THEN
      MP_TAC(SPECL [`b:bool`; `d:byte list`] S2N_IMP_W_FLUSH) THEN
      ASM_ARITH_TAC;
      ASM_CASES_TAC `d:byte list = []` THEN ASM_REWRITE_TAC[] THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_CASES_TAC `tls_msg_prot m <=> b` THEN ASM_REWRITE_TAC[] THENL
       [ASM_ARITH_TAC;
        REWRITE_TAC[S2N_IMP_W_APPEND] THEN
        MP_TAC(SPECL [`b:bool`; `d:byte list`] S2N_IMP_W_FLUSH) THEN
        ASM_ARITH_TAC]];
    REWRITE_TAC[tls_ev_msgs] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun ih ->
      ASSUME_TAC(REWRITE_RULE[LENGTH; ADD_CLAUSES]
        (MP (SPECL [`b:bool`; `[]:byte list`] ih)
            (ASSUME `ALL (\m. LENGTH m <= B) (tls_ev_msgs t)`)))) THEN
    DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `r:bool` BOOL_CASES_AX) THEN
    REWRITE_TAC[tls_items; COND_CLAUSES; S2N_IMP_W_APPEND; s2n_imp_w] THEN
    MP_TAC(SPECL [`b:bool`; `d:byte list`] S2N_IMP_W_FLUSH) THEN
    ASM_ARITH_TAC]);;

(* the final lemma *)
let S2N_IMS_RO_BOUND = prove(S2N_IMS_RO_BOUND_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `R0:byte list` (X_CHOOSE_THEN `hb:byte list`
      STRIP_ASSUME_TAC)) (K ALL_TAC))) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_BND_TRACE_COUNT) THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL (\m. LENGTH (m:byte list) <= 2 EXP 24 + 3)
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o REWRITE_RULE[tls_srv_trace] o check (fun th ->
      has_const_named "tls_srv_trace" (concl th))) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    MATCH_ACCEPT_TAC TLS_BND_LEGAL_MSGS;
    ALL_TAC] THEN
  MP_TAC(SPECL [`tls_g_ro g`; `~(tls_g_fl g = [])`;
    `tls_items T [] (APPEND (tls_g_tr g) (tls_g_fl g))`] S2N_IMP_RO_W) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`2 EXP 24 + 3`; `APPEND (tls_g_tr g) (tls_g_fl g)`; `T`;
                `[]:byte list`] S2N_IMP_ITEMS_W) THEN
  ASM_REWRITE_TAC[LENGTH; ADD_CLAUSES] THEN DISCH_TAC THEN
  SUBGOAL_THEN `LENGTH (FILTER tls_rec_prot (tls_g_ro g)) <=
                (2 EXP 24 + 3) *
                LENGTH (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))`
    MP_TAC THENL [ASM_MESON_TAC[LE_TRANS]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o check (fun th ->
    try rand(concl th) = `13` with Failure _ -> false)) THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  SPEC_TAC(`LENGTH (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))`,
           `n:num`) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The trace of the invariant with the event in flight.                      *)
(* ------------------------------------------------------------------------- *)

(* the order of the events of the trace with its flight, from the invariant *)
let S2N_IMP_INV_ORDER = prove
 (`!P cfg (g:tls_ghost).
     tls_inv_abs P cfg g
     ==> ?st. tls_srv_legal P cfg (tls_g_ss g) []
                (APPEND (tls_g_tr g) (tls_g_fl g)) /\
              tls_srv_order (APPEND (tls_g_tr g) (tls_g_fl g)) st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `R0:byte list` (X_CHOOSE_THEN `hb:byte list` MP_TAC))
    (K ALL_TAC))) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[TLS_SRV_TRACE_ORDER] THEN
  DISCH_TAC THEN EXISTS_TAC `st:tls_server_state` THEN
  ASM_REWRITE_TAC[]);;

(* the flight is a message that the server sends: the machine takes the    *)
(* step of its event from the state after the trace                        *)
let S2N_IMP_FLIGHT_MSG = prove
 (`!P cfg (g:tls_ghost) m.
     tls_inv_abs P cfg g /\ tls_g_fl g = [EvMsg F m]
     ==> ?st rs1 s0 a.
           MAP tls_ev_event (tls_g_tr g) = MAP SOME rs1 /\
           tls_server_run S_START (tls_server_handshake_events rs1) s0 /\
           tls_server_event_of F m = SOME a /\ tls_server_step s0 a st /\
           tls_srv_order (APPEND (tls_g_tr g) [EvMsg F m]) st`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IMP_INV_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` (CONJUNCTS_THEN2 (K ALL_TAC)
    MP_TAC)) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[tls_srv_order]) THEN
  DISCH_THEN(X_CHOOSE_THEN `rs:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `?r. tls_ev_event (EvMsg F m) = SOME r` MP_TAC THENL
   [MP_TAC(ISPECL [`APPEND (tls_g_tr g) [EvMsg F m]`;
      `rs:tls_server_record_event list`; `EvMsg F m`] TLS_EVENT_IN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[MEM_APPEND; MEM]; ALL_TAC] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:tls_server_record_event` ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IMS_EV_OF) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:tls_server_event` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tls_g_tr g`; `EvMsg F m`;
                 `rs:tls_server_record_event list`;
                 `r:tls_server_record_event`] TLS_MAP_SNOC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `rs:tls_server_record_event list`))
      THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `r:tls_server_record_event`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    has_const_named "tls_server_run" (concl th))) THEN
  REWRITE_TAC[TLS_HEVS_APPEND; TLS_HEVS_CONS; tls_server_record_handshake;
              APPEND; S2N_ENT_EVENTS_NIL; TLS_SERVER_RUN_APPEND;
              TLS_SERVER_RUN_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `s0:tls_server_state` (CONJUNCTS_THEN2
    ASSUME_TAC (X_CHOOSE_THEN `s1:tls_server_state` STRIP_ASSUME_TAC))) THEN
  ASM_MESON_TAC[]);;

(* the flight is a change_cipher_spec record of the server *)
let S2N_IMP_FLIGHT_CCS = prove
 (`!P cfg (g:tls_ghost).
     tls_inv_abs P cfg g /\ tls_g_fl g = [EvCcs F]
     ==> ?st rs1.
           MAP tls_ev_event (tls_g_tr g) = MAP SOME rs1 /\
           tls_server_run S_START (tls_server_handshake_events rs1) st /\
           tls_srv_ccs_ok F F F (APPEND rs1 [SendChangeCipherSpec])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IMP_INV_ORDER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` (CONJUNCTS_THEN2 (K ALL_TAC)
    MP_TAC)) THEN
  REWRITE_TAC[tls_srv_order] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tls_g_tr g`; `EvCcs F`;
                 `rs:tls_server_record_event list`;
                 `SendChangeCipherSpec`] TLS_MAP_SNOC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[tls_ev_event]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `rs:tls_server_record_event list`))
      THEN
  MAP_EVERY EXISTS_TAC [`st:tls_server_state`;
                        `rs1:tls_server_record_event list`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    has_const_named "tls_server_run" (concl th))) THEN
  REWRITE_TAC[TLS_HEVS_APPEND; TLS_HEVS_CONS; tls_server_record_handshake;
              APPEND; APPEND_NIL; S2N_ENT_EVENTS_NIL]);;

(* ------------------------------------------------------------------------- *)
(* The events of the messages that the server sends and receives.            *)
(* ------------------------------------------------------------------------- *)

(* the events of the messages that the server sends: the hello (a hello    *)
(* message, with the event of a ServerHello or a HelloRetryRequest) or a   *)
(* message of the later flight                                              *)
let S2N_IMP_EVENT_KIND = prove
 (`!m a. tls_server_event_of F m = SOME a
         ==> ((a = SendHelloRetryRequest \/ a = SendServerHello) /\
              ~(m = []) /\ HD m = tls_msg_server_hello) \/
             (tls_srv_after_sh (HandshakeEvent a) /\ ~(m = []) /\
              ~(HD m = tls_msg_client_hello) /\
              ~(HD m = tls_msg_server_hello))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_EVENT_OF_CMSG) THEN
  REWRITE_TAC[tls_cmsg] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `b:byte list`
    (fun th -> ASSUME_TAC th THEN
       MP_TAC(REWRITE_RULE[MATCH_MP TLS_DECODE_DECODES
                             TLS_DECODES_GET_HANDSHAKE] th)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST_ALL_TAC) THEN
  UNDISCH_TAC `tls_server_event_of F (tls_handshake (t:byte,b:byte list)) =
               SOME a` THEN
  REWRITE_TAC[tls_server_event_of] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[tls_server_handshake_event; tls_handshake; NOT_CONS_NIL; HD] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[option_INJ; option_DISTINCT] THEN
  TRY(DISCH_THEN(MP_TAC o MATCH_MP TLS_HELLO_EVENT_SHAPE) THEN STRIP_TAC) THEN
  TRY(DISCH_THEN(MP_TAC o MATCH_MP TLS_EE_EVENT_SHAPE) THEN STRIP_TAC) THEN
  TRY(DISCH_THEN(SUBST_ALL_TAC o SYM)) THEN
  ASM_REWRITE_TAC[tls_srv_after_sh; NOT_CONS_NIL; HD;
                  TLS_SERVER_RECORD_EVENT_INJECTIVE;
                  TLS_SERVER_RECORD_EVENT_DISTINCT] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  REWRITE_TAC[tls_msg_server_hello; tls_msg_client_hello;
    tls_msg_encrypted_extensions;
              tls_msg_certificate_request; tls_msg_certificate;
              tls_msg_certificate_verify; tls_msg_finished;
              tls_msg_end_of_early_data] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_IMP_RECV_NOT_HELLO = prove
 (`!m y. tls_server_event_of T m = SOME y
         ==> ~(y = SendServerHello) /\ ~(y = SendHelloRetryRequest)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_server_event_of] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:byte#byte list` ASSUME_TAC)
    (ISPEC `tls_decode tls_get_handshake m` (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_server_handshake_event; option_DISTINCT];
    MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:byte` (X_CHOOSE_THEN `body:byte list`
      SUBST_ALL_TAC)) THEN
    ASM_REWRITE_TAC[tls_server_handshake_event] THEN
    REPEAT COND_CASES_TAC THEN
    FIRST
     [REWRITE_TAC[option_DISTINCT] THEN NO_TAC;
      DISCH_THEN(MP_TAC o MATCH_MP TLS_CERT_EVENT_SHAPE) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
      DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT];
      REWRITE_TAC[option_INJ] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
      REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]]]);;

(* the event RecvClientHello is that of a ClientHello *)
let S2N_IMP_RECV_CH_MSG = prove
 (`!r m. tls_server_event_of r m = SOME RecvClientHello
         ==> ~(m = []) /\ HD m = tls_msg_client_hello`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_EVENT_OF_CMSG) THEN
  REWRITE_TAC[tls_cmsg] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `b:byte list`
    (fun th -> ASSUME_TAC th THEN
       MP_TAC(REWRITE_RULE[MATCH_MP TLS_DECODE_DECODES
                             TLS_DECODES_GET_HANDSHAKE] th)))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) SUBST_ALL_TAC) THEN
  UNDISCH_TAC `tls_server_event_of r (tls_handshake (t:byte,b:byte list)) =
               SOME RecvClientHello` THEN
  REWRITE_TAC[tls_server_event_of] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[tls_server_handshake_event; tls_handshake; NOT_CONS_NIL; HD] THEN
  DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `r:bool` BOOL_CASES_AX) THEN
  REPEAT COND_CASES_TAC THEN DISCH_TAC THEN
  FIRST [ASM_REWRITE_TAC[] THEN NO_TAC;
         FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
            rand(concl th) = `SOME RecvClientHello`)) THEN
         REWRITE_TAC[option_INJ; option_DISTINCT;
                     TLS_SERVER_EVENT_DISTINCT] THEN NO_TAC;
         ASM_MESON_TAC[TLS_CERT_EVENT_SHAPE; TLS_HELLO_EVENT_SHAPE;
                       TLS_EE_EVENT_SHAPE; TLS_SERVER_EVENT_DISTINCT]]);;

(* ------------------------------------------------------------------------- *)
(* The machine: sends, Finished messages, the ClientHello.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_IMP_EV_OF = prove
 (`!b m r. tls_ev_event (EvMsg b m) = SOME r
     ==> ?a. r = HandshakeEvent a /\ tls_server_event_of b m = SOME a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_ev_event] THEN
  STRUCT_CASES_TAC(ISPEC `tls_server_event_of b m` (cases "option")) THEN
  REWRITE_TAC[tls_opt_map; option_DISTINCT; injectivity "option"] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN EXISTS_TAC `a:tls_server_event` THEN
  REWRITE_TAC[]);;

(* a step that sends an event leaves a state with no Finished counted, and *)
(* is not the step of START                                                 *)
let S2N_IMP_SEND_STEP = prove
 (`!s a s'. tls_server_step s a s' /\
            (a = SendHelloRetryRequest \/ a = SendServerHello \/
             (?b. a = SendEncryptedExtensions b) \/
             a = SendCertificateRequest \/ a = SendCertificate \/
             a = SendCertificateVerify \/ a = SendFinished)
            ==> tls_st_nfin s = 0 /\ ~(s = S_START)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM; tls_st_nfin; TLS_SERVER_STATE_DISTINCT]
    THEN
  REPEAT GEN_TAC THEN
  MESON_TAC[TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE]);;

(* the step on RecvFinished starts from a state with a Finished counted *)
let S2N_IMP_RF_STEP = prove
 (`!s s'. tls_server_step s RecvFinished s' ==> ~(tls_st_nfin s = 0)`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM; tls_st_nfin; TLS_SERVER_EVENT_DISTINCT;
              TLS_SERVER_EVENT_INJECTIVE; TLS_SERVER_STATE_DISTINCT] THEN
  REWRITE_TAC[ARITH_RULE `~(1 = 0) /\ ~(2 = 0)`] THEN
  MESON_TAC[]);;

(* a Finished that is counted has been preceded by the server's Finished *)
let S2N_IMP_NFIN_SF = prove
 (`!es s s'. tls_server_run s es s' /\ tls_st_nfin s = 0 /\
             ~(tls_st_nfin s' = 0)
             ==> MEM SendFinished es`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; MEM] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s1:tls_server_state` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `h = SendFinished` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_ST_NFIN_STEP) THEN
  ASM_CASES_TAC `h = RecvFinished` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`s:tls_server_state`; `s1:tls_server_state`]
                 S2N_IMP_RF_STEP) THEN
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s1:tls_server_state`;
                                  `s':tls_server_state`]) THEN
    ASM_MESON_TAC[]]);;

(* the windows of the change_cipher_spec records: one sent at the end of   *)
(* the events needs a ClientHello received and no Finished sent            *)
let S2N_IMP_CCS_OK_SNOC = prove
 (`!rs seen sfin cfin.
     tls_srv_ccs_ok seen sfin cfin (APPEND rs [SendChangeCipherSpec])
     ==> (seen \/ MEM (HandshakeEvent RecvClientHello) rs) /\
         ~(sfin \/ MEM (HandshakeEvent SendFinished) rs)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; tls_srv_ccs_ok; MEM; TLS_SERVER_RECORD_EVENT_DISTINCT]
    THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`seen \/ h = HandshakeEvent RecvClientHello`;
    `sfin \/ h = HandshakeEvent SendFinished`;
    `cfin \/ h = HandshakeEvent RecvFinished`]) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* the ClientHello of a trace: the event RecvClientHello is that of a      *)
(* message of the trace                                                    *)
let S2N_IMP_CH_MSG = prove
 (`!(tr:tls_ev list) rs.
     MAP tls_ev_event tr = MAP SOME rs /\
     MEM (HandshakeEvent RecvClientHello) rs
     ==> ~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello)
                  (tls_ev_msgs tr) = [])`,
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN
    LIST_CASES_NAMED_TAC `rs:tls_server_record_event list`
      `r:tls_server_record_event` `rs':tls_server_record_event list` THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; MEM];
    GEN_TAC THEN
    LIST_CASES_NAMED_TAC `rs:tls_server_record_event list`
      `r:tls_server_record_event` `rs':tls_server_record_event list` THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11; MEM] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
        is_eq(concl th) && rand(concl th) = `r:tls_server_record_event`)) THEN
      MP_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
      DISCH_THEN(DISJ_CASES_THEN2
        (X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC))
        (X_CHOOSE_THEN `b:bool` SUBST_ALL_TAC)) THENL
       [FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_IMP_EV_OF) THEN
        REWRITE_TAC[TLS_SERVER_RECORD_EVENT_INJECTIVE] THEN
        DISCH_THEN(X_CHOOSE_THEN `a:tls_server_event` STRIP_ASSUME_TAC) THEN
        FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
          try lhand(concl th) = `RecvClientHello` with Failure _ -> false))
            THEN
        FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IMP_RECV_CH_MSG) THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[tls_ev_msgs; FILTER; NOT_CONS_NIL];
        DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `b:bool` BOOL_CASES_AX) THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
          (try rand(concl th) = `SOME (HandshakeEvent RecvClientHello)`
           with Failure _ -> false))) THEN
        REWRITE_TAC[tls_ev_event; option_INJ;
                    TLS_SERVER_RECORD_EVENT_DISTINCT]];
      FIRST_X_ASSUM(MP_TAC o SPEC `rs':tls_server_record_event list`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
      DISCH_THEN(DISJ_CASES_THEN2
        (X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC))
        (X_CHOOSE_THEN `b:bool` SUBST_ALL_TAC)) THENL
       [REWRITE_TAC[tls_ev_msgs; FILTER] THEN COND_CASES_TAC THEN
        ASM_REWRITE_TAC[NOT_CONS_NIL];
        REWRITE_TAC[tls_ev_msgs] THEN ASM_REWRITE_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* S2N_IMS_FLIGHT_FACTS.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_IMP_NFIN_OF_RUN = prove
 (`!tr rs1 s0.
     MAP tls_ev_event tr = MAP SOME rs1 /\
     tls_server_run S_START (tls_server_handshake_events rs1) s0
     ==> tls_nfin (tls_ev_msgs tr) = tls_st_nfin s0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`]
               TLS_NFIN_OF_EVENTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`tls_server_handshake_events rs1`; `S_START`;
                `s0:tls_server_state`] TLS_ST_NFIN_RUN) THEN
  ASM_REWRITE_TAC[tls_st_nfin; ADD_CLAUSES]);;

let S2N_IMP_START_CH = prove
 (`!es s0. tls_server_run S_START es s0 /\ ~(s0 = S_START)
           ==> MEM RecvClientHello es`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `es:tls_server_event list` list_CASES) THEN
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; MEM] THEN
  REPEAT GEN_TAC THENL
   [MESON_TAC[];
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> has_const_named "tls_server_step"
      (concl th))) THEN
    REWRITE_TAC[TLS_SERVER_STEP_FROM] THEN MESON_TAC[]]);;

let S2N_IMS_FLIGHT_FACTS = prove(S2N_IMS_FLIGHT_FACTS_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [(* a message *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `e:tls_ev`)) THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `m:byte list`]
                 S2N_IMP_FLIGHT_MSG) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state`
      (X_CHOOSE_THEN `rs1:tls_server_record_event list`
        (X_CHOOSE_THEN `s0:tls_server_state`
          (X_CHOOSE_THEN `a:tls_server_event` STRIP_ASSUME_TAC)))) THEN
    MP_TAC(SPECL [`m:byte list`; `a:tls_server_event`] S2N_IMP_EVENT_KIND) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[tls_srv_after_sh; TLS_SERVER_RECORD_EVENT_INJECTIVE] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `a = SendHelloRetryRequest \/ a = SendServerHello \/
        (?b. a = SendEncryptedExtensions b) \/ a = SendCertificateRequest \/
        a = SendCertificate \/ a = SendCertificateVerify \/
        a = SendFinished` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th))) THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`s0:tls_server_state`; `a:tls_server_event`;
                  `st:tls_server_state`] S2N_IMP_SEND_STEP) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`tls_g_tr g`; `rs1:tls_server_record_event list`;
                  `s0:tls_server_state`] S2N_IMP_NFIN_OF_RUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`tls_server_handshake_events rs1`; `s0:tls_server_state`]
                 S2N_IMP_START_CH) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP TLS_HEVS_MEM) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`tls_g_tr g`; `rs1:tls_server_record_event list`]
                 S2N_IMP_CH_MSG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; FILTER_APPEND; APPEND_EQ_NIL] THEN
    ARITH_TAC;
    (* a change_cipher_spec record *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `e:tls_ev`)) THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
                 S2N_IMP_FLIGHT_CCS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state`
      (X_CHOOSE_THEN `rs1:tls_server_record_event list` STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`rs1:tls_server_record_event list`; `F`; `F`; `F`]
                 S2N_IMP_CCS_OK_SNOC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`tls_g_tr g`; `rs1:tls_server_record_event list`]
                 S2N_IMP_CH_MSG) THEN
    ASM_REWRITE_TAC[TLS_EV_MSGS_APPEND_CCS] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`tls_g_tr g`; `rs1:tls_server_record_event list`;
                  `st:tls_server_state`] S2N_IMP_NFIN_OF_RUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `~(tls_st_nfin st = 0)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`tls_server_handshake_events rs1`; `S_START`;
                  `st:tls_server_state`] S2N_IMP_NFIN_SF) THEN
    ASM_REWRITE_TAC[tls_st_nfin] THEN
    DISCH_THEN(MP_TAC o MATCH_MP TLS_HEVS_MEM) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* S2N_IMS_PROT_STATE.                                                       *)
(* ------------------------------------------------------------------------- *)

(* after the ServerHello of the trace the machine is not in START or       *)
(* RECVD_CH                                                                 *)
let S2N_IMP_LATE = prove
 (`!tr rs1 s0.
     MAP tls_ev_event tr = MAP SOME rs1 /\
     tls_server_run S_START (tls_server_handshake_events rs1) s0 /\
     tls_sent_sh (tls_ev_msgs tr)
     ==> ~(s0 = S_START) /\ ~(s0 = S_RECVD_CH)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[tls_sent_sh; tls_ms_sh]) THEN
  DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tls_dec_typed tls_msg_server_hello tls_get_server_hello`;
                 `tls_ev_msgs tr`; `sh:tls_server_hello`] TLS_LAST_DEC_SOME)
                   THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m':byte list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `m':byte list`] TLS_MEM_EV_MSGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:bool` ASSUME_TAC) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                `r:bool`; `m':byte list`; `sh:tls_server_hello`]
               TLS_TRACE_SH_EVENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM SendServerHello (tls_server_handshake_events rs1)`
    ASSUME_TAC THENL
   [MP_TAC(SPECL [`rs1:tls_server_record_event list`; `SendServerHello`]
                 TLS_HEVS_MEM_REV) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`tls_server_handshake_events rs1`; `S_START`;
                `s0:tls_server_state`] TLS_SH_RUN) THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMS_PROT_STATE = prove(S2N_IMS_PROT_STATE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `m:byte list`]
               S2N_IMP_FLIGHT_MSG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state`
    (X_CHOOSE_THEN `rs1:tls_server_record_event list`
      (X_CHOOSE_THEN `s0:tls_server_state`
        (X_CHOOSE_THEN `a:tls_server_event` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`tls_g_tr g`; `rs1:tls_server_record_event list`;
                `s0:tls_server_state`] S2N_IMP_LATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s0:tls_server_state`; `a:tls_server_event`;
                `st:tls_server_state`] TLS_LATE_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`m:byte list`; `a:tls_server_event`] S2N_IMP_EVENT_KIND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[tls_msg_prot]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[tls_nonhello_msg]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`tls_g_tr g`; `HandshakeEvent a`; `EvMsg F m`;
                  `st:tls_server_state`] S2N_IMS_NEXT_AFTER_SH_A) THEN
    ASM_REWRITE_TAC[tls_ev_event; tls_opt_map] THEN
    DISCH_THEN(X_CHOOSE_THEN `rs2:tls_server_record_event list`
      (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `hs2:tls_server_event list`
        STRIP_ASSUME_TAC))) THEN
    MP_TAC(SPECL [`tls_g_tr g`; `rs2:tls_server_record_event list`;
                  `n:num`; `hs2:tls_server_event list`]
                 TLS_NEXT_AFTER_SH_B) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`s0:tls_server_state`; `a:tls_server_event`;
                `st:tls_server_state`] TLS_STEP_AFTER_SH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`tls_g_tr g`; `rs1:tls_server_record_event list`;
                `s0:tls_server_state`] S2N_IMP_NFIN_OF_RUN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[tls_flight1_state] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_st_nfin]);;

(* ------------------------------------------------------------------------- *)
(* The records written for the items, and the bytes of the wire.             *)
(* ------------------------------------------------------------------------- *)

(* nothing is written only if the items are at most one: only the last item *)
(* may be carried in part                                                  *)
let S2N_IMP_RO_NIL = prove
 (`!its. tls_ro_ok T its [] ==> its = [] \/ ?it. its = [it]`,
  GEN_TAC THEN
  LIST_CASES_NAMED_TAC `its:tls_item list` `it:tls_item`
    `its':tls_item list` THENL
   [REWRITE_TAC[];
    MP_TAC(ISPEC `it:tls_item` (cases "tls_item")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `d:byte list` SUBST_ALL_TAC)))
        THEN
    REWRITE_TAC[tls_ro_ok] THEN DISCH_THEN SUBST_ALL_TAC THEN
    REWRITE_TAC[NOT_CONS_NIL; CONS_11] THEN MESON_TAC[]]);;

(* each record has bytes on the wire *)
let S2N_IMP_WIRE_NIL = prove
 (`!(ro:tls_rec list) P c ss ms_sh sn.
     tls_wire_out P c ss ms_sh sn ro = [] ==> ro = []`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[] THEN REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
  DISCH_THEN(X_CHOOSE_THEN `t0:byte` (X_CHOOSE_THEN `x:byte list`
    (X_CHOOSE_THEN `p:bool` SUBST_ALL_TAC))) THEN
  REWRITE_TAC[tls_wire_out] THEN COND_CASES_TAC THEN
  REWRITE_TAC[APPEND_EQ_NIL; tls_plain; tls_protect; tls_record;
              NOT_CONS_NIL]);;

(* a sent message that is not empty is in a run of its own protection *)
let S2N_IMP_ITEMS_OPEN = prove
 (`!tr b d. ~(d = []) ==> ?w. MEM (ItRun b w) (tls_items b d tr)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_items; tls_flush] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:bool`; `d:byte list`] THEN DISCH_TAC THEN
  MP_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `r:bool` (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC))
    (X_CHOOSE_THEN `r:bool` SUBST_ALL_TAC)) THENL
   [DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `r:bool` BOOL_CASES_AX) THEN
    REWRITE_TAC[tls_items; COND_CLAUSES] THENL
     [ASM_REWRITE_TAC[tls_flush; MEM_APPEND; MEM] THEN MESON_TAC[];
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `tls_msg_prot m <=> b` THEN ASM_REWRITE_TAC[] THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`b:bool`; `APPEND (d:byte list) m`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[APPEND_EQ_NIL]; ALL_TAC] THEN
        MESON_TAC[];
        ASM_REWRITE_TAC[tls_flush; MEM_APPEND; MEM] THEN MESON_TAC[]]];
    DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `r:bool` BOOL_CASES_AX) THEN
    REWRITE_TAC[tls_items; COND_CLAUSES; tls_flush; MEM_APPEND] THEN
    ASM_REWRITE_TAC[MEM] THEN MESON_TAC[]]);;

(* a message that the server sent, and that is not empty, is in a run of the *)
(* items of its own protection                                               *)
let S2N_IMP_ITEMS_HAS = prove
 (`!tr b d m. MEM (EvMsg F m) tr /\ ~(m = [])
              ==> ?w. MEM (ItRun (tls_msg_prot m) w) (tls_items b d tr)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[MEM]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`b:bool`; `d:byte list`; `m:byte list`] THEN
  MP_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `r:bool` (X_CHOOSE_THEN `m':byte list` SUBST_ALL_TAC))
    (X_CHOOSE_THEN `r:bool` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[MEM; injectivity "tls_ev"] THEN STRIP_TAC THENL
   [(* the head is the message *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `m:byte list`)) THEN
    ASM_REWRITE_TAC[tls_items] THEN
    ASM_CASES_TAC `d:byte list = []` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(SPECL [`t:tls_ev list`; `tls_msg_prot m'`; `m':byte list`]
                   S2N_IMP_ITEMS_OPEN) THEN
      ASM_REWRITE_TAC[];
      ASM_CASES_TAC `tls_msg_prot m' <=> b` THEN ASM_REWRITE_TAC[] THENL
       [MP_TAC(SPECL [`t:tls_ev list`; `b:bool`; `APPEND (d:byte list) m'`]
                     S2N_IMP_ITEMS_OPEN) THEN
        ASM_REWRITE_TAC[APPEND_EQ_NIL];
        REWRITE_TAC[MEM_APPEND] THEN
        MP_TAC(SPECL [`t:tls_ev list`; `tls_msg_prot m'`; `m':byte list`]
                     S2N_IMP_ITEMS_OPEN) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[]]];
    (* a message of the rest *)
    FIRST_X_ASSUM(fun ih ->
      let pre = CONJ (ASSUME `MEM (EvMsg F m) t`)
                     (ASSUME `~(m = ([]:byte list))`) in
      MAP_EVERY (fun (bb,dd) ->
          ASSUME_TAC(MP (SPECL [bb;dd;`m:byte list`] ih) pre))
        [`b:bool`,`[]:byte list`; `b:bool`,`APPEND (d:byte list) m'`;
         `tls_msg_prot m'`,`m':byte list`]) THEN
    DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `r:bool` BOOL_CASES_AX) THEN
    REWRITE_TAC[tls_items; COND_CLAUSES; MEM_APPEND] THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term (fun t -> t = `tls_items b ([]:byte list) t`))
            (concl th))) THEN
      MESON_TAC[];
      ASM_CASES_TAC `d:byte list = []` THEN ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `tls_msg_prot m' <=> b` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[MEM_APPEND] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        can (find_term (fun t -> t = `tls_items (tls_msg_prot m') m' t`))
            (concl th))) THEN
      MESON_TAC[]];
    (* a message cannot be a change_cipher_spec record *)
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `EvMsg F m`)) THEN
    REWRITE_TAC[distinctness "tls_ev"];
    (* a change_cipher_spec record, and the message in the rest *)
    FIRST_X_ASSUM(fun ih ->
      ASSUME_TAC(MP (SPECL [`b:bool`; `[]:byte list`; `m:byte list`] ih)
        (CONJ (ASSUME `MEM (EvMsg F m) t`)
              (ASSUME `~(m = ([]:byte list))`)))) THEN
    DISJ_CASES_THEN SUBST_ALL_TAC (SPEC `r:bool` BOOL_CASES_AX) THEN
    REWRITE_TAC[tls_items; COND_CLAUSES; MEM_APPEND; MEM] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> t = `tls_items b ([]:byte list) t`))
          (concl th))) THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* S2N_IMS_OUT_NONNIL.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_IMP_DEC_NONNIL = prove
 (`!m x. tls_decode tls_get_handshake m = SOME x ==> ~(m = [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `m:byte list`)) THEN
  MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `u:byte` (X_CHOOSE_THEN `b:byte list`
    SUBST1_TAC)) THEN
  REWRITE_TAC[tls_handshake; NOT_CONS_NIL]);;

let S2N_IMP_OK_NONNIL = prove
 (`!P cfg ss ms r (m:byte list). tls_srv_ok P cfg ss ms r m ==> ~(m = [])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_ok] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_ENT_OPT_ALL_SOME) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_IMP_DEC_NONNIL o check (fun th ->
    is_eq(concl th) && has_const_named "tls_decode" (lhand(concl th)))) THEN
  REWRITE_TAC[]);;

(* the messages of a legal trace are not empty (they decode) *)
let S2N_IMP_LEGAL_NONNIL = prove
 (`!tr P cfg ss ms r (m:byte list).
     tls_srv_legal P cfg ss ms tr /\ MEM (EvMsg r m) tr ==> ~(m = [])`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `r':bool` (X_CHOOSE_THEN `m':byte list` SUBST_ALL_TAC))
    (X_CHOOSE_THEN `r':bool` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[tls_srv_legal; injectivity "tls_ev"; distinctness "tls_ev"] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `m:byte list`)) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IMP_OK_NONNIL o check (fun th ->
      has_const_named "tls_srv_ok" (concl th))) THEN REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`P:tls_prims`; `cfg:tls_cfg`;
      `ss:byte list`; `APPEND ms [m':byte list]`; `r:bool`; `m:byte list`])
        THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`P:tls_prims`; `cfg:tls_cfg`;
      `ss:byte list`; `ms:(byte list)list`; `r:bool`; `m:byte list`]) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_IMP_DEC_TYPED_HD = prove
 (`!(t:byte) (g:byte list->(A#byte list)option) m (x:A).
     tls_dec_typed t g m = SOME x ==> ~(m = []) /\ HD m = t`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `m = ([]:byte list)` THENL
   [ASM_REWRITE_TAC[TLS_DEC_TYPED_NIL; option_DISTINCT];
    ASM_CASES_TAC `HD (m:byte list) = t` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    ASM_MESON_TAC[TLS_DEC_TYPED_OTHER; option_DISTINCT]]);;

(* the ServerHello that the trace has sent *)
let S2N_IMP_SENT_SH_MSG = prove
 (`!tr rs1.
     MAP tls_ev_event tr = MAP SOME rs1 /\ tls_sent_sh (tls_ev_msgs tr)
     ==> ?m'. MEM (EvMsg F m') tr /\ ~(m' = []) /\ HD m' =
       tls_msg_server_hello`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[tls_sent_sh; tls_ms_sh]) THEN
  DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`tls_dec_typed tls_msg_server_hello tls_get_server_hello`;
                 `tls_ev_msgs tr`; `sh:tls_server_hello`] TLS_LAST_DEC_SOME)
                   THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m':byte list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `m':byte list`] TLS_MEM_EV_MSGS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:bool` ASSUME_TAC) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                `r:bool`; `m':byte list`; `sh:tls_server_hello`]
               TLS_TRACE_SH_EVENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `r = F` SUBST_ALL_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `m':byte list` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_IMP_DEC_TYPED_HD o check (fun th ->
    is_eq(concl th) && has_const_named "tls_dec_typed" (lhand(concl th)))) THEN
  REWRITE_TAC[]);;

(* nothing is in the buffer of out and nothing was sent: the items that the *)
(* records carry are at most one                                            *)
let S2N_IMP_OUT_EMPTY = prove
 (`!P cfg (g:tls_ghost).
     tls_inv_abs P cfg g /\ ~(tls_g_fl g = []) /\ tls_g_out P g = [] /\
     tls_g_S g = []
     ==> tls_items T [] (APPEND (tls_g_tr g) (tls_g_fl g)) = [] \/
         ?it. tls_items T [] (APPEND (tls_g_tr g) (tls_g_fl g)) = [it]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[tls_inv_abs; tls_inv_st; tls_srv_view] o
    check (fun th -> concl th = `tls_inv_abs P cfg g`)) THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `R0:byte list` (X_CHOOSE_THEN `hb:byte list`
      STRIP_ASSUME_TAC)) (K ALL_TAC))) THEN
  SUBGOAL_THEN `tls_srv_wire P (APPEND (tls_g_tr g) (tls_g_fl g))
                  (tls_g_ss g) (tls_g_ro g) = []` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `tls_g_out P g`)) THEN
    ASM_REWRITE_TAC[tls_g_out; tls_g_wire; LENGTH; SUB_0; SUB_LIST_LENGTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_g_ro g = ([]:tls_rec list)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `[]:byte list` &&
      (try lhand(concl th) = `tls_srv_wire P (APPEND (tls_g_tr g)
        (tls_g_fl g)) (tls_g_ss g) (tls_g_ro g)` with Failure _ -> false)))
          THEN
    REWRITE_TAC[tls_srv_wire] THEN MATCH_ACCEPT_TAC S2N_IMP_WIRE_NIL;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term (fun t -> t = `tls_ro_ok`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_ACCEPT_TAC S2N_IMP_RO_NIL);;

let S2N_IMS_OUT_NONNIL = prove(S2N_IMS_OUT_NONNIL_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THENL
   [(* a message after the ServerHello *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `e:tls_ev`)) THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `m:byte list`]
                 S2N_IMP_FLIGHT_MSG) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state`
      (X_CHOOSE_THEN `rs1:tls_server_record_event list`
        (X_CHOOSE_THEN `s0:tls_server_state`
          (X_CHOOSE_THEN `a:tls_server_event` STRIP_ASSUME_TAC)))) THEN
    MP_TAC(SPECL [`tls_g_tr g`; `rs1:tls_server_record_event list`]
                 S2N_IMP_SENT_SH_MSG) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `m1:byte list` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `m:byte list`]
                 S2N_IMS_PROT_STATE) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
                 S2N_IMP_OUT_EMPTY) THEN
    ASM_REWRITE_TAC[NOT_CONS_NIL] THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(m:byte list = [])` ASSUME_TAC THENL
     [MP_TAC(ASSUME `tls_nonhello_msg m`) THEN
      REWRITE_TAC[tls_nonhello_msg] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `tls_msg_prot m1 <=> F` ASSUME_TAC THENL
     [REWRITE_TAC[tls_msg_prot] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?w. MEM (ItRun F w) (tls_items T [] (tls_g_tr g))`
      STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`tls_g_tr g`; `T`; `[]:byte list`; `m1:byte list`]
        S2N_IMP_ITEMS_HAS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`tls_g_tr g`; `T`; `[]:byte list`; `m:byte list`]
      S2N_IMS_ITEMS_NEW) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THENL
     [(* the message joins the last run, which is the unprotected one *)
      SUBGOAL_THEN `its0:tls_item list = []` ASSUME_TAC THENL
       [MP_TAC(ASSUME `tls_items true [] (APPEND (tls_g_tr g)
          [EvMsg false m]) = [] \/
          (?it. tls_items true [] (APPEND (tls_g_tr g) [EvMsg false m]) =
                [it])`) THEN
        REWRITE_TAC[ASSUME `tls_items true [] (APPEND (tls_g_tr g)
          [EvMsg false m]) = APPEND its0 [ItRun p (APPEND w' m)]`] THEN
        STRUCT_CASES_TAC(ISPEC `its0:tls_item list` list_CASES) THEN
        REWRITE_TAC[APPEND; NOT_CONS_NIL; CONS_11; APPEND_EQ_NIL];
        ALL_TAC] THEN
      MP_TAC(ASSUME `MEM (ItRun false w)
                         (tls_items true [] (tls_g_tr g))`) THEN
      REWRITE_TAC[ASSUME `tls_items true [] (tls_g_tr g) =
                          APPEND its0 [ItRun p w']`;
                  ASSUME `its0:tls_item list = []`; APPEND; MEM;
                  injectivity "tls_item"] THEN
      MP_TAC(ASSUME `p <=> tls_msg_prot m`) THEN
      MP_TAC(ASSUME `tls_msg_prot m`) THEN
      CONV_TAC TAUT;
      (* the message makes a new run after the unprotected one *)
      MP_TAC(ASSUME `MEM (ItRun false w)
                         (tls_items true [] (tls_g_tr g))`) THEN
      MP_TAC(ASSUME `tls_items true [] (APPEND (tls_g_tr g) [EvMsg false m]) =
          [] \/
          (?it. tls_items true [] (APPEND (tls_g_tr g) [EvMsg false m]) =
                [it])`) THEN
      REWRITE_TAC[ASSUME `tls_items true [] (APPEND (tls_g_tr g)
          [EvMsg false m]) = APPEND (tls_items true [] (tls_g_tr g))
          [ItRun (tls_msg_prot m) m]`] THEN
      SPEC_TAC(`tls_items true [] (tls_g_tr g)`, `x:tls_item list`) THEN
      GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:tls_item list` list_CASES) THEN
      REWRITE_TAC[MEM; APPEND; NOT_CONS_NIL; CONS_11; APPEND_EQ_NIL]];
    (* a change_cipher_spec after a message *)
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `e:tls_ev`)) THEN
    SUBGOAL_THEN `MEM (EvMsg false m) (APPEND (tls_g_tr g) (tls_g_fl g))`
      ASSUME_TAC THENL
     [REWRITE_TAC[MEM_APPEND] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(m:byte list = [])` ASSUME_TAC THENL
     [MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
                   S2N_IMP_INV_ORDER) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` (fun th ->
        ACCEPT_TAC(MATCH_MP (SPEC_ALL S2N_IMP_LEGAL_NONNIL)
          (CONJ (CONJUNCT1 th) (ASSUME `MEM (EvMsg false m)
            (APPEND (tls_g_tr g) (tls_g_fl g))`)))));
      ALL_TAC] THEN
    SUBGOAL_THEN `?w. MEM (ItRun (tls_msg_prot m) w)
                      (tls_items T [] (tls_g_tr g))` STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`tls_g_tr g`; `T`; `[]:byte list`; `m:byte list`]
        S2N_IMP_ITEMS_HAS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
                 S2N_IMP_OUT_EMPTY) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[NOT_CONS_NIL]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `tls_g_fl g = [EvCcs false]`;
                TLS_ITEMS_APPEND_CCS_F] THEN
    MP_TAC(ASSUME `MEM (ItRun (tls_msg_prot m) w)
                       (tls_items true [] (tls_g_tr g))`) THEN
    SPEC_TAC(`tls_items true [] (tls_g_tr g)`, `x:tls_item list`) THEN
    GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `x:tls_item list` list_CASES) THEN
    REWRITE_TAC[MEM; APPEND; NOT_CONS_NIL; CONS_11; APPEND_EQ_NIL] THEN
    MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* S2N_IMS_CCS_AFTER_MSG and S2N_IMS_CCS_MSG_OF_INV.                         *)
(* ------------------------------------------------------------------------- *)

(* two lists that end in one element are equal if the lists are *)
let S2N_IMP_SNOC_EQ = prove
 (`!(l1:A list) l2 a b. APPEND l1 [a] = APPEND l2 [b] ==> l1 = l2 /\ a = b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `BUTLAST:A list->A list`) THEN
    REWRITE_TAC[BUTLAST_APPEND; BUTLAST; NOT_CONS_NIL; APPEND_NIL;
                COND_CLAUSES; EQ_REFL];
    FIRST_X_ASSUM(MP_TAC o AP_TERM `LAST:A list->A`) THEN
    REWRITE_TAC[LAST_APPEND; LAST; NOT_CONS_NIL; COND_CLAUSES; EQ_REFL]]);;

let S2N_IMS_SENT_OF_EVENT = prove
 (`!tr x. MEM (SOME x) (MAP tls_ev_event tr) /\
          (x = HandshakeEvent SendServerHello \/
           x = HandshakeEvent SendHelloRetryRequest)
          ==> ?m. MEM (EvMsg F m) tr`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM_MAP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `e:tls_ev` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  DISJ_CASES_THEN2
    (X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC))
    (X_CHOOSE_THEN `b:bool` SUBST_ALL_TAC)
    (ISPEC `e:tls_ev` (cases "tls_ev")) THENL
   [(* a message: a received one is not a ServerHello *)
    MP_TAC(MATCH_MP S2N_IMP_EV_OF (SYM(ASSUME
      `SOME x = tls_ev_event (EvMsg b m)`))) THEN
    DISCH_THEN(X_CHOOSE_THEN `a:tls_server_event` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `x:tls_server_record_event`)) THEN
    DISJ_CASES_THEN SUBST_ALL_TAC (ISPEC `b:bool` BOOL_CASES_AX) THENL
     [MP_TAC(SPECL [`m:byte list`; `a:tls_server_event`]
                   S2N_IMP_RECV_NOT_HELLO) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(ASSUME `HandshakeEvent a = HandshakeEvent SendServerHello \/
                     HandshakeEvent a = HandshakeEvent SendHelloRetryRequest`)
      THEN REWRITE_TAC[TLS_SERVER_RECORD_EVENT_INJECTIVE] THEN MESON_TAC[];
      EXISTS_TAC `m:byte list` THEN FIRST_ASSUM ACCEPT_TAC];
    (* a change_cipher_spec record *)
    DISJ_CASES_THEN SUBST_ALL_TAC (ISPEC `b:bool` BOOL_CASES_AX) THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o REWRITE_RULE[tls_ev_event; option_INJ] o
      check (fun th -> is_eq(concl th) &&
        lhand(concl th) = `SOME (x:tls_server_record_event)`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_disj(concl th))) THEN
    REWRITE_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT]]);;

let S2N_IMS_CCS_GEN = prove
 (`!tr es.
     tls_no_rccs (MAP tls_ev_event (APPEND tr [EvCcs F])) = MAP SOME es
     ==> ~(es = []) /\ LAST es = SendChangeCipherSpec /\
         ((MEM (HandshakeEvent SendServerHello) (BUTLAST es) \/
           MEM (HandshakeEvent SendHelloRetryRequest) (BUTLAST es))
          ==> ?m. MEM (EvMsg F m) tr)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MAP_APPEND; MAP; S2N_ENT_NO_RCCS_APPEND; tls_ev_event;
              S2N_ENT_NO_RCCS_SING; TLS_SERVER_RECORD_EVENT_DISTINCT;
              COND_CLAUSES] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(es:tls_server_record_event list = [])` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `APPEND (tls_no_rccs (MAP tls_ev_event tr))
                        [SOME SendChangeCipherSpec] = MAP SOME []` THEN
    REWRITE_TAC[MAP; APPEND_EQ_NIL; NOT_CONS_NIL];
    ALL_TAC] THEN
  SUBGOAL_THEN `?es1 z. es = APPEND es1 [z:tls_server_record_event]`
    (X_CHOOSE_THEN `es1:tls_server_record_event list`
      (X_CHOOSE_THEN `z:tls_server_record_event` SUBST_ALL_TAC)) THENL
   [MAP_EVERY EXISTS_TAC [`BUTLAST (es:tls_server_record_event list)`;
                          `LAST (es:tls_server_record_event list)`] THEN
    FIRST_ASSUM(ACCEPT_TAC o SYM o MATCH_MP APPEND_BUTLAST_LAST);
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_IMP_SNOC_EQ o
    REWRITE_RULE[MAP_APPEND; MAP] o
    check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `APPEND (tls_no_rccs (MAP tls_ev_event tr))
                                [SOME SendChangeCipherSpec]`)) THEN
  REWRITE_TAC[option_INJ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST_ALL_TAC o SYM)) THEN
  REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; LAST_APPEND; LAST;
              BUTLAST_APPEND; BUTLAST; APPEND_NIL; COND_CLAUSES; EQ_REFL] THEN
  SUBGOAL_THEN `!y. MEM y es1 ==> MEM (SOME y) (MAP tls_ev_event tr)`
    ASSUME_TAC THENL
   [X_GEN_TAC `y:tls_server_record_event` THEN DISCH_TAC THEN
    SUBGOAL_THEN `MEM (SOME y) (tls_no_rccs (MAP tls_ev_event tr))`
      MP_TAC THENL
     [ASM_REWRITE_TAC[MEM_MAP; option_INJ] THEN ASM_MESON_TAC[];
      REWRITE_TAC[tls_no_rccs; MEM_FILTER] THEN MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN (fun th ->
    MATCH_MP_TAC S2N_IMS_SENT_OF_EVENT THEN
    FIRST [EXISTS_TAC `HandshakeEvent SendServerHello` THEN
           CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ACCEPT_TAC th;
                           DISJ1_TAC THEN REFL_TAC];
           EXISTS_TAC `HandshakeEvent SendHelloRetryRequest` THEN
           CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ACCEPT_TAC th;
                           DISJ2_TAC THEN REFL_TAC]])));;

(* one position (t, mn) of the rows: the events of the first mn + 1 entries *)
(* of the row end with the change_cipher_spec record of the server, after a *)
(* ServerHello or a HelloRetryRequest                                       *)

let s2n_ims_ccsmsg_case t mn : tactic =
  CONV_TAC S2N_ENT_CONV THEN
  REWRITE_TAC[s2n_ent_rel_th t (mn + 1)] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_IMS_CCS_GEN) THEN
  REWRITE_TAC[LAST; BUTLAST; MEM; NOT_CONS_NIL; COND_CLAUSES; EQ_REFL;
              TLS_SERVER_RECORD_EVENT_DISTINCT;
              TLS_SERVER_RECORD_EVENT_INJECTIVE;
              TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE];;

let S2N_IMS_CCS_AFTER_MSG = prove(S2N_IMS_CCS_AFTER_MSG_STMT,
  S2N_ENT_TYPES_TAC s2n_ims_ccsmsg_case);;

(* the position facts of a change_cipher_spec of the server in flight: the *)
(* state machine is the one of TLS 1.3 (the relation of the other one has *)
(* no events), and the position is a position of the rows 35 and 51        *)
let S2N_IMP_POS_CCS = prove
 (`!sm t mn (tr:tls_ev list).
     s2n_rel_progress sm t (mn + 1) (APPEND tr [EvCcs F]) /\
     (sm = 2 ==> (t = 35 \/ t = 51) /\
                 mn < LENGTH (tls13_handshake_gcc13_O2 t))
     ==> ?m. MEM (EvMsg F m) tr`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `sm = 2` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      has_const_named "s2n_rel_progress" (concl th))) THEN
    REWRITE_TAC[s2n_rel_progress] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MATCH_MP_TAC S2N_IMS_CCS_AFTER_MSG THEN
  EXISTS_TAC `t:num` THEN EXISTS_TAC `mn:num` THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_IMS_CCS_MSG_OF_INV = prove(S2N_IMS_CCS_MSG_OF_INV_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_fields_in; s2n_srv_fl_pos; NOT_CONS_NIL; LET_DEF;
              LET_END_DEF] THEN
  STRIP_TAC THEN
  ASM_MESON_TAC[S2N_IMP_POS_CCS]);;
