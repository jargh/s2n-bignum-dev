(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Regression checks of the definitions of the top-level theorem: one        *)
(* theorem or check for each item of the second and the third independent    *)
(* review (TOPLEVEL_DESIGN.md, section 9) and for the findings of the        *)
(* negative conformance run, on the abstract layer. The lines T128 <id> and  *)
(* T137 <id> print PASS or FAIL; every theorem is proved without hypotheses  *)
(* (the two Finished checks of the examples are theorems of the SHA-256 of   *)
(* tls13_sha256.ml, or antecedents of the generic statements).               *)
(* ========================================================================= *)

needs "common/tls13_server_machine_kats.ml";;
needs "common/tls13_server_lemmas.ml";;

(* ========================================================================= *)
(* a128, item 1.1 (exit and maximal traces): lemmas.                         *)
(* A. a server that is waiting for the client, after a non-empty exchange,   *)
(*    has sent something: the wire of such a view is not empty.              *)
(* ========================================================================= *)

let TLS_WIRE_OUT_NONEMPTY = prove
 (`!P c ss ms_sh sn (ro:tls_rec list).
     ~(ro = []) ==> ~(tls_wire_out P c ss ms_sh sn ro = [])`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ro:tls_rec list` list_CASES) THEN
  REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_wire_out] THEN COND_CASES_TAC THEN
  REWRITE_TAC[tls_protect; tls_plain; tls_record; APPEND; NOT_CONS_NIL]);;

let TLS_RO_OK_NONEMPTY = prove
 (`!its (ro:tls_rec list). ~(its = []) /\ tls_ro_ok F its ro ==> ~(ro = [])`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `its:tls_item list` list_CASES) THEN
  REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_item` (cases "tls_item")) THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ro:tls_rec list` list_CASES) THEN
  REWRITE_TAC[tls_ro_ok; NOT_CONS_NIL]);;

let tls_ev_DISTINCT = distinctness "tls_ev";;

let tls_ev_INJ = injectivity "tls_ev";;

let TLS_ITEMS_NONEMPTY_D = prove
 (`!tr b d. ~(d = []) ==> ~(tls_items b d tr = [])`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_items; tls_flush] THEN REPEAT GEN_TAC THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[NOT_CONS_NIL];
    MP_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (X_CHOOSE_THEN `r:bool` (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC))
      (X_CHOOSE_THEN `r:bool` SUBST_ALL_TAC)) THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tls_items] THEN
    ASM_CASES_TAC `r:bool` THEN ASM_REWRITE_TAC[] THEN
    TRY(REWRITE_TAC[tls_flush; APPEND; APPEND_EQ_NIL; NOT_CONS_NIL] THEN
        ASM_REWRITE_TAC[NOT_CONS_NIL] THEN NO_TAC) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[APPEND_EQ_NIL];
      REWRITE_TAC[tls_flush; APPEND; NOT_CONS_NIL; APPEND_EQ_NIL] THEN
      ASM_REWRITE_TAC[NOT_CONS_NIL]]]);;

let TLS_ITEMS_NONEMPTY_SEND = prove
 (`!tr b. (?m. MEM (EvMsg F m) tr /\ ~(m = [])) ==> ~(tls_items b [] tr = [])`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MEM] THEN MESON_TAC[];
    MP_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (X_CHOOSE_THEN `r:bool` (X_CHOOSE_THEN `m':byte list` SUBST_ALL_TAC))
      (X_CHOOSE_THEN `r:bool` SUBST_ALL_TAC)) THEN
    GEN_TAC THEN REWRITE_TAC[tls_items; MEM; tls_ev_INJ; tls_ev_DISTINCT] THENL
     [ASM_CASES_TAC `r:bool` THENL
       [ASM_REWRITE_TAC[tls_flush; APPEND];
        ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `m':byte list = []` THENL
         [ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
           [ASM_MESON_TAC[];
            FIRST_X_ASSUM(MP_TAC o SPEC `tls_msg_prot []`) THEN ANTS_TAC THENL
             [EXISTS_TAC `m:byte list` THEN ASM_REWRITE_TAC[];
              ASM_REWRITE_TAC[]]];
          STRIP_TAC THEN MATCH_MP_TAC TLS_ITEMS_NONEMPTY_D THEN
          ASM_REWRITE_TAC[]]];
      ASM_CASES_TAC `r:bool` THEN
      ASM_REWRITE_TAC[tls_flush; APPEND; NOT_CONS_NIL]]]);;

(* ========================================================================= *)
(* B. a legal trace that is not empty and ends in a state where the server   *)
(*    waits has sent a message                                              *)
(* ========================================================================= *)

let TLS_EV_RECV_SHAPE = prove
 (`!m e. tls_server_event_of T m = SOME e
         ==> e = RecvClientHello \/ e = RecvEndOfEarlyData \/
             (?b. e = RecvCertificate b) \/ e = RecvCertificateVerify \/
             e = RecvFinished`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[tls_server_event_of] THEN
  SPEC_TAC(`tls_decode tls_get_handshake m`,`xo:(byte#byte list)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_server_handshake_event;
              option_DISTINCT] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ] THEN
  TRY(DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN NO_TAC) THEN
  SPEC_TAC(`tls_decode tls_get_certificate p2`,
           `co:(byte list#(byte list#tls_exts)list)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM;
              tls_server_certificate_event; option_DISTINCT; option_INJ] THEN
  GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT; TLS_SERVER_EVENT_INJECTIVE] THEN
  MESON_TAC[]);;

let TLS_EV_RECV_NOT_SEND = prove
 (`!m e. tls_server_event_of T m = SOME e
         ==> ~(e = SendHelloRetryRequest) /\ ~(e = SendServerHello)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TLS_EV_RECV_SHAPE) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]);;

let TLS_OPT_MAP_HS = prove
 (`!y a. tls_opt_map HandshakeEvent y = SOME (HandshakeEvent a)
         ==> y = SOME a`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_opt_map; option_DISTINCT; option_INJ;
              TLS_SERVER_RECORD_EVENT_INJECTIVE]);;

let MEM_MAP_SOME = prove
 (`!(f:A->B option) l rs r. MAP f l = MAP SOME rs /\ MEM r rs
        ==> ?x. MEM x l /\ f x = SOME r`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[MAP] THEN GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:B list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; MEM];
    GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:B list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; MEM; CONS_11; option_INJ] THEN
    REPEAT STRIP_TAC THENL
     [EXISTS_TAC `h:A` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPECL [`t':B list`; `r:B`]) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;

(* the run from the state after the ClientHello: the first event is a send *)
let TLS_RUN_RECVD_CH = prove
 (`!es st. tls_server_run S_RECVD_CH es st /\ ~(st = S_RECVD_CH)
           ==> ?a es'. es = CONS a es' /\
                       (a = SendHelloRetryRequest \/ a = SendServerHello)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `es:tls_server_event list` list_CASES) THEN
  REWRITE_TAC[TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM] THEN
  MESON_TAC[NOT_CONS_NIL; TLS_SERVER_STATE_DISTINCT]);;

let TLS_CASES_LIST_TAC t1 h tl' =
  DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN h (X_CHOOSE_THEN tl' SUBST_ALL_TAC))
    (ISPEC t1 list_CASES);;

let TLS_TRACE_SEND = prove
 (`!P cfg ss tr st.
     tls_srv_trace P cfg ss tr st /\ ~(tr = []) /\ tls_srv_waits st
     ==> ?m. MEM (EvMsg F m) tr /\ ~(m = [])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (K ALL_TAC)
      (X_CHOOSE_THEN `rs:tls_server_record_event list` STRIP_ASSUME_TAC))
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  TLS_CASES_LIST_TAC `tr:tls_ev list` `e:tls_ev` `tr1:tls_ev list` THENL
   [UNDISCH_TAC `~([]:tls_ev list = [])` THEN REWRITE_TAC[]; ALL_TAC] THEN
  TLS_CASES_LIST_TAC `rs:tls_server_record_event list`
                     `r:tls_server_record_event`
                     `rs1:tls_server_record_event list` THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[MAP; NOT_CONS_NIL]) THEN FIRST_ASSUM CONTR_TAC;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MAP; CONS_11]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPEC `r:tls_server_record_event` (cases "tls_server_record_event"))
    THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
    (fun th -> if is_exists(concl th)
               then X_CHOOSE_THEN `a:tls_server_event` SUBST_ALL_TAC th
               else SUBST_ALL_TAC th)) THENL
   [ALL_TAC;
    UNDISCH_TAC `tls_srv_ccs_ok F F F (CONS SendChangeCipherSpec rs1)` THEN
    REWRITE_TAC[tls_srv_ccs_ok];
    UNDISCH_TAC `tls_srv_ccs_ok F F F (CONS RecvChangeCipherSpec rs1)` THEN
    REWRITE_TAC[tls_srv_ccs_ok; TLS_SERVER_RECORD_EVENT_DISTINCT]] THEN
  UNDISCH_TAC `tls_server_run S_START (tls_server_handshake_events
                (CONS (HandshakeEvent a) rs1)) st` THEN
  REWRITE_TAC[TLS_HEVS_CONS; tls_server_record_handshake; APPEND;
              TLS_SERVER_RUN_CLAUSES; TLS_SERVER_STEP_FROM] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if concl th = `s' = S_RECVD_CH`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  SUBGOAL_THEN `~(st = S_RECVD_CH)` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_srv_waits st` THEN REWRITE_TAC[tls_srv_waits] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[TLS_SERVER_STATE_DISTINCT];
    ALL_TAC] THEN
  MP_TAC(SPECL [`tls_server_handshake_events rs1`; `st:tls_server_state`]
               TLS_RUN_RECVD_CH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a2:tls_server_event`
    (X_CHOOSE_THEN `es':tls_server_event list`
      (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  SUBGOAL_THEN `MEM (HandshakeEvent a2) rs1` ASSUME_TAC THENL
   [MATCH_MP_TAC TLS_HEVS_MEM THEN ASM_REWRITE_TAC[MEM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`tls_ev_event`; `tr1:tls_ev list`;
                 `rs1:tls_server_record_event list`;
                 `HandshakeEvent a2`] MEM_MAP_SOME) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:tls_ev` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `x:tls_ev` (cases "tls_ev")) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `b:bool` (X_CHOOSE_THEN `m':byte list` SUBST_ALL_TAC))
    (X_CHOOSE_THEN `b:bool` SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC `tls_ev_event (EvMsg b m') = SOME (HandshakeEvent a2)` THEN
    REWRITE_TAC[tls_ev_event] THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP TLS_OPT_MAP_HS) THEN
    ASM_CASES_TAC `b:bool` THENL
     [UNDISCH_TAC `tls_server_event_of b m' = SOME a2` THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP TLS_EV_RECV_NOT_SEND) THEN
      UNDISCH_TAC `a2 = SendHelloRetryRequest \/ a2 = SendServerHello` THEN
      MESON_TAC[];
      SUBGOAL_THEN `b = F` SUBST_ALL_TAC THENL
       [UNDISCH_TAC `~b` THEN CONV_TAC TAUT; ALL_TAC] THEN
      EXISTS_TAC `m':byte list` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[MEM]; ALL_TAC] THEN
      DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `tls_server_event_of F [] = SOME a2` THEN
      REWRITE_TAC[TLS_EVENT_OF_NIL; option_DISTINCT]];
    UNDISCH_TAC `tls_ev_event (EvCcs b) = SOME (HandshakeEvent a2)` THEN
    BOOL_CASES_TAC `b:bool` THEN
    REWRITE_TAC[tls_ev_event; option_INJ; TLS_SERVER_RECORD_EVENT_DISTINCT]]);;

let TLS_VIEW_WAIT_FLIGHT = prove
 (`!P cfg ss tr ri ro R rest S pend st.
     tls_srv_view P cfg ss tr ri ro R rest S pend st F /\
     ~(tr = []) /\ tls_srv_waits st
     ==> ~(tls_srv_wire P tr ss ro = [])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `R0:byte list` (X_CHOOSE_THEN `hb:byte list`
       STRIP_ASSUME_TAC))
    STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `st:tls_server_state`] TLS_TRACE_SEND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:byte list` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(tls_items T [] tr = [])` ASSUME_TAC THENL
   [MATCH_MP_TAC TLS_ITEMS_NONEMPTY_SEND THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ro:tls_rec list = [])` ASSUME_TAC THENL
   [MATCH_MP_TAC TLS_RO_OK_NONEMPTY THEN
    EXISTS_TAC `tls_items T [] tr` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tls_srv_wire] THEN MATCH_MP_TAC TLS_WIRE_OUT_NONEMPTY THEN
  ASM_REWRITE_TAC[]);;

let W23_22 = prove
 (`~(word 23:byte = word 22)`,
  CONV_TAC(RAND_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let WI_SINGLE = prove
 (`!P c ss ms sn ri R0 rest v (D:byte list).
     tls_wire_in P c ss ms sn ri R0 /\
     APPEND R0 rest = tls_record(word 22,v,D) /\ LENGTH D < 65536
     ==> (ri = [] /\ R0 = []) \/
         (ri = [TlsRec (word 22) D F] /\ R0 = tls_record(word 22,v,D) /\
          rest = [])`,
  REPEAT GEN_TAC THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `h:tls_rec` (X_CHOOSE_THEN `rs:tls_rec list` SUBST_ALL_TAC))
    (ISPEC `ri:tls_rec list` list_CASES) THENL
   [REWRITE_TAC[TLS_WIRE_IN_NIL2] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  DISCH_THEN(X_CHOOSE_THEN `ty:byte` (X_CHOOSE_THEN `dd:byte list`
    (X_CHOOSE_THEN `pr:bool` SUBST_ALL_TAC))) THEN
  REWRITE_TAC[tls_wire_in] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `r:byte list` (X_CHOOSE_THEN `R':byte list`
       (CONJUNCTS_THEN2 ASSUME_TAC
         (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `pr:bool` THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[COND_CLAUSES; tls_unprotect] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `e:byte list` (X_CHOOSE_THEN `inner:byte list`
        (X_CHOOSE_THEN `pad:num` STRIP_ASSUME_TAC))) ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> try fst(dest_const t) = "tls_get_ciphertext"
                               with _ -> false)) (concl th))) THEN
    REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_CIPHERTEXT;
                tls_ciphertext_wf; tls_bounded] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `APPEND (tls_record(word 23:byte,word 771:int16,e))
                         (APPEND (R':byte list) rest) =
                  APPEND (tls_record(word 22:byte,v,D)) []` ASSUME_TAC THENL
     [UNDISCH_TAC `APPEND R0 rest = tls_record (word 22:byte,v,D)` THEN
      ASM_REWRITE_TAC[APPEND_NIL; GSYM APPEND_ASSOC]; ALL_TAC] THEN
    MP_TAC(SPECL [`word 23:byte`; `word 771:int16`; `e:byte list`;
                  `APPEND (R':byte list) rest`; `word 22:byte`;
                  `v:int16`; `D:byte list`; `[]:byte list`]
                 TLS_RECORD_PREFIX_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[W23_22];
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[COND_CLAUSES] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `v':int16` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    SUBGOAL_THEN `APPEND (tls_record(ty:byte,v':int16,dd))
                         (APPEND (R':byte list) rest) =
                  APPEND (tls_record(word 22:byte,v,D)) []` ASSUME_TAC THENL
     [UNDISCH_TAC `APPEND R0 rest = tls_record (word 22:byte,v,D)` THEN
      ASM_REWRITE_TAC[APPEND_NIL; GSYM APPEND_ASSOC]; ALL_TAC] THEN
    MP_TAC(SPECL [`ty:byte`; `v':int16`; `dd:byte list`;
                  `APPEND (R':byte list) rest`; `word 22:byte`;
                  `v:int16`; `D:byte list`; `[]:byte list`]
                 TLS_RECORD_PREFIX_EQ) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `R':byte list = [] /\ rest:byte list = []`
      STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `APPEND (R':byte list) rest = []` THEN
      REWRITE_TAC[APPEND_EQ_NIL]; ALL_TAC] THEN
    SUBGOAL_THEN `rs:tls_rec list = []` ASSUME_TAC THENL
     [UNDISCH_TAC `tls_wire_in P c ss ms sn rs R'` THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o MATCH_MP TLS_WIRE_IN_NIL) THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISJ2_TAC THEN ASM_REWRITE_TAC[APPEND_NIL]]);;

let TLS_VIEW_NO_RI = prove
 (`!P cfg ss tr ro R rest S pend st part.
     tls_srv_view P cfg ss tr [] ro R rest S pend st part
     ==> tr = [] /\ ro = [] /\ S = [] /\ pend = []`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list`
    (X_CHOOSE_THEN `hb:byte list` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `tr:tls_ev list = []` ASSUME_TAC THENL
   [DISJ_CASES_THEN2 ACCEPT_TAC
      (X_CHOOSE_THEN `e:tls_ev` (X_CHOOSE_THEN `tr1:tls_ev list`
        SUBST_ALL_TAC)) (ISPEC `tr:tls_ev list` list_CASES) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP TLS_TRACE_FIRST) THEN
    DISCH_THEN(X_CHOOSE_THEN `m:byte list` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `tls_in_hs [] =
                 APPEND (ITLIST APPEND (tls_ev_recv_msgs
                           (CONS (EvMsg T m) tr1)) [])
                        (APPEND pend hb)` THEN
    REWRITE_TAC[tls_in_hs; tls_ev_recv_msgs; ITLIST] THEN
    DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[APPEND_EQ_NIL] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `pend:byte list = []` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_in_hs [] =
                 APPEND (ITLIST APPEND (tls_ev_recv_msgs []) [])
                        (APPEND pend hb)` THEN
    REWRITE_TAC[tls_in_hs; tls_ev_recv_msgs; ITLIST; APPEND] THEN
    DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[APPEND_EQ_NIL] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ro:tls_rec list = []` ASSUME_TAC THENL
   [DISJ_CASES_THEN2 ACCEPT_TAC
      (X_CHOOSE_THEN `r:tls_rec` (X_CHOOSE_THEN `rs:tls_rec list`
        SUBST_ALL_TAC)) (ISPEC `ro:tls_rec list` list_CASES) THEN
    UNDISCH_TAC `tls_ro_ok part (tls_items T [] []) (CONS r rs)` THEN
    REWRITE_TAC[tls_items; tls_flush; tls_ro_ok];
    ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  UNDISCH_TAC `tls_is_prefix S (tls_srv_wire P [] ss [])` THEN
  REWRITE_TAC[tls_srv_wire; tls_wire_out; tls_is_prefix; APPEND_EQ_NIL] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let TLS_APPEND_SING = prove
 (`!(l:A list) x y. APPEND l [x] = [y] <=> l = [] /\ x = y`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `l:A list` list_CASES) THEN
  REWRITE_TAC[APPEND; CONS_11; NOT_CONS_NIL; APPEND_EQ_NIL] THEN
  MESON_TAC[]);;

let TLS_MSG_CH_CMSG = prove
 (`!m ch. tls_msg_ch m = SOME ch ==> tls_cmsg m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_msg_ch; tls_cmsg] THEN
  SPEC_TAC(`tls_decode tls_get_handshake m`,`xo:(byte#byte list)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_msg_ch_aux;
              option_DISTINCT; option_INJ] THEN
  MESON_TAC[]);;

let TLS_VIEW_SINGLE = prove
 (`!P cfg ss tr ri ro rest S pend st part v (D:byte list).
     tls_srv_view P cfg ss tr ri ro (tls_record(word 22,v,D)) rest S pend st
                  part /\
     LENGTH D < 65536
     ==> (ri = [] /\ tr = [] /\ ro = [] /\ S = [] /\ pend = [] /\
          rest = tls_record(word 22,v,D)) \/
         (ri = [TlsRec (word 22) D F] /\ rest = [] /\
          ?hb. D = APPEND (ITLIST APPEND (tls_ev_recv_msgs tr) [])
                          (APPEND pend hb) /\
               tls_hs_incomplete hb /\ tls_srv_trace P cfg ss tr st)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> ASSUME_TAC th THEN MP_TAC(REWRITE_RULE[tls_srv_view] th))
    ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list`
    (X_CHOOSE_THEN `hb:byte list` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`P:tls_prims`; `tls_ms_suite (tls_ev_msgs tr)`;
                `ss:byte list`; `tls_sh_prefix (tls_ev_msgs tr)`; `0`;
                `ri:tls_rec list`; `R0:byte list`; `rest:byte list`;
                `v:int16`; `D:byte list`] WI_SINGLE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC)
    (CONJUNCTS_THEN2 SUBST_ALL_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))
  THENL
   [DISJ1_TAC THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                  `tr:tls_ev list`; `ro:tls_rec list`;
                  `tls_record(word 22:byte,v,D)`; `rest:byte list`;
                  `S:byte list`; `pend:byte list`; `st:tls_server_state`;
                  `part:bool`] TLS_VIEW_NO_RI) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `tls_record (word 22:byte,v,D) = APPEND [] rest` THEN
    REWRITE_TAC[APPEND] THEN MESON_TAC[];
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `hb:byte list` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `tls_in_hs [TlsRec (word 22) D F] =
                 APPEND (ITLIST APPEND (tls_ev_recv_msgs tr) [])
                        (APPEND pend hb)` THEN
    REWRITE_TAC[tls_in_hs; APPEND_NIL]]);;

let TLS_HS_INC_NIL = prove(`tls_hs_incomplete []`,
  REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH]);;

let tls_rec_INJ = injectivity "tls_rec";;

let W20_22 = prove(`~(word 20:byte = word 22)`,
  CONV_TAC(RAND_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let W21_22 = prove(`~(word 21:byte = word 22)`, CONV_TAC WORD_REDUCE_CONV);;
let W23_22 = prove(`~(word 23:byte = word 22)`, CONV_TAC WORD_REDUCE_CONV);;

(* The class X14 (tls_x14) is empty for a single record: the view has no or *)
(* one record, not 2^64 protected ones.                                      *)

let TLS_X14_NOT_SINGLE = prove
 (`!P cfg v (D:byte list) S.
     LENGTH D < 65536 ==> ~tls_x14 P cfg (tls_record(word 22,v,D)) S`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tls_x14] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
    (X_CHOOSE_THEN `ri:tls_rec list` (X_CHOOSE_THEN `ro:tls_rec list`
    (X_CHOOSE_THEN `rest:byte list` (X_CHOOSE_THEN `st:tls_server_state`
    (X_CHOOSE_THEN `S0:byte list` STRIP_ASSUME_TAC))))))) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                `rest:byte list`; `S0:byte list`; `[]:byte list`;
                `st:tls_server_state`; `F`; `v:int16`; `D:byte list`]
               TLS_VIEW_SINGLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `2 EXP 64 <= tls_n_prot ri` THEN
  ASM_REWRITE_TAC[tls_n_prot; COND_CLAUSES; ADD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let TLS_EXIT_NO_HIDING = prove
 (`!P cfg v m1 m2.
     tls_cmsg m1 /\ tls_cmsg m2 /\ LENGTH (APPEND m1 m2) < 65536 /\
     ~tls_x9 P cfg (tls_record(word 22,v,APPEND m1 m2)) [] /\
     ~tls_x10 P cfg (tls_record(word 22,v,APPEND m1 m2)) [] /\
     ~tls_x11 P cfg (tls_record(word 22,v,APPEND m1 m2)) []
     ==> ~tls_srv_exit P cfg (tls_record(word 22,v,APPEND m1 m2)) []`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_srv_exit; tls_x0; tls_x7; tls_x8; tls_x13] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
      (X_CHOOSE_THEN `ri:tls_rec list` (X_CHOOSE_THEN `ro:tls_rec list`
      (X_CHOOSE_THEN `rest:byte list` (X_CHOOSE_THEN `st:tls_server_state`
      (X_CHOOSE_THEN `S0:byte list` STRIP_ASSUME_TAC))))))) THEN
   MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                 `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                 `rest:byte list`; `S0:byte list`; `[]:byte list`;
                 `st:tls_server_state`; `F`; `v:int16`;
                 `APPEND (m1:byte list) m2`] TLS_VIEW_SINGLE) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THENL
    [UNDISCH_TAC `128 <= val (HD (rest:byte list))` THEN
     ASM_REWRITE_TAC[tls_record; HD; VAL_WORD; DIMINDEX_8] THEN
     CONV_TAC NUM_REDUCE_CONV;
     ASM_MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
      (X_CHOOSE_THEN `ri':tls_rec list` (X_CHOOSE_THEN `d:byte list`
      (X_CHOOSE_THEN `ro:tls_rec list` (X_CHOOSE_THEN `rest:byte list`
      (X_CHOOSE_THEN `junk:byte list`
      (X_CHOOSE_THEN `S0:byte list` STRIP_ASSUME_TAC)))))))) THEN
   MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                 `tr:tls_ev list`;
                 `APPEND (ri':tls_rec list) [TlsRec (word 22) d F]`;
                 `ro:tls_rec list`;
                 `rest:byte list`; `S0:byte list`; `[]:byte list`;
                 `S_RECVD_CH`; `F`; `v:int16`;
                 `APPEND (m1:byte list) m2`] TLS_VIEW_SINGLE) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THENL
    [ASM_MESON_TAC[APPEND_EQ_NIL; NOT_CONS_NIL]; ALL_TAC] THEN
   UNDISCH_TAC `APPEND (ri':tls_rec list) [TlsRec (word 22) d F] =
                [TlsRec (word 22) (APPEND (m1:byte list) m2) F]` THEN
   REWRITE_TAC[TLS_APPEND_SING; tls_rec_INJ] THEN STRIP_TAC THEN
   FIRST_X_ASSUM(fun th -> if concl th = `ri':tls_rec list = []`
                           then SUBST_ALL_TAC th else NO_TAC) THEN
   FIRST_X_ASSUM(fun th -> if concl th = `d:byte list = APPEND (m1:byte list)
     m2`
                           then SUBST_ALL_TAC th else NO_TAC) THEN
   MP_TAC(SPECL [`tls_ev_recv_msgs tr`; `[m1:byte list; m2]`;
                 `junk:byte list`; `[]:byte list`] TLS_MSGS_UNIQUE) THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THENL
      [MATCH_MP_TAC TLS_TRACE_CMSG THEN ASM_MESON_TAC[];
       ASM_REWRITE_TAC[ALL];
       FIRST_ASSUM ACCEPT_TAC;
       ACCEPT_TAC TLS_HS_INC_NIL;
       ALL_TAC] THEN
     ONCE_REWRITE_TAC[TLS_ITLIST_APPEND_SHIFT] THEN
     REWRITE_TAC[ITLIST; APPEND_NIL] THEN
     UNDISCH_TAC `tls_in_hs (APPEND [] [TlsRec (word 22) (APPEND m1 m2) F]) =
                  APPEND (ITLIST APPEND (tls_ev_recv_msgs tr) []) junk` THEN
     REWRITE_TAC[APPEND; tls_in_hs; APPEND_NIL] THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
     ALL_TAC] THEN
   ASM_MESON_TAC[];
    (* X8: the record of the change_cipher_spec is a record of the type 20 or
       23, and the single record read is a handshake record (type 22) *)
    DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
      (X_CHOOSE_THEN `ri':tls_rec list` (X_CHOOSE_THEN `ro:tls_rec list`
      (X_CHOOSE_THEN `r:byte list` (X_CHOOSE_THEN `rest:byte list`
      (X_CHOOSE_THEN `st:tls_server_state` (X_CHOOSE_THEN `S0:byte list`
      STRIP_ASSUME_TAC)))))))) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `ty:byte` (X_CHOOSE_THEN `v':int16`
      (X_CHOOSE_THEN `e:byte list` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))
      o MATCH_MP TLS_CCS_REC_SHAPE) THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                  `tr:tls_ev list`; `ri':tls_rec list`; `ro:tls_rec list`;
                  `APPEND (r:byte list) rest`; `S0:byte list`;
                  `[]:byte list`; `st:tls_server_state`; `F`; `v:int16`;
                  `APPEND (m1:byte list) m2`] TLS_VIEW_SINGLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try lhs(concl th) = `APPEND (r:byte list) rest` with Failure _ ->
        false)) THEN
      ASM_REWRITE_TAC[tls_record; APPEND; CONS_11; W20_22; W23_22] THEN
      ASM_MESON_TAC[W20_22; W23_22];
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try lhs(concl th) = `APPEND (r:byte list) rest` with Failure _ ->
        false)) THEN
      ASM_REWRITE_TAC[tls_record; APPEND; NOT_CONS_NIL]];
    DISCH_TAC THEN ASM_MESON_TAC[];
    DISCH_TAC THEN ASM_MESON_TAC[];
    DISCH_TAC THEN ASM_MESON_TAC[];
    (* X13: the record of the close_notify is a record of the type 21 or 23,
       and the single record read is a handshake record (type 22) *)
    DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
      (X_CHOOSE_THEN `ri:tls_rec list` (X_CHOOSE_THEN `ro:tls_rec list`
      (X_CHOOSE_THEN `r:byte list` (X_CHOOSE_THEN `rest:byte list`
      (X_CHOOSE_THEN `st:tls_server_state` (X_CHOOSE_THEN `S0:byte list`
      STRIP_ASSUME_TAC)))))))) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `ty:byte` (X_CHOOSE_THEN `v':int16`
      (X_CHOOSE_THEN `e:byte list` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))
      o MATCH_MP TLS_CLOSE_NOTIFY_REC_SHAPE) THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                  `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                  `APPEND (r:byte list) rest`; `S0:byte list`;
                  `[]:byte list`; `st:tls_server_state`; `F`; `v:int16`;
                  `APPEND (m1:byte list) m2`] TLS_VIEW_SINGLE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try lhs(concl th) = `APPEND (r:byte list) rest` with Failure _ ->
        false)) THEN
      ASM_REWRITE_TAC[tls_record; APPEND; CONS_11; W21_22; W23_22] THEN
      ASM_MESON_TAC[W21_22; W23_22];
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try lhs(concl th) = `APPEND (r:byte list) rest` with Failure _ ->
        false)) THEN
      ASM_REWRITE_TAC[tls_record; APPEND; NOT_CONS_NIL]];
    DISCH_TAC THEN ASM_MESON_TAC[TLS_X14_NOT_SINGLE];
    DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
      (X_CHOOSE_THEN `ri:tls_rec list` (X_CHOOSE_THEN `ro:tls_rec list`
      (X_CHOOSE_THEN `rest:byte list` (X_CHOOSE_THEN `pend:byte list`
      (X_CHOOSE_THEN `st:tls_server_state`
      (X_CHOOSE_THEN `S0:byte list` STRIP_ASSUME_TAC)))))))) THEN
   SUBGOAL_THEN `S0:byte list = []` ASSUME_TAC THENL
    [UNDISCH_TAC `tls_is_prefix (S0:byte list) ([]:byte list)` THEN
     REWRITE_TAC[tls_is_prefix; APPEND_EQ_NIL] THEN MESON_TAC[]; ALL_TAC] THEN
   SUBGOAL_THEN `tr:tls_ev list = []` ASSUME_TAC THENL
    [ASM_CASES_TAC `tr:tls_ev list = []` THEN ASM_REWRITE_TAC[] THEN
     MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                   `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                   `tls_record(word 22:byte,v,APPEND (m1:byte list) m2)`;
                   `rest:byte list`; `S0:byte list`; `pend:byte list`;
                   `st:tls_server_state`] TLS_VIEW_WAIT_FLIGHT) THEN
     ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
     ALL_TAC] THEN
   FIRST_X_ASSUM SUBST_ALL_TAC THEN
   MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`; `[]:tls_ev
     list`;
                 `ri:tls_rec list`; `ro:tls_rec list`; `rest:byte list`;
                 `S0:byte list`; `pend:byte list`; `st:tls_server_state`;
                 `F`; `v:int16`; `APPEND (m1:byte list) m2`]
                TLS_VIEW_SINGLE) THEN
   ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
   DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THENL
    [ASM_MESON_TAC[]; ALL_TAC] THEN
   MP_TAC(SPECL [`[pend:byte list]`; `[m1:byte list; m2]`; `hb:byte list`;
                 `[]:byte list`] TLS_MSGS_UNIQUE) THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THENL
      [REWRITE_TAC[ALL] THEN
       FIRST_X_ASSUM(MP_TAC o check (fun th ->
         can (find_term (fun t -> try fst(dest_const t) = "tls_exit_msg"
                                  with _ -> false)) (concl th))) THEN
       REWRITE_TAC[tls_exit_msg] THEN
       MESON_TAC[TLS_MSG_CH_CMSG];
       ASM_REWRITE_TAC[ALL];
       FIRST_ASSUM ACCEPT_TAC;
       ACCEPT_TAC TLS_HS_INC_NIL;
       ALL_TAC] THEN
     REWRITE_TAC[ITLIST; APPEND_NIL] THEN
     UNDISCH_TAC `APPEND (m1:byte list) m2 =
                  APPEND (ITLIST APPEND (tls_ev_recv_msgs []) [])
                         (APPEND pend hb)` THEN
     REWRITE_TAC[tls_ev_recv_msgs; ITLIST; APPEND] THEN
     DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
     ALL_TAC] THEN
   REWRITE_TAC[CONS_11; NOT_CONS_NIL]]);;

(* The class X9 (tls_x9): a record that holds a complete message followed by *)
(* more bytes is in the class for any bytes sent (nothing is claimed after   *)
(* it): the coalesced record of RFC 8446, 5.1, which the scope excludes and  *)
(* the image rejects. With the hypotheses of TLS_EXIT_NO_HIDING, X9, X10 and *)
(* X11 are the only classes that such a record can be in.                    *)

let TLS_SRV_TRACE_NIL = prove
 (`!P cfg ss. tls_srv_trace P cfg ss [] S_START`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_trace; tls_srv_legal] THEN
  EXISTS_TAC `[]:tls_server_record_event list` THEN
  REWRITE_TAC[MAP; tls_server_handshake_events; ITLIST;
              TLS_SERVER_RUN_CLAUSES; tls_srv_ccs_ok; tls_srv_auth_ok;
              tls_opt_all; tls_ms_ch1; tls_first_dec; tls_ev_msgs;
              tls_srv_ccs_first]);;

let W22_21 = prove(`~(word 22:byte = word 21)`, CONV_TAC WORD_REDUCE_CONV);;

let TLS_X9_COALESCED = prove
 (`!P cfg v m1 m2 S.
     tls_hs_complete m1 /\ ~(m2 = []) /\ LENGTH (APPEND m1 m2) <= 17535
     ==> tls_srv_exit P cfg (tls_record(word 22,v,APPEND m1 m2)) S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_srv_exit] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  REWRITE_TAC[tls_x9] THEN
  MAP_EVERY EXISTS_TAC [`[]:byte list`; `[]:tls_ev list`;
    `[]:tls_rec list`; `APPEND (m1:byte list) m2`; `F`; `[]:tls_rec list`;
    `[]:byte list`; `S_START`; `m1:byte list`; `m2:byte list`;
    `[]:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tls_view_mid; APPEND] THEN
    EXISTS_TAC `tls_record(word 22:byte,v,APPEND (m1:byte list) m2)` THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[TLS_SRV_TRACE_NIL];
      REWRITE_TAC[APPEND_NIL];
      REWRITE_TAC[tls_wire_in] THEN
      MAP_EVERY EXISTS_TAC
        [`tls_record(word 22:byte,v,APPEND (m1:byte list) m2)`;
         `[]:byte list`] THEN
      REWRITE_TAC[APPEND_NIL; COND_CLAUSES; tls_wire_in] THEN
      EXISTS_TAC `v:int16` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[tls_ri_epochs; W22_21];
      REWRITE_TAC[tls_in_hs; tls_ev_recv_msgs; ITLIST; APPEND; APPEND_NIL];
      REWRITE_TAC[tls_in_ccs_off; tls_ev_ccs_off; APPEND; ADD_CLAUSES];
      REWRITE_TAC[tls_items; tls_flush; tls_ro_ok];
      REWRITE_TAC[tls_srv_wire; tls_wire_out; tls_is_prefix; APPEND] THEN
      MESON_TAC[]];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    UNDISCH_TAC `tls_hs_complete m1` THEN REWRITE_TAC[tls_hs_complete] THEN
    REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;
    REWRITE_TAC[tls_srv_waits];
    REWRITE_TAC[tls_srv_wire; tls_wire_out];
    REWRITE_TAC[tls_is_prefix; APPEND] THEN MESON_TAC[]]);;

(* The class X9 is not a wildcard: a record with exactly one complete        *)
(* message (the ClientHello of RFC 8448, for instance) is not in it, for any *)
(* bytes sent (the decomposition of the handshake bytes into complete        *)
(* messages is unique: a message that is followed by more bytes is not the   *)
(* whole record).                                                            *)

let TLS_HS_COMPLETE_PREFIX = prove
 (`!a b x y:byte list.
     tls_hs_complete a /\ tls_hs_complete b /\ APPEND a x = APPEND b y
     ==> a = b /\ x = y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_hs_complete] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < 4 ==> EL i (a:byte list) = EL i b` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `EL i (APPEND a (x:byte list)) =
                  EL i (APPEND b (y:byte list))` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `i < LENGTH(a:byte list) /\ i < LENGTH(b:byte list)`
      ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[EL_APPEND];
    ALL_TAC] THEN
  SUBGOAL_THEN `EL 1 (a:byte list) = EL 1 b /\ EL 2 a = EL 2 b /\
                EL 3 a = EL 3 b` MP_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
  SUBGOAL_THEN `LENGTH(a:byte list) = LENGTH(b:byte list)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`a:byte list`; `b:byte list`; `x:byte list`;
                 `y:byte list`] APPEND_SAME_LENGTH) THEN
  ASM_REWRITE_TAC[]);;

let TLS_X9_NOT_SINGLE = prove
 (`!P cfg v m0 S.
     tls_cmsg m0 /\ LENGTH m0 < 65536
     ==> ~tls_x9 P cfg (tls_record(word 22,v,m0)) S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_x9] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
    (X_CHOOSE_THEN `ri':tls_rec list` (X_CHOOSE_THEN `d:byte list`
    (X_CHOOSE_THEN `p:bool` (X_CHOOSE_THEN `ro:tls_rec list`
    (X_CHOOSE_THEN `rest:byte list` (X_CHOOSE_THEN `st:tls_server_state`
    (X_CHOOSE_THEN `m:byte list` (X_CHOOSE_THEN `junk:byte list`
    (X_CHOOSE_THEN `S0:byte list` STRIP_ASSUME_TAC)))))))))))  THEN
  MP_TAC(MATCH_MP TLS_VIEW_OF_MID_ANY (ASSUME `tls_view_mid P cfg ss tr
     (APPEND ri' [TlsRec (word 22) d p]) ro (tls_record(word 22,v,m0)) rest
     S0 (APPEND m junk) st F`)) THEN
  DISCH_THEN(fun th -> MP_TAC(CONJ th
    (ASSUME `LENGTH (m0:byte list) < 65536`))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`;
    `ss:byte list`; `tr:tls_ev list`;
    `APPEND (ri':tls_rec list) [TlsRec (word 22) d p]`; `ro:tls_rec list`;
    `rest:byte list`; `S0:byte list`; `APPEND (m:byte list) junk`;
    `st:tls_server_state`; `F`; `v:int16`; `m0:byte list`]
    TLS_VIEW_SINGLE)) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (fun th -> MP_TAC th THEN REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN
               MESON_TAC[])
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `hb:byte list` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `st:tls_server_state`] TLS_TRACE_CMSG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP TLS_CMSG_HS_COMPLETE (ASSUME `tls_cmsg m0`)) THEN
  DISCH_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `m1:byte list` (X_CHOOSE_THEN `ms':(byte list)list`
       ASSUME_TAC)) (ISPEC `tls_ev_recv_msgs tr` list_CASES) THENL
   [MP_TAC(SPECL [`m:byte list`; `m0:byte list`;
                  `APPEND (junk:byte list) hb`; `[]:byte list`]
                 TLS_HS_COMPLETE_PREFIX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ITLIST; APPEND; APPEND_NIL; APPEND_ASSOC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[APPEND_EQ_NIL] THEN
    ASM_MESON_TAC[];
    SUBGOAL_THEN `tls_cmsg (m1:byte list)` ASSUME_TAC THENL
     [UNDISCH_TAC `ALL tls_cmsg (tls_ev_recv_msgs tr)` THEN
      ASM_REWRITE_TAC[ALL] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP TLS_CMSG_HS_COMPLETE (ASSUME `tls_cmsg m1`)) THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`m1:byte list`; `m0:byte list`;
                  `APPEND (ITLIST APPEND (ms':(byte list)list) [])
                          (APPEND (APPEND (m:byte list) junk) hb)`;
                  `[]:byte list`] TLS_HS_COMPLETE_PREFIX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ITLIST; APPEND; APPEND_NIL; APPEND_ASSOC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[APPEND_EQ_NIL] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `tls_hs_complete m` THEN
    ASM_REWRITE_TAC[tls_hs_complete; LENGTH] THEN ARITH_TAC]);;

(* The class X10 (tls_x10): a plaintext handshake record whose first message *)
(* has a complete header and a declared length that makes it larger than the *)
(* capacity of handshake.io is in the class for any bytes sent (the message  *)
(* need not be complete in the record); a record with exactly one complete   *)
(* message that fits is not in it. The header of a message is the same in    *)
(* the bytes read and in any prefix of them that has the 4 bytes.            *)

let TLS_X10_BIG = prove
 (`!P cfg v (m:byte list) S.
     4 <= LENGTH m /\ tls_hio_cap < 4 + tls_num [EL 1 m; EL 2 m; EL 3 m] /\
     LENGTH m <= 17535
     ==> tls_srv_exit P cfg (tls_record(word 22,v,m)) S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_srv_exit] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  REWRITE_TAC[tls_x10] THEN
  MAP_EVERY EXISTS_TAC [`[]:byte list`; `[]:tls_ev list`;
    `[]:tls_rec list`; `m:byte list`; `F`; `[]:tls_rec list`;
    `[]:byte list`; `S_START`; `m:byte list`; `[]:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tls_view_mid; APPEND] THEN
    EXISTS_TAC `tls_record(word 22:byte,v,m)` THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[TLS_SRV_TRACE_NIL];
      REWRITE_TAC[APPEND_NIL];
      REWRITE_TAC[tls_wire_in] THEN
      MAP_EVERY EXISTS_TAC
        [`tls_record(word 22:byte,v,m)`; `[]:byte list`] THEN
      REWRITE_TAC[APPEND_NIL; COND_CLAUSES; tls_wire_in] THEN
      EXISTS_TAC `v:int16` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[tls_ri_epochs; W22_21];
      REWRITE_TAC[tls_in_hs; tls_ev_recv_msgs; ITLIST; APPEND; APPEND_NIL];
      REWRITE_TAC[tls_in_ccs_off; tls_ev_ccs_off; APPEND; ADD_CLAUSES];
      REWRITE_TAC[tls_items; tls_flush; tls_ro_ok];
      REWRITE_TAC[tls_srv_wire; tls_wire_out; tls_is_prefix; APPEND] THEN
      MESON_TAC[]];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[tls_srv_waits];
    REWRITE_TAC[tls_srv_wire; tls_wire_out];
    REWRITE_TAC[tls_is_prefix; APPEND] THEN MESON_TAC[]]);;

let EX_X11 = prove
 (`!P cfg (X:byte list) S.
     5 <= LENGTH X /\ tls_rec_cap < 5 + tls_num [EL 3 X; EL 4 X]
     ==> tls_srv_exit P cfg X S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_srv_exit; tls_x11] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`[]:byte list`; `[]:tls_ev list`; `[]:tls_rec list`;
    `[]:tls_rec list`; `X:byte list`; `S_START`; `[]:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tls_srv_view] THEN
    MAP_EVERY EXISTS_TAC [`[]:byte list`; `[]:byte list`] THEN
    REWRITE_TAC[tls_hs_incomplete; tls_wire_in; tls_wire_out; tls_in_hs;
                tls_in_ccs_off; tls_ev_recv_msgs; tls_ev_ccs_off;
                tls_items; tls_flush; tls_ro_ok; tls_ri_epochs; tls_ev_msgs;
                tls_is_prefix; tls_srv_wire; APPEND; ITLIST; MAP; FILTER;
                LENGTH; ALL; ARITH; EXISTS_REFL; tls_srv_trace; tls_srv_legal;
                NOT_CONS_NIL] THEN
    EXISTS_TAC `[]:tls_server_record_event list` THEN
    REWRITE_TAC[MAP; tls_server_handshake_events; ITLIST;
                TLS_SERVER_RUN_CLAUSES; tls_srv_ccs_ok; tls_srv_auth_ok;
                tls_opt_all; tls_ms_ch1; tls_first_dec; tls_ev_msgs];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[tls_srv_waits];
    REWRITE_TAC[tls_srv_wire; tls_wire_out];
    REWRITE_TAC[TLS_PREFIX_NIL]]);;

let TLS_REC_LEN_FIELD = prove
 (`!t v (D:byte list). LENGTH D < 65536
     ==> tls_num [EL 3 (tls_record(t,v,D)); EL 4 (tls_record(t,v,D))] =
         LENGTH D`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP LIST2 (SPEC `v:int16` LENGTH_TLS_U16)) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:byte` (X_CHOOSE_THEN `b:byte` ASSUME_TAC)) THEN
  MP_TAC(MATCH_MP LIST2
    (SPECL [`2`; `LENGTH(D:byte list)`] LENGTH_TLS_UINT)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:byte` (X_CHOOSE_THEN `e:byte` ASSUME_TAC)) THEN
  SUBGOAL_THEN `tls_num [c:byte; e] = LENGTH (D:byte list)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `tls_uint 2 (LENGTH (D:byte list)) =
                                  [c:byte; e]`)] THEN
    REWRITE_TAC[TLS_NUM_TLS_UINT] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `LENGTH (D:byte list) < 65536` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[tls_record; tls_vector] THEN
  ASM_REWRITE_TAC[APPEND] THEN
  REWRITE_TAC[ARITH_RULE `3 = SUC 2`; ARITH_RULE `4 = SUC 3`;
              ARITH_RULE `2 = SUC 1`; ARITH_RULE `1 = SUC 0`; EL; HD; TL;
              APPEND] THEN
  FIRST_ASSUM ACCEPT_TAC);;

let TLS_X11_NOT_SINGLE = prove
 (`!P cfg v (D:byte list) S.
     LENGTH D + 5 <= tls_rec_cap
     ==> ~tls_x11 P cfg (tls_record(word 22,v,D)) S`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tls_x11] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
    (X_CHOOSE_THEN `ri:tls_rec list` (X_CHOOSE_THEN `ro:tls_rec list`
    (X_CHOOSE_THEN `rest:byte list` (X_CHOOSE_THEN `st:tls_server_state`
    (X_CHOOSE_THEN `S0:byte list` STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `LENGTH (D:byte list) < 65536` ASSUME_TAC THENL
   [UNDISCH_TAC `LENGTH (D:byte list) + 5 <= tls_rec_cap` THEN
    REWRITE_TAC[tls_rec_cap] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                `rest:byte list`; `S0:byte list`; `[]:byte list`;
                `st:tls_server_state`; `F`; `v:int16`; `D:byte list`]
               TLS_VIEW_SINGLE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [FIRST_X_ASSUM(fun th -> if concl th = `rest:byte list =
        tls_record (word 22:byte,v,D)` then SUBST_ALL_TAC th else NO_TAC) THEN
    MP_TAC(SPECL [`word 22:byte`; `v:int16`; `D:byte list`]
                 TLS_REC_LEN_FIELD) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    UNDISCH_TAC `5 <= LENGTH (rest:byte list)` THEN
    ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC]);;

(* The boundary of X11: a record whose header and fragment together fill     *)
(* buffer_in exactly, 5 + 16379 = 16384 = tls_rec_cap, is not in the class   *)
(* (EX_X11_LEN_16379; TLS_X11_NOT_SINGLE for any shorter fragment); one byte *)
(* more, a fragment of 16380 bytes, is an exit (EX_X11_LEN_16380), and so is *)
(* the header alone with that length field (EX_X11_HEADER_16380: the class   *)
(* is decided when the five bytes of the header have been read, before the   *)
(* fragment). The limit is the one of the layout of the read driver, not a   *)
(* rule of the protocol (see X11 in tls13_server_machine.ml).                *)

let TLS_REC_LENGTH_5 = prove
 (`!t v (D:byte list). LENGTH(tls_record(t,v,D)) = 5 + LENGTH D`,
  REWRITE_TAC[tls_record; LENGTH; LENGTH_APPEND; LENGTH_TLS_U16;
              LENGTH_TLS_VECTOR] THEN ARITH_TAC);;

let EX_X11_LEN_16379 = prove
 (`!P cfg v (D:byte list) S.
     LENGTH D = 16379 ==> ~tls_x11 P cfg (tls_record(word 22,v,D)) S`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC TLS_X11_NOT_SINGLE THEN
  REWRITE_TAC[tls_rec_cap] THEN ASM_ARITH_TAC);;

let EX_X11_LEN_16380 = prove
 (`!P cfg v (D:byte list) S.
     LENGTH D = 16380
     ==> tls_srv_exit P cfg (tls_record(word 22,v,D)) S`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EX_X11 THEN
  SUBGOAL_THEN `LENGTH (D:byte list) < 65536` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`word 22:byte`; `v:int16`; `D:byte list`]
               TLS_REC_LEN_FIELD) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[TLS_REC_LENGTH_5; tls_rec_cap] THEN
  CONJ_TAC THEN ASM_ARITH_TAC);;

let EX_X11_HEADER_16380 = prove
 (`!P cfg S. tls_srv_exit P cfg
        [word 22:byte; word 3; word 3; word 0x3f; word 0xfc] S`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC EX_X11 THEN
  REWRITE_TAC[LENGTH; tls_rec_cap; tls_num; REVERSE; APPEND;
              ARITH_RULE `3 = SUC 2`; ARITH_RULE `4 = SUC 3`;
              ARITH_RULE `2 = SUC 1`; ARITH_RULE `1 = SUC 0`; EL; HD; TL;
              num_of_bytelist; VAL_WORD; DIMINDEX_8] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let TLS_HS_HDR_PREFIX = prove
 (`!u v x:byte list.
     4 <= LENGTH u /\ APPEND u x = v
     ==> tls_num [EL 1 u; EL 2 u; EL 3 u] = tls_num [EL 1 v; EL 2 v; EL 3 v]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < 4 ==> EL i (v:byte list) = EL i u` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i < LENGTH(u:byte list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> if concl th = `APPEND u (x:byte list) = v`
                            then SUBST1_TAC(SYM th) else NO_TAC) THEN
    ASM_REWRITE_TAC[EL_APPEND];
    ALL_TAC] THEN
  SUBGOAL_THEN `EL 1 (v:byte list) = EL 1 u /\ EL 2 v = EL 2 u /\
                EL 3 v = EL 3 u` (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

let TLS_X10_NOT_SINGLE = prove
 (`!P cfg v m0 S.
     tls_cmsg m0 /\ LENGTH m0 <= tls_hio_cap
     ==> ~tls_x10 P cfg (tls_record(word 22,v,m0)) S`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_x10] THEN
  DISCH_THEN(X_CHOOSE_THEN `ss:byte list` (X_CHOOSE_THEN `tr:tls_ev list`
    (X_CHOOSE_THEN `ri':tls_rec list` (X_CHOOSE_THEN `d:byte list`
    (X_CHOOSE_THEN `p:bool` (X_CHOOSE_THEN `ro:tls_rec list`
    (X_CHOOSE_THEN `rest:byte list` (X_CHOOSE_THEN `st:tls_server_state`
    (X_CHOOSE_THEN `u:byte list` (X_CHOOSE_THEN `S0:byte list`
    STRIP_ASSUME_TAC)))))))))) THEN
  SUBGOAL_THEN `LENGTH (m0:byte list) < 65536` ASSUME_TAC THENL
   [UNDISCH_TAC `LENGTH (m0:byte list) <= tls_hio_cap` THEN
    REWRITE_TAC[tls_hio_cap] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(MATCH_MP TLS_VIEW_OF_MID_ANY (ASSUME `tls_view_mid P cfg ss tr
     (APPEND ri' [TlsRec (word 22) d p]) ro (tls_record(word 22,v,m0)) rest
     S0 u st F`)) THEN
  DISCH_THEN(fun th -> MP_TAC(CONJ th
    (ASSUME `LENGTH (m0:byte list) < 65536`))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP (SPECL [`P:tls_prims`; `cfg:tls_cfg`;
    `ss:byte list`; `tr:tls_ev list`;
    `APPEND (ri':tls_rec list) [TlsRec (word 22) d p]`; `ro:tls_rec list`;
    `rest:byte list`; `S0:byte list`; `u:byte list`;
    `st:tls_server_state`; `F`; `v:int16`; `m0:byte list`]
    TLS_VIEW_SINGLE)) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (fun th -> MP_TAC th THEN REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN
               MESON_TAC[])
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
       (X_CHOOSE_THEN `hb:byte list` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `st:tls_server_state`] TLS_TRACE_CMSG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP TLS_CMSG_HS_COMPLETE (ASSUME `tls_cmsg m0`)) THEN
  DISCH_TAC THEN
  DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `m1:byte list` (X_CHOOSE_THEN `ms':(byte list)list`
       ASSUME_TAC)) (ISPEC `tls_ev_recv_msgs tr` list_CASES) THENL
   [MP_TAC(SPECL [`u:byte list`; `m0:byte list`; `hb:byte list`]
                 TLS_HS_HDR_PREFIX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ITLIST; APPEND; APPEND_NIL]; ALL_TAC] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `tls_hs_complete m0` THEN REWRITE_TAC[tls_hs_complete] THEN
    ASM_ARITH_TAC;
    SUBGOAL_THEN `tls_cmsg (m1:byte list)` ASSUME_TAC THENL
     [UNDISCH_TAC `ALL tls_cmsg (tls_ev_recv_msgs tr)` THEN
      ASM_REWRITE_TAC[ALL] THEN MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(MATCH_MP TLS_CMSG_HS_COMPLETE (ASSUME `tls_cmsg m1`)) THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`m1:byte list`; `m0:byte list`;
                  `APPEND (ITLIST APPEND (ms':(byte list)list) [])
                          (APPEND (u:byte list) hb)`;
                  `[]:byte list`] TLS_HS_COMPLETE_PREFIX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ITLIST; APPEND; APPEND_NIL; APPEND_ASSOC];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[APPEND_EQ_NIL] THEN
    STRIP_TAC THEN
    UNDISCH_TAC `4 <= LENGTH (u:byte list)` THEN
    ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC]);;

(* ---- the example of the second review, item 1.1 (EXIT_HIDES_FLIGHT of     *)
(* a127):                                                                    *)
(* a plaintext record with the ClientHello of RFC 8448 followed, in the same *)
(* record, by a second ClientHello of class X2.                              *)

let chx = ch_with (drop_ext ch0_exts 0x0d);;

let body2 = rand(concl(ex_ev (mk_comb(`tls_client_hello`, chx))));;

let pend2 = rand(concl(ex_ev (mk_comb(`tls_handshake`, mk_pair(`word 1:byte`,
  body2)))));;

let CMSG_PEND2 = prove(subst [pend2,`pend:byte list`] `tls_cmsg pend`,
  REWRITE_TAC[tls_cmsg; MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE]
    THEN
  EXISTS_TAC `word 1:byte` THEN EXISTS_TAC body2 THEN
  CONV_TAC TLS_EVAL_CONV);;

let ch1_list = rand(concl rfc8448_1rtt_client_hello);;

let ch1_body = mk_list(snd(chop_list 4 (dest_list ch1_list)),`:byte`);;

let CMSG_CH1 = prove(`tls_cmsg rfc8448_1rtt_client_hello`,
  REWRITE_TAC[tls_cmsg; MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE]
    THEN
  EXISTS_TAC `word 1:byte` THEN EXISTS_TAC ch1_body THEN
  REWRITE_TAC[rfc8448_1rtt_client_hello] THEN CONV_TAC TLS_EVAL_CONV);;

let rec_x_tm = subst [pend2,`pend:byte list`]
  `tls_record (word 22:byte,word 0x301:int16,
               APPEND rfc8448_1rtt_client_hello pend)`;;

let EX_EXIT_X9 = prove
 (subst [pend2,`pend:byte list`]
  `!S:byte list. tls_srv_exit (ex_P H ex_SEAL ex_OPEN) ex_cfg
      (tls_record (word 22:byte,word 0x301:int16,
                   APPEND rfc8448_1rtt_client_hello pend)) S`,
  GEN_TAC THEN
  MATCH_MP_TAC(SPECL [`ex_P H ex_SEAL ex_OPEN`; `ex_cfg`;
                      `word 0x301:int16`; `rfc8448_1rtt_client_hello`;
                      pend2; `S:byte list`] TLS_X9_COALESCED) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TLS_CMSG_HS_COMPLETE THEN ACCEPT_TAC CMSG_CH1;
    REWRITE_TAC[NOT_CONS_NIL];
    REWRITE_TAC[LENGTH_APPEND] THEN REWRITE_TAC msg_lens THEN
    CONV_TAC(LAND_CONV(RAND_CONV LENGTH_CONV) THENC NUM_REDUCE_CONV)]);;

let EX_X9_NOT_CH1 = prove
 (`!S:byte list. ~tls_x9 (ex_P H ex_SEAL ex_OPEN) ex_cfg
      (tls_record (word 22:byte,word 0x301:int16,
                   rfc8448_1rtt_client_hello)) S`,
  GEN_TAC THEN
  MATCH_MP_TAC(SPECL [`ex_P H ex_SEAL ex_OPEN`; `ex_cfg`;
                      `word 0x301:int16`; `rfc8448_1rtt_client_hello`;
                      `S:byte list`] TLS_X9_NOT_SINGLE) THEN
  REWRITE_TAC(CMSG_CH1 :: msg_lens) THEN CONV_TAC NUM_REDUCE_CONV);;

let EX_X11_NOT_CH1 = prove
 (`!S:byte list. ~tls_x11 (ex_P H ex_SEAL ex_OPEN) ex_cfg
      (tls_record (word 22:byte,word 0x301:int16,
                   rfc8448_1rtt_client_hello)) S`,
  GEN_TAC THEN
  MATCH_MP_TAC(SPECL [`ex_P H ex_SEAL ex_OPEN`; `ex_cfg`;
                      `word 0x301:int16`; `rfc8448_1rtt_client_hello`;
                      `S:byte list`] TLS_X11_NOT_SINGLE) THEN
  REWRITE_TAC(tls_rec_cap :: msg_lens) THEN CONV_TAC NUM_REDUCE_CONV);;

let EX_X10_NOT_CH1 = prove
 (`!S:byte list. ~tls_x10 (ex_P H ex_SEAL ex_OPEN) ex_cfg
      (tls_record (word 22:byte,word 0x301:int16,
                   rfc8448_1rtt_client_hello)) S`,
  GEN_TAC THEN
  MATCH_MP_TAC(SPECL [`ex_P H ex_SEAL ex_OPEN`; `ex_cfg`;
                      `word 0x301:int16`; `rfc8448_1rtt_client_hello`;
                      `S:byte list`] TLS_X10_NOT_SINGLE) THEN
  REWRITE_TAC(CMSG_CH1 :: tls_hio_cap :: msg_lens) THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the positive side: the same bytes read, the flight sent: the exit holds *)
let ri_xf = subst [pend2,`pend:byte list`]
  `[TlsRec (word 22) (APPEND rfc8448_1rtt_client_hello pend) F]`;;

let view_xf = subst [tr1,`tr:tls_ev list`; ro1_tm,`ro:tls_rec list`;
   ri_xf,`ri:tls_rec list`; rec_x_tm,`rec1:byte list`; s1_tm,`s1:byte list`;
   pend2,`pend:byte list`]
  `tls_srv_view (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss tr ri ro rec1 [] s1
     pend S_WAIT_FINISHED F`;;

let EX_VIEW_XF = prove
 (mk_imp(fs_tm, view_xf),
  STRIP_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [rec_x_tm; `[]:byte list`] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EX_TRACE1 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [rec_x_tm; `[]:byte list`] THEN
    REWRITE_TAC[APPEND_NIL; COND_CLAUSES; tls_wire_in] THEN
    EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
    CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev;
    CONV_TAC ex_ev_w;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

let dec_hs = prove(subst [pend2,`pend:byte list`; body2,`body:byte list`]
  `tls_decode tls_get_handshake pend = SOME(word 1:byte, body)`,
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
  CONV_TAC TLS_EVAL_CONV);;

let dec_ch = prove(subst [chx,`ch:tls_client_hello`; body2,`body:byte list`]
  `tls_decode tls_get_client_hello body = SOME ch`,
  REWRITE_TAC[TLS_DECODE_CLIENT_HELLO] THEN CONV_TAC TLS_EVAL_CONV);;

let dec_ch_strict = prove(subst [chx,`ch:tls_client_hello`; body2,`body:byte
  list`]
  `tls_get_client_hello body = SOME(ch,[])`,
  REWRITE_TAC[GSYM TLS_DECODE_EQ_SOME; dec_ch]);;

let dec_ch_len = MATCH_MP TLS_GET_CLIENT_HELLO_LENIENT dec_ch_strict;;

let chx_rep = rand(concl(REWRITE_CONV[tls_ch_repair] (mk_comb(`tls_ch_repair`,
  chx))));;

let THM_A = prove(subst [pend2,`pend:byte list`; chx_rep,`ch:tls_client_hello`]
  `tls_msg_ch pend = SOME ch`,
  REWRITE_TAC[tls_msg_ch; dec_hs; tls_msg_ch_aux; tls_msg_client_hello;
              dec_ch_len; tls_ch_dec; tls_ch_repair] THEN
  CONV_TAC(LAND_CONV TLS_EVAL_CONV) THEN REWRITE_TAC[] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]));;

let exit_ch_tm = subst [chx_rep,`ch:tls_client_hello`; tr1,`tr:tls_ev list`]
  `tls_exit_ch (ex_P H ex_SEAL ex_OPEN) ex_cfg (tls_ev_msgs tr) ch`;;

let THM_B1 = EQT_ELIM(ex_ev exit_ch_tm);;

let EX_EXIT_FLIGHT = prove
 (mk_imp(fs_tm, subst [rec_x_tm,`rec1:byte list`; s1_tm,`s1:byte list`]
  `tls_srv_exit (ex_P H ex_SEAL ex_OPEN) ex_cfg rec1 s1`),
  STRIP_TAC THEN REWRITE_TAC[tls_srv_exit] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  MAP_EVERY EXISTS_TAC [`ex_ss`; tr1; ri_xf; ro1_tm; `[]:byte list`;
                        pend2; `S_WAIT_FINISHED`; s1_tm] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC(MP EX_VIEW_XF (ASSUME fs_tm));
    REWRITE_TAC[NOT_CONS_NIL];
    REWRITE_TAC[tls_exit_msg] THEN EXISTS_TAC chx_rep THEN
    REWRITE_TAC[THM_A; THM_B1];
    REWRITE_TAC[tls_srv_waits];
    REFL_TAC;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

(* ========================================================================= *)
(* The echo class X7 is not empty: the ClientHello of RFC 8448 followed, in  *)
(* its record, by the first three bytes of a handshake header (probe echo/   *)
(* hdr3 of the probes: the image sends them back and fails) is an exit for   *)
(* any bytes sent.                                                           *)
(* ========================================================================= *)

let junk3_tm = `[word 20:byte; word 0; word 0]`;;

let d_j_tm = subst [junk3_tm,`j:byte list`]
  `APPEND rfc8448_1rtt_client_hello (j:byte list)`;;

let rec_j_tm = subst [d_j_tm,`d:byte list`]
  `tls_record (word 22:byte,word 0x301:int16,d)`;;

let ri_j_tm = subst [d_j_tm,`d:byte list`] `[TlsRec (word 22) d F]`;;

let view_j_tm = subst [tr0,`tr:tls_ev list`; ri_j_tm,`ri:tls_rec list`;
   rec_j_tm,`rec1:byte list`]
  `tls_srv_view (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss tr ri [] rec1 [] []
     [] S_RECVD_CH F`;;

let EX_VIEW_J = prove
 (view_j_tm,
  REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [rec_j_tm; junk3_tm] THEN REPEAT CONJ_TAC THENL
   [ACCEPT_TAC EX_TRACE_0;
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [rec_j_tm; `[]:byte list`] THEN
    REWRITE_TAC[APPEND_NIL; COND_CLAUSES; tls_wire_in] THEN
    EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
    CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev;
    CONV_TAC ex_ev_w;
    REWRITE_TAC[tls_is_prefix; APPEND] THEN MESON_TAC[]]);;

let EX_X7 = prove
 (subst [rec_j_tm,`rec1:byte list`]
  `!S:byte list. tls_srv_exit (ex_P H ex_SEAL ex_OPEN) ex_cfg rec1 S`,
  GEN_TAC THEN REWRITE_TAC[tls_srv_exit; tls_x7] THEN
  DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`ex_ss`; tr0; `[]:tls_rec list`; d_j_tm;
                        `[]:tls_rec list`; `[]:byte list`; junk3_tm;
                        `[]:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[APPEND] THEN ACCEPT_TAC EX_VIEW_J;
    REWRITE_TAC[NOT_CONS_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_srv_wire; tls_wire_out];
    REWRITE_TAC[TLS_PREFIX_NIL]]);;

(* ========================================================================= *)
(* The class X8 is not empty, in both states in which the server waits for   *)
(* the client, in both forms of the record. A change_cipher_spec record that *)
(* follows a fragment of one byte of a handshake message is an exit after    *)
(* the flight of the 1-RTT handshake of RFC 8448 (the state S_WAIT_FINISHED: *)
(* the first version of the class needed S_START and a HelloRetryRequest)    *)
(* and after the HelloRetryRequest of the handshake with one: a plaintext    *)
(* record with ANY byte u (the first version asked for the byte 1), and      *)
(* after the flight a protected record that opens to the inner type 20 and   *)
(* the byte u. A handshake record is not a change_cipher_spec record in      *)
(* either form. The record of the fragment is plaintext and the bytes sent   *)
(* are those of the trace.                                                   *)
(* ========================================================================= *)

let frag_rec_tm = `tls_record (word 22:byte,word 0x303:int16,[word 1:byte])`;;

let EX_APPEND1_NE = prove
 (`!(x:byte list) (a:byte). ~(APPEND x [a] = x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `LENGTH:byte list->num`) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC);;

let r0_x8_tm = subst [rec1_tm,`r1:byte list`; frag_rec_tm,`f:byte list`]
  `APPEND (r1:byte list) (f:byte list)`;;

let ri1f_tm = `[TlsRec (word 22) rfc8448_1rtt_client_hello F;
                TlsRec (word 22) [word 1:byte] F]`;;

(* the view of the records before the record c (the ClientHello and the    *)
(* fragment), with c and nothing else after them                           *)
let view1x8_tm = subst [tr1,`tr:tls_ev list`; ro1_tm,`ro:tls_rec list`;
   ri1f_tm,`ri:tls_rec list`; r0_x8_tm,`r0:byte list`; s1_tm,`s1:byte list`]
  `tls_srv_view (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss tr ri ro
     (APPEND r0 (c:byte list)) (APPEND c ([]:byte list)) s1 [] S_WAIT_FINISHED
     F`;;

let EX_VIEW1_X8 = prove
 (mk_forall(`c:byte list`, mk_imp(fs_tm, view1x8_tm)),
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [r0_x8_tm; `[word 1:byte]`] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EX_TRACE1 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [rec1_tm; frag_rec_tm] THEN
    REWRITE_TAC[COND_CLAUSES; tls_wire_in] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
      MAP_EVERY EXISTS_TAC [frag_rec_tm; `[]:byte list`] THEN
      REWRITE_TAC[APPEND_NIL; COND_CLAUSES; tls_wire_in] THEN
      EXISTS_TAC `word 0x0303:int16` THEN CONV_TAC ex_ev];
    REWRITE_TAC[APPEND; tls_ri_epochs; TLS_SENT_SH_EVAL] THEN CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[tls_in_hs; APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev THEN REWRITE_TAC[tls_in_ccs_off; tls_ev_ccs_off];
    CONV_TAC ex_ev_w;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

(* a plaintext change_cipher_spec record of any version v and any byte u    *)
let ccsp_tm = `tls_record (word 20:byte,v:int16,[u:byte])`;;

let rx8_tm = subst [r0_x8_tm,`r0:byte list`; ccsp_tm,`c:byte list`]
  `APPEND (r0:byte list) (c:byte list)`;;

let EX_X8_FIN = prove
 (mk_forall(`v:int16`, mk_forall(`u:byte`,
   mk_imp(fs_tm, subst [rx8_tm,`r:byte list`; s1_tm,`s1:byte list`]
   `tls_srv_exit (ex_P H ex_SEAL ex_OPEN) ex_cfg r s1`))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ex_P H ex_SEAL ex_OPEN`; `ex_cfg`; `ex_ss`; tr1; ri1f_tm;
                ro1_tm; rx8_tm; ccsp_tm; `[]:byte list`; s1_tm; s1_tm;
                `S_WAIT_FINISHED`] TLS_X8_OF_VIEW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(MP (SPEC ccsp_tm EX_VIEW1_X8) (ASSUME fs_tm));
      MATCH_ACCEPT_TAC TLS_CCS_REC_PLAIN;
      REWRITE_TAC[tls_srv_waits];
      CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL; EX_APPEND1_NE];
      REFL_TAC;
      REWRITE_TAC[TLS_PREFIX_REFL]];
    DISCH_THEN ACCEPT_TAC]);;

(* a protected record that opens to the inner type 20 and the byte u (the   *)
(* client's handshake traffic key of the trace; the toy AEAD of the         *)
(* witnesses)                                                               *)
let EX_UNPROTECT_CCS = prove
 (`!a k iv (u:byte).
     tls_unprotect (tls_p_OPEN (ex_P H ex_SEAL ex_OPEN)) a k iv 0
       (tls_protect (tls_p_SEAL (ex_P H ex_SEAL ex_OPEN)) a k iv 0
          (word 20) [u])
       (word 20) [u]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ex_P; tls_p_SEAL; tls_p_OPEN] THEN
  MP_TAC(SPECL [`ex_SEAL`; `ex_OPEN`; `a:num`; `k:byte list`;
                `iv:byte list`; `0`; `word 20:byte`; `[u:byte]`]
               TLS_PROTECT_UNPROTECT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EX_AEAD_CORRECT; LENGTH] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    SIMP_TAC[]]);;

let ccsprot_tm = subst [tr1,`tr:tls_ev list`]
  `tls_protect (tls_p_SEAL (ex_P (H:tls_hashf) ex_SEAL ex_OPEN))
     (tls_suite_aead (tls_ms_suite (tls_ev_msgs tr)))
     (tls_c_hs_key (ex_P (H:tls_hashf) ex_SEAL ex_OPEN)
        (tls_ms_suite (tls_ev_msgs tr)) ex_ss
        (tls_sh_prefix (tls_ev_msgs tr)))
     (tls_c_hs_iv (ex_P (H:tls_hashf) ex_SEAL ex_OPEN)
        (tls_ms_suite (tls_ev_msgs tr)) ex_ss
        (tls_sh_prefix (tls_ev_msgs tr)))
     0 (word 20:byte) [u:byte]`;;

let rx8p_tm = subst [r0_x8_tm,`r0:byte list`; ccsprot_tm,`c:byte list`]
  `APPEND (r0:byte list) (c:byte list)`;;

let EX_X8_FIN_PROT = prove
 (mk_forall(`u:byte`,
   mk_imp(fs_tm, subst [rx8p_tm,`r:byte list`; s1_tm,`s1:byte list`]
   `tls_srv_exit (ex_P H ex_SEAL ex_OPEN) ex_cfg r s1`)),
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ex_P H ex_SEAL ex_OPEN`; `ex_cfg`; `ex_ss`; tr1; ri1f_tm;
                ro1_tm; rx8p_tm; ccsprot_tm; `[]:byte list`; s1_tm; s1_tm;
                `S_WAIT_FINISHED`] TLS_X8_OF_VIEW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(MP (SPEC ccsprot_tm EX_VIEW1_X8) (ASSUME fs_tm));
      MATCH_MP_TAC TLS_CCS_REC_PROT THEN EXISTS_TAC `u:byte` THEN
      REWRITE_TAC[tls_n_prot; COND_CLAUSES; ADD_CLAUSES] THEN
      MATCH_ACCEPT_TAC EX_UNPROTECT_CCS;
      REWRITE_TAC[tls_srv_waits];
      CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL; EX_APPEND1_NE];
      REFL_TAC;
      REWRITE_TAC[TLS_PREFIX_REFL]];
    DISCH_THEN ACCEPT_TAC]);;

let hri_f_tm = `[TlsRec (word 22) rfc8448_hrr_client_hello_1 F;
                 TlsRec (word 22) [word 1:byte] F]`;;

let hr0_x8_tm = subst [hrec1_tm,`r1:byte list`; frag_rec_tm,`f:byte list`]
  `APPEND (r1:byte list) (f:byte list)`;;

let hview_f_tm = subst [htr_a,`tr:tls_ev list`; hri_f_tm,`ri:tls_rec list`;
   hro_a_tm,`ro:tls_rec list`; hr0_x8_tm,`r0:byte list`;
   hs_a_tm,`s:byte list`]
  `tls_srv_view (ex_hrr_P H ex_SEAL ex_OPEN) ex_hrr_cfg ex_hrr_ss tr ri ro
     (APPEND r0 (c:byte list)) (APPEND c ([]:byte list)) s [] S_START F`;;

let HRR_VIEW_X8 = prove
 (mk_forall(`c:byte list`, hview_f_tm),
  GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [hr0_x8_tm; `[word 1:byte]`] THEN REPEAT CONJ_TAC THENL
   [ACCEPT_TAC(MP HRR_TRACE_A TRUTH);
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [hrec1_tm; frag_rec_tm] THEN
    REWRITE_TAC[COND_CLAUSES; tls_wire_in] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
      MAP_EVERY EXISTS_TAC [frag_rec_tm; `[]:byte list`] THEN
      REWRITE_TAC[APPEND_NIL; COND_CLAUSES; tls_wire_in] THEN
      EXISTS_TAC `word 0x0303:int16` THEN CONV_TAC ex_ev];
    CONV_TAC ex_ev THEN REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
    CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[tls_in_hs; APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev;
    CONV_TAC ex_ev_w;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

let hrx8_tm = subst [hr0_x8_tm,`r0:byte list`; ccsp_tm,`c:byte list`]
  `APPEND (r0:byte list) (c:byte list)`;;

let EX_X8_HRR = prove
 (mk_forall(`v:int16`, mk_forall(`u:byte`,
   subst [hrx8_tm,`r:byte list`; hs_a_tm,`s:byte list`]
   `tls_srv_exit (ex_hrr_P H ex_SEAL ex_OPEN) ex_hrr_cfg r s`)),
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`ex_hrr_P H ex_SEAL ex_OPEN`; `ex_hrr_cfg`; `ex_hrr_ss`;
                htr_a; hri_f_tm; hro_a_tm; hrx8_tm; ccsp_tm; `[]:byte list`;
                hs_a_tm; hs_a_tm; `S_START`] TLS_X8_OF_VIEW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ACCEPT_TAC(SPEC ccsp_tm HRR_VIEW_X8);
      MATCH_ACCEPT_TAC TLS_CCS_REC_PLAIN;
      REWRITE_TAC[tls_srv_waits];
      CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL; EX_APPEND1_NE];
      REFL_TAC;
      REWRITE_TAC[TLS_PREFIX_REFL]];
    DISCH_THEN ACCEPT_TAC]);;

(* a handshake record is not a change_cipher_spec record, in either form *)
let EX_CCS_NOT_HANDSHAKE = prove
 (`!P ss tr ri (v:int16) (d:byte list).
     ~tls_ccs_rec P ss tr ri (tls_record (word 22,v,d))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TLS_CCS_REC_SHAPE) THEN
  REWRITE_TAC[tls_record; CONS_11] THEN
  MESON_TAC[W20_22; W23_22]);;

(* ========================================================================= *)
(* The class X13 is not empty, in the states in which the server waits: a    *)
(* close_notify alert (two bytes, description 0, any level) that follows the *)
(* records accepted is an exit, plaintext as the first record (any P and     *)
(* cfg), plaintext or protected after the flight of the 1-RTT handshake of   *)
(* RFC 8448 (S_WAIT_FINISHED), and plaintext after the HelloRetryRequest of  *)
(* its handshake with one (S_START). The alert of the legal runs, user_      *)
(* canceled (90), is not a close_notify record in either form: it stays a    *)
(* record of the wire of the model (EX_VIEW1_ALERT is its view).             *)
(* ========================================================================= *)

let EX_X13_START = prove
 (`!P cfg (v:int16) (lv:byte) (X:byte list) S.
     tls_srv_exit P cfg (APPEND (tls_record (word 21,v,[lv; word 0])) X) S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_exit; tls_x13] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`[]:byte list`; `[]:tls_ev list`; `[]:tls_rec list`;
    `[]:tls_rec list`; `tls_record (word 21:byte,v,[lv; word 0])`;
    `X:byte list`; `S_START`; `[]:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tls_srv_view] THEN
    MAP_EVERY EXISTS_TAC [`[]:byte list`; `[]:byte list`] THEN
    REWRITE_TAC[tls_hs_incomplete; tls_wire_in; tls_wire_out; tls_in_hs;
                tls_in_ccs_off; tls_ev_recv_msgs; tls_ev_ccs_off;
                tls_items; tls_flush; tls_ro_ok; tls_ri_epochs; tls_ev_msgs;
                tls_is_prefix; tls_srv_wire; APPEND; ITLIST; MAP; FILTER;
                LENGTH; ALL; ARITH; EXISTS_REFL; tls_srv_trace; tls_srv_legal;
                NOT_CONS_NIL] THEN
    EXISTS_TAC `[]:tls_server_record_event list` THEN
    REWRITE_TAC[MAP; tls_server_handshake_events; ITLIST;
                TLS_SERVER_RUN_CLAUSES; tls_srv_ccs_ok; tls_srv_auth_ok;
                tls_opt_all; tls_ms_ch1; tls_first_dec; tls_ev_msgs];
    REWRITE_TAC[tls_close_notify_rec] THEN EXISTS_TAC `lv:byte` THEN
    DISJ1_TAC THEN EXISTS_TAC `v:int16` THEN REFL_TAC;
    REWRITE_TAC[tls_srv_waits];
    REWRITE_TAC[tls_srv_wire; tls_wire_out];
    REWRITE_TAC[TLS_PREFIX_NIL]]);;

let cn_rec_tm = `tls_record (word 21:byte,v:int16,[lv:byte; word 0])`;;

(* after the first flight of the 1-RTT handshake (S_WAIT_FINISHED): the view
   of the ClientHello record, with any bytes x after it *)
let view1r_tm = subst [tr1,`tr:tls_ev list`; ro1_tm,`ro:tls_rec list`;
   ri1_tm,`ri:tls_rec list`; rec1_tm,`r1:byte list`; s1_tm,`s1:byte list`]
  `tls_srv_view (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss tr ri ro
     (APPEND r1 (x:byte list)) x s1 [] S_WAIT_FINISHED F`;;

let EX_VIEW1_REST = prove
 (mk_forall(`x:byte list`, mk_imp(fs_tm, view1r_tm)),
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [rec1_tm; `[]:byte list`] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EX_TRACE1 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [rec1_tm; `[]:byte list`] THEN
    REWRITE_TAC[APPEND_NIL; COND_CLAUSES; tls_wire_in] THEN
    EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
    CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev;
    CONV_TAC ex_ev_w;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

(* a plaintext close_notify after the flight *)
let rx13_tm = subst [rec1_tm,`r1:byte list`; cn_rec_tm,`c:byte list`]
  `APPEND (r1:byte list) (c:byte list)`;;

let EX_X13_FIN = prove
 (mk_forall(`v:int16`, mk_forall(`lv:byte`,
   mk_imp(fs_tm, subst [rx13_tm,`r:byte list`; s1_tm,`s1:byte list`]
   `tls_srv_exit (ex_P H ex_SEAL ex_OPEN) ex_cfg r s1`))),
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_srv_exit; tls_x13] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`ex_ss`; tr1; ri1_tm; ro1_tm; cn_rec_tm;
                        `[]:byte list`; `S_WAIT_FINISHED`; s1_tm] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC `APPEND (tls_record (word 21:byte,v:int16,[lv:byte; word 0]))
                        ([]:byte list)` EX_VIEW1_REST) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_close_notify_rec] THEN EXISTS_TAC `lv:byte` THEN
    DISJ1_TAC THEN EXISTS_TAC `v:int16` THEN REFL_TAC;
    REWRITE_TAC[tls_srv_waits];
    REFL_TAC;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

(* a protected close_notify (the client's handshake traffic key) *)
let EX_UNPROTECT_CN = prove
 (`!a k iv (lv:byte).
     tls_unprotect (tls_p_OPEN (ex_P H ex_SEAL ex_OPEN)) a k iv 0
       (tls_protect (tls_p_SEAL (ex_P H ex_SEAL ex_OPEN)) a k iv 0
          (word 21) [lv; word 0])
       (word 21) [lv; word 0]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ex_P; tls_p_SEAL; tls_p_OPEN] THEN
  MP_TAC(SPECL [`ex_SEAL`; `ex_OPEN`; `a:num`; `k:byte list`;
                `iv:byte list`; `0`; `word 21:byte`; `[lv:byte; word 0]`]
               TLS_PROTECT_UNPROTECT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EX_AEAD_CORRECT; LENGTH] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    SIMP_TAC[]]);;

let cnprot_tm = subst [tr1,`tr:tls_ev list`]
  `tls_protect (tls_p_SEAL (ex_P (H:tls_hashf) ex_SEAL ex_OPEN))
     (tls_suite_aead (tls_ms_suite (tls_ev_msgs tr)))
     (tls_c_hs_key (ex_P (H:tls_hashf) ex_SEAL ex_OPEN)
        (tls_ms_suite (tls_ev_msgs tr)) ex_ss
        (tls_sh_prefix (tls_ev_msgs tr)))
     (tls_c_hs_iv (ex_P (H:tls_hashf) ex_SEAL ex_OPEN)
        (tls_ms_suite (tls_ev_msgs tr)) ex_ss
        (tls_sh_prefix (tls_ev_msgs tr)))
     0 (word 21:byte) [lv:byte; word 0]`;;

let rx13p_tm = subst [rec1_tm,`r1:byte list`; cnprot_tm,`c:byte list`]
  `APPEND (r1:byte list) (c:byte list)`;;

let EX_X13_FIN_PROT = prove
 (mk_forall(`lv:byte`,
   mk_imp(fs_tm, subst [rx13p_tm,`r:byte list`; s1_tm,`s1:byte list`]
   `tls_srv_exit (ex_P H ex_SEAL ex_OPEN) ex_cfg r s1`)),
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_srv_exit; tls_x13] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`ex_ss`; tr1; ri1_tm; ro1_tm; cnprot_tm;
                        `[]:byte list`; `S_WAIT_FINISHED`; s1_tm] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC (subst [cnprot_tm,`c:byte list`]
                   `APPEND (c:byte list) ([]:byte list)`) EX_VIEW1_REST) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_close_notify_rec] THEN EXISTS_TAC `lv:byte` THEN
    DISJ2_TAC THEN
    REWRITE_TAC[tls_n_prot; COND_CLAUSES; ADD_CLAUSES] THEN
    MATCH_ACCEPT_TAC EX_UNPROTECT_CN;
    REWRITE_TAC[tls_srv_waits];
    REFL_TAC;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

(* after the HelloRetryRequest (S_START): the view of the first ClientHello
   record, with any bytes x after it *)
let hview_r_tm = subst [htr_a,`tr:tls_ev list`; hri_a_tm,`ri:tls_rec list`;
   hro_a_tm,`ro:tls_rec list`; hrec1_tm,`r1:byte list`; hs_a_tm,`s:byte list`]
  `tls_srv_view (ex_hrr_P H ex_SEAL ex_OPEN) ex_hrr_cfg ex_hrr_ss tr ri ro
     (APPEND r1 (x:byte list)) x s [] S_START F`;;

let HRR_VIEW_REST = prove
 (mk_forall(`x:byte list`, hview_r_tm),
  GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [hr_a_tm; `[]:byte list`] THEN REPEAT CONJ_TAC THENL
   [ACCEPT_TAC(MP HRR_TRACE_A TRUTH);
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [hr_a_tm; `[]:byte list`] THEN
    REWRITE_TAC[APPEND_NIL; COND_CLAUSES; tls_wire_in] THEN
    EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
    CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev;
    CONV_TAC ex_ev_w;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

let rx13h_tm = subst [hrec1_tm,`r1:byte list`; cn_rec_tm,`c:byte list`]
  `APPEND (r1:byte list) (c:byte list)`;;

let EX_X13_HRR = prove
 (mk_forall(`v:int16`, mk_forall(`lv:byte`,
   subst [rx13h_tm,`r:byte list`; hs_a_tm,`s:byte list`]
   `tls_srv_exit (ex_hrr_P H ex_SEAL ex_OPEN) ex_hrr_cfg r s`)),
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_exit; tls_x13] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN
  DISJ2_TAC THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`ex_hrr_ss`; htr_a; hri_a_tm; hro_a_tm; cn_rec_tm;
                        `[]:byte list`; `S_START`; hs_a_tm] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPEC `APPEND (tls_record (word 21:byte,v:int16,[lv:byte; word 0]))
                        ([]:byte list)` HRR_VIEW_REST) THEN
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_close_notify_rec] THEN EXISTS_TAC `lv:byte` THEN
    DISJ1_TAC THEN EXISTS_TAC `v:int16` THEN REFL_TAC;
    REWRITE_TAC[tls_srv_waits];
    REFL_TAC;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

(* the last byte of a record is the last byte of its fragment *)

let TLS_RECORD_LAST = prove
 (`!t v (f:byte list). ~(f = []) ==> LAST (tls_record (t,v,f)) = LAST f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_record; tls_vector; LAST] THEN
  ASM_REWRITE_TAC[APPEND_EQ_NIL; LAST_APPEND]);;

(* the alert of the legal runs is not a close_notify: user_canceled (90), in *)
(* a plaintext record or a protected one                                     *)

let EX_CN_NOT_USER_CANCELED = prove
 (`!P ss tr ri (v:int16) (lv:byte).
     ~tls_close_notify_rec P ss tr ri
        (tls_record (word 21,v,[lv; word 90]))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_close_notify_rec] THEN
  DISCH_THEN(X_CHOOSE_THEN `lv':byte` DISJ_CASES_TAC) THENL
   [POP_ASSUM(X_CHOOSE_THEN `v':int16` MP_TAC) THEN
    DISCH_THEN(MP_TAC o AP_TERM `LAST:byte list->byte`) THEN
    SUBGOAL_THEN `~([lv:byte; word 90] = []) /\ ~([lv':byte; word 0] = [])`
      (fun th -> REWRITE_TAC[MATCH_MP TLS_RECORD_LAST (CONJUNCT1 th);
                             MATCH_MP TLS_RECORD_LAST (CONJUNCT2 th)]) THENL
     [REWRITE_TAC[NOT_CONS_NIL]; ALL_TAC] THEN
    REWRITE_TAC[LAST; NOT_CONS_NIL; COND_CLAUSES] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[];
    POP_ASSUM(MP_TAC o MATCH_MP TLS_UNPROTECT_RECORD) THEN
    REWRITE_TAC[tls_record; CONS_11; W21_23] THEN
    MESON_TAC[]]);;

(* ========================================================================= *)
(* 1.2: the version of a plaintext record is ignored: a ClientHello record   *)
(* of ANY version v is read (a124: F1_NO_OUTCOME)                            *)
(* ========================================================================= *)

let rec1v_tm = `tls_record (word 22:byte,v:int16,rfc8448_1rtt_client_hello)`;;

let view1v_tm = subst [tr1,`tr:tls_ev list`; ro1_tm,`ro:tls_rec list`;
   ri1_tm,`ri:tls_rec list`; rec1v_tm,`rec1:byte list`; s1_tm,`s1:byte list`]
  `tls_srv_view (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss tr ri ro rec1 [] s1 []
     S_WAIT_FINISHED F`;;

let EX_VIEW1_V = prove
 (mk_forall(`v:int16`, mk_imp(fs_tm, view1v_tm)),
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [rec1v_tm; `[]:byte list`] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EX_TRACE1 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [rec1v_tm; `[]:byte list`] THEN
    REWRITE_TAC[APPEND_NIL; COND_CLAUSES; tls_wire_in] THEN
    EXISTS_TAC `v:int16` THEN CONV_TAC ex_ev;
    CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev;
    CONV_TAC ex_ev_w;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

let g0v_tm = subst [rec1v_tm,`rec1:byte list`]
  `TlsGhost ex_ss [] [] [] [] [] [] [] rec1`;;

let g1v_tm = subst [tr1,`tr:tls_ev list`; ri1_tm,`ri:tls_rec list`;
   ro1_tm,`ro:tls_rec list`; rec1v_tm,`rec1:byte list`; s1_tm,`s1:byte list`]
  `TlsGhost ex_ss tr [] ri ro rec1 [] s1 []`;;

let step1v_tm = subst [g0v_tm,`g0:tls_ghost`; g1v_tm,`g1:tls_ghost`]
  `tls_step (ex_P H ex_SEAL ex_OPEN) ex_cfg F F g0 g1 OcBlockedRead`;;

let EX_STEP1_V = prove
 (mk_forall(`v:int16`, mk_imp(fs_tm, step1v_tm)),
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[tls_step; tls_oc_post] THEN
  REWRITE_TAC(sel_thms) THEN REWRITE_TAC[APPEND; APPEND_NIL] THEN
  REPEAT CONJ_TAC THENL
   [ACCEPT_TAC(REWRITE_RULE[APPEND] (SPECL [rec1v_tm; `[]:byte list`]
                                           CONSUME_ALL));
    REWRITE_TAC[tls_is_prefix; APPEND] THEN EXISTS_TAC tr1 THEN
    REWRITE_TAC[];
    REWRITE_TAC[TLS_PREFIX_NIL];
    REWRITE_TAC[TLS_PREFIX_NIL];
    REWRITE_TAC[TLS_PREFIX_NIL];
    EXISTS_TAC `S_WAIT_FINISHED` THEN
    REWRITE_TAC(tls_inv_st :: tls_srv_waits :: tls_rec_incomplete :: sel_thms)
    THEN REWRITE_TAC[APPEND_NIL; LENGTH; ARITH; NOT_CLAUSES; EQ_CLAUSES] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP (SPEC `v:int16` EX_VIEW1_V)) THEN
    REWRITE_TAC[];
    REWRITE_TAC(tls_g_wire :: sel_thms) THEN REWRITE_TAC[APPEND_NIL]]);;

(* ========================================================================= *)
(* 1.3: an alert record [level, user_canceled] after the flight is read and  *)
(* ignored (a124: F2_NOT_EXPLAINED, no view at all)                          *)
(* ========================================================================= *)

let alrec_tm = `tls_record (word 21:byte,word 0x303:int16,[lv:byte; word
  90])`;;

let rec1a_tm = subst [rec1_tm,`r1:byte list`; alrec_tm,`a:byte list`]
  `APPEND (r1:byte list) (a:byte list)`;;

let ria_tm = subst [ri1_tm,`ri1:tls_rec list`]
  `APPEND (ri1:tls_rec list) [TlsRec (word 21) [lv:byte; word 90] F]`;;

let view1a_tm = subst [tr1,`tr:tls_ev list`; ro1_tm,`ro:tls_rec list`;
   ria_tm,`ri:tls_rec list`; rec1a_tm,`rec1:byte list`; s1_tm,`s1:byte list`]
  `tls_srv_view (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss tr ri ro rec1 [] s1 []
     S_WAIT_FINISHED F`;;

let EX_VIEW1_ALERT = prove
 (mk_forall(`lv:byte`, mk_imp(fs_tm, view1a_tm)),
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [rec1a_tm; `[]:byte list`] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EX_TRACE1 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[APPEND; tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [rec1_tm; alrec_tm] THEN
    REWRITE_TAC[COND_CLAUSES; tls_wire_in] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
      MAP_EVERY EXISTS_TAC [alrec_tm; `[]:byte list`] THEN
      REWRITE_TAC[APPEND_NIL] THEN CONJ_TAC THENL
       [DISJ2_TAC THEN DISJ2_TAC THEN CONJ_TAC THENL
         [REWRITE_TAC[LENGTH; ARITH];
          REWRITE_TAC[ARITH_RULE `1 = SUC 0`; EL; HD; TL]];
        EXISTS_TAC `word 0x303:int16` THEN REWRITE_TAC[LENGTH; ARITH]]];
    REWRITE_TAC[APPEND; tls_ri_epochs; TLS_SENT_SH_EVAL] THEN CONV_TAC ex_ev;
    CONV_TAC ex_ev THEN REWRITE_TAC[tls_in_hs; APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    CONV_TAC ex_ev THEN REWRITE_TAC[tls_in_ccs_off; tls_ev_ccs_off];
    CONV_TAC ex_ev_w;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

(* ========================================================================= *)
(* X14 is not empty: the flight of RFC 8448 (S_WAIT_FINISHED) with the       *)
(* ClientHello record followed by n protected alert records [level, user_    *)
(* canceled], the alerts that the wire of the model has after the            *)
(* ServerHello, is a view for every n, and for n >= 2^64 its bytes read are  *)
(* in the exit class X14 (any bytes read: they exist). The number of records *)
(* is symbolic (REPLICATE n): a list of 2^64 records is never built.         *)
(* ========================================================================= *)

let W21_20 = prove(`~(word 21:byte = word 20)`, CONV_TAC WORD_REDUCE_CONV);;

let TLS_N_PROT_REPLICATE = prove
 (`!n t (d:byte list). tls_n_prot (REPLICATE n (TlsRec t d T)) = n`,
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[REPLICATE; tls_n_prot; COND_CLAUSES] THEN ARITH_TAC);;

let TLS_RI_EPOCHS_ALERTS = prove
 (`!n (lv:byte).
     tls_ri_epochs T (REPLICATE n (TlsRec (word 21) [lv; word 90] T))`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; tls_ri_epochs; IMP_CLAUSES]);;

let TLS_IN_HS_ALERTS = prove
 (`!n (lv:byte).
     tls_in_hs (REPLICATE n (TlsRec (word 21) [lv; word 90] T)) = []`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; tls_in_hs; W21_22]);;

let TLS_IN_CCS_OFF_ALERTS = prove
 (`!n k (lv:byte).
     tls_in_ccs_off k (REPLICATE n (TlsRec (word 21) [lv; word 90] T)) = []`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; tls_in_ccs_off; W21_22; W21_20]);;

(* the wire of n protected alerts exists when every sequence number has an   *)
(* opening to the alert                                                      *)
let TLS_WIRE_IN_ALERTS = prove
 (`!P c ss ms_sh (lv:byte).
     (!sn. ?r. tls_unprotect (tls_p_OPEN P) (tls_suite_aead c)
                 (tls_c_hs_key P c ss ms_sh) (tls_c_hs_iv P c ss ms_sh)
                 sn r (word 21) [lv; word 90])
     ==> !n sn. ?R. tls_wire_in P c ss ms_sh sn
                      (REPLICATE n (TlsRec (word 21) [lv; word 90] T)) R`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "OP") THEN INDUCT_TAC THENL
   [GEN_TAC THEN EXISTS_TAC `[]:byte list` THEN
    REWRITE_TAC[REPLICATE; tls_wire_in];
    X_GEN_TAC `sn:num` THEN
    FIRST_X_ASSUM(fun th ->
      if can (find_term (fun t -> try fst(dest_const t) = "tls_wire_in"
                                  with Failure _ -> false)) (concl th)
      then X_CHOOSE_TAC `R':byte list` (SPEC `sn + 1` th) else NO_TAC) THEN
    USE_THEN "OP" (X_CHOOSE_TAC `r:byte list` o SPEC `sn:num`) THEN
    EXISTS_TAC `APPEND (r:byte list) R'` THEN
    REWRITE_TAC[REPLICATE; tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [`r:byte list`; `R':byte list`] THEN
    REWRITE_TAC[COND_CLAUSES] THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[LENGTH; ARITH];
      REWRITE_TAC[ARITH_RULE `1 = SUC 0`; EL; HD; TL]]]);;

let EX_UNPROTECT_ALERT = prove
 (`!a k iv sn (lv:byte).
     ?r. tls_unprotect (tls_p_OPEN (ex_P H ex_SEAL ex_OPEN)) a k iv sn r
           (word 21) [lv; word 90]`,
  REPEAT GEN_TAC THEN
  EXISTS_TAC `tls_protect (tls_p_SEAL (ex_P H ex_SEAL ex_OPEN)) a k iv sn
                (word 21) [lv:byte; word 90]` THEN
  REWRITE_TAC[ex_P; tls_p_SEAL; tls_p_OPEN] THEN
  MP_TAC(SPECL [`ex_SEAL`; `ex_OPEN`; `a:num`; `k:byte list`;
                `iv:byte list`; `sn:num`; `word 21:byte`;
                `[lv:byte; word 90]`] TLS_PROTECT_UNPROTECT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EX_AEAD_CORRECT; LENGTH] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
    SIMP_TAC[]]);;

let EX_WIRE_ALERTS = prove
 (subst [tr1,`tr:tls_ev list`]
  `!(lv:byte) n sn. ?R. tls_wire_in (ex_P (H:tls_hashf) ex_SEAL ex_OPEN)
      (tls_ms_suite (tls_ev_msgs tr)) ex_ss (tls_sh_prefix (tls_ev_msgs tr))
      sn (REPLICATE n (TlsRec (word 21) [lv; word 90] T)) R`,
  GEN_TAC THEN MATCH_MP_TAC TLS_WIRE_IN_ALERTS THEN
  X_GEN_TAC `sn:num` THEN MATCH_ACCEPT_TAC EX_UNPROTECT_ALERT);;

let viewAn_tm = subst [tr1,`tr:tls_ev list`; ro1_tm,`ro:tls_rec list`;
   s1_tm,`s1:byte list`]
  `?R. tls_srv_view (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss tr
         (CONS (TlsRec (word 22) rfc8448_1rtt_client_hello F)
               (REPLICATE n (TlsRec (word 21) [lv:byte; word 90] T)))
         ro R [] s1 [] S_WAIT_FINISHED F`;;

let EX_VIEW1_ALERTS = prove
 (mk_forall(`lv:byte`, mk_forall(`n:num`, mk_imp(fs_tm, viewAn_tm))),
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_TAC `Ra:byte list`
    (SPECL [`lv:byte`; `n:num`; `0`] EX_WIRE_ALERTS) THEN
  EXISTS_TAC `APPEND (tls_record (word 22:byte,word 0x301:int16,
                       rfc8448_1rtt_client_hello)) Ra` THEN
  REWRITE_TAC[tls_srv_view] THEN
  MAP_EVERY EXISTS_TAC [`APPEND (tls_record (word 22:byte,word 0x301:int16,
                       rfc8448_1rtt_client_hello)) Ra`; `[]:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC EX_TRACE1 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_wire_in] THEN
    MAP_EVERY EXISTS_TAC [`tls_record (word 22:byte,word 0x301:int16,
                            rfc8448_1rtt_client_hello)`; `Ra:byte list`] THEN
    REWRITE_TAC[COND_CLAUSES] THEN
    CONJ_TAC THENL
     [EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[tls_ri_epochs; TLS_RI_EPOCHS_ALERTS; TLS_SENT_SH_EVAL] THEN
    CONV_TAC ex_ev THEN MATCH_ACCEPT_TAC TLS_RI_EPOCHS_ALERTS;
    REWRITE_TAC[tls_in_hs; TLS_IN_HS_ALERTS; APPEND_NIL] THEN
    CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
    REWRITE_TAC[tls_in_ccs_off; TLS_IN_CCS_OFF_ALERTS; COND_CLAUSES] THEN
    CONV_TAC ex_ev;
    CONV_TAC ex_ev_w;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

let EX_X14 = prove
 (mk_imp(fs_tm, subst [s1_tm,`s1:byte list`]
  `!(lv:byte) n. 2 EXP 64 <= n
      ==> ?R. tls_srv_exit (ex_P H ex_SEAL ex_OPEN) ex_cfg R s1`),
  DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`lv:byte`; `n:num`] EX_VIEW1_ALERTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `R:byte list`) THEN
  EXISTS_TAC `R:byte list` THEN
  MATCH_MP_TAC TLS_X14_OF_VIEW THEN
  MAP_EVERY EXISTS_TAC [`ex_ss`; tr1;
    `CONS (TlsRec (word 22) rfc8448_1rtt_client_hello F)
          (REPLICATE n (TlsRec (word 21) [lv:byte; word 90] T))`;
    ro1_tm; `[]:byte list`; `S_WAIT_FINISHED`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[tls_srv_waits];
    REFL_TAC;
    REWRITE_TAC[tls_n_prot; TLS_N_PROT_REPLICATE; COND_CLAUSES;
                ADD_CLAUSES] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ========================================================================= *)
(* 1.5: an SSL 2.0 format first byte (bit 7 set) at a record boundary is an  *)
(* exit, in every state (a124: F4_NO_OUTCOME, no outcome at all)             *)
(* ========================================================================= *)

let EX_X0 = prove
 (`!P cfg (X:byte list) S. tls_srv_exit P cfg (CONS (word 0x80:byte) X) S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_exit; tls_x0] THEN DISJ1_TAC THEN
  MAP_EVERY EXISTS_TAC [`[]:byte list`; `[]:tls_ev list`; `[]:tls_rec list`;
    `[]:tls_rec list`; `CONS (word 0x80:byte) X`; `S_START`;
    `[]:byte list`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tls_srv_view] THEN
    MAP_EVERY EXISTS_TAC [`[]:byte list`; `[]:byte list`] THEN
    REWRITE_TAC[tls_hs_incomplete; tls_wire_in; tls_wire_out; tls_in_hs;
                tls_in_ccs_off; tls_ev_recv_msgs; tls_ev_ccs_off;
                tls_items; tls_flush; tls_ro_ok; tls_ri_epochs; tls_ev_msgs;
                tls_is_prefix; tls_srv_wire; APPEND; ITLIST; MAP; FILTER;
                LENGTH; ALL; ARITH; EXISTS_REFL; tls_srv_trace; tls_srv_legal;
                NOT_CONS_NIL] THEN
    EXISTS_TAC `[]:tls_server_record_event list` THEN
    REWRITE_TAC[MAP; tls_server_handshake_events; ITLIST;
                TLS_SERVER_RUN_CLAUSES; tls_srv_ccs_ok; tls_srv_auth_ok;
                tls_opt_all; tls_ms_ch1; tls_first_dec; tls_ev_msgs];
    REWRITE_TAC[NOT_CONS_NIL];
    REWRITE_TAC[HD; VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[tls_srv_waits];
    REWRITE_TAC[tls_srv_wire; tls_wire_out];
    REWRITE_TAC[TLS_PREFIX_NIL]]);;

(* ========================================================================= *)
(* 1.4: no bound on the inner plaintext: a record of 20000 bytes of content  *)
(* is unpadded (a124: INNER_BOUND)                                           *)
(* ========================================================================= *)

let W22_0 = prove(`~(word 22:byte = word 0)`,
  CONV_TAC(RAND_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let TLS_UNPAD_LONG = prove
 (`!d:byte list. LENGTH d = 20000
     ==> 2 EXP 14 + 1 < LENGTH (tls_inner_plaintext (d,word 22,5)) /\
         tls_unpad 0 (REVERSE (tls_inner_plaintext (d,word 22,5))) =
         SOME(d,word 22,5)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[tls_inner_plaintext; LENGTH_APPEND; LENGTH; LENGTH_REPLICATE]
     THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MP_TAC(SPECL [`d:byte list`; `word 22:byte`; `5`] TLS_INNER_ROUNDTRIP) THEN
    REWRITE_TAC[W22_0]]);;

(* ========================================================================= *)
(* 2.9: no blocked-on-write in a fair environment (a124: EX_STEP1_BW holds   *)
(* for fair = T); the same ghost step still holds when the send callback may *)
(* fail with EAGAIN                                                          *)
(* ========================================================================= *)

let TLS_STEP_NO_BW_FAIR = prove
 (`!P cfg fr g g'. ~tls_step P cfg fr T g g' OcBlockedWrite`,
  REWRITE_TAC[tls_step; tls_oc_post; NOT_CLAUSES; AND_CLAUSES]);;

let g1b_tm = subst [tr1,`tr:tls_ev list`; ri1_tm,`ri:tls_rec list`;
   ro1_tm,`ro:tls_rec list`; rec1_tm,`rec1:byte list`;
   `[]:byte list`,`s1:byte list`]
  `TlsGhost ex_ss tr [] ri ro rec1 [] s1 []`;;

let view1b_tm = subst [tr1,`tr:tls_ev list`; ro1_tm,`ro:tls_rec list`;
   ri1_tm,`ri:tls_rec list`; rec1_tm,`rec1:byte list`]
  `tls_srv_view (ex_P H ex_SEAL ex_OPEN) ex_cfg ex_ss tr ri ro rec1 [] []
     [] S_WAIT_FINISHED F`;;

let EX_VIEW1_NOSEND = prove
 (mk_imp(fs_tm, view1b_tm),
  DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MP EX_VIEW1) THEN
  REWRITE_TAC[tls_srv_view; TLS_PREFIX_NIL; TLS_PREFIX_REFL_G]);;

let step1b_tm = subst [g0_tm,`g0:tls_ghost`; g1b_tm,`g1:tls_ghost`]
  `tls_step (ex_P H ex_SEAL ex_OPEN) ex_cfg F F g0 g1 OcBlockedWrite`;;

let TLS_WIRE_OUT_PLAIN_NE = prove
 (`!P c ss ms_sh sn t d rs.
     ~(tls_wire_out P c ss ms_sh sn (CONS (TlsRec t d F) rs) = [])`,
  REWRITE_TAC[tls_wire_out; COND_CLAUSES; tls_plain; tls_record; APPEND;
              NOT_CONS_NIL]);;

let EX_STEP1_BW_UNFAIR = prove
 (mk_imp(fs_tm, step1b_tm),
  DISCH_TAC THEN REWRITE_TAC[tls_step; tls_oc_post] THEN
  REWRITE_TAC(sel_thms) THEN REWRITE_TAC[APPEND; APPEND_NIL] THEN
  REPEAT CONJ_TAC THEN
  FIRST [ACCEPT_TAC(REWRITE_RULE[APPEND]
                      (SPECL [rec1_tm; `[]:byte list`] CONSUME_ALL));
         REWRITE_TAC[TLS_PREFIX_NIL] THEN NO_TAC;
         REWRITE_TAC[NOT_CLAUSES] THEN NO_TAC;
         REWRITE_TAC[tls_inv_abs; tls_inv_st] THEN
         EXISTS_TAC `S_WAIT_FINISHED` THEN
         REWRITE_TAC(tls_rec_incomplete :: sel_thms) THEN
         REWRITE_TAC[APPEND_NIL; LENGTH; ARITH; NOT_CLAUSES; EQ_CLAUSES] THEN
         FIRST_ASSUM(MP_TAC o MP EX_VIEW1_NOSEND) THEN REWRITE_TAC[] THEN
         NO_TAC;
         REWRITE_TAC[tls_g_wire] THEN REWRITE_TAC(sel_thms) THEN
         REWRITE_TAC[APPEND_NIL] THEN
         ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN
         REWRITE_TAC[tls_srv_wire; TLS_WIRE_OUT_PLAIN_NE] THEN NO_TAC]);;

let TLS_REC_NOT_ATMOST_ONE = prove
 (`!t v (d:byte list) X. LENGTH d < 65536 /\ ~(X = [])
      ==> ~tls_rec_atmost_one (APPEND (tls_record(t,v,d)) X)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP LIST2 (SPEC `v:int16` LENGTH_TLS_U16)) THEN
  MP_TAC(MATCH_MP LIST2 (SPECL [`2`; `LENGTH(d:byte list)`] LENGTH_TLS_UINT))
    THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:byte`; `e:byte`] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`a:byte`; `b:byte`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `tls_num [c:byte;e] = LENGTH(d:byte list)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `tls_uint 2 (LENGTH(d:byte list)) =
     [c:byte;e]`)] THEN
    REWRITE_TAC[TLS_NUM_TLS_UINT] THEN
    CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_SIMP_TAC[MOD_LT];
    ALL_TAC] THEN
  REWRITE_TAC[tls_rec_atmost_one; tls_record; tls_vector; APPEND] THEN
  ASM_REWRITE_TAC[APPEND] THEN
  REWRITE_TAC[ARITH_RULE `3 = SUC 2`; ARITH_RULE `4 = SUC 3`;
              ARITH_RULE `2 = SUC 1`; ARITH_RULE `1 = SUC 0`; EL; HD; TL;
              APPEND] THEN
  ASM_REWRITE_TAC[LENGTH; LENGTH_APPEND] THEN
  MP_TAC(ISPEC `X:byte list` LENGTH_EQ_NIL) THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let TLS_FAILED_NOT_ANY_REST = prove
 (`!P cfg fair_r fair_w g t v (d:byte list) X.
     tls_g_rest g = APPEND (tls_record(t,v,d)) X /\ LENGTH d < 65536 /\
     ~(X = [])
     ==> ~tls_oc_post P cfg fair_r fair_w OcFailed g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_oc_post] THEN
  DISCH_THEN(X_CHOOSE_THEN `pend:byte list` (X_CHOOSE_THEN
    `st:tls_server_state`
    (MP_TAC o CONJUNCT2))) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`t:byte`; `v:int16`; `d:byte list`; `X:byte list`]
               TLS_REC_NOT_ATMOST_ONE) THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* 1.4 (maximal padded record) and 1.6/2.3 (the schemes of the certificate   *)
(* are those of the policy that its key can make, s2n_cert_rel: tested on    *)
(* the dumps by the memory regression, here the abstract predicates on the   *)
(* list that s2n_cert_rel gives for a P-256 key)                             *)
(* ========================================================================= *)

let TLS_UNPAD_MAXIMAL = prove
 (`!d:byte list. LENGTH d = 16384
     ==> 2 EXP 14 + 1 < LENGTH (tls_inner_plaintext (d,word 22,16)) /\
         tls_unpad 0 (REVERSE (tls_inner_plaintext (d,word 22,16))) =
         SOME(d,word 22,16)`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[tls_inner_plaintext; LENGTH_APPEND; LENGTH;
                LENGTH_REPLICATE] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    MP_TAC(SPECL [`d:byte list`; `word 22:byte`; `16`] TLS_INNER_ROUNDTRIP)
      THEN
    REWRITE_TAC[W22_0]]);;

(* decoders of the lists of schemes of the two ClientHellos *)
let sa_th = prove(`tls_decode tls_get_signature_scheme_list [word 0:byte; word
  2; word 8; word 4] = SOME [word 0x0804:int16]`, TLS_KAT_TAC []);;

let sa_th2 = prove(`tls_decode tls_get_signature_scheme_list [word 0:byte;
  word 2; word 5; word 3] = SOME [word 0x0503:int16]`, TLS_KAT_TAC []);;

Compute.add_thms [sa_th; sa_th2; tls_cert_legal; tls_offered_usable;
  tls_cv_scheme_ok; tls_cert_schemes; tls_cert_chain; tls_cfg_certs;
  tls_ch_sigalgs; tls_opt_decode; tls_opt_mem; tls_cfg_suites; tls_cfg_groups]
  ex_cs;;

(* the ClientHello of RFC 8448 with signature_algorithms =                   *)
(* [rsa_pss_rsae_sha256], or [ecdsa_secp384r1_sha384]                        *)
let ch_sa = ch_with (map (fun e -> if fst(dest_pair e) = w16 0x0d then ext
  0x0d [0;2;8;4] else e) ch0_exts);;

let ch_sa2 = ch_with (map (fun e -> if fst(dest_pair e) = w16 0x0d then ext
  0x0d [0;2;5;3] else e) ch0_exts);;

(* the configuration with the schemes that s2n_cert_rel gives to a P-256 key *)
let cfg_filt = `TlsCfg [word 0x1301] [word 0x1d:int16]
   [([[word 1:byte]], [word 0x0403:int16], 7)]`;;

let leg_f cha ss = evb (subst [cfg_filt,`cfg:tls_cfg`;
  cha,`ch:tls_client_hello`;
                               ss,`ss:int16`]
  `tls_cert_legal cfg ch (HD(tls_cfg_certs cfg)) ss`);;

let t128_check id desc got expect =
  Printf.printf "T128 %-6s %s %s (got %s, expected %s)\n%!" id
    (if got = expect then "PASS" else "FAIL") desc got expect;;

t128_check "1.6a"
  "client lists only rsa_pss_rsae_sha256: 0403 legal (the image sends it)"
  (leg_f ch_sa `word 0x0403:int16`) "true";;

t128_check "1.6b" "... and 0804 (a key that cannot make it) is not legal"
  (leg_f ch_sa `word 0x0804:int16`) "false";;

t128_check "2.3a"
  "client lists only ecdsa_secp384r1_sha384: 0503 is not legal for a P-256 key"
  (leg_f ch_sa2 `word 0x0503:int16`) "false";;

t128_check "2.3b" "... and 0403 (the fallback of RFC 8446, 4.4.3) is legal"
  (leg_f ch_sa2 `word 0x0403:int16`) "true";;

(* ========================================================================= *)
(* Statement-level checks: the items of the review that change the SHAPE of  *)
(* a definition or of a statement (2.1, 2.2, 2.4, 3.1, 3.3, 3.8)             *)
(* ========================================================================= *)

let has_sub tm sub = can (find_term (fun t -> aconv t sub)) tm;;

let has_var_named tm n = can (find_term (fun t -> is_var t && name_of t = n))
  tm;;

let def_rhs th = rand(snd(strip_forall(concl th)));;

t128_check "3.1" "tls_rec_ok is gone"
  (string_of_bool(try ignore(get_const_type "tls_rec_ok"); true
                  with _ -> false)) "false";;

t128_check "2.9" "blocked on write needs a send callback that is not fair"
  (string_of_bool(has_sub (concl tls_oc_post) `~(fair_w:bool)`)) "true";;

(* ========================================================================= *)
(* The negative-conformance run (FINDINGS.md of the project, entries 57,     *)
(* 61, 64 and 65 of FINDINGS.md: N1, N5, N8, N9): the departures of the      *)
(* image that are inside the scope of the design.                            *)
(*   N8 (64) quic_transport_parameters: exit class X1 (definition changed).  *)
(*   N9 (65) two chains of different key types: tls_cert_legal relaxed.      *)
(*   N5 (61) pre_shared_key not last: the definitions never checked it (a    *)
(*           relaxation, REL_PSK_LAST); the offer of a PSK is out of scope   *)
(*           now (patch H8: exit class X1, like N8), whatever its position.  *)
(*   N1 (57) Finished followed by bytes: a failed call that leaves the       *)
(*           handshake complete: the failed outcome covers it, as before.    *)
(* ========================================================================= *)

(* ---- N8: the extension of type 57 makes a ClientHello a class-X1 exit --- *)

let TLS_X1_QUIC = prove
 (`!P cfg ms ch. ~(tls_ch_ext ch (word 57:int16) = NONE)
                 ==> ~tls_ch_in_scope ch /\ tls_exit_ch P cfg ms ch`,
  REWRITE_TAC[tls_exit_ch; tls_ch_in_scope] THEN MESON_TAC[]);;

let TLS_NO_SRV_CH_OK_QUIC = prove
 (`!cfg ms ch. ~(tls_ch_ext ch (word 57:int16) = NONE)
               ==> ~tls_srv_ch_ok cfg ms ch`,
  REWRITE_TAC[tls_srv_ch_ok; tls_ch_in_scope] THEN MESON_TAC[]);;

let srvq ms ch =
  evb (subst [ms,`ms:(byte list)list`; ch,`ch:tls_client_hello`]
    `tls_srv_ch_ok ex_cfg ms ch`);;

let nil_ms = `[]:(byte list)list`;;

let ch_quic = ch_with (ch0_exts @ [ext 0x39 []]);;

t128_check "N8a" "ClientHello + quic_transport_parameters (57), empty: exit X1"
  (exitq nil_ms ch_quic) "true";;

t128_check "N8b" "... with a 10-byte body: exit X1"
  (exitq nil_ms (ch_with (ch0_exts @ [ext 0x39 (1--10)]))) "true";;

t128_check "N8c" "... and tls_srv_ch_ok does not accept it"
  (srvq nil_ms ch_quic) "false";;

t128_check "N8d" "the RFC 8448 ClientHello is accepted (control)"
  (srvq nil_ms ch0) "true";;

t128_check "N8e" "an unknown extension 0x7777 is ignored: accepted (control)"
  (srvq nil_ms (ch_with (ch0_exts @ [ext 0x7777 [1;2]]))) "true";;

t128_check "N8f" "... and is not an exit (control)"
  (exitq nil_ms (ch_with (ch0_exts @ [ext 0x7777 [1;2]]))) "false";;

(* ---- N5: a pre_shared_key extension, anywhere in the extensions, makes a  *)
(* ClientHello a class-X1 exit (patch H8: the offer of a PSK is not          *)
(* claimed); before it the offer was accepted in any position (REL_PSK_LAST) *)

let TLS_X1_PSK = prove
 (`!P cfg ms ch. ~(tls_ch_ext ch tls_ext_pre_shared_key = NONE)
                 ==> ~tls_ch_in_scope ch /\ tls_exit_ch P cfg ms ch`,
  REWRITE_TAC[tls_exit_ch; tls_ch_in_scope] THEN MESON_TAC[]);;

let TLS_NO_SRV_CH_OK_PSK = prove
 (`!cfg ms ch. ~(tls_ch_ext ch tls_ext_pre_shared_key = NONE)
               ==> ~tls_srv_ch_ok cfg ms ch`,
  REWRITE_TAC[tls_srv_ch_ok; tls_ch_in_scope] THEN MESON_TAC[]);;

let psk_e = ext 0x29 [0;1;0;0;0;0;0;0;0;0];;

let modes_e = ext 0x2d [1;1];;

let chp l = ch_with (ch0_exts @ [modes_e; psk_e] @ l);;

t128_check "N5a" "pre_shared_key last: exit X1"
  (exitq nil_ms (chp [])) "true";;

t128_check "N5b" "... and tls_srv_ch_ok does not accept it"
  (srvq nil_ms (chp [])) "false";;

t128_check "N5c" "pre_shared_key followed by an unknown type 0x7777: exit X1"
  (exitq nil_ms (chp [ext 0x7777 [1;2]])) "true";;

t128_check "N5d" "... by GREASE 0x0a0a: exit X1"
  (exitq nil_ms (chp [ext 0x0a0a []])) "true";;

t128_check "N5e" "... by padding (21): exit X1"
  (exitq nil_ms (chp [ext 0x15 [0;0;0]])) "true";;

t128_check "N5f" "... by post_handshake_auth (49): exit X1"
  (exitq nil_ms (chp [ext 0x31 []])) "true";;

t128_check "N5g" "... by status_request (5): exit X1, not accepted"
  (srvq nil_ms (chp [ext 0x05 [1;0;0;0;0]])) "false";;

t128_check "N5h" "pre_shared_key alone, no psk_key_exchange_modes: exit X1"
  (exitq nil_ms (ch_with (ch0_exts @ [psk_e]))) "true";;

t128_check "N5i" "psk_key_exchange_modes without pre_shared_key: no exit"
  (exitq nil_ms (ch_with (ch0_exts @ [modes_e]))) "false";;

t128_check "N5j" "... and it is accepted (control)"
  (srvq nil_ms (ch_with (ch0_exts @ [modes_e]))) "true";;

t128_check "N5k" "session_ticket (35), empty: no exit, accepted (control)"
  (srvq nil_ms (ch_with (ch0_exts @ [ext 0x23 []]))) "true";;

t128_check "N5l" "the RFC 8448 ClientHello is not an exit (control)"
  (exitq nil_ms ch0) "false";;

(* ---- X12: the second ClientHello after a HelloRetryRequest that has no    *)
(* entry for the group of the HelloRetryRequest that AWS-LC decodes is a     *)
(* class-X12 exit. tls_srv_ch_ok does not look at the points: before X12 a   *)
(* hello whose entry for the group is one that the library rejects was in    *)
(* scope and accepted, and the library then kept no client key (patch X12)   *)

let srv2q ch = evb (subst [hms,`ms:(byte list)list`;
  ch,`ch:tls_client_hello`] `tls_srv_ch_ok ex_hrr_cfg ms ch`);;

t128_check "X12a" "second ClientHello, a P-256 entry that AWS-LC rejects: exit"
  (exit2p (ch2_ks [p256_bad])) "true";;

t128_check "X12b" "... and tls_srv_ch_ok accepts it (it was in scope before)"
  (srv2q (ch2_ks [p256_bad])) "true";;

t128_check "X12c" "a P-256 entry of 64 bytes: exit, accepted"
  (exit2p (ch2_ks [p256_short]) ^ " " ^ srv2q (ch2_ks [p256_short]))
  "true true";;

t128_check "X12d" "the entry decodes: not an exit (control)"
  (exit2p (ch2_ks [p256_ok])) "false";;

t128_check "X12e" "... and it is accepted (control)"
  (srv2q (ch2_ks [p256_ok])) "true";;

t128_check "X12f" "the RFC 8448 second ClientHello is not an exit (control)"
  (exit2p ch2) "false";;

t128_check "X12g" "no key_share extension (X5): exit, not accepted"
  (exit2p (ch2_with (drop_ext ch2_exts 0x33)) ^ " " ^
   srv2q (ch2_with (drop_ext ch2_exts 0x33))) "true false";;

t128_check "X12h" "one x25519 entry (the group is P-256, X5): exit, not ok"
  (exit2p (ch2_ks [x25519_ok]) ^ " " ^ srv2q (ch2_ks [x25519_ok]))
  "true false";;

t128_check "X12i" "an empty list of entries: exit, not accepted"
  (exit2p (ch2_ks []) ^ " " ^ srv2q (ch2_ks [])) "true false";;

t128_check "X12j" "two entries for P-256, one decodes: not an exit (control)"
  (exit2p (ch2_ks [p256_bad; p256_ok])) "false";;

t128_check "X12k" "... entries for x25519 and P-256 that decode: no exit"
  (exit2p (ch2_ks [x25519_ok; p256_ok])) "false";;

t128_check "X12l" "the first ClientHello, a rejected P-256 entry only: X4"
  (exitq nil_ms (ch_ks [p256_bad]) ^ " " ^
   x12q nil_ms (ch_ks [p256_bad])) "true false";;

t128_check "X12m" "the first ClientHello, an empty list of entries: no exit"
  (exitq nil_ms (ch_ks []) ^ " " ^ x12q nil_ms (ch_ks [])) "false false";;

t128_check "X12n" "the first ClientHello, P-256 rejected, x25519 decodes"
  (exitq nil_ms (ch_ks [p256_bad; x25519_ok])) "false";;

(* ---- X12 and the legality of g: the second ClientHello must offer the     *)
(* group of the HelloRetryRequest in its supported_groups (and the policy    *)
(* must allow it), not only carry an entry for it that AWS-LC decodes: the   *)
(* library keeps the entry only for a curve whose slot this hello records,   *)
(* and the model has no ServerHello for a group that is not legal for the    *)
(* last hello (tls_srv_sh_ok)                                                *)

let srv2qc cfg ch = evb (subst [hms,`ms:(byte list)list`; cfg,`cfg:tls_cfg`;
  ch,`ch:tls_client_hello`] `tls_srv_ch_ok cfg ms ch`);;

t128_check "X12o" "decoded P-256 entry, P-256 not in supported_groups: exit"
  (exit2pc `ex_hrr_cfg` (ch2_gs [0x1d])) "true";;

t128_check "X12p" "... it is X12 (tls_x12), not X5 (the entry is for g)"
  (x12qc `ex_hrr_cfg` hms (ch2_gs [0x1d]) ^ " " ^ x5q hms (ch2_gs [0x1d]))
  "true false";;

t128_check "X12q" "x25519 only in the policy, P-256 offered and decoded: exit"
  (exit2pc hcfg3 ch2) "true";;

t128_check "X12r" "P-256 offered after x25519, entry decodes (control)"
  (exit2pc `ex_hrr_cfg` (ch2_gs [0x1d; 0x17])) "false";;

t128_check "X12s" "policy x25519 and P-256, hello offers x25519 only: exit, ok"
  (exit2pc hcfg2 (ch2_gs [0x1d]) ^ " " ^ srv2qc hcfg2 (ch2_gs [0x1d]))
  "true true";;

(* ---- N9: two chains of different key types, with a server_name --------- *)

let TLS_CERT_LEGAL_MIXED = prove
 (`!cfg ch cert ss.
     tls_cfg_mixed cfg /\ ~(tls_ch_ext ch tls_ext_server_name = NONE) /\
     MEM cert (tls_cfg_certs cfg) /\ MEM ss (tls_cert_schemes cert) /\
     tls_cv_scheme_ok ss /\
     ~EX (\ss'. tls_cv_scheme_ok ss' /\ tls_opt_mem ss' (tls_ch_sigalgs ch))
         (tls_cert_schemes cert)
     ==> tls_cert_legal cfg ch cert ss`,
  REWRITE_TAC[tls_cert_legal] THEN MESON_TAC[]);;

let TLS_CERT_LEGAL_UNCHANGED = prove
 (`!cfg ch cert ss.
     (~tls_cfg_mixed cfg \/ tls_ch_ext ch tls_ext_server_name = NONE)
     ==> (tls_cert_legal cfg ch cert ss <=>
          MEM cert (tls_cfg_certs cfg) /\ MEM ss (tls_cert_schemes cert) /\
          tls_cv_scheme_ok ss /\
          (tls_opt_mem ss (tls_ch_sigalgs ch) \/
           ~tls_offered_usable cfg ch))`,
  REWRITE_TAC[tls_cert_legal] THEN MESON_TAC[]);;

let sa_th3 = prove(`tls_decode tls_get_signature_scheme_list
  [word 0:byte; word 2; word 4; word 3] = SOME [word 0x0403:int16]`,
  TLS_KAT_TAC []);;

let sa_th4 = prove(`tls_decode tls_get_signature_scheme_list
  [word 0:byte; word 2; word 8; word 4] = SOME [word 0x0804:int16]`,
  TLS_KAT_TAC []);;

Compute.add_thms [sa_th3; sa_th4; tls_cfg_mixed; HD; TL] ex_cs;;

(* RSA key (rsa_pss_rsae schemes) and P-256 key: the two default chains *)
let cfg_mix = `TlsCfg [word 0x1301] [word 0x1d:int16]
   [([[word 1:byte]], [word 0x0403:int16], 7);
    ([[word 2:byte]], [word 0x0804:int16; word 0x0805; word 0x0806], 8)]`;;

let cfg_one = `TlsCfg [word 0x1301] [word 0x1d:int16]
   [([[word 1:byte]], [word 0x0403:int16], 7)]`;;

let sig_exts sa = map (fun e -> if fst(dest_pair e) = w16 0x0d then sa else e)
                      ch0_exts;;

let ch_sa_sni = ch_with (sig_exts (ext 0x0d [0;2;8;4]));;

let ch_sa3_sni = ch_with (sig_exts (ext 0x0d [0;2;4;3]));;

let ch_sa_nosni = ch_with (drop_ext (sig_exts (ext 0x0d [0;2;8;4])) 0x00);;

let leg_m cfg cha k ss =
  evb (subst [cfg,`cfg:tls_cfg`; cha,`ch:tls_client_hello`; ss,`ss:int16`]
    (if k = 0 then `tls_cert_legal cfg ch (HD(tls_cfg_certs cfg)) ss`
     else `tls_cert_legal cfg ch (HD(TL(tls_cfg_certs cfg))) ss`));;

let mixed_q cfg = evb (subst [cfg,`cfg:tls_cfg`] `tls_cfg_mixed cfg`);;

let sni_q cha = evb (subst [cha,`ch:tls_client_hello`]
  `~(tls_ch_ext ch tls_ext_server_name = NONE)`);;

t128_check "N9s" "the RFC 8448 ClientHello has a server_name"
  (sni_q ch_sa_sni) "true";;

t128_check "N9t" "... and the variant without the extension has none"
  (sni_q ch_sa_nosni) "false";;

t128_check "N9a"
  "two chains, name, list 0804 only: ECDSA chain with 0403 (sent by the image)"
  (leg_m cfg_mix ch_sa_sni 0 `word 0x0403:int16`) "true";;

t128_check "N9b" "... the RSA chain with 0804 (offered) is legal as well"
  (leg_m cfg_mix ch_sa_sni 1 `word 0x0804:int16`) "true";;

t128_check "N9c"
  "two chains, name, list 0403 only: RSA chain with 0804 (sent by the image)"
  (leg_m cfg_mix ch_sa3_sni 1 `word 0x0804:int16`) "true";;

t128_check "N9d"
  "two chains, NO name, list 0804 only: ECDSA chain with 0403 not legal"
  (leg_m cfg_mix ch_sa_nosni 0 `word 0x0403:int16`) "false";;

t128_check "N9e"
  "a scheme that the key cannot make is never legal (ECDSA chain, 0804)"
  (leg_m cfg_mix ch_sa_sni 0 `word 0x0804:int16`) "false";;

t128_check "N9f" "one P-256 chain, name, list 0403 only: 0403 legal (control)"
  (leg_m cfg_one ch_sa3_sni 0 `word 0x0403:int16`) "true";;

t128_check "N9g" "P-256 chain + RSA chain is a mixed configuration"
  (mixed_q cfg_mix) "true";;

t128_check "N9h" "a single chain is not"
  (mixed_q cfg_one) "false";;

(* ---- N1: the failed outcome covers the client Finished followed by any    *)
(* bytes in its record (a complete handshake that the call reports as a      *)
(* failure): the post of a failure does not say that the connection is       *)
(* closed or that the handshake is incomplete, only that the run ends        *)
(* (H-APP). The witness: the run of RFC 8448 with the protected record of    *)
(* the client Finished extended by the bytes x (the toy AEAD of the          *)
(* witnesses): the exchange accepted ends in CONNECTED, the bytes x are the  *)
(* pending input (pend), nothing more is sent.                               *)

let EX_UNPROTECT_X = prove
 (`!a k iv x. LENGTH x <= 1000
     ==> tls_unprotect (tls_p_OPEN (ex_P H ex_SEAL ex_OPEN)) a k iv 0
          (tls_protect (tls_p_SEAL (ex_P H ex_SEAL ex_OPEN)) a k iv 0
             (word 22) (APPEND rfc8448_1rtt_client_finished x))
          (word 22) (APPEND rfc8448_1rtt_client_finished x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ex_P; tls_p_SEAL; tls_p_OPEN] THEN
  MP_TAC(SPECL [`ex_SEAL`; `ex_OPEN`; `a:num`; `k:byte list`;
                `iv:byte list`; `0`; `word 22:byte`;
                `APPEND rfc8448_1rtt_client_finished x`]
               TLS_PROTECT_UNPROTECT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[EX_AEAD_CORRECT; LENGTH_APPEND; el 6 msg_lens] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    REWRITE_TAC[] THEN
    UNDISCH_TAC `LENGTH(x:byte list) <= 1000` THEN ARITH_TAC;
    SIMP_TAC[]]);;

let cfrecx_tm = subst [tr2,`tr:tls_ev list`;
  `APPEND rfc8448_1rtt_client_finished (x:byte list)`,`d:byte list`]
  `tls_protect (tls_p_SEAL (ex_P (H:tls_hashf) ex_SEAL ex_OPEN))
     (tls_suite_aead (tls_ms_suite (tls_ev_msgs tr)))
     (tls_c_hs_key (ex_P (H:tls_hashf) ex_SEAL ex_OPEN)
        (tls_ms_suite (tls_ev_msgs tr)) ex_ss
        (tls_sh_prefix (tls_ev_msgs tr)))
     (tls_c_hs_iv (ex_P (H:tls_hashf) ex_SEAL ex_OPEN)
        (tls_ms_suite (tls_ev_msgs tr)) ex_ss
        (tls_sh_prefix (tls_ev_msgs tr)))
     0 (word 22:byte) d`;;

let r2x_tm = subst [rec1_tm,`r1:byte list`; cfrecx_tm,`cf:byte list`]
  `APPEND (r1:byte list) (cf:byte list)`;;

let ri2x_tm =
  `[TlsRec (word 22) rfc8448_1rtt_client_hello F;
    TlsRec (word 22) (APPEND rfc8448_1rtt_client_finished (x:byte list)) T]`;;

let g2x_tm = subst [tr2,`tr:tls_ev list`; ri2x_tm,`ri:tls_rec list`;
   ro1_tm,`ro:tls_rec list`; r2x_tm,`r2:byte list`; s2_tm,`s2:byte list`]
  `TlsGhost ex_ss tr [] ri ro r2 [] s2 []`;;

let n1_post_tm = subst [g2x_tm,`g:tls_ghost`]
  `tls_oc_post (ex_P H ex_SEAL ex_OPEN) ex_cfg F F OcFailed g`;;

let EX_FAILED_N1 = prove
 (mk_imp(mk_conj(fs_tm, fc_tm),
         mk_forall(`x:byte list`,
           mk_imp(`LENGTH (x:byte list) <= 1000`, n1_post_tm))),
  STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tls_oc_post; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro;
              tls_g_R; tls_g_rest; tls_g_S; tls_g_inp; APPEND_NIL] THEN
  MAP_EVERY EXISTS_TAC [`x:byte list`; `S_CONNECTED`] THEN CONJ_TAC THENL
   [REWRITE_TAC[tls_srv_view] THEN
    MAP_EVERY EXISTS_TAC [r2x_tm; `[]:byte list`] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC EX_TRACE2 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[APPEND_NIL];
      REWRITE_TAC[tls_wire_in] THEN
      MAP_EVERY EXISTS_TAC [rec1_tm; cfrecx_tm] THEN
      REWRITE_TAC[COND_CLAUSES] THEN CONJ_TAC THENL
       [EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
        MAP_EVERY EXISTS_TAC [cfrecx_tm; `[]:byte list`] THEN
        FIRST_ASSUM(fun lth ->
          REWRITE_TAC[APPEND_NIL; MP (SPEC_ALL EX_UNPROTECT_X) lth]) THEN
        CONV_TAC ex_ev];
      CONV_TAC ex_ev THEN REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
      CONV_TAC ex_ev;
      CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL; APPEND_ASSOC];
      REWRITE_TAC[tls_hs_incomplete; LENGTH; ARITH];
      CONV_TAC ex_ev;
      CONV_TAC ex_ev_w;
      REWRITE_TAC[TLS_PREFIX_REFL]];
    REWRITE_TAC[tls_rec_atmost_one; LENGTH; ARITH]]);;

(* ---- X9: the client Finished followed by bytes x in its record: the exit  *)
(* of the class X9 (the Finished is the pending message of the view before   *)
(* it is processed, the trace is that of the server's flight, the bytes sent *)
(* are its wire) for any x that is not empty; the same record without x is   *)
(* the legal one of the run of RFC 8448 (the view EX_VIEW2, no class).       *)

let fin_list = rand(concl rfc8448_1rtt_client_finished);;

let fin_body = mk_list(snd(chop_list 4 (dest_list fin_list)),`:byte`);;

let CMSG_FIN1 = prove(`tls_cmsg rfc8448_1rtt_client_finished`,
  REWRITE_TAC[tls_cmsg; MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE]
    THEN
  EXISTS_TAC `word 20:byte` THEN EXISTS_TAC fin_body THEN
  REWRITE_TAC[rfc8448_1rtt_client_finished] THEN CONV_TAC TLS_EVAL_CONV);;

let cfrecx1_tm = subst [tr1,`tr:tls_ev list`;
  `APPEND rfc8448_1rtt_client_finished (x:byte list)`,`d:byte list`]
  `tls_protect (tls_p_SEAL (ex_P (H:tls_hashf) ex_SEAL ex_OPEN))
     (tls_suite_aead (tls_ms_suite (tls_ev_msgs tr)))
     (tls_c_hs_key (ex_P (H:tls_hashf) ex_SEAL ex_OPEN)
        (tls_ms_suite (tls_ev_msgs tr)) ex_ss
        (tls_sh_prefix (tls_ev_msgs tr)))
     (tls_c_hs_iv (ex_P (H:tls_hashf) ex_SEAL ex_OPEN)
        (tls_ms_suite (tls_ev_msgs tr)) ex_ss
        (tls_sh_prefix (tls_ev_msgs tr)))
     0 (word 22:byte) d`;;

let r2x1_tm = subst [rec1_tm,`r1:byte list`; cfrecx1_tm,`cf:byte list`]
  `APPEND (r1:byte list) (cf:byte list)`;;

let EX_X9_FIN = prove
 (mk_imp(fs_tm,
         mk_forall(`x:byte list`,
           mk_imp(`LENGTH (x:byte list) <= 1000 /\ ~(x = [])`,
             subst [r2x1_tm,`r2:byte list`; s1_tm,`s1:byte list`]
             `tls_srv_exit (ex_P H ex_SEAL ex_OPEN) ex_cfg r2 s1`))),
  STRIP_TAC THEN GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_srv_exit] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
  REWRITE_TAC[tls_x9] THEN
  MAP_EVERY EXISTS_TAC [`ex_ss`; tr1;
    `[TlsRec (word 22) rfc8448_1rtt_client_hello F]`;
    `APPEND rfc8448_1rtt_client_finished (x:byte list)`; `T`; ro1_tm;
    `[]:byte list`; `S_WAIT_FINISHED`; `rfc8448_1rtt_client_finished`;
    `x:byte list`; s1_tm] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tls_view_mid; APPEND] THEN
    EXISTS_TAC r2x1_tm THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC EX_TRACE1 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[APPEND_NIL];
      REWRITE_TAC[tls_wire_in] THEN
      MAP_EVERY EXISTS_TAC [rec1_tm; cfrecx1_tm] THEN
      REWRITE_TAC[COND_CLAUSES] THEN CONJ_TAC THENL
       [EXISTS_TAC `word 0x0301:int16` THEN CONV_TAC ex_ev;
        MAP_EVERY EXISTS_TAC [cfrecx1_tm; `[]:byte list`] THEN
        FIRST_ASSUM(fun lth ->
          REWRITE_TAC[APPEND_NIL; MP (SPEC_ALL EX_UNPROTECT_X) lth]) THEN
        CONV_TAC ex_ev];
      CONV_TAC ex_ev THEN REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
      CONV_TAC ex_ev;
      CONV_TAC ex_ev THEN REWRITE_TAC[APPEND_NIL; APPEND_ASSOC];
      CONV_TAC ex_ev;
      CONV_TAC ex_ev_w;
      REWRITE_TAC[TLS_PREFIX_REFL]];
    MATCH_MP_TAC TLS_CMSG_HS_COMPLETE THEN ACCEPT_TAC CMSG_FIN1;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[LENGTH_APPEND] THEN REWRITE_TAC msg_lens THEN ARITH_TAC;
    REWRITE_TAC[tls_srv_waits];
    REFL_TAC;
    REWRITE_TAC[TLS_PREFIX_REFL]]);;

(* ---- the theorems of this file: hypotheses and free variables *)
let () = List.iter (fun (n,th) ->
    Printf.printf "T128 THM %-26s hyps %d frees [%s]\n%!" n (length(hyp th))
      (String.concat "," (map name_of (frees(concl th)))))
  ["TLS_VIEW_WAIT_FLIGHT",TLS_VIEW_WAIT_FLIGHT;
   "TLS_EXIT_NO_HIDING",TLS_EXIT_NO_HIDING;
   "TLS_X9_COALESCED",TLS_X9_COALESCED; "TLS_SRV_TRACE_NIL",TLS_SRV_TRACE_NIL;
   "TLS_HS_COMPLETE_PREFIX",TLS_HS_COMPLETE_PREFIX;
   "TLS_X9_NOT_SINGLE",TLS_X9_NOT_SINGLE;
   "TLS_X10_BIG",TLS_X10_BIG; "TLS_HS_HDR_PREFIX",TLS_HS_HDR_PREFIX;
   "TLS_X10_NOT_SINGLE",TLS_X10_NOT_SINGLE;
   "EX_X10_NOT_CH1",EX_X10_NOT_CH1; "EX_X11",EX_X11;
   "TLS_REC_LEN_FIELD",TLS_REC_LEN_FIELD;
   "TLS_X11_NOT_SINGLE",TLS_X11_NOT_SINGLE;
   "TLS_X14_NOT_SINGLE",TLS_X14_NOT_SINGLE;
   "TLS_X14_MONO",TLS_X14_MONO; "TLS_X14_OF_VIEW",TLS_X14_OF_VIEW;
   "TLS_N_PROT_FITS_OF_VIEW",TLS_N_PROT_FITS_OF_VIEW;
   "TLS_N_PROT_REPLICATE",TLS_N_PROT_REPLICATE;
   "TLS_RI_EPOCHS_ALERTS",TLS_RI_EPOCHS_ALERTS;
   "TLS_IN_HS_ALERTS",TLS_IN_HS_ALERTS;
   "TLS_IN_CCS_OFF_ALERTS",TLS_IN_CCS_OFF_ALERTS;
   "TLS_WIRE_IN_ALERTS",TLS_WIRE_IN_ALERTS;
   "EX_UNPROTECT_ALERT",EX_UNPROTECT_ALERT; "EX_WIRE_ALERTS",EX_WIRE_ALERTS;
   "EX_VIEW1_ALERTS",EX_VIEW1_ALERTS; "EX_X14",EX_X14;
   "TLS_REC_LENGTH_5",TLS_REC_LENGTH_5;
   "EX_X11_LEN_16379",EX_X11_LEN_16379;
   "EX_X11_LEN_16380",EX_X11_LEN_16380;
   "EX_X11_HEADER_16380",EX_X11_HEADER_16380;
   "EX_X11_NOT_CH1",EX_X11_NOT_CH1;
   "EX_EXIT_X9",EX_EXIT_X9; "EX_X9_NOT_CH1",EX_X9_NOT_CH1;
   "EX_EXIT_FLIGHT",EX_EXIT_FLIGHT;
   "EX_X7",EX_X7;
   "EX_APPEND1_NE",EX_APPEND1_NE; "EX_VIEW1_X8",EX_VIEW1_X8;
   "EX_X8_FIN",EX_X8_FIN; "HRR_VIEW_X8",HRR_VIEW_X8;
   "EX_X8_HRR",EX_X8_HRR; "EX_UNPROTECT_CCS",EX_UNPROTECT_CCS;
   "EX_X8_FIN_PROT",EX_X8_FIN_PROT;
   "EX_CCS_NOT_HANDSHAKE",EX_CCS_NOT_HANDSHAKE;
   "TLS_X8_OF_VIEW",TLS_X8_OF_VIEW; "TLS_CCS_REC_PLAIN",TLS_CCS_REC_PLAIN;
   "TLS_CCS_REC_PROT",TLS_CCS_REC_PROT; "TLS_CCS_REC_SHAPE",TLS_CCS_REC_SHAPE;
   "EX_X13_START",EX_X13_START; "EX_VIEW1_REST",EX_VIEW1_REST;
   "EX_X13_FIN",EX_X13_FIN; "EX_UNPROTECT_CN",EX_UNPROTECT_CN;
   "EX_X13_FIN_PROT",EX_X13_FIN_PROT; "HRR_VIEW_REST",HRR_VIEW_REST;
   "EX_X13_HRR",EX_X13_HRR; "TLS_RECORD_LAST",TLS_RECORD_LAST;
   "EX_CN_NOT_USER_CANCELED",EX_CN_NOT_USER_CANCELED;
   "TLS_X13_MONO",TLS_X13_MONO; "TLS_X13_OF_VIEW",TLS_X13_OF_VIEW;
   "TLS_CLOSE_NOTIFY_PLAIN",TLS_CLOSE_NOTIFY_PLAIN;
   "TLS_CLOSE_NOTIFY_PROT",TLS_CLOSE_NOTIFY_PROT;
   "TLS_UNPROTECT_RECORD",TLS_UNPROTECT_RECORD;
   "TLS_CLOSE_NOTIFY_REC_SHAPE",TLS_CLOSE_NOTIFY_REC_SHAPE;
   "TLS_X12_X5",TLS_X12_X5; "TLS_X12_EXIT",TLS_X12_EXIT;
   "TLS_X12_SHAPE",TLS_X12_SHAPE; "TLS_X12_CLAUSE",TLS_X12_CLAUSE;
   "TLS_NOT_EXIT_VALID_SHARE",TLS_NOT_EXIT_VALID_SHARE;
   "TLS_NOT_EXIT_MSG_VALID_SHARE",TLS_NOT_EXIT_MSG_VALID_SHARE;
   "TLS_HAS_VALID_SHARE_MEM",TLS_HAS_VALID_SHARE_MEM;
   "TLS_HAS_VALID_SHARE_HAS",TLS_HAS_VALID_SHARE_HAS;
   "EX_VIEW1_V",EX_VIEW1_V; "EX_STEP1_V",EX_STEP1_V;
   "EX_VIEW1_ALERT",EX_VIEW1_ALERT; "TLS_UNPAD_MAXIMAL",TLS_UNPAD_MAXIMAL;
   "TLS_UNPAD_LONG",TLS_UNPAD_LONG; "EX_X0",EX_X0;
   "TLS_STEP_NO_BW_FAIR",TLS_STEP_NO_BW_FAIR;
   "EX_STEP1_BW_UNFAIR",EX_STEP1_BW_UNFAIR;
   "TLS_FAILED_NOT_ANY_REST",TLS_FAILED_NOT_ANY_REST;
   "TLS_X1_QUIC",TLS_X1_QUIC;
   "TLS_NO_SRV_CH_OK_QUIC",TLS_NO_SRV_CH_OK_QUIC;
   "TLS_CERT_LEGAL_MIXED",TLS_CERT_LEGAL_MIXED;
   "TLS_CERT_LEGAL_UNCHANGED",TLS_CERT_LEGAL_UNCHANGED;
   "EX_UNPROTECT_X",EX_UNPROTECT_X; "EX_FAILED_N1",EX_FAILED_N1;
   "EX_X9_FIN",EX_X9_FIN];;

let t137_check id desc got expect =
  Printf.printf "T137 %-6s %s %s (got %s, expected %s)\n%!" id
    (if got = expect then "PASS" else "FAIL") desc got expect;;

(* ---- 2.3 (T20): the schemes of the chosen key ------------------------- *)

t137_check "2.3a"
  "two chains, name, list 0804 only: RSA chain with 0805 is NOT legal"
  (leg_m cfg_mix ch_sa_sni 1 `word 0x0805:int16`) "false";;

t137_check "2.3b" "... nor with 0806"
  (leg_m cfg_mix ch_sa_sni 1 `word 0x0806:int16`) "false";;

t137_check "2.3c"
  "two chains, list 0403 only: RSA chain with 0805 legal (no scheme)"
  (leg_m cfg_mix ch_sa3_sni 1 `word 0x0805:int16`) "true";;

t137_check "2.3d" "list 0804 only: the ECDSA chain with 0403 stays legal"
  (leg_m cfg_mix ch_sa_sni 0 `word 0x0403:int16`) "true";;

t137_check "2.3e" "list 0804 only: the RSA chain with 0804 stays legal"
  (leg_m cfg_mix ch_sa_sni 1 `word 0x0804:int16`) "true";;

(* ---- 2.1: the positions of the change_cipher_spec records ------------- *)
(* Position lists: the bytes of handshake data before each record of type   *)
(* 20, and the bytes of received messages before each received event; the   *)
(* view says that they are equal.                                           *)

let m4 = `[word 1:byte; word 0; word 0; word 0]`;;

let f4 = `[word 20:byte; word 0; word 0; word 0]`;;

let ccsr = `TlsRec (word 20) [word 1] F`;;

let hsr x = subst [x,`x:byte list`] `TlsRec (word 22) x F`;;

let new_pos ri tr =
  evb (subst [ri,`ri:tls_rec list`; tr,`tr:tls_ev list`]
        `tls_in_ccs_off 0 ri = tls_ev_ccs_off 0 tr`);;

let ev_t x = subst [x,`x:byte list`] `EvMsg T x`;;

t137_check "2.1a" "a CCS record BEFORE the ClientHello record is not legal"
  (new_pos (mk_list([ccsr; hsr m4],`:tls_rec`))
           (mk_list([ev_t m4; `EvCcs T`],`:tls_ev`))) "false";;

t137_check "2.1b" "a CCS record AFTER the client Finished record is not legal"
  (new_pos (mk_list([hsr m4; hsr f4; ccsr],`:tls_rec`))
           (mk_list([ev_t m4; `EvCcs T`; ev_t f4],`:tls_ev`))) "false";;

t137_check "2.1c"
  "a CCS record between two fragments of a message is not legal"
  (new_pos (mk_list([hsr `[word 1:byte; word 0]`; ccsr;
                     hsr `[word 0:byte; word 0]`],`:tls_rec`))
           (mk_list([ev_t m4; `EvCcs T`],`:tls_ev`))) "false";;

t137_check "2.1d"
  "a CCS record between the ClientHello and the Finished is legal"
  (new_pos (mk_list([hsr m4; ccsr; hsr f4],`:tls_rec`))
           (mk_list([ev_t m4; `EvCcs T`; ev_t f4],`:tls_ev`))) "true";;

t137_check "2.1e" "any number of them there is legal"
  (new_pos (mk_list([hsr m4; ccsr; ccsr; ccsr; hsr f4],`:tls_rec`))
           (mk_list([ev_t m4; `EvCcs T`; `EvCcs T`; `EvCcs T`; ev_t f4],
                    `:tls_ev`))) "true";;

(* the lemmas: the number of the records is still tied (the old conjunct is *)
(* a consequence), and a record before any handshake data has position 0    *)
let W22_20 = prove(`~(word 22:byte = word 20)`, CONV_TAC WORD_REDUCE_CONV);;

let TLS_IN_CCS_OFF_LENGTH = prove
 (`!ri n. LENGTH (tls_in_ccs_off n ri) = tls_in_ccs ri`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[tls_in_ccs_off; tls_in_ccs; LENGTH] THEN
  X_GEN_TAC `n:num` THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_in_ccs_off; tls_in_ccs] THEN
  ASM_CASES_TAC `a0 = word 22:byte` THEN ASM_REWRITE_TAC[W22_20] THEN
  ASM_CASES_TAC `a0 = word 20:byte` THEN ASM_REWRITE_TAC[LENGTH] THEN
  ARITH_TAC);;

let TLS_EV_CCS_OFF_LENGTH = prove
 (`!tr n. LENGTH (tls_ev_ccs_off n tr) = tls_ev_recv_ccs tr`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[tls_ev_ccs_off; tls_ev_recv_ccs; LENGTH]
    THEN
  X_GEN_TAC `n:num` THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[tls_ev_ccs_off; tls_ev_recv_ccs] THENL
   [ASM_CASES_TAC `a0:bool` THEN ASM_REWRITE_TAC[LENGTH];
    ASM_CASES_TAC `a:bool` THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC]);;

(* the new conjunct implies the old one (the numbers of the records agree) *)
let TLS_VIEW_CCS_POS = prove
 (`!P cfg ss tr ri ro R rest S pend st part.
     tls_srv_view P cfg ss tr ri ro R rest S pend st part
     ==> tls_in_ccs_off 0 ri = tls_ev_ccs_off 0 tr /\
         tls_in_ccs ri = tls_ev_recv_ccs tr`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list` (X_CHOOSE_THEN `hb:byte list`
    STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `tls_in_ccs_off 0 ri = tls_ev_ccs_off 0 tr`
    then MP_TAC(AP_TERM `LENGTH:num list->num` th) else NO_TAC) THEN
  REWRITE_TAC[TLS_IN_CCS_OFF_LENGTH; TLS_EV_CCS_OFF_LENGTH]);;

(* ---- 2.2: the two flags ----------------------------------------------- *)

let INIT_ST_START = prove
 (`!P cfg ss inp. tls_inv_st P cfg (TlsGhost ss [] [] [] [] [] [] [] inp)
                                 S_START`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_inv_st; tls_g_ss; tls_g_tr; tls_g_fl;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
  REWRITE_TAC[tls_srv_view] THEN
  CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[tls_rec_incomplete; LENGTH; ARITH]] THEN
  MAP_EVERY EXISTS_TAC [`[]:byte list`; `[]:byte list`] THEN
  REWRITE_TAC[tls_hs_incomplete; tls_wire_in; tls_wire_out; tls_in_hs;
              tls_in_ccs_off; tls_ev_recv_msgs; tls_ev_ccs_off;
              tls_items; tls_flush; tls_ro_ok; tls_ri_epochs; tls_ev_msgs;
              tls_is_prefix; tls_srv_wire; APPEND; ITLIST; MAP; FILTER;
              LENGTH; ALL; ARITH; EXISTS_REFL; tls_srv_trace; tls_srv_legal;
              NOT_CLAUSES] THEN
  EXISTS_TAC `[]:tls_server_record_event list` THEN
  REWRITE_TAC[MAP; tls_server_handshake_events; ITLIST;
              TLS_SERVER_RUN_CLAUSES; tls_srv_ccs_ok; tls_srv_auth_ok;
              tls_opt_all; tls_ms_ch1; tls_first_dec; tls_ev_msgs]);;

(* the null server: reads nothing, sends nothing, reports "blocked on read"  *)
let NULL_STEP_BLOCKED_READ = prove
 (`!P cfg fair_r fair_w ss inp.
     (fair_r ==> inp = [])
     ==> tls_step P cfg fair_r fair_w (TlsGhost ss [] [] [] [] [] [] [] inp)
                      (TlsGhost ss [] [] [] [] [] [] [] inp) OcBlockedRead`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tls_step; tls_oc_post; tls_g_ss; tls_g_tr; tls_g_fl;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `0` THEN
    REWRITE_TAC[LE_0; SUB_LIST_CLAUSES; APPEND; SUB_0] THEN
    REWRITE_TAC[SUB_LIST_LENGTH];
    REWRITE_TAC[tls_is_prefix] THEN MESON_TAC[APPEND];
    REWRITE_TAC[tls_is_prefix] THEN MESON_TAC[APPEND];
    REWRITE_TAC[tls_is_prefix] THEN MESON_TAC[APPEND];
    REWRITE_TAC[tls_is_prefix] THEN MESON_TAC[APPEND];
    EXISTS_TAC `S_START` THEN REWRITE_TAC[INIT_ST_START; tls_srv_waits];
    REWRITE_TAC[tls_g_wire; tls_srv_wire; tls_wire_out; tls_g_ss; tls_g_tr;
                tls_g_fl; tls_g_ro; tls_g_S; APPEND];
    FIRST_ASSUM ACCEPT_TAC]);;

(* the review's theorem: without the receive flag the null server passes     *)
let NULL_STEP_UNFAIR_R = prove
 (`!P cfg fair_w ss inp.
     tls_step P cfg F fair_w (TlsGhost ss [] [] [] [] [] [] [] inp)
                      (TlsGhost ss [] [] [] [] [] [] [] inp) OcBlockedRead`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NULL_STEP_BLOCKED_READ THEN
  REWRITE_TAC[]);;

(* with the flag the null server does not pass when input is pending         *)
let NULL_STEP_FAIR_R = prove
 (`!P cfg fair_w ss inp.
     ~(inp = [])
     ==> ~tls_step P cfg T fair_w (TlsGhost ss [] [] [] [] [] [] [] inp)
                       (TlsGhost ss [] [] [] [] [] [] [] inp) OcBlockedRead`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tls_step; tls_oc_post; tls_g_inp; tls_g_ss; tls_g_tr; tls_g_fl;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S] THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* a non-blocking socket (receive fair, send not fair): the first call of    *)
(* the run of RFC 8448 may stall on write, and ends blocked on read          *)
let step1b_tf_tm = subst [g0_tm,`g0:tls_ghost`; g1b_tm,`g1:tls_ghost`]
  `tls_step (ex_P H ex_SEAL ex_OPEN) ex_cfg T F g0 g1 OcBlockedWrite`;;

let EX_STEP1_BW_NONBLOCKING = prove
 (mk_imp(fs_tm, step1b_tf_tm),
  DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP EX_STEP1_BW_UNFAIR) THEN
  REWRITE_TAC[tls_step; tls_oc_post]);;

let step1v_tf_tm = subst [g0v_tm,`g0:tls_ghost`; g1v_tm,`g1:tls_ghost`]
  `tls_step (ex_P H ex_SEAL ex_OPEN) ex_cfg T F g0 g1 OcBlockedRead`;;

let EX_STEP1_V_NONBLOCKING = prove
 (mk_forall(`v:int16`, mk_imp(fs_tm, step1v_tf_tm)),
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP (SPEC `v:int16` EX_STEP1_V)) THEN
  REWRITE_TAC[tls_step; tls_oc_post; tls_g_inp; tls_g_ss; tls_g_tr;
              tls_g_fl; tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S] THEN
  REWRITE_TAC[]);;

t137_check "2.2a"
  "null server (blocked on read) excluded when input is pending"
  (string_of_bool(can (fun () -> NULL_STEP_FAIR_R) ())) "true";;

t137_check "2.2b"
  "a flag setting excludes the null server and allows a write stall"
  (string_of_bool(can (fun () -> (NULL_STEP_FAIR_R, EX_STEP1_BW_NONBLOCKING,
                                  EX_STEP1_V_NONBLOCKING)) ())) "true";;

t137_check "2.2c" "the flags are two parameters of tls_step and of tls_oc_post"
  (string_of_bool(has_sub (concl tls_oc_post) `~(fair_w:bool)` &&
                  has_sub (concl tls_oc_post) `(fair_r:bool) ==> tls_g_inp g =
                    []`))
  "true";;

Printf.printf "TESTS137 DONE\n%!";;
