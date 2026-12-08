(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Lemmas on the definitions of the top-level theorem that the sanity        *)
(* theorems and the checks use: the decomposition of the handshake data into *)
(* messages is unique (TLS_MSGS_UNIQUE), the decomposition of bytes into     *)
(* records is unique (TLS_RECORD_PREFIX_EQ), the messages of a legal trace   *)
(* are complete, and the events of a trace (tls_cmsg and the helpers of      *)
(* tls13_server.ml's events).                                                *)
(* ========================================================================= *)

needs "common/tls13_server_machine.ml";;

let TLS_HEVS_CONS = prove
 (`!r rs. tls_server_handshake_events (CONS r rs) =
          APPEND (tls_server_record_handshake r)
                 (tls_server_handshake_events rs)`,
  REWRITE_TAC[tls_server_handshake_events; MAP; ITLIST]);;

let TLS_HEVS_MEM = prove
 (`!rs e. MEM e (tls_server_handshake_events rs)
          ==> MEM (HandshakeEvent e) rs`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_server_handshake_events; MAP; ITLIST; MEM];
    X_GEN_TAC `e:tls_server_event` THEN
    STRUCT_CASES_TAC(SPEC `h:tls_server_record_event`
                          (cases "tls_server_record_event")) THEN
    REWRITE_TAC[TLS_HEVS_CONS; tls_server_record_handshake; APPEND; MEM;
                TLS_SERVER_RECORD_EVENT_INJECTIVE;
                TLS_SERVER_RECORD_EVENT_DISTINCT] THEN
    ASM_MESON_TAC[]]);;

(* ========================================================================= *)
(* C. complete handshake messages: the prefix of a stream that is a message  *)
(*    is determined; a complete message is not an incomplete tail           *)
(* ========================================================================= *)

let tls_cmsg = new_definition
 `tls_cmsg (m:byte list) <=>
    ?t:byte b:byte list. tls_decode tls_get_handshake m = SOME(t,b)`;;

let TLS_CMSG_SHAPE = prove
 (`!m. tls_cmsg m ==> ?x. m = tls_handshake x /\ tls_handshake_wf x`,
  GEN_TAC THEN REWRITE_TAC[tls_cmsg] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `b:byte list` MP_TAC)) THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
  MESON_TAC[]);;

let TLS_HS_DECODES = MATCH_MP TLS_DECODES TLS_DECODES_GET_HANDSHAKE;;

let TLS_CMSG_PREFIX = prove
 (`!m m' X Y. tls_cmsg m /\ tls_cmsg m' /\ APPEND m X = APPEND m' Y
              ==> m = m' /\ X = Y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `m:byte list` TLS_CMSG_SHAPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:byte#byte list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `m':byte list` TLS_CMSG_SHAPE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `x':byte#byte list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`x:byte#byte list`; `X:byte list`] TLS_HS_DECODES) THEN
  MP_TAC(SPECL [`x':byte#byte list`; `Y:byte list`] TLS_HS_DECODES) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if concl th = `m = tls_handshake x`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `m' = tls_handshake x'`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  SIMP_TAC[] THEN
  ASM_CASES_TAC `APPEND (tls_handshake x) X = APPEND (tls_handshake x') Y` THEN
  ASM_REWRITE_TAC[] THEN
  MESON_TAC[option_INJ; PAIR_EQ]);;

let LIST3 = prove
 (`!l:A list. LENGTH l = 3 ==> ?a b c. l = [a;b;c]`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `3 = SUC 2`; ARITH_RULE `2 = SUC 1`;
              ARITH_RULE `1 = SUC 0`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let TLS_CMSG_COMPLETE = prove
 (`!m X. tls_cmsg m ==> ~tls_hs_incomplete (APPEND m X)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:byte#byte list` STRIP_ASSUME_TAC o
             MATCH_MP TLS_CMSG_SHAPE) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `m = tls_handshake x`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte`
    (X_CHOOSE_THEN `b:byte list` SUBST_ALL_TAC)) THEN
  UNDISCH_TAC `tls_handshake_wf (t,b)` THEN
  REWRITE_TAC[tls_handshake_wf; tls_bounded] THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP LIST3
    (SPECL [`3`; `LENGTH(b:byte list)`] LENGTH_TLS_UINT)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:byte` (X_CHOOSE_THEN `c2:byte`
    (X_CHOOSE_THEN `c3:byte` ASSUME_TAC))) THEN
  SUBGOAL_THEN `tls_num [c1:byte;c2;c3] = LENGTH (b:byte list)` ASSUME_TAC
    THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `tls_uint 3 (LENGTH (b:byte list)) =
                                  [c1:byte;c2;c3]`)] THEN
    REWRITE_TAC[TLS_NUM_TLS_UINT] THEN
    MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `LENGTH (b:byte list) <= 2 EXP 24 - 1` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[tls_hs_incomplete; tls_handshake; tls_vector; APPEND] THEN
  ASM_REWRITE_TAC[APPEND] THEN
  REWRITE_TAC[ARITH_RULE `3 = SUC 2`; ARITH_RULE `2 = SUC 1`;
              ARITH_RULE `1 = SUC 0`; EL; HD; TL; APPEND] THEN
  ASM_REWRITE_TAC[LENGTH; LENGTH_APPEND] THEN ARITH_TAC);;

let TLS_CMSG_HS_COMPLETE = prove
 (`!m. tls_cmsg m ==> tls_hs_complete m`,
  GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `x:byte#byte list` STRIP_ASSUME_TAC o
             MATCH_MP TLS_CMSG_SHAPE) THEN
  FIRST_X_ASSUM(fun th -> if concl th = `m = tls_handshake x`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:byte`
    (X_CHOOSE_THEN `b:byte list` SUBST_ALL_TAC)) THEN
  UNDISCH_TAC `tls_handshake_wf (t,b)` THEN
  REWRITE_TAC[tls_handshake_wf; tls_bounded] THEN STRIP_TAC THEN
  MP_TAC(MATCH_MP LIST3
    (SPECL [`3`; `LENGTH(b:byte list)`] LENGTH_TLS_UINT)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c1:byte` (X_CHOOSE_THEN `c2:byte`
    (X_CHOOSE_THEN `c3:byte` ASSUME_TAC))) THEN
  SUBGOAL_THEN `tls_num [c1:byte;c2;c3] = LENGTH (b:byte list)` ASSUME_TAC
    THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `tls_uint 3 (LENGTH (b:byte list)) =
                                  [c1:byte;c2;c3]`)] THEN
    REWRITE_TAC[TLS_NUM_TLS_UINT] THEN
    MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `LENGTH (b:byte list) <= 2 EXP 24 - 1` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[tls_hs_complete; tls_handshake; tls_vector; APPEND] THEN
  ASM_REWRITE_TAC[APPEND] THEN
  REWRITE_TAC[ARITH_RULE `3 = SUC 2`; ARITH_RULE `2 = SUC 1`;
              ARITH_RULE `1 = SUC 0`; EL; HD; TL; APPEND] THEN
  ASM_REWRITE_TAC[LENGTH; LENGTH_APPEND] THEN ARITH_TAC);;

let TLS_MSGS_UNIQUE = prove
 (`!ms ms' (u:byte list) (u':byte list).
     ALL tls_cmsg ms /\ ALL tls_cmsg ms' /\
     tls_hs_incomplete u /\ tls_hs_incomplete u' /\
     ITLIST APPEND ms u = ITLIST APPEND ms' u'
     ==> ms = ms' /\ u = u'`,
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ms':(byte list)list` list_CASES) THEN
    REWRITE_TAC[ITLIST; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[TLS_CMSG_COMPLETE];
    GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `ms':(byte list)list` list_CASES) THEN
    REWRITE_TAC[ITLIST; ALL] THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [ASM_MESON_TAC[TLS_CMSG_COMPLETE];
      ALL_TAC] THEN
    MP_TAC(SPECL [`h:byte list`; `h':byte list`;
                  `ITLIST APPEND (t:(byte list)list) u`;
                  `ITLIST APPEND (t':(byte list)list) u'`]
                 TLS_CMSG_PREFIX) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':(byte list)list`; `u:byte list`;
                                  `u':byte list`]) THEN
    ASM_REWRITE_TAC[CONS_11]]);;

let TLS_EVENT_OF_CMSG = prove
 (`!b m e. tls_server_event_of b m = SOME e ==> tls_cmsg m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_server_event_of; tls_cmsg] THEN
  SPEC_TAC(`tls_decode tls_get_handshake m`,`xo:(byte#byte list)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_server_handshake_event;
              option_DISTINCT; option_INJ] THEN
  MESON_TAC[]);;

let TLS_OPT_MAP_SOME = prove
 (`!(f:A->B) y x. tls_opt_map f y = SOME x ==> ?e. y = SOME e`,
  GEN_TAC THEN REWRITE_TAC[FORALL_OPTION_THM; tls_opt_map; option_DISTINCT;
                           option_INJ] THEN MESON_TAC[]);;

let TLS_RECV_MSGS_CMSG = prove
 (`!tr rs. MAP tls_ev_event tr = MAP SOME rs
           ==> ALL tls_cmsg (tls_ev_recv_msgs tr)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_ev_recv_msgs; ALL];
    GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t':tls_server_record_event list`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `h:tls_ev` (cases "tls_ev")) THEN
    DISCH_THEN(DISJ_CASES_THEN2
      (X_CHOOSE_THEN `r:bool` (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC))
      (X_CHOOSE_THEN `r:bool` SUBST_ALL_TAC)) THENL
     [REWRITE_TAC[tls_ev_recv_msgs] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[ALL] THEN
      UNDISCH_TAC `tls_ev_event (EvMsg r m) = SOME h'` THEN
      REWRITE_TAC[tls_ev_event] THEN
      DISCH_THEN(MP_TAC o MATCH_MP TLS_OPT_MAP_SOME) THEN
      MESON_TAC[TLS_EVENT_OF_CMSG];
      REWRITE_TAC[tls_ev_recv_msgs] THEN ASM_REWRITE_TAC[]]]);;

let VAL16_BOUND = prove(`!v:int16. val v < 256 EXP 2`,
  GEN_TAC THEN MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV);;

let TLS_U16_EQ = prove
 (`!v w:int16. tls_u16 v = tls_u16 w ==> v = w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_u16] THEN
  MP_TAC(SPECL [`2`; `val(v:int16)`; `val(w:int16)`] TLS_UINT_EQ) THEN
  REWRITE_TAC[VAL16_BOUND] THEN
  DISCH_THEN(fun th -> DISCH_THEN(fun th2 -> MP_TAC(EQ_MP th th2))) THEN
  SIMP_TAC[VAL_EQ]);;

let APPEND_SAME_LENGTH = prove
 (`!(l1:A list) l1' l2 l2'. LENGTH l1 = LENGTH l1'
     ==> (APPEND l1 l2 = APPEND l1' l2' <=> l1 = l1' /\ l2 = l2')`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH] THEN
    DISCH_THEN(MP_TAC o SYM) THEN REWRITE_TAC[LENGTH_EQ_NIL] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[APPEND];
    REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `l1':A list` list_CASES) THENL
     [REWRITE_TAC[LENGTH; NOT_SUC];
      REWRITE_TAC[LENGTH; SUC_INJ; APPEND; CONS_11] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`t':A list`; `l2:A list`; `l2':A list`])
        THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT]]);;

let LEN_U16 = prove(`!v w:int16. LENGTH(tls_u16 v) = LENGTH(tls_u16 w)`,
  REWRITE_TAC[LENGTH_TLS_U16]);;

let LEN_UINT2 = prove(`!m n. LENGTH(tls_uint 2 m) = LENGTH(tls_uint 2 n)`,
  REWRITE_TAC[LENGTH_TLS_UINT]);;

let is_list_eq th = let c = concl th in is_eq c && (try
  fst(dest_type(type_of(lhand c))) = "list" with _ -> false);;

let TLS_RECORD_PREFIX_EQ = prove
 (`!t v (f:byte list) X t' v' f' Y.
     LENGTH f < 65536 /\ LENGTH f' < 65536 /\
     APPEND (tls_record(t,v,f)) X = APPEND (tls_record(t',v',f')) Y
     ==> t = t' /\ v = v' /\ f = f' /\ X = Y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `APPEND (tls_record(t:byte,v:int16,f:byte list)) X =
               APPEND (tls_record(t',v',f')) Y` THEN
  REWRITE_TAC[tls_record; tls_vector; APPEND; CONS_11] THEN
  REWRITE_TAC[GSYM APPEND_ASSOC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if is_list_eq th then MP_TAC th else NO_TAC) THEN
  REWRITE_TAC[MATCH_MP APPEND_SAME_LENGTH (SPECL [`v:int16`; `v':int16`]
    LEN_U16)] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_U16_EQ) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if is_list_eq th && can (find_term (fun t ->
    name_of(fst(strip_comb t)) = "tls_uint")) (concl th) then MP_TAC th else
    NO_TAC) THEN
  REWRITE_TAC[MATCH_MP APPEND_SAME_LENGTH (SPECL [`LENGTH(f:byte list)`;
    `LENGTH(f':byte list)`] LEN_UINT2)] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH(f:byte list) = LENGTH(f':byte list)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`2`; `LENGTH(f:byte list)`; `LENGTH(f':byte list)`]
     TLS_UINT_EQ) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_list_eq th && can (find_term (fun t ->
    name_of(fst(strip_comb t)) = "APPEND")) (concl th) then
    MP_TAC(REWRITE_RULE[MATCH_MP APPEND_SAME_LENGTH (ASSUME `LENGTH(f:byte
    list) = LENGTH(f':byte list)`)] th) else NO_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let TLS_WIRE_IN_NIL2 = prove
 (`!P c ss ms sn (R0:byte list). tls_wire_in P c ss ms sn [] R0 <=> R0 = []`,
  REWRITE_TAC[tls_wire_in]);;

let TLS_ITLIST_APPEND_SHIFT = prove
 (`!l (x:byte list). ITLIST APPEND l x = APPEND (ITLIST APPEND l []) x`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN REWRITE_TAC[ITLIST] THENL
   [REWRITE_TAC[APPEND];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:byte list`) THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[APPEND_ASSOC]]);;

let TLS_TRACE_CMSG = prove
 (`!P cfg ss tr st. tls_srv_trace P cfg ss tr st
                    ==> ALL tls_cmsg (tls_ev_recv_msgs tr)`,
  REWRITE_TAC[tls_srv_trace] THEN MESON_TAC[TLS_RECV_MSGS_CMSG]);;

(* ========================================================================= *)
(* 2.7: the failed outcome keeps at most one record in rest (a124: any       *)
(* bytes)                                                                    *)
(* ========================================================================= *)

let LIST2 = prove(`!l:A list. LENGTH l = 2 ==> ?a b. l = [a;b]`,
  GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `2 = SUC 1`; ARITH_RULE `1 = SUC 0`; LENGTH_EQ_CONS;
              LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;
