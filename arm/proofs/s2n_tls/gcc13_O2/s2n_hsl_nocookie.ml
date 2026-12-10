(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE HELLORETRYREQUEST WITHOUT A COOKIE IN THE TRACE (D1b-xv, a247): the   *)
(* pure lemmas that the lifts of the senders use for the conjunct F5 of the  *)
(* postcondition of s2n_hs_send_contract_rep (s2n_hsl_defs.ml):              *)
(*                                                                           *)
(*   tls_hrr_nocookie (tls_ev_msgs (APPEND tr [EvMsg F m]))                  *)
(*                                                                           *)
(* for the message m = tls_handshake (mt,body) that the sender leaves in     *)
(* flight. The clause tls_hrr_nocookie of the messages ms says: if the       *)
(* second message is a HelloRetryRequest, it has no cookie extension. When a *)
(* message is appended the clause can change only if the message becomes     *)
(* the second one:                                                           *)
(*  - S2N_NC_LONG: with two messages or more nothing changes;                *)
(*  - S2N_NC_NONHRR: a message that is not a HelloRetryRequest keeps the     *)
(*    clause;                                                                *)
(*  - S2N_NC_NONHRR_OF_EV: a message of the server whose event is not        *)
(*    SendHelloRetryRequest is not a HelloRetryRequest (the event decodes    *)
(*    the type 2 and the random of the message);                             *)
(*  - S2N_NC_SEND: the five senders that are not the HelloRetryRequest       *)
(*    sender (the ServerHello, the EncryptedExtensions, the Certificate, the *)
(*    CertificateVerify and the Finished): F5 from the clause of the trace   *)
(*    and the event F4 of the message;                                       *)
(*  - S2N_NC_FIELDS, S2N_NC_SISI: the clause of the trace at the entry of    *)
(*    a handler, from s2n_srv_fields_in and from the invariant inside a      *)
(*    call.                                                                  *)
(* The HelloRetryRequest sender has its own lemma, S2N_HSSH_HRR_NOCOOKIE of  *)
(* s2n_hssh_rfc.ml (from the two extensions that it writes).                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let S2N_NC_MSGS_APPEND = prove
 (`!(tr:tls_ev list) (m:byte list).
     tls_ev_msgs (APPEND tr [EvMsg F m]) = APPEND (tls_ev_msgs tr) [m]`,
  REWRITE_TAC[TLS_EV_MSGS_APPEND; tls_ev_msgs]);;

(* with two messages or more the second one does not change *)

let S2N_NC_LONG = prove
 (`!(ms:(byte list)list) m.
     2 <= LENGTH ms
     ==> (tls_hrr_nocookie (APPEND ms [m]) <=> tls_hrr_nocookie ms)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `EL 1 (APPEND (ms:(byte list)list) [m]) = EL 1 ms`
    ASSUME_TAC THENL
   [REWRITE_TAC[EL_APPEND] THEN
    SUBGOAL_THEN `1 < LENGTH (ms:(byte list)list)`
      (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `2 <= LENGTH (APPEND (ms:(byte list)list) [m])` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[tls_hrr_nocookie; tls_has_hrr] THEN ASM_REWRITE_TAC[]);;

(* a message that is not a HelloRetryRequest keeps the clause *)

let S2N_NC_NONHRR = prove
 (`!(ms:(byte list)list) m.
     tls_hrr_nocookie ms /\ ~tls_hello_retry_request m
     ==> tls_hrr_nocookie (APPEND ms [m])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `2 <= LENGTH (ms:(byte list)list)` THENL
   [ASM_MESON_TAC[S2N_NC_LONG];
    SUBGOAL_THEN `~tls_has_hrr (APPEND (ms:(byte list)list) [m])` ASSUME_TAC
    THENL
     [UNDISCH_TAC `~(2 <= LENGTH (ms:(byte list)list))` THEN
      STRUCT_CASES_TAC(ISPEC `ms:(byte list)list` list_CASES) THENL
       [REWRITE_TAC[APPEND; tls_has_hrr; LENGTH] THEN ARITH_TAC;
        STRUCT_CASES_TAC(ISPEC `t:(byte list)list` list_CASES) THENL
         [DISCH_TAC THEN
          REWRITE_TAC[APPEND; tls_has_hrr; LENGTH; ARITH] THEN
          REWRITE_TAC[num_CONV `1`; EL; HD; TL] THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[LENGTH; ARITH_RULE `!n. 2 <= SUC (SUC n)`]]];
      ASM_REWRITE_TAC[tls_hrr_nocookie]]]);;

(* the event of a message of the server that is not SendHelloRetryRequest *)
(* says that the message is not a HelloRetryRequest                       *)

let S2N_NC_NONHRR_OF_EV = prove
 (`!(m:byte list) e.
     tls_server_event_of F m = SOME e /\ ~(e = SendHelloRetryRequest)
     ==> ~tls_hello_retry_request m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[TLS_HRR_EVAL] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `sh:tls_server_hello` ASSUME_TAC)
    (ISPEC `tls_dec_typed tls_msg_server_hello tls_get_server_hello m`
           (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_opt_all];
    MP_TAC(SPECL [`m:byte list`; `sh:tls_server_hello`] TLS_SH_EVENT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[tls_opt_all] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[GSYM tls_sh_is_hrr] THEN DISCH_TAC THEN
    UNDISCH_TAC `SOME e = SOME (if tls_sh_is_hrr sh
                                then SendHelloRetryRequest
                                else SendServerHello)` THEN
    ASM_REWRITE_TAC[option_INJ] THEN ASM_MESON_TAC[]]);;

(* the sender of the message type mt has the event SendHelloRetryRequest     *)
(* only for the type 2 and not sh                                            *)

let S2N_NC_SEND_EV = prove
 (`!(mt:byte) (sh:bool).
     s2n_hsl_send_ev mt sh = HandshakeEvent SendHelloRetryRequest
     ==> mt = tls_msg_server_hello /\ ~sh`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hsl_send_ev] THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[TLS_SERVER_RECORD_EVENT_DISTINCT;
              injectivity "tls_server_record_event";
              distinctness "tls_server_event"] THEN
  ASM_REWRITE_TAC[]);;

(* the second message of a trace of two messages (the ServerHello after a  *)
(* ClientHello, no HelloRetryRequest before) *)

let S2N_NC_PAIR = prove
 (`!(m1:byte list) (x:byte list).
     ~tls_hello_retry_request x ==> tls_hrr_nocookie [m1; x]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`[m1:byte list]`; `x:byte list`] S2N_NC_NONHRR) THEN
  REWRITE_TAC[APPEND] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[tls_hrr_nocookie; tls_has_hrr; LENGTH; ARITH];
    DISCH_THEN ACCEPT_TAC]);;

(* F5 for a sender that is not the HelloRetryRequest sender *)

let S2N_NC_SEND = prove
 (`!(tr:tls_ev list) (mt:byte) (sh:bool) (body:byte list).
     tls_hrr_nocookie (tls_ev_msgs tr) /\
     tls_ev_event (EvMsg F (tls_handshake (mt,body))) =
       SOME (s2n_hsl_send_ev mt sh) /\
     ~(mt = tls_msg_server_hello /\ ~sh)
     ==> tls_hrr_nocookie
           (tls_ev_msgs (APPEND tr [EvMsg F (tls_handshake (mt,body))]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[S2N_NC_MSGS_APPEND] THEN
  MATCH_MP_TAC S2N_NC_NONHRR THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
    `tls_ev_event (EvMsg F (tls_handshake (mt:byte,body:byte list))) =
     SOME (s2n_hsl_send_ev mt sh)`)) THEN
  REWRITE_TAC[tls_ev_event] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `e:tls_server_event` ASSUME_TAC)
    (ISPEC `tls_server_event_of F (tls_handshake (mt:byte,body:byte list))`
           (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_opt_map; option_DISTINCT];
    ASM_REWRITE_TAC[tls_opt_map; option_INJ] THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_NC_NONHRR_OF_EV THEN EXISTS_TAC `e:tls_server_event` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`mt:byte`; `sh:bool`] S2N_NC_SEND_EV) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* the clause of the trace at the entry of a handler *)

let S2N_NC_FIELDS = prove
 (`!(conn:int64) (tr:tls_ev list) (s:armstate).
     s2n_srv_fields_in conn tr s ==> tls_hrr_nocookie (tls_ev_msgs tr)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_fields_in; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_NC_MEM_IN = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (conn:int64)
    (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (cfg:tls_cfg) (tr:tls_ev list) (ri:tls_rec list) (rest:byte list)
    (s:armstate).
     s2n_srv_mem_in pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx
       cfg tr ri rest s
     ==> tls_hrr_nocookie (tls_ev_msgs tr)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_mem_in] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_NC_FIELDS THEN
  MAP_EVERY EXISTS_TAC [`conn:int64`; `s:armstate`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_NC_SISI = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate).
     s2n_srv_inv_send_in pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
       kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> tls_hrr_nocookie (tls_ev_msgs (tls_g_tr g))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_inv_send_in] THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_NC_MEM_IN THEN
  MAP_EVERY EXISTS_TAC [`pc:num`; `imp:string->int64`; `hs12:num`;
    `sm12:num`; `pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `conn:int64`; `recvf:int64`; `sendf:int64`; `rctx:int64`; `sctx:int64`;
    `cfg:tls_cfg`; `tls_g_ri g`; `tls_g_rest g`; `s:armstate`] THEN
  ASM_REWRITE_TAC[]);;

(* the clause of the position of the message in flight (s2n_srv_fl_pos of   *)
(* toplevel_mem.ml), for the message of the server: what the write pass     *)
(* has at the end of its iteration, where the message joins the trace       *)

let S2N_NC_OF_FLPOS = prove
 (`!(conn:int64) (tr:tls_ev list) (m:byte list) (s:armstate).
     s2n_srv_fl_pos conn tr [EvMsg F m] s
     ==> tls_hrr_nocookie (tls_ev_msgs (APPEND tr [EvMsg F m]))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_fl_pos; s2n_srv_fl_nc; LET_DEF; LET_END_DEF;
              NOT_CONS_NIL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the senders of the ServerHello (sh) and of the other messages (not sh,    *)
(* with a type that is not 2): the forms that the lifts use                  *)

let S2N_NC_SEND_NOTSH = prove
 (`!(tr:tls_ev list) (mt:byte) (body:byte list).
     tls_hrr_nocookie (tls_ev_msgs tr) /\
     tls_ev_event (EvMsg F (tls_handshake (mt,body))) =
       SOME (s2n_hsl_send_ev mt F) /\
     ~(mt = tls_msg_server_hello)
     ==> tls_hrr_nocookie
           (tls_ev_msgs (APPEND tr [EvMsg F (tls_handshake (mt,body))]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `mt:byte`; `F`; `body:byte list`]
               S2N_NC_SEND) THEN
  ASM_REWRITE_TAC[]);;

let S2N_NC_SEND_SH = prove
 (`!(tr:tls_ev list) (body:byte list).
     tls_hrr_nocookie (tls_ev_msgs tr) /\
     tls_ev_event (EvMsg F (tls_handshake (tls_msg_server_hello,body))) =
       SOME (s2n_hsl_send_ev tls_msg_server_hello T)
     ==> tls_hrr_nocookie
           (tls_ev_msgs
             (APPEND tr [EvMsg F (tls_handshake (tls_msg_server_hello,
                                                 body))]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `tls_msg_server_hello`; `T`;
                `body:byte list`] S2N_NC_SEND) THEN
  ASM_REWRITE_TAC[]);;

(* the clause of the trace at the entry, found among the assumptions in the *)
(* forms that the invariants have (the lifts keep one of them)              *)

let S2N_NC_ENTRY_TAC : tactic = fun (asl,w) ->
  try ACCEPT_TAC (find (fun th -> aconv (concl th) w) (map snd asl)) (asl,w)
  with Failure _ ->
    let cands = mapfilter (fun (_,th) ->
      let r = tryfind (fun lem -> MATCH_MP lem th)
                [S2N_NC_FIELDS; S2N_NC_MEM_IN; S2N_NC_SISI] in
      REWRITE_RULE[tls_g_tr] r) asl in
    ACCEPT_TAC (find (fun th -> aconv (concl th) w) cands) (asl,w);;

(* the types of the messages of the senders that are not the ServerHello    *)

let S2N_NC_MT_TAC : tactic =
  REWRITE_TAC[tls_msg_server_hello; tls_msg_encrypted_extensions;
              tls_msg_certificate; tls_msg_certificate_verify;
              tls_msg_finished] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[];;

(* F5 of a sender, from the tactic of its event (F4: the goal               *)
(* tls_ev_event (EvMsg F (tls_handshake (mt,body))) = SOME (s2n_hsl_send_ev  *)
(* mt sh)): for the senders of the types that are not 2 (sh = F), and for    *)
(* the sender of the ServerHello                                             *)

let S2N_NC_NOTSH_TAC (ev_tac:tactic) : tactic =
  MATCH_MP_TAC S2N_NC_SEND_NOTSH THEN
  REPEAT CONJ_TAC THENL [S2N_NC_ENTRY_TAC; ev_tac; S2N_NC_MT_TAC];;

let S2N_NC_SH_TAC (ev_tac:tactic) : tactic =
  MATCH_MP_TAC S2N_NC_SEND_SH THEN CONJ_TAC THENL [S2N_NC_ENTRY_TAC; ev_tac];;
