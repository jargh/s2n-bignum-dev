(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The RFC side of the lift of the hello handlers (s2n_hssh_lift.ml,         *)
(* s2n_contracts_discharged_hssh.ml): the HelloRetryRequest that             *)
(* s2n_server_hello_retry_send writes, as a message of the abstract machine  *)
(* of the server (common/tls13_server_*.ml), and what adding it to the       *)
(* messages in flight does to the parts of the invariant of the top-level    *)
(* statement. None of it reads the memory of the image except through the    *)
(* definitions of the invariant.                                             *)
(*                                                                           *)
(*  - s2n_hssh_hrr_sh sid c g: the ServerHello of the image for a            *)
(*    HelloRetryRequest: legacy version 0x0303, the fixed random, the        *)
(*    session id sid of the ClientHello, the suite c, the compression method *)
(*    0, and the extensions supported_versions (TLS 1.3) and key_share (the  *)
(*    group g), in this order.                                               *)
(*  - It is a legal HelloRetryRequest for the ClientHello m1                 *)
(*    (tls_srv_hrr_ok) when the suite and the group are legal for that       *)
(*    ClientHello, the session id is its session id (at most 32 bytes), and  *)
(*    the ClientHello has a key_share extension without an entry for the     *)
(*    group (S2N_HSSH_HRR_OK); with it in flight the abstract invariant      *)
(*    holds (S2N_HSSH_INV_ABS_HRR, through the view of the trace,            *)
(*    S2N_HSSH_VIEW_HRR).                                                    *)
(*  - The parts of the internal invariant that mention the messages (the     *)
(*    session id, the stored ClientHello, the miscellaneous fields, the      *)
(*    choice of the suite and the group, the output records, the key         *)
(*    exchange) are not changed by it (S2N_HSSH_SID_HRR to                   *)
(*    S2N_HSSH_KEX_HRR).                                                     *)
(*  - RFC departure: the rule tls_srv_hrr_ok asks the ClientHello to have a  *)
(*    key_share extension; the image also sends the HelloRetryRequest when   *)
(*    the extension is absent. The lift assumes the extension as a part of   *)
(*    the invariant at the position of the HelloRetryRequest                 *)
(*    (s2n_hssh_hrr_ch of s2n_hssh_defs.ml).                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_msg.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_nocookie.ml";;

let S2N_HSSH_MSG_CH = prove
 (`!(m:byte list) ch. tls_msg_ch m = SOME ch
       ==> ~(m = []) /\ HD m = tls_msg_client_hello /\
           LENGTH m < 2 EXP 24 + 4`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_msg_ch] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:byte#byte list` ASSUME_TAC)
   (ISPEC `tls_decode tls_get_handshake m` (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_msg_ch_aux; option_DISTINCT];
    MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:byte` (X_CHOOSE_THEN `body:byte list`
      ASSUME_TAC)) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `x:byte#byte list`
      then SUBST_ALL_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[tls_msg_ch_aux] THEN
    COND_CASES_TAC THENL
     [DISCH_THEN(K ALL_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        try concl th = `tls_decode tls_get_handshake m = SOME (u:byte,body:byte
          list)`
        with Failure _ -> false)) THEN
      DISCH_THEN(MP_TAC o MATCH_MP TLS_DEC_HD) THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(fun th ->
        if is_eq(concl th) && lhand(concl th) = `m:byte list`
        then SUBST_ALL_TAC th else NO_TAC) THEN
      REWRITE_TAC[tls_handshake; HD; NOT_CONS_NIL; LENGTH; tls_vector;
                  LENGTH_APPEND; LENGTH_TLS_UINT] THEN
      UNDISCH_TAC `tls_handshake_wf (u:byte,body:byte list)` THEN
      REWRITE_TAC[tls_handshake_wf; tls_bounded] THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      REWRITE_TAC[option_DISTINCT]]]);;

let S2N_HSSH_TRANSCRIPT_1 = prove
 (`!H (m:byte list). tls_transcript H [m] = m`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_transcript; LENGTH; ARITH; ITLIST; APPEND_NIL]);;

(* RFC side: the HelloRetryRequest in flight *)
let S2N_HSSH_WIRE_IN_PLAIN = prove
 (`!ri P (c:int16) ss (ms:(byte list)list) (c':int16) ss'
    (ms':(byte list)list) sn R.
     tls_ri_epochs F ri
     ==> (tls_wire_in P c ss ms sn ri R <=> tls_wire_in P c' ss' ms' sn ri R)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[tls_wire_in] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_ri_epochs; tls_wire_in] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(a2:bool)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_HSSH_RO_NIL_FIRST = prove
 (`!m ro part. tls_ro_ok part (tls_items T [] [EvMsg T m]) ro ==> ro = []`,
  REWRITE_TAC[tls_items; tls_flush; APPEND] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `ro:tls_rec list` (cases "list")) THEN
  REWRITE_TAC[tls_ro_ok]);;

let S2N_HSSH_HRR_MSG_FACTS = prove
 (`!v r s c m e.
     tls_server_hello_wf (ServerHello v r s c m e) /\
     tls_handshake_wf (tls_msg_server_hello,
                       tls_server_hello (ServerHello v r s c m e))
     ==> tls_decode tls_get_handshake
           (tls_handshake (tls_msg_server_hello,
                           tls_server_hello (ServerHello v r s c m e))) =
         SOME (tls_msg_server_hello,
               tls_server_hello (ServerHello v r s c m e)) /\
         tls_dec_typed tls_msg_server_hello tls_get_server_hello
           (tls_handshake (tls_msg_server_hello,
                           tls_server_hello (ServerHello v r s c m e))) =
         SOME (ServerHello v r s c m e) /\
         (r = tls_hello_retry_request_random
          ==> tls_server_event_of F
               (tls_handshake (tls_msg_server_hello,
                               tls_server_hello (ServerHello v r s c m e))) =
              SOME SendHelloRetryRequest)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tls_decode tls_get_handshake
      (tls_handshake (tls_msg_server_hello,
                      tls_server_hello (ServerHello v r s c m e))) =
    SOME (tls_msg_server_hello,tls_server_hello (ServerHello v r s c m e))`
   ASSUME_TAC THENL
   [REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tls_decode tls_get_server_hello (tls_server_hello (ServerHello v r s c m
     e))
    = SOME (ServerHello v r s c m e)` ASSUME_TAC THENL
   [REWRITE_TAC[TLS_DECODE_SERVER_HELLO] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tls_dec_typed; tls_dec_typed_aux; tls_server_event_of;
                  tls_server_handshake_event; tls_server_hello_event] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_SH_NE_CH = prove
 (`~(tls_msg_server_hello = tls_msg_client_hello)`,
  REWRITE_TAC[tls_msg_server_hello; tls_msg_client_hello] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV));;

let S2N_HSSH_SH_NE_CERT = prove
 (`~(tls_msg_server_hello = tls_msg_certificate)`,
  REWRITE_TAC[tls_msg_server_hello; tls_msg_certificate] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV));;

let S2N_HSSH_SENT_SH_NO_SH = prove
 (`!(m1:byte list). ~(m1 = []) /\ HD m1 = tls_msg_client_hello
                    ==> ~tls_sent_sh [m1]`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_sent_sh; tls_ms_sh; tls_last_dec; tls_orelse] THEN
  SUBGOAL_THEN `tls_dec_typed tls_msg_server_hello tls_get_server_hello m1
                = NONE` (fun th -> REWRITE_TAC[th]) THENL
   [MATCH_MP_TAC TLS_DEC_TYPED_OTHER THEN ASM_REWRITE_TAC[] THEN
    MP_TAC S2N_HSSH_SH_NE_CH THEN MESON_TAC[];
    REWRITE_TAC[option_DISTINCT]]);;

(* D1b-xv (item 4): the premise of the last conjunct of s2n_int_fresh is on  *)
(* the messages without the last one, which are none for a single message    *)

let S2N_HSSH_SENT_SH_NIL = prove
 (`~tls_sent_sh ([]:(byte list)list)`,
  REWRITE_TAC[tls_sent_sh; tls_ms_sh; tls_last_dec; option_DISTINCT]);;

let S2N_HSSH_SENT_SH_HRR = prove
 (`!(m1:byte list) (hrr:byte list) sh.
     tls_dec_typed tls_msg_server_hello tls_get_server_hello hrr = SOME sh /\
     tls_sh_is_hrr sh
     ==> ~tls_sent_sh [m1;hrr]`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `tls_sent_sh [m1;hrr]` THEN
  REWRITE_TAC[tls_sent_sh; tls_ms_sh; tls_last_dec; tls_orelse] THEN
  ASM_REWRITE_TAC[tls_orelse; option_INJ] THEN ASM_MESON_TAC[]);;

(* RFC side: the HelloRetryRequest of the image is legal *)
let s2n_hssh_hrr_sh = new_definition
 `s2n_hssh_hrr_sh (sid:byte list) (c:int16) (g:int16) =
    ServerHello (word 0x0303) tls_hello_retry_request_random sid c (word 0)
      (SOME [word 43,tls_u16 (word 0x0304); word 51,tls_u16 g])`;;

let S2N_HSSH_LEN_HRR_RANDOM = prove
 (`LENGTH tls_hello_retry_request_random = 32`,
  REWRITE_TAC[tls_hello_retry_request_random; LENGTH] THEN ARITH_TAC);;

let S2N_HSSH_HRR_SH_WF = prove
 (`!sid c g. LENGTH sid <= 32 ==> tls_server_hello_wf (s2n_hssh_hrr_sh sid c
   g)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_hssh_hrr_sh; tls_server_hello_wf; S2N_HSSH_LEN_HRR_RANDOM;
              tls_bounded; tls_option_wf; tls_extensions_wf; ALL;
              tls_extension_wf; tls_list; MAP; ITLIST; tls_extension;
              APPEND_NIL; LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_VECTOR;
              LENGTH] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_HSSH_HRR_SH_LEN = prove
 (`!sid c g. LENGTH (tls_server_hello (s2n_hssh_hrr_sh sid c g)) =
             52 + LENGTH sid`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hssh_hrr_sh; tls_server_hello; ITLIST; APPEND_NIL;
              LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_VECTOR; LENGTH;
              S2N_HSSH_LEN_HRR_RANDOM; tls_option; tls_extensions; tls_list;
              MAP; tls_extension] THEN
  ARITH_TAC);;

let S2N_HSSH_HRR_MSG_WF = prove
 (`!sid c g. LENGTH sid <= 32
             ==> tls_handshake_wf (tls_msg_server_hello,
                                   tls_server_hello (s2n_hssh_hrr_sh sid c
                                     g))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_handshake_wf; tls_bounded] THEN
  REWRITE_TAC[S2N_HSSH_HRR_SH_LEN] THEN ASM_ARITH_TAC);;

let S2N_HSSH_DEC_SV = prove
 (`!v. tls_decode tls_get_supported_versions_server (tls_u16 v) = SOME v`,
  GEN_TAC THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES
                TLS_DECODES_GET_SUPPORTED_VERSIONS_SERVER;
              tls_supported_versions_server]);;

let S2N_HSSH_DEC_KS = prove
 (`!g. tls_decode tls_get_key_share_hello_retry_request (tls_u16 g) = SOME g`,
  GEN_TAC THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES
                TLS_DECODES_GET_KEY_SHARE_HELLO_RETRY_REQUEST;
              tls_key_share_hello_retry_request]);;
let S2N_HSSH_DEC_U16 = prove
 (`!g. tls_decode tls_get_u16 (tls_u16 g) = SOME g`,
  GEN_TAC THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_U16]);;

let S2N_HSSH_HRR_OK = prove
 (`!cfg m1 ch (sid:byte list) (c:int16) (g:int16).
     tls_msg_ch m1 = SOME ch /\ tls_suite_legal cfg ch c /\
     tls_group_legal cfg ch g /\ tls_ch_sid ch = sid /\ LENGTH sid <= 32 /\
     ~(tls_ch_ext ch tls_ext_key_share = NONE) /\ ~tls_has_share ch g
     ==> tls_srv_hrr_ok cfg [m1] (s2n_hssh_hrr_sh sid c g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP S2N_HSSH_HRR_SH_WF
    (ASSUME `LENGTH(sid:byte list) <= 32`))) THEN
  DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_ext_key_share]) THEN
  REWRITE_TAC[tls_srv_hrr_ok] THEN
  ASM_REWRITE_TAC[tls_sh_is_hrr; s2n_hssh_hrr_sh; tls_server_hello_random;
                  tls_sh_version; tls_sh_comp; tls_hrr_exts_ok; tls_sh_exts;
                  tls_distinct; PAIRWISE; MAP; ALL; tls_opt_all;
                  tls_sh_ext_decode; tls_ext_supported_versions;
                  tls_ext_key_share; tls_find_ext; tls_opt_decode;
                  tls_sh_sid; tls_sh_suite; tls_hrr_group; LENGTH;
                  S2N_HSSH_DEC_SV; S2N_HSSH_DEC_U16; ARITH;
                  tls_get_key_share_hello_retry_request] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[tls_opt_decode; S2N_HSSH_DEC_U16; tls_opt_all] THEN
  ASM_REWRITE_TAC[]);;

(* RFC side: the view and the abstract invariant with the HRR in flight *)
let S2N_HSSH_VIEW_HRR = prove
 (`!P cfg ss m1 ri ro R rest S st hrr sh.
     tls_srv_view P cfg ss [EvMsg T m1] ri ro R rest S [] st F /\
     ~(m1 = []) /\ HD m1 = tls_msg_client_hello /\
     tls_srv_next_event [EvMsg T m1] (HandshakeEvent SendHelloRetryRequest) /\
     tls_server_event_of F hrr = SOME SendHelloRetryRequest /\
     ~(hrr = []) /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello hrr = SOME sh /\
     tls_sh_is_hrr sh /\
     tls_srv_ok P cfg ss [m1] F hrr
     ==> ?st'. tls_srv_view P cfg ss (APPEND [EvMsg T m1] [EvMsg F hrr])
                 ri ro R rest S [] st' T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `R0:byte list`
     (X_CHOOSE_THEN `hb:byte list` STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `EvMsg F hrr` o
                REWRITE_RULE[tls_srv_next_event]) THEN
  ASM_REWRITE_TAC[tls_ev_event; tls_opt_map] THEN
  DISCH_THEN(X_CHOOSE_TAC `st':tls_server_state`) THEN
  EXISTS_TAC `st':tls_server_state` THEN
  MAP_EVERY EXISTS_TAC [`R0:byte list`; `hb:byte list`] THEN
  SUBGOAL_THEN `ro:tls_rec list = []` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_RO_NIL_FIRST THEN
    EXISTS_TAC `m1:byte list` THEN EXISTS_TAC `F` THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~tls_sent_sh [m1:byte list]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_SENT_SH_NO_SH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~tls_sent_sh [m1:byte list; hrr]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_SENT_SH_HRR THEN EXISTS_TAC `sh:tls_server_hello`
     THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `tls_ri_epochs F ri` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th -> if concl th =
      `tls_ri_epochs (tls_sent_sh (tls_ev_msgs [EvMsg T m1])) ri` then
      MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[tls_ev_msgs] THEN
    FIRST_ASSUM(fun th -> if concl th = `~tls_sent_sh [m1:byte list]` then
      DISCH_THEN(fun th2 -> MP_TAC(REWRITE_RULE[th] th2)) else NO_TAC) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> if concl th = `ro:tls_rec list = []` then
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th] else NO_TAC) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TLS_SRV_TRACE_ORDER; TLS_SRV_LEGAL_APPEND_MSG] THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o REWRITE_RULE[TLS_SRV_TRACE_ORDER] o
          check (fun th -> has_const_named "tls_srv_trace" (concl th))) THEN
        MESON_TAC[];
        REWRITE_TAC[APPEND; tls_ev_msgs] THEN FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    MP_TAC(ISPECL [`ri:tls_rec list`; `P:tls_prims`;
      `tls_ms_suite (tls_ev_msgs [EvMsg T m1])`; `ss:byte list`;
      `tls_sh_prefix (tls_ev_msgs [EvMsg T m1])`;
      `tls_ms_suite (tls_ev_msgs (APPEND [EvMsg T m1] [EvMsg F hrr]))`;
      `ss:byte list`;
      `tls_sh_prefix (tls_ev_msgs (APPEND [EvMsg T m1] [EvMsg F hrr]))`;
      `0`; `R0:byte list`] S2N_HSSH_WIRE_IN_PLAIN) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; tls_ev_msgs; APPEND] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[TLS_EV_RECV_MSGS_APPEND_SENT] THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[TLS_EV_CCS_OFF_APPEND_SENT] THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC TLS_RO_OK_SNOC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[tls_srv_wire; tls_wire_out] THEN
    FIRST_ASSUM(fun th -> if has_const_named "tls_is_prefix" (concl th) then
      MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[tls_srv_wire; tls_wire_out]]);;

let S2N_HSSH_DEC_SH = prove
 (`!sh. tls_server_hello_wf sh
        ==> tls_decode tls_get_server_hello (tls_server_hello sh) = SOME sh`,
  GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[TLS_DECODE_SERVER_HELLO]);;

let S2N_HSSH_HRR_SRV_OK = prove
 (`!P cfg ss m1 (sid:byte list) (c:int16) (g:int16).
     tls_srv_hrr_ok cfg [m1] (s2n_hssh_hrr_sh sid c g) /\ LENGTH sid <= 32
     ==> tls_srv_ok P cfg ss [m1] F
           (tls_handshake (tls_msg_server_hello,
                           tls_server_hello (s2n_hssh_hrr_sh sid c g)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP S2N_HSSH_HRR_SH_WF
    (ASSUME `LENGTH(sid:byte list) <= 32`)) THEN
  DISCH_THEN(MP_TAC o SPECL [`c:int16`; `g:int16`]) THEN
  MP_TAC(SPECL [`sid:byte list`; `c:int16`; `g:int16`] S2N_HSSH_HRR_MSG_WF)
    THEN
  ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_hssh_hrr_sh]) THEN
  REWRITE_TAC[s2n_hssh_hrr_sh] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(MATCH_MP S2N_HSSH_HRR_MSG_FACTS (CONJ th2 th1)) THEN
    ASSUME_TAC(MATCH_MP S2N_HSSH_DEC_SH th2))) THEN
  STRIP_TAC THEN
  REWRITE_TAC[tls_srv_ok] THEN
  ASM_REWRITE_TAC[tls_opt_all] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSSH_HRR_FACTS = prove
 (`!(sid:byte list) (c:int16) (g:int16).
     LENGTH sid <= 32
     ==> tls_dec_typed tls_msg_server_hello tls_get_server_hello
           (tls_handshake (tls_msg_server_hello,
                           tls_server_hello (s2n_hssh_hrr_sh sid c g))) =
         SOME (s2n_hssh_hrr_sh sid c g) /\
         tls_server_event_of F
           (tls_handshake (tls_msg_server_hello,
                           tls_server_hello (s2n_hssh_hrr_sh sid c g))) =
         SOME SendHelloRetryRequest /\
         tls_sh_is_hrr (s2n_hssh_hrr_sh sid c g) /\
         ~(tls_handshake (tls_msg_server_hello,
                          tls_server_hello (s2n_hssh_hrr_sh sid c g)) = [])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`sid:byte list`; `c:int16`; `g:int16`] S2N_HSSH_HRR_MSG_WF)
    THEN
  MP_TAC(SPECL [`sid:byte list`; `c:int16`; `g:int16`] S2N_HSSH_HRR_SH_WF) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_hssh_hrr_sh] THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 ->
    MP_TAC(REWRITE_RULE[] (MATCH_MP S2N_HSSH_HRR_MSG_FACTS (CONJ th1 th2)))))
      THEN
  STRIP_TAC THEN
  REWRITE_TAC[s2n_hssh_hrr_sh] THEN
  ASM_REWRITE_TAC[tls_sh_is_hrr; tls_server_hello_random; tls_handshake;
                  NOT_CONS_NIL]);;

(* D1b-xv (a247): the HelloRetryRequest of the image has no cookie: its      *)
(* extensions are supported_versions (43) and key_share (51). With it the    *)
(* trace of the messages has no HelloRetryRequest with a cookie              *)
(* (tls_hrr_nocookie), the conjunct F5 of the contract of the sender.        *)
let S2N_HSSH_HRR_COOKIE_NONE = prove
 (`!(sid:byte list) (c:int16) (g:int16).
     tls_hrr_cookie (s2n_hssh_hrr_sh sid c g) = NONE`,
  REWRITE_TAC[tls_hrr_cookie; s2n_hssh_hrr_sh; tls_sh_exts; tls_find_ext;
              tls_ext_cookie] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_HSSH_HRR_NOCOOKIE = prove
 (`!(ms:(byte list)list) (sid:byte list) (c:int16) (g:int16).
     LENGTH sid <= 32 /\ tls_hrr_nocookie ms
     ==> tls_hrr_nocookie
           (APPEND ms [tls_handshake (tls_msg_server_hello,
                         tls_server_hello (s2n_hssh_hrr_sh sid c g))])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `2 <= LENGTH (ms:(byte list)list)` THENL
   [MP_TAC(SPECL [`ms:(byte list)list`;
      `tls_handshake (tls_msg_server_hello,
         tls_server_hello (s2n_hssh_hrr_sh sid c g))`] S2N_NC_LONG) THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `~(2 <= LENGTH (ms:(byte list)list))` THEN
    STRUCT_CASES_TAC(ISPEC `ms:(byte list)list` list_CASES) THENL
     [DISCH_TAC THEN
      REWRITE_TAC[tls_hrr_nocookie; tls_has_hrr; APPEND; LENGTH; ARITH];
      STRUCT_CASES_TAC(ISPEC `t:(byte list)list` list_CASES) THENL
       [DISCH_TAC THEN
        MP_TAC(SPECL [`sid:byte list`; `c:int16`; `g:int16`]
                 S2N_HSSH_HRR_FACTS) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        REWRITE_TAC[tls_hrr_nocookie; tls_has_hrr; APPEND; LENGTH; ARITH] THEN
        REWRITE_TAC[num_CONV `1`; EL; HD; TL] THEN
        ASM_REWRITE_TAC[tls_opt_all; S2N_HSSH_HRR_COOKIE_NONE];
        REWRITE_TAC[LENGTH; ARITH_RULE `!n. 2 <= SUC (SUC n)`]]]]);;

let S2N_HSSH_INV_ABS_HRR = prove
 (`!P cfg ss m1 ri ro R rest S inp ch (sid:byte list) (c:int16) (g:int16).
     tls_inv_abs P cfg (TlsGhost ss [EvMsg T m1] [] ri ro R rest S inp) /\
     tls_srv_next_event [EvMsg T m1] (HandshakeEvent SendHelloRetryRequest) /\
     tls_msg_ch m1 = SOME ch /\ tls_suite_legal cfg ch c /\
     tls_group_legal cfg ch g /\ tls_ch_sid ch = sid /\ LENGTH sid <= 32 /\
     ~(tls_ch_ext ch tls_ext_key_share = NONE) /\ ~tls_has_share ch g
     ==> tls_inv_abs P cfg
           (TlsGhost ss [EvMsg T m1]
             [EvMsg F (tls_handshake (tls_msg_server_hello,
                         tls_server_hello (s2n_hssh_hrr_sh sid c g)))]
             ri ro R rest S inp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_HSSH_MSG_CH) THEN
  SUBGOAL_THEN `tls_srv_ok P cfg ss [m1] F
        (tls_handshake (tls_msg_server_hello,
                        tls_server_hello (s2n_hssh_hrr_sh sid c g)))`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_HRR_SRV_OK THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HSSH_HRR_OK THEN EXISTS_TAC `ch:tls_client_hello` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> STRIP_ASSUME_TAC(MATCH_MP S2N_HSSH_HRR_FACTS
    (ASSUME `LENGTH(sid:byte list) <= 32`) |> SPECL [`c:int16`; `g:int16`]))
      THEN
  UNDISCH_TAC `tls_inv_abs P cfg (TlsGhost ss [EvMsg T m1] [] ri ro R rest S
    inp)` THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              APPEND_NIL; NOT_CONS_NIL] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`; `m1:byte list`;
                `ri:tls_rec list`; `ro:tls_rec list`; `R:byte list`;
                `rest:byte list`; `S:byte list`; `st:tls_server_state`;
                `tls_handshake (tls_msg_server_hello,
                   tls_server_hello (s2n_hssh_hrr_sh sid c g))`;
                `s2n_hssh_hrr_sh sid c g`]
               S2N_HSSH_VIEW_HRR) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM] THEN MESON_TAC[]);;

(* RFC side: the parts of the internal invariant with the HRR in flight *)
let S2N_HSSH_LAST_DEC_SOME = prove
 (`!(f:byte list->A option) ms m x.
     f m = SOME x ==> tls_last_dec f (APPEND ms [m]) = SOME x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; tls_last_dec; tls_orelse] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[tls_orelse]);;

let S2N_HSSH_MS_CH_HRR = prove
 (`!ms (hrr:byte list).
     ~(hrr = []) /\ ~(HD hrr = tls_msg_client_hello)
     ==> tls_ms_ch (APPEND ms [hrr]) = tls_ms_ch ms`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_ms_ch] THEN
  MATCH_MP_TAC TLS_LAST_DEC_APPEND_NONE THEN
  MATCH_MP_TAC TLS_MSG_CH_OTHER THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_MS_SH_HRR = prove
 (`!ms (hrr:byte list) sh.
     tls_dec_typed tls_msg_server_hello tls_get_server_hello hrr = SOME sh
     ==> tls_ms_sh (APPEND ms [hrr]) = SOME sh`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_ms_sh] THEN
  MATCH_MP_TAC S2N_HSSH_LAST_DEC_SOME THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_MS_CERT_HRR = prove
 (`!ms (hrr:byte list).
     ~(hrr = []) /\ ~(HD hrr = tls_msg_certificate)
     ==> tls_ms_cert (APPEND ms [hrr]) = tls_ms_cert ms`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_ms_cert] THEN
  MATCH_MP_TAC TLS_LAST_DEC_APPEND_NONE THEN
  MATCH_MP_TAC TLS_DEC_TYPED_OTHER THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_SID_HRR = prove
 (`!conn ms (hrr:byte list) s.
     ~(hrr = []) /\ ~(HD hrr = tls_msg_client_hello) /\ ~(ms = [])
     ==> (s2n_int_sid conn (APPEND ms [hrr]) s <=> s2n_int_sid conn ms s)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[s2n_int_sid; S2N_HSSH_MS_CH_HRR; APPEND_EQ_NIL; NOT_CONS_NIL]);;

let S2N_HSSH_FILTER_HRR = prove
 (`!ms (hrr:byte list).
     ~(hrr = []) /\ ~(HD hrr = tls_msg_client_hello)
     ==> FILTER (\m:byte list. ~(m = []) /\ HD m = tls_msg_client_hello)
                (APPEND ms [hrr]) =
         FILTER (\m:byte list. ~(m = []) /\ HD m = tls_msg_client_hello) ms`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[FILTER_APPEND; FILTER] THEN ASM_REWRITE_TAC[APPEND_NIL]);;

let S2N_HSSH_SCHEME_APPEND = prove
 (`!pc (conn:int64) ms (hrr:byte list) (s:armstate).
     ~(hrr = []) /\ ~(HD hrr = tls_msg_client_hello)
     ==> (s2n_int_scheme pc conn (APPEND ms [hrr]) s <=>
          s2n_int_scheme pc conn ms s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`ms:(byte list)list`; `hrr:byte list`]
               S2N_HSSH_FILTER_HRR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[s2n_int_scheme; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSSH_INT_OUT_G = prove
 (`!pc (conn:int64) (live:H->(int64#num)list) (h:H)
    (ss:byte list) (tr:tls_ev list) (fl:tls_ev list) (ri:tls_rec list)
    (ro:tls_rec list) (R:byte list) (rest:byte list) (S:byte list)
    (inp:byte list)
    (ss':byte list) (tr':tls_ev list) (fl':tls_ev list) (ri':tls_rec list)
    (ro':tls_rec list) (R':byte list) (rest':byte list) (inp':byte list)
    (s:armstate).
     s2n_int_out pc conn live h (TlsGhost ss tr fl ri ro R rest S inp) s <=>
     s2n_int_out pc conn live h (TlsGhost ss' tr' fl' ri' ro' R' rest' S inp')
       s`,
  REWRITE_TAC[s2n_int_out; tls_g_S]);;

(* Since D1b-iii s2n_int_ch depends on the messages through tls_has_hrr (the *)
(* bits of supported_versions and key_share in the bitmap are claimed unless *)
(* a HelloRetryRequest is in the trace): a message that does not change      *)
(* tls_has_hrr leaves it alone. (The HelloRetryRequest handler does not use  *)
(* the lemma: its message changes tls_has_hrr, and the part is stated with   *)
(* the messages after the handler.)                                          *)
let S2N_HSSH_CH_HRR = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms (hrr:byte list) s.
     ~(hrr = []) /\ ~(HD hrr = tls_msg_client_hello) /\
     (tls_has_hrr (APPEND ms [hrr]) <=> tls_has_hrr ms)
     ==> (s2n_int_ch conn live h (APPEND ms [hrr]) s <=>
          s2n_int_ch conn live h ms s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`ms:(byte list)list`; `hrr:byte list`]
               S2N_HSSH_FILTER_HRR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `tls_ms_ch (APPEND ms [hrr:byte list]) = tls_ms_ch ms`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_MS_CH_HRR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[s2n_int_ch] THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_MISC_HRR = prove
 (`!conn ss tr ri ro R rest S inp (hrr:byte list) s.
     ~(tls_ev_msgs tr = []) /\
     (tls_sent_sh (APPEND (tls_ev_msgs tr) [hrr]) <=>
      tls_sent_sh (tls_ev_msgs tr))
     ==> (s2n_int_misc conn
            (TlsGhost ss tr [EvMsg F hrr] ri ro R rest S inp) s <=>
          s2n_int_misc conn (TlsGhost ss tr [] ri ro R rest S inp) s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_int_misc; s2n_int_noprot; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp;
              APPEND_NIL; TLS_EV_MSGS_APPEND_MSG; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL]);;

let S2N_HSSH_REL_CHOICE_HRR = prove
 (`!cfg ms (hrr:byte list) sh cs g cert sg.
     ~(ms = []) /\ ~(hrr = []) /\ ~(HD hrr = tls_msg_client_hello) /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello hrr = SOME sh /\
     tls_sh_suite sh = cs /\ s2n_rel_choice cfg ms cs g cert sg
     ==> s2n_rel_choice cfg (APPEND ms [hrr]) cs g cert sg`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `s2n_rel_choice cfg ms cs g cert sg` THEN
  REWRITE_TAC[s2n_rel_choice] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ch:tls_client_hello` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `tls_ms_ch (APPEND ms [hrr]) = tls_ms_ch ms` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_MS_CH_HRR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `tls_ms_sh (APPEND ms [hrr]) = SOME sh` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_MS_SH_HRR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN
  EXISTS_TAC `ch:tls_client_hello` THEN
  ASM_REWRITE_TAC[option_INJ] THEN
  GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_HSSH_CHOICE_HRR = prove
 (`!cfg conn ms (hrr:byte list) sh s.
     ~(ms = []) /\ ~(hrr = []) /\ ~(HD hrr = tls_msg_client_hello) /\
     ~(HD hrr = tls_msg_certificate) /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello hrr = SOME sh /\
     tls_sh_suite sh = s2n_conn_suite conn s /\
     s2n_int_choice cfg conn ms s
     ==> s2n_int_choice cfg conn (APPEND ms [hrr]) s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tls_ms_cert (APPEND ms [hrr:byte list]) = tls_ms_cert ms`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_MS_CERT_HRR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(?m. MEM m (APPEND ms [hrr:byte list]) /\ ~(m = []) /\
         HD m = tls_msg_certificate) <=>
    (?m. MEM m ms /\ ~(m = []) /\ HD m = tls_msg_certificate)`
    ASSUME_TAC THENL
   [REWRITE_TAC[MEM_APPEND; MEM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `s2n_int_choice cfg conn ms s` THEN
  REWRITE_TAC[s2n_int_choice; LET_DEF; LET_END_DEF; GSYM EX_MEM] THEN
  REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `cert:tls_cert` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `cert:tls_cert` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HSSH_REL_CHOICE_HRR THEN
    EXISTS_TAC `sh:tls_server_hello` THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC]);;

(* the last message of a list with one appended *)
let S2N_HSSH_LAST_SNOC = prove
 (`!(l:A list) x. LAST (APPEND l [x]) = x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; LAST] THEN
  GEN_TAC THEN REWRITE_TAC[NOT_CONS_NIL; APPEND_EQ_NIL] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSSH_KEX_HRR = prove
 (`!P ka kl kv conn ms (hrr:byte list) sh ss (s:armstate).
     ~(hrr = []) /\ ~(HD hrr = tls_msg_client_hello) /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello hrr = SOME sh /\
     tls_sh_is_hrr sh /\
     read (memory :> bytes64 (word_add conn (word
       (s2n_connection__kex_params__server_ecc_evp_params +
        s2n_ecc_evp_params__evp_pkey)))) s = word 0 /\
     read (memory :> bytes64 (word_add conn (word
       (s2n_connection__kex_params__client_ecc_evp_params +
        s2n_ecc_evp_params__evp_pkey)))) s = word 0
     ==> s2n_int_kex P ka kl kv conn (APPEND ms [hrr]) [EvMsg F hrr] ss s`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_int_kex; LET_DEF; LET_END_DEF; s2n_fl_msg] THEN
  ASM_REWRITE_TAC[tls_opt_all; NOT_CLAUSES; COND_CLAUSES; OR_CLAUSES;
                  S2N_HSSH_LAST_SNOC]);;

let S2N_HSSH_OUT_HRR = prove
 (`!P ss tr ri ro R rest S inp (hrr:byte list).
     ro = []
     ==> tls_g_out P (TlsGhost ss tr [EvMsg F hrr] ri ro R rest S inp) =
         tls_g_out P (TlsGhost ss tr [] ri ro R rest S inp)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_g_out; tls_g_wire; tls_g_tr; tls_g_fl; tls_g_ss;
                  tls_g_ro; tls_g_S; tls_srv_wire; tls_wire_out]);;

(* the bits 0 and 1 of the flags byte of handshake.io are kept by the        *)
(* clearing of its bit 2 (the tainted flag) that the writers of the stuffer  *)
(* do                                                                        *)
let S2N_HSSH_BIT_AND251 = prove
 (`!fl:byte. (bit 0 fl ==> bit 0 (word_and fl (word 251):byte)) /\
             (bit 1 fl ==> bit 1 (word_and fl (word 251):byte))`,
  GEN_TAC THEN REWRITE_TAC[BIT_WORD_AND; DIMINDEX_8] THEN
  CONV_TAC(DEPTH_CONV(BIT_WORD_CONV ORELSEC NUM_RED_CONV)) THEN
  REWRITE_TAC[] THEN CONV_TAC TAUT);;

(* what a ClientHello handler finds in the connection (s2n_int_fresh) with   *)
(* the HelloRetryRequest in the trace after the first ClientHello: the bit 4 *)
(* of the flags byte of the ClientHello (the ClientHello is parsed) is clear *)
(* the bit 0 of the flag client_hello_received is clear, the bitmap of the   *)
(* requests received is empty, and the curve and the key of the client are   *)
(* NULL (the handler of the HelloRetryRequest clears the flags and the       *)
(* bitmap, the invariant has the curve and the key after the                 *)
(* HelloRetryRequest)                                                        *)
let S2N_HSSH_FRESH_HRR = prove
 (`!(conn:int64) (m1:byte list) (hrr:byte list) sh (s:armstate).
     ~(m1 = []) /\ HD m1 = tls_msg_client_hello /\
     ~(hrr = []) /\ ~(HD hrr = tls_msg_client_hello) /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello hrr = SOME sh /\
     tls_sh_is_hrr sh /\ tls_hello_retry_request hrr /\
     ~bit 4 (read (memory :> bytes8 (word_add conn
       (word s2n_connection__client_hello__callback_invoked))) s) /\
     ~bit 0 (read (memory :> bytes8 (word_add conn
       (word s2n_connection__handshake__client_hello_received))) s) /\
     read (memory :> bytes (word_add conn
       (word s2n_connection__extension_requests_received),3)) s = 0 /\
     read (memory :> bytes64 (word_add conn
       (word s2n_connection__kex_params__client_ecc_evp_params))) s =
     word 0 /\
     read (memory :> bytes64 (word_add conn
       (word (s2n_connection__kex_params__client_ecc_evp_params +
              s2n_ecc_evp_params__evp_pkey)))) s = word 0 /\
     ~bit s2n_connection__handshake__renegotiation_bit
       (read (memory :> bytes8 (word_add conn
         (word s2n_connection__handshake__renegotiation))) s) /\
     read (memory :> bytes64 (word_add conn (word s2n_kem_srv_pkey))) s =
     word 0 /\
     s2n_int_fresh conn [m1] s
     ==> s2n_int_fresh conn [m1;hrr] s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`[m1:byte list]`; `hrr:byte list`] S2N_HSSH_FILTER_HRR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[APPEND] THEN DISCH_TAC THEN
  SUBGOAL_THEN `tls_ms_ch [m1:byte list; hrr] = tls_ms_ch [m1]`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`[m1:byte list]`; `hrr:byte list`] S2N_HSSH_MS_CH_HRR) THEN
    ASM_REWRITE_TAC[APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `~tls_sent_sh [m1:byte list; hrr]` ASSUME_TAC THENL
   [REWRITE_TAC[tls_sent_sh] THEN
    MP_TAC(SPECL [`[m1:byte list]`; `hrr:byte list`; `sh:tls_server_hello`]
                 S2N_HSSH_MS_SH_HRR) THEN
    ASM_REWRITE_TAC[APPEND] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th; option_INJ; UNWIND_THM1]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~tls_sent_sh [m1:byte list]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_SENT_SH_NO_SH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `tls_has_hrr [m1:byte list; hrr]` ASSUME_TAC THENL
   [REWRITE_TAC[tls_has_hrr; LENGTH; ARITH] THEN
    CONV_TAC(DEPTH_CONV num_CONV) THEN REWRITE_TAC[EL; HD; TL] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~tls_has_hrr [m1:byte list]` ASSUME_TAC THENL
   [REWRITE_TAC[tls_has_hrr; LENGTH; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `~tls_sent_sh ([]:(byte list)list)` ASSUME_TAC THENL
   [ACCEPT_TAC S2N_HSSH_SENT_SH_NIL; ALL_TAC] THEN
  UNDISCH_TAC `s2n_int_fresh conn [m1:byte list] s` THEN
  REWRITE_TAC[s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FILTER; NOT_CONS_NIL; LENGTH; BUTLAST] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;
