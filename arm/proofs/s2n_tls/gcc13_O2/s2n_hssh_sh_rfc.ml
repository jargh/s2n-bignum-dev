(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The RFC side of the lift of s2n_server_hello_send (s2n_hssh_sh_lift.ml,   *)
(* s2n_contracts_discharged_hssh_sh.ml): the ServerHello that the handler    *)
(* writes, as a message of the abstract machine of the server                *)
(* (common/tls13_server_*.ml), and what adding it to the messages in flight  *)
(* does to the parts of the invariant of the top-level statement. None of it *)
(* reads the memory of the image except through the definitions of the       *)
(* invariant.                                                                *)
(*                                                                           *)
(*  - s2n_hssh_sh_sh rnd sid c g kx: the ServerHello of the image: legacy    *)
(*    version 0x0303, the random rnd of the generator, the session id sid of *)
(*    the ClientHello, the suite c, the compression method 0, and the        *)
(*    extensions supported_versions (TLS 1.3) and key_share (the group g and *)
(*    the public value kx of the key pair that the handler creates), in this *)
(*    order.                                                                 *)
(*  - It is a legal ServerHello for the ClientHello m1 (tls_srv_sh_ok) when  *)
(*    the suite and the group are legal for that ClientHello, the session id *)
(*    is its session id (at most 32 bytes), the random is not the value that *)
(*    marks a HelloRetryRequest, kx is the public value of a key pair k of   *)
(*    the group and the shared secret is the one that the key pair makes     *)
(*    with a share of the client for the group (S2N_HSSH_SH_OK); with it in  *)
(*    flight the abstract invariant holds (S2N_HSSH_INV_ABS_SH, through the  *)
(*    view of the trace, S2N_HSSH_VIEW_SH).                                  *)
(*  - The parts of the internal invariant that mention the messages are kept *)
(*    (S2N_HSSH_CORE_NK_SH, S2N_HSSH_REST_NK_SH: the session id, the stored  *)
(*    ClientHello, the miscellaneous fields, the choice of the suite and the *)
(*    group, the output records, the secrets, the AEAD contexts, the heap),  *)
(*    the hashes absorb nothing yet (S2N_HSSH_HASHES_SH), and the key        *)
(*    exchange of the connection holds with the new key pair: the key object *)
(*    of the server is the pair, that of the client is the public key of the *)
(*    share, and the shared secret is the one they make (S2N_HSSH_KEX_SH).   *)
(*  - The monotonicity lemmas (S2N_HSSH_*_MONO) say that the parts of the    *)
(*    invariant that follow pointers to live blocks stay true when the       *)
(*    allocator has more live blocks, as after the handler (which allocates  *)
(*    and frees only the blocks of the objects of AWS-LC, in the region      *)
(*    (ka,kl)).                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_rfc.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_sh_defs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_carve.ml";;

(* ------------------------------------------------------------------------- *)
(* The ServerHello of the image: legacy version 0x0303, the random, the      *)
(* session id and the suite, compression method 0, and the extensions        *)
(* supported_versions (TLS 1.3) and key_share (the group g and the public    *)
(* value kx of the key pair), in this order.                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_hssh_sh_sh = new_definition
 `s2n_hssh_sh_sh (rnd:byte list) (sid:byte list) (c:int16) (g:int16)
    (kx:byte list) =
    ServerHello (word 0x0303) rnd sid c (word 0)
      (SOME [word 43,tls_u16 (word 0x0304);
             word 51,tls_key_share_server (g,kx)])`;;

let S2N_HSSH_SH_SH_WF = prove
 (`!rnd sid c g kx.
     LENGTH rnd = 32 /\ LENGTH sid <= 32 /\ 1 <= LENGTH kx /\
     LENGTH kx <= 256
     ==> tls_server_hello_wf (s2n_hssh_sh_sh rnd sid c g kx)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_hssh_sh_sh; tls_server_hello_wf; tls_bounded;
              tls_option_wf; tls_extensions_wf; ALL; tls_extension_wf;
                tls_list;
              MAP; ITLIST; tls_extension; APPEND_NIL; LENGTH_APPEND;
              LENGTH_TLS_U16; LENGTH_TLS_VECTOR; LENGTH; tls_key_share_server;
              tls_key_share_entry] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_HSSH_SH_SH_LEN = prove
 (`!rnd sid c g kx.
     LENGTH rnd = 32
     ==> LENGTH (tls_server_hello (s2n_hssh_sh_sh rnd sid c g kx)) =
         54 + LENGTH sid + LENGTH kx`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_hssh_sh_sh; tls_server_hello; ITLIST; APPEND_NIL;
              LENGTH_APPEND; LENGTH_TLS_U16; LENGTH_TLS_VECTOR; LENGTH;
              tls_option; tls_extensions; tls_list; MAP; tls_extension;
              tls_key_share_server; tls_key_share_entry] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let S2N_HSSH_SH_MSG_WF = prove
 (`!rnd sid c g kx.
     LENGTH rnd = 32 /\ LENGTH sid <= 32 /\ LENGTH kx <= 256
     ==> tls_handshake_wf (tls_msg_server_hello,
                           tls_server_hello (s2n_hssh_sh_sh rnd sid c g kx))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_handshake_wf; tls_bounded] THEN
  MP_TAC(SPECL [`rnd:byte list`; `sid:byte list`; `c:int16`; `g:int16`;
                `kx:byte list`] S2N_HSSH_SH_SH_LEN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC);;

let S2N_HSSH_SH_MSG_FACTS = prove
 (`!v r s c m e.
     tls_server_hello_wf (ServerHello v r s c m e) /\
     tls_handshake_wf (tls_msg_server_hello,
                       tls_server_hello (ServerHello v r s c m e)) /\
     ~(r = tls_hello_retry_request_random)
     ==> tls_dec_typed tls_msg_server_hello tls_get_server_hello
           (tls_handshake (tls_msg_server_hello,
                           tls_server_hello (ServerHello v r s c m e))) =
         SOME (ServerHello v r s c m e) /\
         tls_server_event_of F
           (tls_handshake (tls_msg_server_hello,
                           tls_server_hello (ServerHello v r s c m e))) =
         SOME SendServerHello`,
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
                  tls_server_handshake_event; tls_server_hello_event]);;

let S2N_HSSH_DEC_KSS = prove
 (`!g (kx:byte list).
     1 <= LENGTH kx /\ LENGTH kx < 2 EXP 16
     ==> tls_decode tls_get_key_share_server (tls_key_share_server (g,kx)) =
         SOME (g,kx)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_KEY_SHARE_SERVER;
              tls_key_share_server_wf; tls_key_share_entry_wf; tls_bounded]
                THEN
  ASM_ARITH_TAC);;

let S2N_HSSH_MS_SH_NONE = prove
 (`!(m1:byte list). ~(m1 = []) /\ HD m1 = tls_msg_client_hello
                    ==> tls_ms_sh [m1] = NONE`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_ms_sh; tls_last_dec; tls_orelse] THEN
  SUBGOAL_THEN `tls_dec_typed tls_msg_server_hello tls_get_server_hello m1
                = NONE` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC TLS_DEC_TYPED_OTHER THEN ASM_REWRITE_TAC[] THEN
  MP_TAC S2N_HSSH_SH_NE_CH THEN MESON_TAC[]);;

let S2N_HSSH_SH_OK = prove
 (`!P cfg ss m1 ch (rnd:byte list) (sid:byte list) (c:int16) (g:int16)
    (kx:byte list) k.
     tls_msg_ch m1 = SOME ch /\
     LENGTH rnd = 32 /\ ~(rnd = tls_hello_retry_request_random) /\
     tls_ch_sid ch = sid /\ LENGTH sid <= 32 /\
     tls_suite_legal cfg ch c /\ tls_group_legal cfg ch g /\
     1 <= LENGTH kx /\ LENGTH kx <= 256 /\
     kx = tls_p_pub P (tls_group_nid g) k /\
     tls_opt_all
      (\ks. EX (\(h,cx). h = g /\
                         ss = tls_p_dh P (tls_group_nid g) k
                                (tls_p_pt P (tls_group_nid g) cx)) ks)
      (tls_ch_shares ch)
     ==> tls_srv_sh_ok P cfg ss [m1] (s2n_hssh_sh_sh rnd sid c g kx)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `kx:byte list` with Failure _ -> false)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_HSSH_MSG_CH) THEN
  MP_TAC(SPECL [`rnd:byte list`; `sid:byte list`; `c:int16`; `g:int16`;
                `tls_p_pub P (tls_group_nid g) k`] S2N_HSSH_SH_SH_WF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `m1:byte list` S2N_HSSH_MS_SH_NONE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `tls_ms_ch [m1:byte list] = SOME ch` ASSUME_TAC THENL
   [REWRITE_TAC[tls_ms_ch; tls_last_dec; tls_orelse] THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`g:int16`; `tls_p_pub P (tls_group_nid g) k`]
               S2N_HSSH_DEC_KSS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_ext_key_share]) THEN
  REWRITE_TAC[tls_srv_sh_ok; tls_sh_exts_two] THEN
  ASM_REWRITE_TAC[tls_sh_is_hrr; s2n_hssh_sh_sh; tls_server_hello_random;
                  tls_sh_version; tls_sh_comp; tls_distinct; PAIRWISE; MAP;
                  ALL; tls_opt_all; tls_sh_ext_decode;
                  tls_ext_supported_versions; tls_ext_key_share; tls_find_ext;
                  tls_opt_decode; tls_sh_sid; tls_sh_suite; tls_sh_exts;
                  LENGTH; S2N_HSSH_DEC_SV; ARITH] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[COND_CLAUSES; tls_opt_decode; tls_opt_all] THEN
  ASM_REWRITE_TAC[option_DISTINCT] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_REWRITE_TAC[option_DISTINCT; tls_opt_all] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_EPOCHS_MONO = prove
 (`!ri. tls_ri_epochs F ri ==> tls_ri_epochs T ri`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[tls_ri_epochs] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
  REWRITE_TAC[tls_ri_epochs] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

let S2N_HSSH_CH_DEC = prove
 (`!(m:byte list) ch. tls_msg_ch m = SOME ch
       ==> ?body. tls_decode tls_get_handshake m =
                  SOME (tls_msg_client_hello,body)`,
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
     [DISCH_THEN(K ALL_TAC) THEN EXISTS_TAC `body:byte list` THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[option_DISTINCT]]]);;

let S2N_HSSH_OK_CH_SS = prove
 (`!P cfg ss ss' ms (m:byte list) ch.
     tls_msg_ch m = SOME ch
     ==> (tls_srv_ok P cfg ss ms T m <=> tls_srv_ok P cfg ss' ms T m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(X_CHOOSE_TAC `body:byte list` o
    MATCH_MP S2N_HSSH_CH_DEC) THEN
  REWRITE_TAC[tls_srv_ok] THEN ASM_REWRITE_TAC[tls_opt_all] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[COND_CLAUSES; tls_msg_client_hello; tls_msg_finished] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_HSSH_SENT_SH_NEW = prove
 (`!(m1:byte list) (msg:byte list) sh.
     tls_dec_typed tls_msg_server_hello tls_get_server_hello msg = SOME sh /\
     ~tls_sh_is_hrr sh
     ==> tls_sent_sh [m1;msg]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_sent_sh] THEN
  EXISTS_TAC `sh:tls_server_hello` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`[m1:byte list]`; `msg:byte list`; `sh:tls_server_hello`]
         S2N_HSSH_MS_SH_HRR) THEN
  ASM_REWRITE_TAC[APPEND]);;

let S2N_HSSH_SH_FACTS = prove
 (`!(rnd:byte list) (sid:byte list) (c:int16) (g:int16) (kx:byte list).
     LENGTH rnd = 32 /\ ~(rnd = tls_hello_retry_request_random) /\
     LENGTH sid <= 32 /\ LENGTH kx <= 256 /\ 1 <= LENGTH kx
     ==> tls_dec_typed tls_msg_server_hello tls_get_server_hello
           (tls_handshake (tls_msg_server_hello,
                           tls_server_hello (s2n_hssh_sh_sh rnd sid c g kx))) =
         SOME (s2n_hssh_sh_sh rnd sid c g kx) /\
         tls_server_event_of F
           (tls_handshake (tls_msg_server_hello,
                           tls_server_hello (s2n_hssh_sh_sh rnd sid c g kx))) =
         SOME SendServerHello /\
         ~tls_sh_is_hrr (s2n_hssh_sh_sh rnd sid c g kx) /\
         ~(tls_handshake (tls_msg_server_hello,
                          tls_server_hello (s2n_hssh_sh_sh rnd sid c g kx)) =
           [])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`rnd:byte list`; `sid:byte list`; `c:int16`; `g:int16`;
                `kx:byte list`] S2N_HSSH_SH_MSG_WF) THEN
  MP_TAC(SPECL [`rnd:byte list`; `sid:byte list`; `c:int16`; `g:int16`;
                `kx:byte list`] S2N_HSSH_SH_SH_WF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`word 0x0303:int16`; `rnd:byte list`; `sid:byte list`;
                `c:int16`; `word 0:byte`;
                `SOME [word 43,tls_u16 (word 0x0304);
                       word 51,tls_key_share_server (g,kx:byte list)]:
                 tls_exts option`] S2N_HSSH_SH_MSG_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> if has_const_named "tls_server_hello_wf" (concl th)
        then MP_TAC th else NO_TAC) THEN REWRITE_TAC[s2n_hssh_sh_sh];
      FIRST_ASSUM(fun th -> if has_const_named "tls_handshake_wf" (concl th)
        then MP_TAC th else NO_TAC) THEN REWRITE_TAC[s2n_hssh_sh_sh];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  STRIP_TAC THEN
  REWRITE_TAC[s2n_hssh_sh_sh] THEN
  ASM_REWRITE_TAC[tls_sh_is_hrr; tls_server_hello_random; tls_handshake;
                  NOT_CONS_NIL]);;

let S2N_HSSH_VIEW_SH = prove
 (`!P cfg ss ss' m1 ch ri ro R rest S st (msg:byte list) sh.
     tls_srv_view P cfg ss [EvMsg T m1] ri ro R rest S [] st F /\
     tls_msg_ch m1 = SOME ch /\
     tls_srv_next_event [EvMsg T m1] (HandshakeEvent SendServerHello) /\
     tls_server_event_of F msg = SOME SendServerHello /\
     ~(msg = []) /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello msg = SOME sh /\
     ~tls_sh_is_hrr sh /\
     tls_srv_ok P cfg ss' [m1] F msg
     ==> ?st'. tls_srv_view P cfg ss' (APPEND [EvMsg T m1] [EvMsg F msg])
                 ri ro R rest S [] st' T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `R0:byte list`
     (X_CHOOSE_THEN `hb:byte list` STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_HSSH_MSG_CH) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `EvMsg F msg` o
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
  SUBGOAL_THEN `tls_sent_sh [m1:byte list; msg]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_SENT_SH_NEW THEN EXISTS_TAC `sh:tls_server_hello`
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
        MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                      `ss':byte list`; `[]:(byte list)list`;
                      `m1:byte list`; `ch:tls_client_hello`]
                     S2N_HSSH_OK_CH_SS) THEN
        ASM_REWRITE_TAC[tls_srv_legal; APPEND] THEN MESON_TAC[];
        REWRITE_TAC[APPEND; tls_ev_msgs] THEN FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    MP_TAC(ISPECL [`ri:tls_rec list`; `P:tls_prims`;
      `tls_ms_suite (tls_ev_msgs [EvMsg T m1])`; `ss:byte list`;
      `tls_sh_prefix (tls_ev_msgs [EvMsg T m1])`;
      `tls_ms_suite (tls_ev_msgs (APPEND [EvMsg T m1] [EvMsg F msg]))`;
      `ss':byte list`;
      `tls_sh_prefix (tls_ev_msgs (APPEND [EvMsg T m1] [EvMsg F msg]))`;
      `0`; `R0:byte list`] S2N_HSSH_WIRE_IN_PLAIN) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG; tls_ev_msgs; APPEND] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_HSSH_EPOCHS_MONO THEN
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[TLS_EV_RECV_MSGS_APPEND_SENT] THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[TLS_EV_CCS_OFF_APPEND_SENT] THEN FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC TLS_RO_OK_SNOC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[tls_srv_wire; tls_wire_out] THEN
    FIRST_ASSUM(fun th -> if has_const_named "tls_is_prefix" (concl th) then
      MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[tls_srv_wire; tls_wire_out]]);;

let S2N_HSSH_SH_SRV_OK = prove
 (`!P cfg ss m1 (rnd:byte list) (sid:byte list) (c:int16) (g:int16)
    (kx:byte list).
     tls_srv_sh_ok P cfg ss [m1] (s2n_hssh_sh_sh rnd sid c g kx) /\
     LENGTH rnd = 32 /\ LENGTH sid <= 32 /\ 1 <= LENGTH kx /\
     LENGTH kx <= 256
     ==> tls_srv_ok P cfg ss [m1] F
           (tls_handshake (tls_msg_server_hello,
                           tls_server_hello (s2n_hssh_sh_sh rnd sid c g kx)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`rnd:byte list`; `sid:byte list`; `c:int16`; `g:int16`;
                `kx:byte list`] S2N_HSSH_SH_SH_WF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`rnd:byte list`; `sid:byte list`; `c:int16`; `g:int16`;
                `kx:byte list`] S2N_HSSH_SH_MSG_WF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `tls_decode tls_get_handshake
      (tls_handshake (tls_msg_server_hello,
                      tls_server_hello (s2n_hssh_sh_sh rnd sid c g kx))) =
    SOME (tls_msg_server_hello,
          tls_server_hello (s2n_hssh_sh_sh rnd sid c g kx))` ASSUME_TAC THENL
   [REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tls_decode tls_get_server_hello
      (tls_server_hello (s2n_hssh_sh_sh rnd sid c g kx)) =
    SOME (s2n_hssh_sh_sh rnd sid c g kx)` ASSUME_TAC THENL
   [REWRITE_TAC[TLS_DECODE_SERVER_HELLO] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[tls_srv_ok] THEN ASM_REWRITE_TAC[tls_opt_all] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_INV_ABS_SH = prove
 (`!P cfg ss ss' m1 ri ro R rest S inp ch (rnd:byte list) (sid:byte list)
    (c:int16) (g:int16) (kx:byte list) k.
     tls_inv_abs P cfg (TlsGhost ss [EvMsg T m1] [] ri ro R rest S inp) /\
     tls_srv_next_event [EvMsg T m1] (HandshakeEvent SendServerHello) /\
     tls_msg_ch m1 = SOME ch /\
     LENGTH rnd = 32 /\ ~(rnd = tls_hello_retry_request_random) /\
     tls_ch_sid ch = sid /\ LENGTH sid <= 32 /\
     tls_suite_legal cfg ch c /\ tls_group_legal cfg ch g /\
     1 <= LENGTH kx /\ LENGTH kx <= 256 /\
     kx = tls_p_pub P (tls_group_nid g) k /\
     tls_opt_all
      (\ks. EX (\(h,cx). h = g /\
                         ss' = tls_p_dh P (tls_group_nid g) k
                                (tls_p_pt P (tls_group_nid g) cx)) ks)
      (tls_ch_shares ch)
     ==> tls_inv_abs P cfg
           (TlsGhost ss' [EvMsg T m1]
             [EvMsg F (tls_handshake (tls_msg_server_hello,
                         tls_server_hello (s2n_hssh_sh_sh rnd sid c g kx)))]
             ri ro R rest S inp)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `kx:byte list` with Failure _ -> false)) THEN
  SUBGOAL_THEN `tls_srv_ok P cfg ss' [m1] F
        (tls_handshake (tls_msg_server_hello,
                        tls_server_hello (s2n_hssh_sh_sh rnd sid c g
                          (tls_p_pub P (tls_group_nid g) k))))`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_SH_SRV_OK THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HSSH_SH_OK THEN EXISTS_TAC `ch:tls_client_hello` THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`rnd:byte list`; `sid:byte list`; `c:int16`; `g:int16`;
                `tls_p_pub P (tls_group_nid g) k`] S2N_HSSH_SH_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_inv_abs P cfg (TlsGhost ss [EvMsg T m1] [] ri ro R rest S
    inp)` THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              APPEND_NIL; NOT_CONS_NIL] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `ss':byte list`; `m1:byte list`; `ch:tls_client_hello`;
                `ri:tls_rec list`; `ro:tls_rec list`; `R:byte list`;
                `rest:byte list`; `S:byte list`; `st:tls_server_state`;
                `tls_handshake (tls_msg_server_hello,
                   tls_server_hello (s2n_hssh_sh_sh rnd sid c g
                     (tls_p_pub P (tls_group_nid g) k)))`;
                `s2n_hssh_sh_sh rnd sid c g (tls_p_pub P (tls_group_nid g) k)`]
               S2N_HSSH_VIEW_SH) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM] THEN MESON_TAC[]);;

(* the parts of the invariant that do not read the shared secret before the  *)
(* ServerHello is in the trace                                               *)
let S2N_HSSH_NFIN_CH = prove
 (`!(m1:byte list). ~(m1 = []) /\ HD m1 = tls_msg_client_hello
                    ==> tls_nfin [m1] = 0`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_nfin; FILTER] THEN
  SUBGOAL_THEN `~(HD (m1:byte list) = tls_msg_finished)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tls_msg_client_hello; tls_msg_finished] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LENGTH]);;

let S2N_HSSH_SECRETS_SS = prove
 (`!(P:tls_prims) (conn:int64) (ss:byte list) (ss':byte list)
    (ms:(byte list)list) (s:armstate).
     ~tls_sent_sh ms /\ tls_nfin ms = 0
     ==> (s2n_int_secrets P conn ss ms s <=> s2n_int_secrets P conn ss' ms s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_int_secrets; s2n_rel_secrets; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[]);;

let S2N_HSSH_REL_REC_SS = prove
 (`!(P:tls_prims) (conn:int64) (tr:tls_ev list) (ri:tls_rec list)
    (ro:tls_rec list) (ss:byte list) (ss':byte list) (s:armstate).
     ~tls_sent_sh (tls_ev_msgs tr) /\ tls_nfin (tls_ev_msgs tr) = 0
     ==> (s2n_rel_rec P conn tr ri ro ss s <=>
          s2n_rel_rec P conn tr ri ro ss' s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_rel_rec; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[]);;

let S2N_HSSH_AEAD_SS = prove
 (`!(P:tls_prims) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (conn:int64) (ms:(byte list)list) (ss:byte list) (ss':byte list)
    (s:armstate).
     ~tls_sent_sh ms /\ tls_nfin ms = 0
     ==> (s2n_int_aead P ka kl aeadv blkv cipv conn ms ss s <=>
          s2n_int_aead P ka kl aeadv blkv cipv conn ms ss' s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_int_aead; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[]);;

(* the parts of the invariant are monotone in the live blocks *)
let S2N_HSSH_STUFFER_MONO = prove
 (`!(st:int64) (live:H->(int64#num)list) (h:H) (h':H) (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\ s2n_int_stuffer st live h s
     ==> s2n_int_stuffer st live h' s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_stuffer; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_HSSH_BUFS_MONO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h':H) (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_hsl_int_bufs_nohio conn live h s
     ==> s2n_hsl_int_bufs_nohio conn live h' s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hsl_int_bufs_nohio; ALL] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_HSSH_STUFFER_MONO THEN
  EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_CH_MONO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h':H) ms (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\ s2n_int_ch conn live h ms s
     ==> s2n_int_ch conn live h' ms s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_ch; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun th -> if is_imp(concl th) && not(is_neg(lhand(concl th)))
                          then ACCEPT_TAC th else NO_TAC);
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && is_neg(lhand(concl th)))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

let S2N_HSSH_HEAP_MONO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h':H) (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\ s2n_srv_heap conn live h s
     ==> s2n_srv_heap conn live h' s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_heap; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* the heap conjunct of the invariant is monotone in the live blocks *)
let S2N_HSSH_ALL_MONO = prove
 (`!(P:A->bool) (Q:A->bool) (l:A list).
     (!x. P x ==> Q x) ==> ALL P l ==> ALL Q l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ALL_IMP THEN EXISTS_TAC `P:A->bool` THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HSSH_EX_MEM_MONO = prove
 (`!(P:A->bool) (l:A list) (l':A list).
     (!b. MEM b l ==> MEM b l') /\ EX P l ==> EX P l'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x:A` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `x:A` THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HSSH_INT_BLOBS_MONO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h':H) (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\ s2n_int_blobs conn live h s
     ==> s2n_int_blobs conn live h' s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_blobs] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    has_const_named "ALL" (concl th) &&
    can (find_term (fun t ->
      t = `(live:H->(int64#num)list) (h:H)`)) (concl th))) THEN
  MATCH_MP_TAC S2N_HSSH_ALL_MONO THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun a0 ->
    if is_imp(concl a0) && not(is_forall(concl a0)) &&
       has_const_named "bit" (lhand(concl a0)) &&
       can (find_term (fun t -> t = `x:num`)) (concl a0) then
      FIRST_ASSUM(fun a7 ->
        if is_forall(concl a7) && has_const_named "MEM" (concl a7) &&
           not(has_const_named "ALL" (concl a7)) then MESON_TAC[a0; a7]
        else NO_TAC)
    else NO_TAC));;

let S2N_HSSH_INT_HEAP_MONO = prove
 (`!(pc:num) (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H)
    (h':H) (ms:(byte list)list) (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_int_heap pc cfg conn live h ms s
     ==> s2n_int_heap pc cfg conn live h' ms s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_heap; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `s2n_int_blobs conn (live:H->(int64#num)list) (h':H) s`
    ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_INT_BLOBS_MONO THEN EXISTS_TAC `h:H` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      has_const_named "ALL" (concl th) &&
      can (find_term (fun t ->
        t = `(live:H->(int64#num)list) (h:H)`)) (concl th) &&
      can (find_term (fun t -> try fst(dest_const(rator t)) = "s2n_owned"
                               with Failure _ -> false)) (concl th) &&
      not(can (find_term (fun t ->
        try fst(dest_const(rator t)) = "s2n_fp_foreign"
        with Failure _ -> false)) (concl th)) &&
      not(can (find_term (fun t ->
        try fst(dest_const(rator t)) = "s2n_default_certs"
        with Failure _ -> false)) (concl th)))) THEN
    MATCH_MP_TAC S2N_HSSH_ALL_MONO THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      has_const_named "ALL" (concl th) &&
      can (find_term (fun t ->
        t = `(live:H->(int64#num)list) (h:H)`)) (concl th) &&
      can (find_term (fun t ->
        try fst(dest_const(rator t)) = "s2n_default_certs"
        with Failure _ -> false)) (concl th))) THEN
    MATCH_MP_TAC S2N_HSSH_ALL_MONO THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      has_const_named "ALL" (concl th) &&
      can (find_term (fun t ->
        try fst(dest_const(rator t)) = "s2n_fp_foreign"
        with Failure _ -> false)) (concl th))) THEN
    MATCH_MP_TAC S2N_HSSH_ALL_MONO THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    X_GEN_TAC `r:int64#num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HSSH_EX_MEM_MONO THEN
    EXISTS_TAC `(live:H->(int64#num)list) (h:H)` THEN
    ASM_REWRITE_TAC[]]);;

(* the output buffer: monotone in the live blocks, and it depends on the     *)
(* ghost only through the bytes sent                                         *)
let S2N_HSSH_INT_OUT_MONO = prove
 (`!(pc:num) (conn:int64) (live:H->(int64#num)list) (h:H) (h':H)
    (g:tls_ghost) (g':tls_ghost) (s:armstate).
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     tls_g_S g' = tls_g_S g /\ s2n_int_out pc conn live h g s
     ==> s2n_int_out pc conn live h' g' s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_out; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_HSSH_DEC_TYPED_SH = prove
 (`!sh. tls_server_hello_wf sh /\
        tls_handshake_wf (tls_msg_server_hello, tls_server_hello sh)
        ==> tls_dec_typed tls_msg_server_hello tls_get_server_hello
              (tls_handshake (tls_msg_server_hello, tls_server_hello sh)) =
            SOME sh`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tls_decode tls_get_handshake
      (tls_handshake (tls_msg_server_hello, tls_server_hello sh)) =
    SOME (tls_msg_server_hello, tls_server_hello sh)` ASSUME_TAC THENL
   [REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `tls_decode tls_get_server_hello (tls_server_hello sh) = SOME sh`
   ASSUME_TAC THENL
   [REWRITE_TAC[TLS_DECODE_SERVER_HELLO] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tls_dec_typed; tls_dec_typed_aux]);;

let S2N_HSSH_NOT_HRR_MSG = prove
 (`!(msg:byte list) sh.
     tls_dec_typed tls_msg_server_hello tls_get_server_hello msg = SOME sh /\
     ~tls_sh_is_hrr sh
     ==> ~tls_hello_retry_request msg`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `tls_hello_retry_request (msg:byte list)` THEN
  REWRITE_TAC[tls_hello_retry_request] THEN
  DISCH_THEN(X_CHOOSE_THEN `sh':tls_server_hello` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `msg:byte list` with Failure _ -> false)) THEN
  MP_TAC(SPEC `sh':tls_server_hello` S2N_HSSH_DEC_TYPED_SH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(fun th2 ->
    if has_const_named "tls_dec_typed" (concl th2) then
      MP_TAC(REWRITE_RULE[th] th2) else NO_TAC)) THEN
  REWRITE_TAC[option_INJ] THEN DISCH_THEN SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_neg(concl th) && has_const_named "tls_sh_is_hrr" (concl th))) THEN
  REWRITE_TAC[tls_sh_is_hrr] THEN ASM_REWRITE_TAC[]);;

let S2N_HSSH_ABSORBED_SH = prove
 (`!H (m1:byte list) (msg:byte list).
     ~(msg = []) /\ ~tls_hello_retry_request msg
     ==> s2n_absorbed H [m1] [EvMsg F msg] = tls_transcript H [m1]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `tls_transcript H [m1:byte list; msg] = APPEND m1 msg`
   ASSUME_TAC THENL
   [REWRITE_TAC[tls_transcript; LENGTH; num_CONV `1`; EL; HD; TL; ITLIST;
                APPEND_NIL] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_absorbed; s2n_fl_msg; LET_DEF; LET_END_DEF; OR_CLAUSES;
              NOT_CLAUSES; COND_CLAUSES; APPEND] THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; ADD_SUB; S2N_HSSH_TRANSCRIPT_1] THEN
  SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_LENGTH]);;

let S2N_HSSH_OUT_SH = prove
 (`!P ss ss' tr ri ro R rest S inp (msg:byte list).
     ro = []
     ==> tls_g_out P (TlsGhost ss' tr [EvMsg F msg] ri ro R rest S inp) =
         tls_g_out P (TlsGhost ss tr [] ri ro R rest S inp)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_g_out; tls_g_wire; tls_g_tr; tls_g_fl; tls_g_ss;
                  tls_g_ro; tls_g_S; tls_srv_wire; tls_wire_out]);;

let S2N_HSSH_MISC_SH = prove
 (`!conn ss ss' tr ri ro R rest S inp (msg:byte list) s.
     ~(tls_ev_msgs tr = [])
     ==> (s2n_hssh_misc_nl conn
            (TlsGhost ss' tr [EvMsg F msg] ri ro R rest S inp) s <=>
          s2n_hssh_misc_nl conn (TlsGhost ss tr [] ri ro R rest S inp) s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_hssh_misc_nl; s2n_int_noprot; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp;
              APPEND_NIL; TLS_EV_MSGS_APPEND_MSG; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL]);;

let S2N_HSSH_ABS_EQ = prove
 (`!H (m1:byte list) (msg:byte list).
     ~(msg = []) /\ ~tls_hello_retry_request msg
     ==> s2n_absorbed H [m1] [EvMsg F msg] = s2n_absorbed H [m1] []`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[S2N_HSSH_ABSORBED_SH; S2N_ABSORBED_NIL]);;

let S2N_HSSH_HASHES_SH = prove
 (`!pc mds mdr ka kl P (conn:int64) (m1:byte list) (msg:byte list)
    (s:armstate).
     s2n_int_hashes pc mds mdr ka kl P conn [m1] [] s /\
     ~(msg = []) /\ ~tls_hello_retry_request msg
     ==> s2n_int_hashes pc mds mdr ka kl P conn [m1] [EvMsg F msg] s`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `s2n_int_hashes pc mds mdr ka kl P conn [m1:byte list] [] s` THEN
  SUBGOAL_THEN `!H:byte list->byte list.
                  s2n_absorbed H [m1] [EvMsg F msg] = s2n_absorbed H [m1] []`
   ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC S2N_HSSH_ABS_EQ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_int_hashes; LET_DEF; LET_END_DEF; s2n_rel_hash_fl] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_fl_msg; S2N_ABSORBED_NIL; tls_ev_msgs; APPEND; APPEND_NIL;
              NOT_CONS_NIL] THEN
  DISCH_THEN ACCEPT_TAC);;

(* what a ClientHello handler finds in the connection (s2n_int_fresh) with *)
(* the ServerHello in the trace after the first ClientHello                *)
let S2N_HSSH_FRESH_SH = prove
 (`!(conn:int64) (m1:byte list) (msg:byte list) sh (s:armstate).
     ~(m1 = []) /\ HD m1 = tls_msg_client_hello /\
     ~(msg = []) /\ ~(HD msg = tls_msg_client_hello) /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello msg = SOME sh /\
     ~tls_sh_is_hrr sh /\
     s2n_int_fresh conn [m1] s
     ==> s2n_int_fresh conn [m1;msg] s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`[m1:byte list]`; `msg:byte list`] S2N_HSSH_FILTER_HRR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[APPEND] THEN DISCH_TAC THEN
  SUBGOAL_THEN `tls_ms_ch [m1:byte list; msg] = tls_ms_ch [m1]`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`[m1:byte list]`; `msg:byte list`] S2N_HSSH_MS_CH_HRR) THEN
    ASM_REWRITE_TAC[APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `tls_sent_sh [m1:byte list; msg]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_SENT_SH_NEW THEN EXISTS_TAC `sh:tls_server_hello`
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~tls_sent_sh [m1:byte list]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_SENT_SH_NO_SH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~tls_has_hrr [m1:byte list; msg]` ASSUME_TAC THENL
   [REWRITE_TAC[tls_has_hrr; LENGTH; EL; HD; TL; ARITH] THEN
    MP_TAC(SPECL [`msg:byte list`; `sh:tls_server_hello`]
                 S2N_HSSH_NOT_HRR_MSG) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV num_CONV) THEN REWRITE_TAC[EL; HD; TL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~tls_has_hrr [m1:byte list]` ASSUME_TAC THENL
   [REWRITE_TAC[tls_has_hrr; LENGTH; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `~tls_sent_sh ([]:(byte list)list)` ASSUME_TAC THENL
   [ACCEPT_TAC S2N_HSSH_SENT_SH_NIL; ALL_TAC] THEN
  UNDISCH_TAC `s2n_int_fresh conn [m1:byte list] s` THEN
  REWRITE_TAC[s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FILTER; NOT_CONS_NIL; BUTLAST] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

let S2N_HSSH_CORE_NK_SH = prove
 (`!(pc:num) (ka:int64) (kl:num) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (P:tls_prims) (cfg:tls_cfg) (conn:int64)
    (live:H->(int64#num)list) (h:H) (h':H) ss ss' m1 ri ro R rest S inp
    (msg:byte list) sh (s:armstate).
     s2n_hssh_core_nk pc ka kl blkv aeadv cipv P cfg conn live h
       (TlsGhost ss [EvMsg T m1] [] ri ro R rest S inp) s /\
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     ro = [] /\ ~(m1 = []) /\ HD m1 = tls_msg_client_hello /\
     ~(msg = []) /\ ~(HD msg = tls_msg_client_hello) /\
     ~(HD msg = tls_msg_certificate) /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello msg = SOME sh /\
     ~tls_sh_is_hrr sh /\
     tls_sh_suite sh = s2n_conn_suite conn s
     ==> s2n_hssh_core_nk pc ka kl blkv aeadv cipv P cfg conn live h'
           (TlsGhost ss' [EvMsg T m1] [EvMsg F msg] ri ro R rest S inp) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `ro:tls_rec list` with Failure _ -> false)) THEN
  SUBGOAL_THEN `~tls_sent_sh [m1:byte list]` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_SENT_SH_NO_SH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `tls_nfin [m1:byte list] = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_NFIN_CH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    has_const_named "s2n_hssh_core_nk" (concl th))) THEN
  REWRITE_TAC[s2n_hssh_core_nk; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ri;
              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp; APPEND_NIL;
              TLS_EV_MSGS_APPEND_MSG; tls_ev_msgs; APPEND] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `tls_g_out P (TlsGhost ss' [EvMsg T m1] [EvMsg F msg] ri [] R
                  rest S inp) =
                tls_g_out P (TlsGhost ss [EvMsg T m1] [] ri [] R rest S inp)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_OUT_SH THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_rel_rec (P:tls_prims) (conn:int64) [EvMsg T m1] ri []
                  (ss':byte list) (s:armstate) <=>
                s2n_rel_rec P conn [EvMsg T m1] ri [] ss s` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_REL_REC_SS THEN
    ASM_REWRITE_TAC[tls_ev_msgs]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_sid (conn:int64) [m1;msg] (s:armstate) <=>
                s2n_int_sid conn [m1] s`
   ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `[m1:byte list]`; `msg:byte list`;
                  `s:armstate`] S2N_HSSH_SID_HRR) THEN
    ASM_REWRITE_TAC[APPEND; NOT_CONS_NIL]; ALL_TAC] THEN
  SUBGOAL_THEN `~tls_has_hrr [m1:byte list; msg]` ASSUME_TAC THENL
   [REWRITE_TAC[tls_has_hrr; LENGTH; EL; HD; TL; ARITH] THEN
    MP_TAC(SPECL [`msg:byte list`; `sh:tls_server_hello`]
                 S2N_HSSH_NOT_HRR_MSG) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV num_CONV) THEN REWRITE_TAC[EL; HD; TL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~tls_has_hrr [m1:byte list]` ASSUME_TAC THENL
   [REWRITE_TAC[tls_has_hrr; LENGTH; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `tls_has_hrr [m1:byte list; msg] <=> tls_has_hrr [m1]`
   ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_ch (conn:int64) (live:H->(int64#num)list) (h':H)
                  [m1;msg] (s:armstate) <=>
                s2n_int_ch conn live h' [m1] s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h':H`;
                  `[m1:byte list]`; `msg:byte list`; `s:armstate`]
                 S2N_HSSH_CH_HRR) THEN
    ASM_REWRITE_TAC[APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_hssh_misc_nl (conn:int64) (TlsGhost ss' [EvMsg T m1]
                  [EvMsg F msg] ri [] R rest S inp) (s:armstate) <=>
                s2n_hssh_misc_nl conn (TlsGhost ss [EvMsg T m1] [] ri [] R
                  rest S inp) s` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_MISC_SH THEN REWRITE_TAC[tls_ev_msgs; NOT_CONS_NIL];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_secrets (P:tls_prims) (conn:int64) (ss':byte list)
                  [m1] (s:armstate) <=>
                s2n_int_secrets P conn ss [m1] s` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_SECRETS_SS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_aead (P:tls_prims) (ka:int64) (kl:num)
                  (aeadv:num->int64->(num#byte list)option)
                  (blkv:num->int64->num option) (cipv:num->int64->C option)
                  (conn:int64) [m1] (ss':byte list) (s:armstate) <=>
                s2n_int_aead P ka kl aeadv blkv cipv conn [m1] ss s`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_AEAD_SS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_fresh (conn:int64) [m1;msg] (s:armstate)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_FRESH_SH THEN EXISTS_TAC `sh:tls_server_hello` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_choice (cfg:tls_cfg) (conn:int64) [m1;msg]
                  (s:armstate)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`cfg:tls_cfg`; `conn:int64`; `[m1:byte list]`;
                  `msg:byte list`; `sh:tls_server_hello`; `s:armstate`]
                 S2N_HSSH_CHOICE_HRR) THEN
    ASM_REWRITE_TAC[APPEND; NOT_CONS_NIL]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_hsl_int_bufs_nohio (conn:int64)
                  (live:H->(int64#num)list) (h':H) (s:armstate)` ASSUME_TAC
   THENL
   [MATCH_MP_TAC S2N_HSSH_BUFS_MONO THEN EXISTS_TAC `h:H` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_ch (conn:int64) (live:H->(int64#num)list) (h':H)
                  [m1] (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_CH_MONO THEN EXISTS_TAC `h:H` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_heap pc cfg conn (live:H->(int64#num)list) (h:H)
                  [m1;msg] s <=>
                s2n_int_heap pc cfg conn live h [m1] s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `cfg:tls_cfg`; `conn:int64`;
                  `live:H->(int64#num)list`; `h:H`; `[m1:byte list]`;
                  `msg:byte list`; `s:armstate`] S2N_INT_HEAP_APPEND) THEN
    ASM_REWRITE_TAC[APPEND; NOT_CONS_NIL]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_heap pc cfg conn (live:H->(int64#num)list) (h':H)
                  [m1;msg] s` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_INT_HEAP_MONO THEN EXISTS_TAC `h:H` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_scheme pc conn [m1;msg] s <=>
                s2n_int_scheme pc conn [m1] s` ASSUME_TAC THENL
   [MP_TAC(SPECL [`pc:num`; `conn:int64`; `[m1:byte list]`; `msg:byte list`;
                  `s:armstate`] S2N_HSSH_SCHEME_APPEND) THEN
    ASM_REWRITE_TAC[APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_int_out pc conn (live:H->(int64#num)list) (h':H)
                  (TlsGhost ss' [EvMsg T m1] [EvMsg F msg] ri [] R rest S inp)
                  s` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_INT_OUT_MONO THEN EXISTS_TAC `h:H` THEN
    EXISTS_TAC `TlsGhost ss [EvMsg T m1] [] ri [] R rest S inp` THEN
    ASM_REWRITE_TAC[tls_g_S]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HSSH_KEX_SH = prove
 (`!(P:tls_prims) (ka:int64) (kl:num)
    (kv:num->int64->kex_obj option) (conn:int64) (ms:(byte list)list)
    (msg:byte list) sh g k ch ks (own:int64) (peer:int64) (m:num)
    (s:armstate).
     read (memory :> bytes64 (word_add conn (word
       (s2n_connection__kex_params__server_ecc_evp_params +
        s2n_ecc_evp_params__evp_pkey)))) s = own /\
     read (memory :> bytes64 (word_add conn (word
       (s2n_connection__kex_params__client_ecc_evp_params +
        s2n_ecc_evp_params__evp_pkey)))) s = peer /\
     read (memory :> bytes(ka,kl)) s = m /\
     ~(own = word 0) /\ ~(peer = word 0) /\
     kv m own = SOME(Kex_pkey(Evp_pkey_pair (tls_group_nid g) k)) /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello msg = SOME sh /\
     ~tls_sh_is_hrr sh /\
     tls_sh_ext_decode tls_get_key_share_server sh tls_ext_key_share =
     SOME (g,tls_p_pub P (tls_group_nid g) k) /\
     tls_ms_ch ms = SOME ch /\ tls_ch_shares ch = SOME ks /\
     EX (\(h,cx). h = g /\
                  kv m peer =
                  SOME(Kex_pkey(Evp_pkey_public (tls_group_nid h)
                         (tls_p_pt P (tls_group_nid h) cx)))) ks
     ==> s2n_int_kex P ka kl kv conn ms [EvMsg F msg]
           (tls_p_dh P (tls_group_nid g) k (s2n_kex_pub (kv m peer))) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> has_const_named "EX" (concl th)))
    THEN
  REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int16#(byte list)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `x:int16#(byte list)` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int16` (X_CHOOSE_THEN `cx:byte list`
    ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `x:int16#(byte list)` with Failure _ -> false)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV GEN_BETA_CONV)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    check (fun th -> is_conj(concl th) &&
           (try lhs(lhand(concl th)) = `h:int16` with Failure _ -> false)))
             THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `h:int16` with Failure _ -> false)) THEN
  REWRITE_TAC[s2n_int_kex; LET_DEF; LET_END_DEF; s2n_fl_msg] THEN
  ASM_REWRITE_TAC[NOT_CLAUSES; COND_CLAUSES; OR_CLAUSES; tls_opt_all;
                  s2n_kex_priv; s2n_kex_pub] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_REWRITE_TAC[s2n_kex_priv; s2n_kex_pub] THEN
  REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(g:int16,cx:byte list)` THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[]);;

let S2N_HSSH_REST_NK_SH = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (P:tls_prims) (cfg:tls_cfg) (conn:int64) (recvf:int64) (sendf:int64)
    (rctx:int64) (sctx:int64) (io:int64) (iol:num)
    (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (h':H) ss ss' m1 ri ro R rest S inp
    (msg:byte list) sh (s:armstate).
     s2n_hssh_rest_nk pc imp hs12 sm12 pkv ka kl blkv aeadv cipv P cfg conn
       recvf sendf rctx sctx io iol inpf outpf live h
       (TlsGhost ss [EvMsg T m1] [] ri ro R rest S inp) s /\
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     ro = [] /\ ~(m1 = []) /\ HD m1 = tls_msg_client_hello /\
     ~(msg = []) /\ ~(HD msg = tls_msg_client_hello) /\
     ~(HD msg = tls_msg_certificate) /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello msg = SOME sh /\
     ~tls_sh_is_hrr sh /\
     tls_sh_suite sh = s2n_conn_suite conn s
     ==> s2n_hssh_rest_nk pc imp hs12 sm12 pkv ka kl blkv aeadv cipv P cfg
           conn recvf sendf rctx sctx io iol inpf outpf live h'
           (TlsGhost ss' [EvMsg T m1] [EvMsg F msg] ri ro R rest S inp) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `ro:tls_rec list` with Failure _ -> false)) THEN
  SUBGOAL_THEN `s2n_hssh_core_nk (pc:num) (ka:int64) (kl:num)
                  (blkv:num->int64->num option)
                  (aeadv:num->int64->(num#byte list)option)
                  (cipv:num->int64->C option) (P:tls_prims) (cfg:tls_cfg)
                  (conn:int64) (live:H->(int64#num)list) (h':H)
                  (TlsGhost ss' [EvMsg T m1] [EvMsg F msg] ri [] R rest S inp)
                  (s:armstate)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HSSH_CORE_NK_SH THEN
    MAP_EVERY EXISTS_TAC [`h:H`; `ss:byte list`; `sh:tls_server_hello`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      has_const_named "s2n_hssh_rest_nk" (concl th))) THEN
    REWRITE_TAC[s2n_hssh_rest_nk; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ri;
                tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    has_const_named "s2n_hssh_rest_nk" (concl th))) THEN
  REWRITE_TAC[s2n_hssh_rest_nk; tls_g_tr; tls_g_fl; tls_g_ss; tls_g_ri;
              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_HSSH_HEAP_MONO THEN EXISTS_TAC `h:H` THEN
  ASM_REWRITE_TAC[]);;

(* the live blocks stay live: the carved blocks and the others *)
let S2N_HSSH_PAIRWISE_FST = prove
 (`(\(p:int64,m:num) (q:int64,n:num). ~(p = q)) =
   (\x y. ~(FST x = FST y))`,
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN REWRITE_TAC[FST]);;

let S2N_HSSH_PAIRWISE_NE = prove
 (`!(l:(int64#num)list) (x:int64#num) (y:int64#num).
     PAIRWISE (\(p,m) (q,n). ~(p = q)) l /\ MEM x l /\ MEM y l /\
     FST x = FST y
     ==> x = y`,
  REWRITE_TAC[S2N_HSSH_PAIRWISE_FST] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE; GSYM ALL_MEM] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

let S2N_HSSH_LIVE_SUPER = prove
 (`!(live:H->(int64#num)list) (h:H) (h':H) (bl:(int64#num)list).
     PAIRWISE (\(p,m) (q,n). ~(p = q)) (live h) /\
     ALL (\x. MEM x (live h)) bl /\ ALL (\x. MEM x (live h')) bl /\
     (!b. MEM b (s2n_hsee_carves_live live bl h)
          ==> MEM b (s2n_hsee_carves_live live bl h'))
     ==> !b. MEM b (live h) ==> MEM b (live h')`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `MEM (FST(b:int64#num)) (MAP FST (bl:(int64#num)list))` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      has_const_named "MAP" (concl th))) THEN
    REWRITE_TAC[MEM_MAP] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:int64#num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `b:int64#num = x` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC S2N_HSSH_PAIRWISE_NE THEN EXISTS_TAC
       `(live:H->(int64#num)list) (h:H)` THEN
      ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[ALL_MEM];
      ASM_MESON_TAC[ALL_MEM]];
    FIRST_X_ASSUM(MP_TAC o SPEC `b:int64#num` o check (fun th ->
      is_forall(concl th))) THEN
    REWRITE_TAC[S2N_HSEE_CARVES_LIVE] THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]]);;

(* the key share of the ServerHello of the image decodes *)
let S2N_HSSH_SH_KS_DEC = prove
 (`!rnd sid c (g:int16) (kx:byte list).
     1 <= LENGTH kx /\ LENGTH kx <= 256
     ==> tls_sh_ext_decode tls_get_key_share_server
           (s2n_hssh_sh_sh rnd sid c g kx) tls_ext_key_share = SOME (g,kx)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`g:int16`; `kx:byte list`] S2N_HSSH_DEC_KSS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[tls_sh_ext_decode; s2n_hssh_sh_sh; tls_sh_exts; tls_find_ext;
              tls_ext_key_share] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[COND_CLAUSES; tls_opt_decode] THEN
  ASM_REWRITE_TAC[]);;

(* the shared secret witnessed by the share of the client *)
let S2N_HSSH_SHARES_DH = prove
 (`!(P:tls_prims) (kv:num->int64->kex_obj option) (m:num) (cpkey:int64)
    (ks:(int16#(byte list))list) (k:num) (g:int16).
     EX (\(h,cx). h = g /\
                  kv m cpkey =
                  SOME(Kex_pkey(Evp_pkey_public (tls_group_nid h)
                         (tls_p_pt P (tls_group_nid h) cx)))) ks
     ==> tls_opt_all
          (\ks. EX (\(h,cx). h = g /\
                    tls_p_dh P (tls_group_nid g) k (s2n_kex_pub (kv m cpkey)) =
                    tls_p_dh P (tls_group_nid g) k
                     (tls_p_pt P (tls_group_nid g) cx)) ks)
          (SOME ks)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_opt_all] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> has_const_named "EX" (concl th)))
    THEN
  REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int16#(byte list)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `x:int16#(byte list)` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int16` (X_CHOOSE_THEN `cx:byte list`
    ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `x:int16#(byte list)` with Failure _ -> false)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV GEN_BETA_CONV)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    check (fun th -> is_conj(concl th) &&
           (try lhs(lhand(concl th)) = `h:int16` with Failure _ -> false)))
             THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `h:int16` with Failure _ -> false)) THEN
  REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `(g:int16,cx:byte list)` THEN
  ASM_REWRITE_TAC[s2n_kex_pub] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[]);;

let S2N_HSSH_SH_EXTS_LEN = prove
 (`!(g:int16) (kx:byte list).
     LENGTH (tls_extensions [word 43,tls_u16 (word 772);
                             word 51,tls_key_share_server (g,kx)]) =
     16 + LENGTH kx`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_extensions; ITLIST; APPEND_NIL; LENGTH_APPEND;
              LENGTH_TLS_U16; LENGTH_TLS_VECTOR; LENGTH; tls_list; MAP;
              tls_extension; tls_key_share_server; tls_key_share_entry] THEN
  ARITH_TAC);;

let S2N_HSSH_SHARES_NN = prove
 (`!(P:tls_prims) (kv:num->int64->kex_obj option) (m:num) (c:int64)
    (ks:(int16#(byte list))list) (g:int16).
     EX (\(h,cx). h = g /\
                  kv m c =
                  SOME(Kex_pkey(Evp_pkey_public (tls_group_nid h)
                         (tls_p_pt P (tls_group_nid h) cx)))) ks
     ==> ~(kv m c = NONE)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int16#(byte list)` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `x:int16#(byte list)` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int16` (X_CHOOSE_THEN `cx:byte list`
    ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `x:int16#(byte list)` with Failure _ -> false)) THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV GEN_BETA_CONV)) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    check (fun th -> is_conj(concl th) &&
           (try lhs(lhand(concl th)) = `h:int16` with Failure _ -> false)))
             THEN
  ASM_REWRITE_TAC[option_DISTINCT]);;

(* the stuffer handshake.io after the handler: its blob, its flags *)
let S2N_HSSH_INT_HIO_MONO = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) (h':H) (ms:(byte list)list)
    (s:armstate) (s':armstate).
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
        (word s2n_connection__handshake__io__alloced))) s) /\
      bit 1 (read (memory :> bytes8 (word_add conn
        (word s2n_connection__handshake__io__alloced))) s)
      ==> bit 0 (read (memory :> bytes8 (word_add conn
            (word s2n_connection__handshake__io__alloced))) s') /\
          bit 1 (read (memory :> bytes8 (word_add conn
            (word s2n_connection__handshake__io__alloced))) s')) /\
     (!b. MEM b (live h) ==> MEM b (live h')) /\
     s2n_int_hio conn live h ms s
     ==> s2n_int_hio conn live h' ms s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_hio; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    has_const_named "bit" (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;
