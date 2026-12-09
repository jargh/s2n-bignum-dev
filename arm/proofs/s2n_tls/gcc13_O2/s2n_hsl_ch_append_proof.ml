(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the statements of s2n_hsl_ch_append_spec.ml: the lemmas of the  *)
(* received messages for a ClientHello.                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_append_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The messages with a hello appended.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCA_ORELSE_NONE = prove
 (`!(x:A option). tls_orelse x NONE = x`,
  GEN_TAC THEN MP_TAC(ISPEC `x:A option` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_orelse]);;

let S2N_HCA_ORELSE_ASSOC = prove
 (`!(a:A option) b c. tls_orelse (tls_orelse a b) c =
                      tls_orelse a (tls_orelse b c)`,
  GEN_TAC THEN MP_TAC(ISPEC `a:A option` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_orelse]);;

let S2N_HCA_LAST_DEC_APPEND = prove
 (`!(f:byte list->A option) ms m.
     tls_last_dec f (APPEND ms [m]) = tls_orelse (f m) (tls_last_dec f ms)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN X_GEN_TAC `m:byte list` THEN
  REWRITE_TAC[APPEND; tls_last_dec; tls_orelse; S2N_HCA_ORELSE_NONE] THEN
  ASM_REWRITE_TAC[S2N_HCA_ORELSE_ASSOC]);;

let S2N_HCA_MSG_CH_TYPE = prove
 (`!m (ch:tls_client_hello). tls_msg_ch m = SOME ch
     ==> ?body. tls_decode tls_get_handshake m =
                SOME(tls_msg_client_hello,body)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_msg_ch] THEN
  MP_TAC(ISPEC `tls_decode tls_get_handshake m` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_msg_ch_aux; option_DISTINCT] THEN
  X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `body:byte list` SUBST_ALL_TAC)
    (ISPEC `a:byte#byte list` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[tls_msg_ch_aux] THEN COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT] THEN DISCH_TAC THEN
  EXISTS_TAC `body:byte list` THEN ASM_REWRITE_TAC[]);;

let S2N_HCA_MS_CH_APPEND = prove
 (`!ms m (ch:tls_client_hello).
     tls_msg_ch m = SOME ch ==> tls_ms_ch (APPEND ms [m]) = SOME ch`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_ms_ch; S2N_HCA_LAST_DEC_APPEND] THEN
  ASM_REWRITE_TAC[tls_orelse]);;

let S2N_HCA_MS_SH_APPEND = prove
 (`!ms m (ch:tls_client_hello).
     tls_msg_ch m = SOME ch ==> tls_ms_sh (APPEND ms [m]) = tls_ms_sh ms`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_ms_sh; S2N_HCA_LAST_DEC_APPEND] THEN
  SUBGOAL_THEN `tls_dec_typed tls_msg_server_hello tls_get_server_hello m =
                NONE` (fun th -> REWRITE_TAC[th; tls_orelse]) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `body:byte list` o
    MATCH_MP S2N_HCA_MSG_CH_TYPE) THEN
  REWRITE_TAC[tls_dec_typed] THEN
  ASM_REWRITE_TAC[tls_dec_typed_aux; tls_msg_client_hello;
                  tls_msg_server_hello] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

(* a message that is not a HelloRetryRequest does not change whether there   *)
(* is one in the messages (TLS_HAS_HRR_APPEND for the messages that are not  *)
(* server hellos: the hello is one of them)                                  *)

let S2N_HCA_HAS_HRR_APPEND = prove
 (`!ms m. ~(m = []) /\ ~(HD m = tls_msg_server_hello)
          ==> (tls_has_hrr (APPEND ms [m]) <=> tls_has_hrr ms)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_has_hrr; LENGTH_APPEND; LENGTH; ADD_CLAUSES;
              ARITH_RULE `SUC 0 = 1`] THEN
  ASM_CASES_TAC `LENGTH(ms:(byte list)list) = 0` THENL
   [ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  ASM_CASES_TAC `LENGTH(ms:(byte list)list) = 1` THENL
   [ASM_REWRITE_TAC[ARITH] THEN
    SUBGOAL_THEN `EL 1 (APPEND ms [m]) = (m:byte list)`
      (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[EL_APPEND] THEN ASM_REWRITE_TAC[ARITH] THEN
      REWRITE_TAC[EL; HD];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP TLS_HRR_HD) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 < LENGTH(ms:(byte list)list)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[EL_APPEND] THEN
  SUBGOAL_THEN `2 <= LENGTH(ms:(byte list)list) + 1`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= LENGTH(ms:(byte list)list)` (fun th -> REWRITE_TAC[th])
  THEN ASM_ARITH_TAC);;

let S2N_HCA_MS_FACTS = prove
 (S2N_HCA_MS_FACTS_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `body:byte list` o
    MATCH_MP S2N_HCA_MSG_CH_TYPE) THEN
  SUBGOAL_THEN `~(m:byte list = []) /\ ~(HD m = tls_msg_server_hello)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP TLS_DEC_HD) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[tls_handshake; NOT_CONS_NIL; HD;
                                    tls_msg_client_hello;
                                    tls_msg_server_hello] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_HCA_MS_CH_APPEND; S2N_HCA_MS_SH_APPEND;
               S2N_HCA_HAS_HRR_APPEND; tls_ms_suite; tls_sent_sh]);;

(* ------------------------------------------------------------------------- *)
(* The event of the message and its legality.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HCA_DECODE_HELLO = prove
 (`!(body:byte list). LENGTH body < 2 EXP 24
     ==> tls_decode tls_get_handshake (tls_handshake (word 1:byte,body)) =
         SOME(word 1:byte,body)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `tls_handshake_wf (word 1:byte,body)` ASSUME_TAC THENL
   [REWRITE_TAC[tls_handshake_wf; tls_bounded] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE) THEN
  DISCH_THEN(MP_TAC o SPECL [`tls_handshake(word 1:byte,body:byte list)`;
                             `(word 1:byte,body:byte list)`]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCA_EV_HELLO = prove
 (S2N_HCA_EV_HELLO_STMT,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HCA_DECODE_HELLO) THEN
  ASM_REWRITE_TAC[tls_ev_event; tls_server_event_of;
                  tls_server_handshake_event; tls_msg_client_hello;
                  tls_opt_map]);;

let S2N_HCA_SRV_OK = prove
 (S2N_HCA_SRV_OK_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HCA_DECODE_HELLO) THEN
  ASM_REWRITE_TAC[tls_srv_ok; tls_opt_all] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[tls_msg_client_hello; tls_msg_finished] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  ASM_REWRITE_TAC[tls_opt_all]);;

(* ----------------------------------------------------------------------- *)
(* Plain records do not depend on the keys.                                *)
(* ----------------------------------------------------------------------- *)

let S2N_HCA_WIRE_OUT_PLAIN = prove
 (S2N_HCA_WIRE_OUT_PLAIN_STMT,
  REPEAT GEN_TAC THEN SPEC_TAC(`sn:num`,`sn:num`) THEN
  SPEC_TAC(`ro:tls_rec list`,`ro:tls_rec list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[tls_wire_out; ALL] THEN
  X_GEN_TAC `sn:num` THEN
  X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `x:byte list`
    (X_CHOOSE_THEN `p:bool` SUBST_ALL_TAC))
    (SPEC `h:tls_rec` TLS_REC_CASES) THEN
  REWRITE_TAC[tls_rec_prot; tls_wire_out] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sn:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_HCA_WIRE_IN_PLAIN = prove
 (S2N_HCA_WIRE_IN_PLAIN_STMT,
  REPEAT GEN_TAC THEN SPEC_TAC(`R0:byte list`,`R0:byte list`) THEN
  SPEC_TAC(`sn:num`,`sn:num`) THEN
  SPEC_TAC(`ri:tls_rec list`,`ri:tls_rec list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[tls_wire_in; ALL] THEN
  MAP_EVERY X_GEN_TAC [`sn:num`; `R0:byte list`] THEN
  X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `x:byte list`
    (X_CHOOSE_THEN `p:bool` SUBST_ALL_TAC))
    (SPEC `h:tls_rec` TLS_REC_CASES) THEN
  REWRITE_TAC[tls_rec_prot; tls_wire_in] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let S2N_HCA_RI_PLAIN = prove
 (`!(ri:tls_rec list). tls_ri_epochs F ri ==> ALL (\r. ~tls_rec_prot r) ri`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `x:byte list`
    (X_CHOOSE_THEN `p:bool` SUBST_ALL_TAC))
    (SPEC `h:tls_rec` TLS_REC_CASES) THEN
  REWRITE_TAC[tls_ri_epochs; tls_rec_prot] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCA_SRV_WIRE = prove
 (S2N_HCA_SRV_WIRE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_srv_wire; TLS_EV_MSGS_APPEND_MSG] THEN
  MATCH_MP_TAC S2N_HCA_WIRE_OUT_PLAIN THEN ASM_REWRITE_TAC[]);;

(* ----------------------------------------------------------------------- *)
(* The records of a trace of the shape of S2N_HCP_TR_SHAPE are plain: the  *)
(* messages that the server sends in it are the HelloRetryRequest only.    *)
(* ----------------------------------------------------------------------- *)

let S2N_HCA_MEM_MSGS = prove
 (`!(tr:tls_ev list) r m. MEM (EvMsg r m) tr ==> MEM m (tls_ev_msgs tr)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[tls_ev_msgs; MEM; injectivity "tls_ev";
              distinctness "tls_ev"] THEN
  ASM_MESON_TAC[]);;

let S2N_HCA_EVENT_F_HELLO = prove
 (`!(c:byte list). ~(c = []) /\ HD c = tls_msg_client_hello
     ==> tls_ev_event (EvMsg F c) = NONE`,
  GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_ev_event; tls_server_event_of] THEN
  MP_TAC(ISPEC `tls_decode tls_get_handshake c` (cases "option")) THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[tls_server_handshake_event; tls_opt_map];
    ALL_TAC] THEN
  X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `body:byte list` SUBST_ALL_TAC)
    (ISPEC `a:byte#byte list` PAIR_SURJECTIVE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_DEC_HD) THEN STRIP_TAC THEN
  SUBGOAL_THEN `t:byte = tls_msg_client_hello` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `HD (c:byte list) = tls_msg_client_hello` THEN
    ASM_REWRITE_TAC[tls_handshake; HD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[tls_server_handshake_event; tls_opt_map] THEN
  REWRITE_TAC[tls_msg_client_hello; tls_msg_server_hello;
              tls_msg_encrypted_extensions; tls_msg_certificate_request;
              tls_msg_certificate; tls_msg_certificate_verify;
              tls_msg_finished] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[tls_opt_map]);;
let S2N_HCA_SENT_SH = prove
 (`!(tr:tls_ev list) m.
     S2N_HCP_TR_SHAPE tr /\ S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\
     MEM (EvMsg F m) tr
     ==> ~(m = []) /\ HD m = tls_msg_server_hello`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP S2N_HCA_MEM_MSGS) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[S2N_HCP_MS_SHAPE] o
    check (fun th -> try fst(dest_const(fst(strip_comb(concl th)))) =
                         "S2N_HCP_MS_SHAPE" with _ -> false)) THEN
  DISCH_THEN(DISJ_CASES_THEN2
    (fun th -> UNDISCH_TAC `MEM m (tls_ev_msgs tr)` THEN
               REWRITE_TAC[th; MEM])
    (X_CHOOSE_THEN `c:byte list` (X_CHOOSE_THEN `h:byte list`
      STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "MEM" &&
        (hd(snd(strip_comb(concl th))) = `m:byte list`)
    with _ -> false)) THEN
  ASM_REWRITE_TAC[MEM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC) THENL
   [SUBGOAL_THEN `tls_ev_event (EvMsg F (c:byte list)) = NONE` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HCA_EVENT_F_HELLO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `MEM (NONE:tls_server_record_event option)
                      (tls_no_rccs (MAP tls_ev_event tr))` ASSUME_TAC THENL
     [REWRITE_TAC[tls_no_rccs; MEM_FILTER; MEM_MAP; option_DISTINCT] THEN
      EXISTS_TAC `EvMsg F (c:byte list)` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `S2N_HCP_TR_SHAPE (tr:tls_ev list)` THEN
    REWRITE_TAC[S2N_HCP_TR_SHAPE] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
      (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_const(fst(strip_comb(concl th)))) = "MEM" &&
          is_const(hd(snd(strip_comb(concl th))))
      with _ -> false)) THEN
    REWRITE_TAC[MEM; option_DISTINCT];
    ASM_MESON_TAC[TLS_HRR_HD]]);;

let S2N_HCA_PLAIN_ITEM = new_definition
 `S2N_HCA_PLAIN_ITEM (i:tls_item) <=> i = ItCcs \/ ?d. i = ItRun F d`;;

let S2N_HCA_FLUSH_PLAIN = prove
 (`!b d. (~b \/ d = [])
         ==> ALL S2N_HCA_PLAIN_ITEM (tls_flush b d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_flush] THEN
  ASM_CASES_TAC `d:byte list = []` THEN ASM_REWRITE_TAC[ALL] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[ALL; S2N_HCA_PLAIN_ITEM] THEN
  MESON_TAC[]);;

let S2N_HCA_ITEMS_PLAIN = prove
 (`!(tr:tls_ev list) b d.
     (!m. MEM (EvMsg F m) tr ==> ~(m = []) /\ HD m = tls_msg_server_hello) /\
     (~b \/ d = [])
     ==> ALL S2N_HCA_PLAIN_ITEM (tls_items b d tr)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_items; S2N_HCA_FLUSH_PLAIN] THEN
    MESON_TAC[S2N_HCA_FLUSH_PLAIN];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "IH") THEN
  MAP_EVERY X_GEN_TAC [`b:bool`; `d:byte list`] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[tls_items; MEM; injectivity "tls_ev";
              distinctness "tls_ev"] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SH") (LABEL_TAC "DIS")) THEN
  (SUBGOAL_THEN `!m. MEM (EvMsg F m) t
                     ==> ~(m = []) /\ HD m = tls_msg_server_hello`
     (LABEL_TAC "SHT") THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `ALL S2N_HCA_PLAIN_ITEM (tls_items b [] t)` ASSUME_TAC THENL
   [USE_THEN "IH" (fun ih -> MP_TAC(SPECL [`b:bool`; `[]:byte list`] ih)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ALL S2N_HCA_PLAIN_ITEM (tls_flush b d)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_HCA_FLUSH_PLAIN THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  TRY(COND_CASES_TAC THEN
      ASM_REWRITE_TAC[ALL_APPEND; ALL; S2N_HCA_PLAIN_ITEM] THEN NO_TAC) THEN
  ASM_CASES_TAC `a0:bool` THEN ASM_REWRITE_TAC[ALL_APPEND] THEN
  (SUBGOAL_THEN `tls_msg_prot a1 = F` ASSUME_TAC THENL
   [REWRITE_TAC[tls_msg_prot] THEN
    USE_THEN "SH" (MP_TAC o SPEC `a1:byte list`) THEN ASM_MESON_TAC[];
    ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [USE_THEN "IH" (fun ih -> MP_TAC(SPECL [`F`; `a1:byte list`] ih)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    (SUBGOAL_THEN `~b` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "IH" (fun ih ->
      MP_TAC(SPECL [`F`; `APPEND d (a1:byte list)`] ih)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]]);;

let S2N_HCA_RO_ITEMS = prove
 (`!(ro:tls_rec list) (its:tls_item list) part.
     ALL S2N_HCA_PLAIN_ITEM its /\ tls_ro_ok part its ro
     ==> ALL (\r. ~tls_rec_prot r) ro`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  MAP_EVERY X_GEN_TAC [`its:tls_item list`; `part:bool`] THEN
  X_CHOOSE_THEN `ty:byte` (X_CHOOSE_THEN `x:byte list`
    (X_CHOOSE_THEN `p:bool` SUBST_ALL_TAC))
    (SPEC `h:tls_rec` TLS_REC_CASES) THEN
  LIST_CASES_NAMED_TAC `its:tls_item list` `i:tls_item`
                       `its':tls_item list` THENL
   [REWRITE_TAC[tls_ro_ok]; ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `i:tls_item` (cases "tls_item")) THEN
  REWRITE_TAC[tls_ro_ok; tls_rec_prot; ALL; S2N_HCA_PLAIN_ITEM;
              injectivity "tls_item"; distinctness "tls_item"] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`its':tls_item list`; `part:bool`]) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN (SUBGOAL_THEN `~p` ASSUME_TAC THENL
                     [ASM_MESON_TAC[]; ALL_TAC]) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `tls_strip x a1` (cases "option")) THEN STRIP_TAC THENL
     [UNDISCH_TAC `tls_opt_all
        (\d'. tls_ro_ok part (if d' = [] then its' else CONS (ItRun a0 d')
                                                                  its') t)
        (tls_strip x a1)` THEN ASM_REWRITE_TAC[tls_opt_all];
      UNDISCH_TAC `tls_opt_all
        (\d'. tls_ro_ok part (if d' = [] then its' else CONS (ItRun a0 d')
                                                                  its') t)
        (tls_strip x a1)` THEN
      ASM_REWRITE_TAC[tls_opt_all] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`(if a:byte list = [] then its' else CONS (ItRun a0 a) its')`;
         `part:bool`]) THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
      ASM_REWRITE_TAC[ALL; S2N_HCA_PLAIN_ITEM; injectivity "tls_item";
                      distinctness "tls_item"] THEN MESON_TAC[]]]);;

let S2N_HCA_RO_PLAIN = prove
 (S2N_HCA_RO_PLAIN_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_HCA_RO_ITEMS THEN
  MAP_EVERY EXISTS_TAC [`tls_items T [] (tr:tls_ev list)`; `part:bool`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `T`; `[]:byte list`]
            S2N_HCA_ITEMS_PLAIN) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCA_SENT_SH THEN EXISTS_TAC `tr:tls_ev list` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN ACCEPT_TAC]);;
(* ----------------------------------------------------------------------- *)
(* The view of the trace with the received hello appended, and the         *)
(* abstract invariant of the ghost with the hello in flight.               *)
(* ----------------------------------------------------------------------- *)

let S2N_HCA_VIEW_GEN = prove
 (`!P cfg (ss:byte list) (tr:tls_ev list) (ri:tls_rec list) (ro:tls_rec list)
     (R:byte list) (rest:byte list) (S:byte list) (st:tls_server_state)
     (m:byte list) (r:tls_server_record_event).
     tls_srv_view P cfg ss tr ri ro R rest S m st F /\
     tls_srv_next_event tr r /\ tls_ev_event (EvMsg T m) = SOME r /\
     S2N_HCP_TR_SHAPE tr /\ S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\
     ~tls_sent_sh (tls_ev_msgs tr) /\
     tls_srv_ok P cfg ss (tls_ev_msgs tr) T m /\
     ~tls_sent_sh (APPEND (tls_ev_msgs tr) [m])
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
  (SUBGOAL_THEN `ALL (\r. ~tls_rec_prot r) ri` ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_HCA_RI_PLAIN THEN
     UNDISCH_TAC `tls_ri_epochs (tls_sent_sh (tls_ev_msgs tr)) ri` THEN
     ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `ALL (\r. ~tls_rec_prot r) ro` ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_HCA_RO_PLAIN THEN EXISTS_TAC `tr:tls_ev list` THEN
     EXISTS_TAC `F` THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tls_srv_wire P (APPEND tr [EvMsg T m]) ss ro =
                 tls_srv_wire P tr ss ro` ASSUME_TAC THENL
    [REWRITE_TAC[tls_srv_wire; TLS_EV_MSGS_APPEND_MSG] THEN
     MATCH_MP_TAC S2N_HCA_WIRE_OUT_PLAIN THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[TLS_SRV_TRACE_ORDER; TLS_SRV_LEGAL_APPEND_MSG; APPEND] THEN
    CONJ_TAC THENL
     [CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (fun th ->
          can (find_term (fun t ->
            try fst(dest_const t) = "tls_srv_trace" with _ -> false))
            (concl th))) THEN
        REWRITE_TAC[TLS_SRV_TRACE_ORDER] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    REFL_TAC;
    UNDISCH_TAC `tls_wire_in P (tls_ms_suite (tls_ev_msgs tr)) ss
                   (tls_sh_prefix (tls_ev_msgs tr)) 0 ri R0` THEN
    MP_TAC(ISPECL [`P:tls_prims`; `tls_ms_suite (tls_ev_msgs tr)`;
      `tls_ms_suite (tls_ev_msgs (APPEND tr [EvMsg T m]))`; `ss:byte list`;
      `tls_sh_prefix (tls_ev_msgs tr)`;
      `tls_sh_prefix (tls_ev_msgs (APPEND tr [EvMsg T m]))`; `0`;
      `ri:tls_rec list`; `R0:byte list`] S2N_HCA_WIRE_IN_PLAIN) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    UNDISCH_TAC `tls_ri_epochs (tls_sent_sh (tls_ev_msgs tr)) ri` THEN
    ASM_REWRITE_TAC[TLS_EV_MSGS_APPEND_MSG];
    REWRITE_TAC[TLS_EV_RECV_MSGS_APPEND_RECV; TLS_ITLIST_APPEND_SNOC; APPEND;
                APPEND_NIL; APPEND_ASSOC];
    FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[TLS_EV_CCS_OFF_APPEND_RECV];
    REWRITE_TAC[TLS_ITEMS_APPEND_RECV] THEN
    MATCH_MP_TAC TLS_RO_OK_PART_MONO THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[]]);;

let S2N_HCA_VIEW_RECV_HELLO = prove
 (S2N_HCA_VIEW_RECV_HELLO_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `tls_ev_event (EvMsg T (tls_handshake (word 1:byte,body))) =
                 SOME (HandshakeEvent RecvClientHello)` ASSUME_TAC THENL
    [MATCH_MP_TAC S2N_HCA_EV_HELLO THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (SUBGOAL_THEN `tls_srv_ok P cfg ss (tls_ev_msgs tr) T
                   (tls_handshake (word 1:byte,body))` ASSUME_TAC THENL
    [MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                   `tls_ev_msgs tr`; `body:byte list`;
                   `ch:tls_client_hello`] S2N_HCA_SRV_OK) THEN
     ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  FIRST_ASSUM(MP_TAC o SPEC `tls_ev_msgs tr` o MATCH_MP S2N_HCA_MS_FACTS) THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                `R:byte list`; `rest:byte list`; `S:byte list`;
                `st:tls_server_state`; `tls_handshake (word 1:byte,body)`;
                `HandshakeEvent RecvClientHello`] S2N_HCA_VIEW_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC]);;

let S2N_HCA_INV_ABS_RECV_HELLO = prove
 (S2N_HCA_INV_ABS_RECV_HELLO_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              NOT_CONS_NIL] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                `R:byte list`; `rest:byte list`; `S:byte list`;
                `st:tls_server_state`; `body:byte list`;
                `ch:tls_client_hello`] S2N_HCA_VIEW_RECV_HELLO) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM] THEN MESON_TAC[]);;
(* ----------------------------------------------------------------------- *)
(* The internal part with the hello in flight.                             *)
(* ----------------------------------------------------------------------- *)

let S2N_HCA_INT_HASHES_RECV = prove
 (S2N_HCA_INT_HASHES_RECV_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_int_hashes; s2n_rel_hash_fl; LET_DEF; LET_END_DEF] THEN
  ASM_CASES_TAC `ms:(byte list)list = []` THEN
  ASM_REWRITE_TAC[S2N_ABSORBED_RECV; S2N_ABSORBED_NIL; tls_ev_msgs; APPEND;
                  APPEND_NIL; APPEND_EQ_NIL; NOT_CONS_NIL; NOT_CLAUSES;
                  IMP_CLAUSES; AND_CLAUSES] THEN
  CONV_TAC TAUT);;

let S2N_HCA_REST_RECV_HELLO = prove
 (S2N_HCA_REST_RECV_HELLO_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_hsl_rest; s2n_hsl_int_core_nohio; s2n_int_out; tls_g_tr;
              tls_g_ri; tls_g_rest; tls_g_inp; tls_g_S; tls_g_fl; tls_g_ss;
              tls_g_ro; tls_g_R; APPEND_NIL; TLS_EV_MSGS_APPEND_MSG;
              tls_g_out; tls_g_wire] THEN
  ASM_SIMP_TAC[S2N_HCA_SRV_WIRE] THEN CONV_TAC TAUT);;
