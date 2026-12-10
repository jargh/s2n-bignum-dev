(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* A handshake message of the server in flight, for the lifts of the senders *)
(* of the messages that are not hellos (EncryptedExtensions, Certificate,    *)
(* CertificateVerify, Finished) to the contracts s2n_hs_send_contract_rep of *)
(* s2n_hsl_defs.ml. After such a handler the ghost state has the message m   *)
(* in flight: g' = TlsGhost ss tr [EvMsg F m] ri ro R rest S inp with the    *)
(* same trace tr, shared secret and records as the state g at the entry      *)
(* (fl = []). What changes of the invariant:                                 *)
(*                                                                           *)
(*  - the abstract part (TLS_INV_ABS_MSG_FLIGHT): the view of the bytes read *)
(*    and written for the trace with the message appended, if the order of   *)
(*    RFC 8446, A.2 allows the event of m next (tls_srv_next_event, the fact *)
(*    that the table position gives the driver), the content of m is legal   *)
(*    (tls_srv_ok, which the lift proves from what the handler wrote) and m  *)
(*    is not a hello: the suite and the messages up to the ServerHello are   *)
(*    those of the trace (tls_nonhello_msg, tls_prefix_len), the records     *)
(*    carry the items but for the message, which may be only partly written  *)
(*    (TLS_RO_OK_SNOC);                                                      *)
(*  - the internal part (S2N_HSL_REST_MSG): nothing but the ghost message    *)
(*    changes, as the handshake hash has absorbed the transcript of the      *)
(*    trace without the message in flight (S2N_ABSORBED_SENT), and the       *)
(*    messages that the stored choices see are those of the trace and m,     *)
(*    which has no effect on the hellos; the iff lemmas for each part of     *)
(*    the internal part are S2N_INT_*_MSG, S2N_INT_*_APPEND.                 *)
(*                                                                           *)
(*  - what the order of the events says of the trace (TLS_NEXT_AFTER_SH): if *)
(*    the machine allows a message after the ServerHello next, the trace has *)
(*    a ServerHello and its messages are long enough for the prefix.         *)
(*                                                                           *)
(* Hellos (the HelloRetryRequest and the ServerHello change the suite, the   *)
(* prefix and, for the ServerHello, the secrets) are not covered.            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

(* ------------------------------------------------------------------------- *)
(* The typed decoders of the messages and the messages that are not hellos.  *)
(* ------------------------------------------------------------------------- *)

let TLS_DEC_HD = prove
 (`!(m:byte list) u b. tls_decode tls_get_handshake m = SOME (u,b)
                       ==> m = tls_handshake (u,b) /\ tls_handshake_wf (u,b)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_HANDSHAKE] THEN
  MESON_TAC[]);;

let TLS_DEC_TYPED_OTHER = prove
 (`!(t:byte) (g:byte list->(A#byte list)option) (m:byte list).
     ~(m = []) /\ ~(HD m = t) ==> tls_dec_typed t g m = NONE`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_dec_typed] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:byte#byte list` ASSUME_TAC)
   (ISPEC `tls_decode tls_get_handshake m` (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_dec_typed_aux];
    MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:byte` (X_CHOOSE_THEN `body:byte list`
      ASSUME_TAC)) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `x:byte#byte list`
      then SUBST_ALL_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[tls_dec_typed_aux] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP TLS_DEC_HD) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(u:byte = t)` (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) && is_eq(rand(concl th)) &&
      (try fst(dest_const(rator(lhand(rand(concl th))))) = "HD"
       with _ -> false))) THEN
    ASM_REWRITE_TAC[tls_handshake; HD]]);;

let TLS_MSG_CH_OTHER = prove
 (`!(m:byte list). ~(m = []) /\ ~(HD m = tls_msg_client_hello)
                   ==> tls_msg_ch m = NONE`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_msg_ch] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:byte#byte list` ASSUME_TAC)
   (ISPEC `tls_decode tls_get_handshake m` (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_msg_ch_aux];
    MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:byte` (X_CHOOSE_THEN `body:byte list`
      ASSUME_TAC)) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `x:byte#byte list`
      then SUBST_ALL_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[tls_msg_ch_aux] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP TLS_DEC_HD) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `~(u:byte = tls_msg_client_hello)` (fun th -> REWRITE_TAC[th])
    THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_neg(concl th) && is_eq(rand(concl th)) &&
      (try fst(dest_const(rator(lhand(rand(concl th))))) = "HD"
       with _ -> false))) THEN
    ASM_REWRITE_TAC[tls_handshake; HD]]);;

let TLS_LAST_DEC_APPEND_NONE = prove
 (`!(f:byte list->A option) ms m.
     f m = NONE ==> tls_last_dec f (APPEND ms [m]) = tls_last_dec f ms`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; tls_last_dec; tls_orelse] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let TLS_FIRST_DEC_APPEND_NONE = prove
 (`!(f:byte list->A option) ms m.
     f m = NONE ==> tls_first_dec f (APPEND ms [m]) = tls_first_dec f ms`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; tls_first_dec] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[tls_orelse] THEN
  TRY(FIRST_X_ASSUM(MP_TAC o SPEC `m:byte list`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th])));;


(* ------------------------------------------------------------------------- *)
(* A message that is not a hello changes none of the hellos, the suite and   *)
(* the prefix up to the ServerHello of a list of messages that is long       *)
(* enough (tls_prefix_len).                                                  *)
(* ------------------------------------------------------------------------- *)

let tls_nonhello_msg = new_definition
 `tls_nonhello_msg (m:byte list) <=>
    ~(m = []) /\ ~(HD m = tls_msg_client_hello) /\
    ~(HD m = tls_msg_server_hello)`;;

let TLS_NONHELLO_SH = prove
 (`!m. tls_nonhello_msg m
       ==> tls_dec_typed tls_msg_server_hello tls_get_server_hello m = NONE`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TLS_DEC_TYPED_OTHER THEN
  ASM_MESON_TAC[tls_nonhello_msg]);;

let TLS_MS_CH_APPEND = prove
 (`!ms m. tls_nonhello_msg m
          ==> tls_ms_ch (APPEND ms [m]) = tls_ms_ch ms`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_ms_ch] THEN
  MATCH_MP_TAC TLS_LAST_DEC_APPEND_NONE THEN
  MATCH_MP_TAC TLS_MSG_CH_OTHER THEN ASM_MESON_TAC[tls_nonhello_msg]);;

let TLS_MS_CH1_APPEND = prove
 (`!ms m. tls_nonhello_msg m
          ==> tls_ms_ch1 (APPEND ms [m]) = tls_ms_ch1 ms`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_ms_ch1] THEN
  MATCH_MP_TAC TLS_FIRST_DEC_APPEND_NONE THEN
  MATCH_MP_TAC TLS_MSG_CH_OTHER THEN ASM_MESON_TAC[tls_nonhello_msg]);;

let TLS_MS_SH_APPEND = prove
 (`!ms m. tls_nonhello_msg m
          ==> tls_ms_sh (APPEND ms [m]) = tls_ms_sh ms`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_ms_sh] THEN
  MATCH_MP_TAC TLS_LAST_DEC_APPEND_NONE THEN
  MATCH_MP_TAC TLS_NONHELLO_SH THEN ASM_REWRITE_TAC[]);;

let TLS_MS_CERT_APPEND = prove
 (`!ms m. tls_nonhello_msg m /\ ~(HD m = tls_msg_certificate)
          ==> tls_ms_cert (APPEND ms [m]) = tls_ms_cert ms`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_ms_cert] THEN
  MATCH_MP_TAC TLS_LAST_DEC_APPEND_NONE THEN
  MATCH_MP_TAC TLS_DEC_TYPED_OTHER THEN ASM_MESON_TAC[tls_nonhello_msg]);;

let TLS_MS_SUITE_APPEND = prove
 (`!ms m. tls_nonhello_msg m
          ==> tls_ms_suite (APPEND ms [m]) = tls_ms_suite ms`,
  SIMP_TAC[tls_ms_suite; TLS_MS_SH_APPEND]);;

let TLS_SENT_SH_APPEND = prove
 (`!ms m. tls_nonhello_msg m
          ==> (tls_sent_sh (APPEND ms [m]) <=> tls_sent_sh ms)`,
  SIMP_TAC[tls_sent_sh; TLS_MS_SH_APPEND]);;

let TLS_HRR_HD = prove
 (`!m. tls_hello_retry_request m ==> ~(m = []) /\ HD m = tls_msg_server_hello`,
  GEN_TAC THEN REWRITE_TAC[tls_hello_retry_request; tls_handshake] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[NOT_CONS_NIL; HD]);;

let TLS_HAS_HRR_APPEND = prove
 (`!ms m. tls_nonhello_msg m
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
    ASM_MESON_TAC[tls_nonhello_msg];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 < LENGTH(ms:(byte list)list)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[EL_APPEND] THEN
  SUBGOAL_THEN `2 <= LENGTH(ms:(byte list)list) + 1`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= LENGTH(ms:(byte list)list)` (fun th -> REWRITE_TAC[th])
  THEN ASM_ARITH_TAC);;

(* the messages of the trace are long enough for the prefix up to the       *)
(* ServerHello (CH, SH; or CH1, HRR, CH2, SH after a HelloRetryRequest)     *)

let tls_prefix_len = new_definition
 `tls_prefix_len (ms:(byte list)list) <=>
    2 <= LENGTH ms /\ (tls_has_hrr ms ==> 4 <= LENGTH ms)`;;

let TLS_SH_PREFIX_APPEND = prove
 (`!ms m. tls_nonhello_msg m /\ tls_prefix_len ms
          ==> tls_sh_prefix (APPEND ms [m]) = tls_sh_prefix ms`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[tls_sh_prefix] THEN
  ASM_SIMP_TAC[TLS_HAS_HRR_APPEND] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[tls_prefix_len]) THEN
  ASM_CASES_TAC `tls_has_hrr ms` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN MATCH_MP_TAC SUB_LIST_APPEND_LEFT THEN ASM_ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* The trace with a message of the server appended, and the records that     *)
(* carry the items.                                                          *)
(* ------------------------------------------------------------------------- *)

let TLS_EV_MSGS_APPEND_MSG = prove
 (`!tr r m. tls_ev_msgs (APPEND tr [EvMsg r m]) =
            APPEND (tls_ev_msgs tr) [m]`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ev_msgs] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[APPEND; tls_ev_msgs]);;

let TLS_EV_RECV_MSGS_APPEND_SENT = prove
 (`!tr m. tls_ev_recv_msgs (APPEND tr [EvMsg F m]) = tls_ev_recv_msgs tr`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ev_recv_msgs] THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[APPEND; tls_ev_recv_msgs]);;

let TLS_EV_CCS_OFF_APPEND_SENT = prove
 (`!tr n m. tls_ev_ccs_off n (APPEND tr [EvMsg F m]) = tls_ev_ccs_off n tr`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[APPEND; tls_ev_ccs_off] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[APPEND; tls_ev_ccs_off]);;

let TLS_SRV_LEGAL_APPEND_MSG = prove
 (`!tr P cfg ss ms r m.
     tls_srv_legal P cfg ss ms (APPEND tr [EvMsg r m]) <=>
     tls_srv_legal P cfg ss ms tr /\
     tls_srv_ok P cfg ss (APPEND ms (tls_ev_msgs tr)) r m`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; tls_srv_legal; tls_ev_msgs; APPEND_NIL] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  ASM_REWRITE_TAC[APPEND; tls_srv_legal; tls_ev_msgs] THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN
  CONV_TAC TAUT);;


let TLS_RO_OK_APPEND_NEW = prove
 (`!ro1 L1 L2 ro2 part.
     tls_ro_ok F L1 ro1 /\ tls_ro_ok part L2 ro2
     ==> tls_ro_ok part (APPEND L1 L2) (APPEND ro1 ro2)`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    LIST_CASES_NAMED_TAC `L1:tls_item list` `i:tls_item`
                         `its:tls_item list` THENL
     [REWRITE_TAC[APPEND] THEN MESON_TAC[];
      STRUCT_CASES_TAC(ISPEC `i:tls_item` (cases "tls_item")) THEN
      REWRITE_TAC[tls_ro_ok]];
    REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
    LIST_CASES_NAMED_TAC `L1:tls_item list` `i:tls_item`
                         `its:tls_item list` THENL
     [REWRITE_TAC[tls_ro_ok];
      STRUCT_CASES_TAC(ISPEC `i:tls_item` (cases "tls_item")) THENL
       [REWRITE_TAC[tls_ro_ok; APPEND] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[tls_ro_ok; APPEND] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th ->
          has_const_named "tls_opt_all" (concl th))) THEN
        STRUCT_CASES_TAC(ISPEC `tls_strip (a1:byte list) (a1':byte list)`
                               (cases "option")) THEN
        ASM_REWRITE_TAC[tls_opt_all] THEN
        COND_CASES_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SPEC `its:tls_item list`) THEN
          DISCH_THEN(MP_TAC o SPECL [`L2:tls_item list`; `ro2:tls_rec list`;
                                     `part:bool`]) THEN
          ASM_REWRITE_TAC[];
          FIRST_X_ASSUM(MP_TAC o SPEC `CONS (ItRun (a0':bool) (a:byte list))
                                      its`) THEN
          DISCH_THEN(MP_TAC o SPECL [`L2:tls_item list`; `ro2:tls_rec list`;
                                     `part:bool`]) THEN
          ASM_REWRITE_TAC[APPEND]]]]]);;


(* ------------------------------------------------------------------------- *)
(* Splitting the records of a list of items, and extending a run.            *)
(* ------------------------------------------------------------------------- *)

let TLS_STRIP_APPEND = prove
 (`!x d d' m. tls_strip x d = SOME d'
              ==> tls_strip x (APPEND d m) = SOME (APPEND d' m)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[tls_strip; option_INJ; APPEND] THEN
  REPEAT GEN_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN REWRITE_TAC[tls_strip];
    LIST_CASES_NAMED_TAC `d:byte list` `b:byte` `dd:byte list` THEN
    REWRITE_TAC[tls_strip; APPEND; option_DISTINCT] THEN
    COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let TLS_RO_OK_SPLIT = prove
 (`!ro L1 L2. tls_ro_ok F (APPEND L1 L2) ro
              ==> ?ro1 ro2. ro = APPEND ro1 ro2 /\ tls_ro_ok F L1 ro1 /\
                            tls_ro_ok F L2 ro2`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    LIST_CASES_NAMED_TAC `L1:tls_item list` `i:tls_item`
                         `its:tls_item list` THENL
     [REWRITE_TAC[APPEND] THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`[]:tls_rec list`; `[]:tls_rec list`] THEN
      ASM_REWRITE_TAC[APPEND; tls_ro_ok];
      STRUCT_CASES_TAC(ISPEC `i:tls_item` (cases "tls_item")) THEN
      REWRITE_TAC[tls_ro_ok; APPEND]];
    REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
    LIST_CASES_NAMED_TAC `L1:tls_item list` `i:tls_item`
                         `its:tls_item list` THENL
     [REWRITE_TAC[APPEND] THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`[]:tls_rec list`;
                            `CONS (TlsRec a0 a1 a2) t`] THEN
      ASM_REWRITE_TAC[APPEND; tls_ro_ok];
      STRUCT_CASES_TAC(ISPEC `i:tls_item` (cases "tls_item")) THENL
       [REWRITE_TAC[tls_ro_ok; APPEND] THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`its:tls_item list`;
                                      `L2:tls_item list`]) THEN
        ASM_REWRITE_TAC[] THEN
        DISCH_THEN(X_CHOOSE_THEN `ro1:tls_rec list`
          (X_CHOOSE_THEN `ro2:tls_rec list` STRIP_ASSUME_TAC)) THEN
        MAP_EVERY EXISTS_TAC [`CONS (TlsRec a0 a1 a2) ro1`;
                              `ro2:tls_rec list`] THEN
        ASM_REWRITE_TAC[APPEND; tls_ro_ok];
        REWRITE_TAC[tls_ro_ok; APPEND] THEN STRIP_TAC THEN
        DISJ_CASES_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `x:byte list` (LABEL_TAC "S"))
          (ISPEC `tls_strip (a1:byte list) (a1':byte list)` (cases "option"))
        THENL
         [FIRST_X_ASSUM(MP_TAC o check (fun th ->
            has_const_named "tls_opt_all" (concl th))) THEN
          ASM_REWRITE_TAC[tls_opt_all];
          ALL_TAC] THEN
        USE_THEN "S" (fun seq ->
          FIRST_X_ASSUM(fun th ->
            if has_const_named "tls_opt_all" (concl th)
            then ASSUME_TAC(REWRITE_RULE[seq; tls_opt_all] th)
            else NO_TAC)) THEN
        ASM_CASES_TAC `x:byte list = []` THENL
         [FIRST_X_ASSUM SUBST_ALL_TAC THEN
          RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
          FIRST_X_ASSUM(MP_TAC o SPECL [`its:tls_item list`;
                                        `L2:tls_item list`]) THEN
          ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          DISCH_THEN(X_CHOOSE_THEN `ro1:tls_rec list`
            (X_CHOOSE_THEN `ro2:tls_rec list` STRIP_ASSUME_TAC)) THEN
          MAP_EVERY EXISTS_TAC [`CONS (TlsRec a0 a1 a2) ro1`;
                                `ro2:tls_rec list`] THEN
          ASM_REWRITE_TAC[APPEND; tls_ro_ok; tls_opt_all];
          FIRST_X_ASSUM(fun th ->
            if has_const_named "COND" (concl th)
            then ASSUME_TAC(REWRITE_RULE[ASSUME `~(x:byte list = [])`] th)
            else NO_TAC) THEN
          FIRST_X_ASSUM(MP_TAC o SPECL
            [`CONS (ItRun (a0':bool) (x:byte list)) its`;
             `L2:tls_item list`]) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[APPEND]; ALL_TAC] THEN
          DISCH_THEN(X_CHOOSE_THEN `ro1:tls_rec list`
            (X_CHOOSE_THEN `ro2:tls_rec list` STRIP_ASSUME_TAC)) THEN
          MAP_EVERY EXISTS_TAC [`CONS (TlsRec a0 a1 a2) ro1`;
                                `ro2:tls_rec list`] THEN
          ASM_REWRITE_TAC[APPEND; tls_ro_ok; tls_opt_all]]]]]);;


(* ------------------------------------------------------------------------- *)
(* The items of the trace with the message appended.                         *)
(* ------------------------------------------------------------------------- *)

let TLS_RO_OK_EXT = prove
 (`!ro b d m. ~(m = []) /\ tls_ro_ok F (tls_flush b d) ro
              ==> tls_ro_ok T (tls_flush b (APPEND d m)) ro`,
  LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `d:byte list = []` THEN
    ASM_REWRITE_TAC[tls_flush; APPEND; tls_ro_ok; NOT_CONS_NIL;
                    APPEND_EQ_NIL];
    REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `h:tls_rec` (cases "tls_rec")) THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `d:byte list = []` THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        has_const_named "tls_flush" (concl th))) THEN
      ASM_REWRITE_TAC[tls_flush; tls_ro_ok];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      has_const_named "tls_flush" (concl th) &&
      has_const_named "tls_ro_ok" (concl th))) THEN
    ASM_REWRITE_TAC[tls_flush; tls_ro_ok; APPEND_EQ_NIL] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `x:byte list` (LABEL_TAC "S"))
      (ISPEC `tls_strip (a1:byte list) (d:byte list)` (cases "option")) THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        has_const_named "tls_opt_all" (concl th))) THEN
      ASM_REWRITE_TAC[tls_opt_all];
      ALL_TAC] THEN
    USE_THEN "S" (fun seq ->
      FIRST_X_ASSUM(fun th ->
        if has_const_named "tls_opt_all" (concl th)
        then ASSUME_TAC(REWRITE_RULE[seq; tls_opt_all] th)
        else NO_TAC) THEN
      ASSUME_TAC(MATCH_MP TLS_STRIP_APPEND seq)) THEN
    ASM_REWRITE_TAC[tls_opt_all] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`b:bool`; `x:byte list`; `m:byte list`]) THEN
    ASM_REWRITE_TAC[tls_flush; APPEND_EQ_NIL]]);;


let TLS_RO_OK_CLOSE = prove
 (`!L1 X X' ro.
     (!ro'. tls_ro_ok F X ro' ==> tls_ro_ok T X' ro') /\
     tls_ro_ok F (APPEND L1 X) ro
     ==> tls_ro_ok T (APPEND L1 X') ro`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`ro:tls_rec list`; `L1:tls_item list`; `X:tls_item list`]
               TLS_RO_OK_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ro1:tls_rec list`
    (X_CHOOSE_THEN `ro2:tls_rec list` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `ro:tls_rec list`)) THEN
  MP_TAC(SPECL [`ro1:tls_rec list`; `L1:tls_item list`; `X':tls_item list`;
                `ro2:tls_rec list`; `T`] TLS_RO_OK_APPEND_NEW) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th))) THEN
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

let SNOC_CLOSE_TAC bb dd =
  MATCH_MP_TAC TLS_RO_OK_CLOSE THEN
  EXISTS_TAC (mk_comb(mk_comb(mk_comb(`tls_items`,bb),dd),
                      `t:tls_ev list`)) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `ro':tls_rec list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [bb; dd; `ro':tls_rec list`]) THEN
    ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC];;

let TLS_RO_OK_SNOC = prove
 (`!m tr b d ro. ~(m = []) /\ tls_ro_ok F (tls_items b d tr) ro
                 ==> tls_ro_ok T (tls_items b d (APPEND tr [EvMsg F m])) ro`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[APPEND; tls_items] THEN STRIP_TAC THEN
    ASM_CASES_TAC `d:byte list = []` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      REWRITE_TAC[tls_flush] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        has_const_named "tls_ro_ok" (concl th))) THEN
      STRUCT_CASES_TAC(ISPEC `ro:tls_rec list` (cases "list")) THEN
      REWRITE_TAC[tls_ro_ok; NOT_CONS_NIL; tls_flush] THEN
      ASM_REWRITE_TAC[tls_ro_ok];
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `tls_msg_prot m = b` THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TLS_RO_OK_EXT THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[] THEN
        MP_TAC(SPECL [`tls_flush b d`; `[]:tls_item list`;
                      `tls_flush (tls_msg_prot m) m`; `ro:tls_rec list`]
                     TLS_RO_OK_CLOSE) THEN
        REWRITE_TAC[APPEND_NIL] THEN ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN
          X_GEN_TAC `ro':tls_rec list` THEN
          STRUCT_CASES_TAC(ISPEC `ro':tls_rec list` (cases "list")) THEN
          REWRITE_TAC[tls_flush; tls_ro_ok; NOT_CONS_NIL] THEN
          ASM_REWRITE_TAC[tls_ro_ok];
          DISCH_THEN ACCEPT_TAC]]];
    REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THENL
     [BOOL_CASES_TAC `a0:bool` THENL
       [REWRITE_TAC[APPEND; tls_items] THEN STRIP_TAC THEN
        SNOC_CLOSE_TAC `b:bool` `[]:byte list`;
        REWRITE_TAC[APPEND; tls_items] THEN
        ASM_CASES_TAC `d:byte list = []` THEN ASM_REWRITE_TAC[] THEN
        ASM_CASES_TAC `tls_msg_prot a1 = b` THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN
        SNOC_CLOSE_TAC `tls_msg_prot a1` `a1:byte list`];
      BOOL_CASES_TAC `a:bool` THENL
       [REWRITE_TAC[APPEND; tls_items] THEN STRIP_TAC THEN
        SNOC_CLOSE_TAC `b:bool` `[]:byte list`;
        REWRITE_TAC[APPEND; tls_items] THEN
        SUBGOAL_THEN `!(L:tls_item list) x Y. APPEND L (CONS x Y) =
                      APPEND (APPEND L [x]) Y` (fun th -> ONCE_REWRITE_TAC[th])
        THENL [REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
        STRIP_TAC THEN SNOC_CLOSE_TAC `b:bool` `[]:byte list`]]]);;


(* ------------------------------------------------------------------------- *)
(* The view and the abstract invariant with the message in flight.           *)
(* ------------------------------------------------------------------------- *)

let TLS_VIEW_MSG_FLIGHT = prove
 (`!P cfg ss tr ri ro R rest S st m r.
     tls_srv_view P cfg ss tr ri ro R rest S [] st F /\
     tls_srv_next_event tr r /\ tls_ev_event (EvMsg F m) = SOME r /\
     tls_nonhello_msg m /\ tls_prefix_len (tls_ev_msgs tr) /\
     tls_srv_ok P cfg ss (tls_ev_msgs tr) F m
     ==> ?st'. tls_srv_view P cfg ss (APPEND tr [EvMsg F m]) ri ro R rest S []
                 st' T`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `R0:byte list`
     (X_CHOOSE_THEN `hb:byte list` STRIP_ASSUME_TAC))
   STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(m:byte list = [])` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_nonhello_msg m` THEN REWRITE_TAC[tls_nonhello_msg] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `EvMsg F m` o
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
               TLS_SENT_SH_APPEND; TLS_EV_RECV_MSGS_APPEND_SENT;
               TLS_EV_CCS_OFF_APPEND_SENT; tls_srv_wire] THEN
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
    MATCH_MP_TAC TLS_RO_OK_SNOC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      has_const_named "tls_is_prefix" (concl th))) THEN
    REWRITE_TAC[tls_srv_wire]]);;

let TLS_INV_ABS_MSG_FLIGHT = prove
 (`!P cfg ss tr ri ro R rest S inp m r.
     tls_inv_abs P cfg (TlsGhost ss tr [] ri ro R rest S inp) /\
     tls_srv_next_event tr r /\ tls_ev_event (EvMsg F m) = SOME r /\
     tls_nonhello_msg m /\ tls_prefix_len (tls_ev_msgs tr) /\
     tls_srv_ok P cfg ss (tls_ev_msgs tr) F m
     ==> tls_inv_abs P cfg (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              APPEND_NIL; NOT_CONS_NIL] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `ri:tls_rec list`; `ro:tls_rec list`;
                `R:byte list`; `rest:byte list`; `S:byte list`;
                `st:tls_server_state`; `m:byte list`;
                `r:tls_server_record_event`]
               TLS_VIEW_MSG_FLIGHT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RIGHT_IMP_EXISTS_THM] THEN MESON_TAC[]);;


(* ------------------------------------------------------------------------- *)
(* The bytes that the hash has absorbed with the message in flight.          *)
(* ------------------------------------------------------------------------- *)

let ITLIST_APPEND_ACC = prove
 (`!(l:(A list)list) (x:A list).
     ITLIST APPEND l x = APPEND (ITLIST APPEND l []) x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ITLIST; APPEND; APPEND_NIL] THEN
  GEN_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:A list`) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[APPEND_ASSOC]);;

let TLS_TRANSCRIPT_APPEND_SENT = prove
 (`!H ms m. tls_nonhello_msg m
            ==> tls_transcript H (APPEND ms [m]) =
                APPEND (tls_transcript H ms) m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_transcript; GSYM tls_has_hrr] THEN
  ASM_SIMP_TAC[TLS_HAS_HRR_APPEND] THEN
  ASM_CASES_TAC `tls_has_hrr ms` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `tls_has_hrr ms` THEN
    LIST_CASES_NAMED_TAC `ms:(byte list)list` `x:byte list`
                         `ms':(byte list)list` THENL
     [REWRITE_TAC[tls_has_hrr; LENGTH; ARITH];
      DISCH_TAC THEN
      REWRITE_TAC[APPEND; HD; TL; ITLIST_APPEND; ITLIST; APPEND_NIL] THEN
      MP_TAC(ISPECL [`ms':(byte list)list`; `m:byte list`]
                    ITLIST_APPEND_ACC) THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[APPEND_ASSOC]];
    REWRITE_TAC[ITLIST_APPEND; ITLIST; APPEND_NIL] THEN
    MP_TAC(ISPECL [`ms:(byte list)list`; `m:byte list`]
                  ITLIST_APPEND_ACC) THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let S2N_ABSORBED_SENT = prove
 (`!H ms m. tls_nonhello_msg m
            ==> s2n_absorbed H ms [EvMsg F m] = tls_transcript H ms`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(m:byte list = [])` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_nonhello_msg m` THEN REWRITE_TAC[tls_nonhello_msg] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_absorbed; s2n_fl_msg; LET_DEF; LET_END_DEF; OR_CLAUSES;
              NOT_CLAUSES; COND_CLAUSES; NOT_CONS_NIL] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[TLS_TRANSCRIPT_APPEND_SENT; LENGTH_APPEND; ADD_SUB] THEN
  SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_LENGTH; ADD_CLAUSES]);;


(* ------------------------------------------------------------------------- *)
(* The parts of the internal part with the message in flight.                *)
(* ------------------------------------------------------------------------- *)

let TLS_DEC_TYPED_NIL = prove
 (`!(t:byte) (g:byte list->(A#byte list)option).
     tls_dec_typed t g [] = NONE`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_dec_typed; tls_decode; tls_get_handshake; tls_get_u8;
              tls_bind; tls_complete; tls_dec_typed_aux]);;

let TLS_MS_NONNIL_OF_SENT_SH = prove
 (`!ms. tls_sent_sh ms ==> ~(ms = [])`,
  GEN_TAC THEN REWRITE_TAC[tls_sent_sh; tls_ms_sh] THEN
  STRUCT_CASES_TAC(ISPEC `ms:(byte list)list` list_CASES) THEN
  REWRITE_TAC[tls_last_dec; NOT_CONS_NIL] THEN MESON_TAC[option_DISTINCT]);;

let TLS_SRV_WIRE_APPEND_SENT = prove
 (`!P tr ss ro m.
     tls_nonhello_msg m /\ tls_prefix_len (tls_ev_msgs tr)
     ==> tls_srv_wire P (APPEND tr [EvMsg F m]) ss ro =
         tls_srv_wire P tr ss ro`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[tls_srv_wire; TLS_EV_MSGS_APPEND_MSG; TLS_MS_SUITE_APPEND;
               TLS_SH_PREFIX_APPEND]);;

let S2N_INT_SID_APPEND = prove
 (`!conn ms m s.
     tls_nonhello_msg m /\ ~(ms = [])
     ==> (s2n_int_sid conn (APPEND ms [m]) s <=> s2n_int_sid conn ms s)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[s2n_int_sid; TLS_MS_CH_APPEND; APPEND_EQ_NIL; NOT_CONS_NIL]);;

(* a message that is not a Certificate does not change whether there is one *)

let S2N_HAS_CERT_APPEND = prove
 (`!ms (m:byte list).
     ~(HD m = tls_msg_certificate)
     ==> ((?m'. MEM m' (APPEND ms [m]) /\ ~(m' = []) /\
                HD m' = tls_msg_certificate) <=>
          (?m'. MEM m' ms /\ ~(m' = []) /\ HD m' = tls_msg_certificate))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MEM_APPEND; MEM] THEN
  ASM_MESON_TAC[]);;

let S2N_INT_CHOICE_APPEND = prove
 (`!cfg conn ms m s.
     tls_nonhello_msg m /\ ~(HD m = tls_msg_certificate) /\ ~(ms = [])
     ==> (s2n_int_choice cfg conn (APPEND ms [m]) s <=>
          s2n_int_choice cfg conn ms s)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[s2n_int_choice; s2n_rel_choice; TLS_MS_CH_APPEND;
               TLS_MS_SH_APPEND; TLS_MS_CERT_APPEND; APPEND_EQ_NIL;
               NOT_CONS_NIL; S2N_HAS_CERT_APPEND]);;

let S2N_INT_CH_APPEND = prove
 (`!(conn:int64) (live:H->(int64#num)list) (h:H) ms m s.
     tls_nonhello_msg m
     ==> (s2n_int_ch conn live h (APPEND ms [m]) s <=>
          s2n_int_ch conn live h ms s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FILTER (\m:byte list. ~(m = []) /\ HD m = tls_msg_client_hello)
           (APPEND ms [m]) =
    FILTER (\m:byte list. ~(m = []) /\ HD m = tls_msg_client_hello) ms`
   ASSUME_TAC THENL
   [REWRITE_TAC[FILTER_APPEND; FILTER] THEN
    UNDISCH_TAC `tls_nonhello_msg m` THEN REWRITE_TAC[tls_nonhello_msg] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[APPEND_NIL];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_ms_ch (APPEND ms [m]) = tls_ms_ch ms` ASSUME_TAC THENL
   [MATCH_MP_TAC TLS_MS_CH_APPEND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[s2n_int_ch] THEN ASM_SIMP_TAC[TLS_HAS_HRR_APPEND]);;

(* what a ClientHello handler finds in the connection depends on the         *)
(* messages through the ClientHellos, the HelloRetryRequest and the          *)
(* ServerHello. D1b-xv (item 4): the last conjunct of s2n_int_fresh has the  *)
(* premise ~tls_sent_sh (BUTLAST ms), which a message appended after the    *)
(* ServerHello makes false (the ServerHello is then no more the last         *)
(* message): the invariant with a message appended follows from the one      *)
(* without it, not the other way round.                                      *)

let S2N_INT_FRESH_APPEND = prove
 (`!(conn:int64) ms m (s:armstate).
     tls_nonhello_msg m /\ tls_sent_sh ms
     ==> (s2n_int_fresh conn ms s ==> s2n_int_fresh conn (APPEND ms [m]) s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FILTER (\m:byte list. ~(m = []) /\ HD m = tls_msg_client_hello)
           (APPEND ms [m]) =
    FILTER (\m:byte list. ~(m = []) /\ HD m = tls_msg_client_hello) ms`
   ASSUME_TAC THENL
   [REWRITE_TAC[FILTER_APPEND; FILTER] THEN
    UNDISCH_TAC `tls_nonhello_msg m` THEN REWRITE_TAC[tls_nonhello_msg] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[APPEND_NIL];
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_ms_ch (APPEND ms [m]) = tls_ms_ch ms` ASSUME_TAC THENL
   [MATCH_MP_TAC TLS_MS_CH_APPEND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `BUTLAST (APPEND (ms:(byte list)list) [m]) = ms` ASSUME_TAC
  THENL [REWRITE_TAC[BUTLAST_APPEND; BUTLAST; NOT_CONS_NIL; APPEND_NIL];
         ALL_TAC] THEN
  UNDISCH_TAC `s2n_int_fresh conn ms s` THEN
  REWRITE_TAC[s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  ASM_SIMP_TAC[TLS_HAS_HRR_APPEND; TLS_SENT_SH_APPEND]);;

let S2N_INT_SCHEME_APPEND = prove
 (`!pc (conn:int64) ms m (s:armstate).
     tls_nonhello_msg m
     ==> (s2n_int_scheme pc conn (APPEND ms [m]) s <=>
          s2n_int_scheme pc conn ms s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `FILTER (\m:byte list. ~(m = []) /\ HD m = tls_msg_client_hello)
           (APPEND ms [m]) =
    FILTER (\m:byte list. ~(m = []) /\ HD m = tls_msg_client_hello) ms`
   ASSUME_TAC THENL
   [REWRITE_TAC[FILTER_APPEND; FILTER] THEN
    UNDISCH_TAC `tls_nonhello_msg m` THEN REWRITE_TAC[tls_nonhello_msg] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[APPEND_NIL];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_int_scheme; LET_DEF; LET_END_DEF] THEN
  ASM_REWRITE_TAC[]);;

(* the heap part depends on the messages only through "none yet"            *)

let S2N_INT_HEAP_APPEND = prove
 (`!(pc:num) (cfg:tls_cfg) (conn:int64) (live:H->(int64#num)list) (h:H)
    (ms:(byte list)list) (m:byte list) (s:armstate).
     ~(ms = [])
     ==> (s2n_int_heap pc cfg conn live h (APPEND ms [m]) s <=>
          s2n_int_heap pc cfg conn live h ms s)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_int_heap; s2n_fp_foreign; s2n_fp_choice;
                  APPEND_EQ_NIL; NOT_CONS_NIL]);;

let S2N_INT_MISC_MSG = prove
 (`!conn ss tr ri ro R rest S inp m s.
     tls_nonhello_msg m /\ ~(tls_ev_msgs tr = [])
     ==> (s2n_int_misc conn
            (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp) s <=>
          s2n_int_misc conn (TlsGhost ss tr [] ri ro R rest S inp) s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_int_misc; s2n_int_noprot; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp;
              APPEND_NIL; TLS_EV_MSGS_APPEND_MSG; LET_DEF; LET_END_DEF] THEN
  ASM_SIMP_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; TLS_SENT_SH_APPEND]);;

let S2N_INT_HASHES_MSG = prove
 (`!pc mds mdr ka kl P conn ms m s.
     tls_nonhello_msg m /\ ~(ms = [])
     ==> (s2n_int_hashes pc mds mdr ka kl P conn ms [EvMsg F m] s <=>
          s2n_int_hashes pc mds mdr ka kl P conn ms [] s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_int_hashes; s2n_rel_hash_fl; LET_DEF; LET_END_DEF] THEN
  ASM_SIMP_TAC[S2N_ABSORBED_SENT; S2N_ABSORBED_NIL; tls_ev_msgs; APPEND_NIL;
               APPEND_EQ_NIL; NOT_CONS_NIL]);;

let S2N_INT_KEX_MSG = prove
 (`!P ka kl kv conn ms m ss s.
     tls_nonhello_msg m /\ ~(ms = []) /\ tls_sent_sh ms
     ==> (s2n_int_kex P ka kl kv conn (APPEND ms [m]) [EvMsg F m] ss s <=>
          s2n_int_kex P ka kl kv conn ms [] ss s)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_int_kex; s2n_fl_msg; LET_DEF; LET_END_DEF; OR_CLAUSES;
              NOT_CLAUSES; COND_CLAUSES; TLS_DEC_TYPED_NIL] THEN
  ASM_SIMP_TAC[TLS_NONHELLO_SH; TLS_SENT_SH_APPEND; APPEND_EQ_NIL;
               NOT_CONS_NIL; LAST_APPEND; tls_opt_all] THEN
  UNDISCH_TAC `tls_nonhello_msg m` THEN REWRITE_TAC[tls_nonhello_msg] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LAST]);;


(* ------------------------------------------------------------------------- *)
(* What of the invariant is not described by a handler that writes the       *)
(* message: the ghost message in flight changes nothing of it.               *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_REST_MSG_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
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
            (TlsGhost ss tr [EvMsg F m] ri ro R rest S inp) s)`;;

(* D1b-xv (item 4): an implication from the rest without the message in      *)
(* flight to the rest with it (it was an equivalence: the last conjunct of   *)
(* s2n_int_fresh has the premise ~tls_sent_sh (BUTLAST ms), which the        *)
(* message in flight after the ServerHello makes false)                      *)

let S2N_HSL_REST_MSG = prove
 (S2N_HSL_REST_MSG_STMT,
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
  ASM_SIMP_TAC[TLS_SRV_WIRE_APPEND_SENT; S2N_INT_SID_APPEND;
               S2N_INT_CH_APPEND; S2N_INT_MISC_MSG; S2N_INT_HASHES_MSG;
               S2N_INT_CHOICE_APPEND; S2N_INT_KEX_MSG; S2N_INT_HEAP_APPEND;
               S2N_INT_FRESH_APPEND; S2N_INT_SCHEME_APPEND]);;

(* ------------------------------------------------------------------------- *)
(* The order of the events. tls_srv_next_event tr r, for an event r of a     *)
(* message after the ServerHello (tls_srv_after_sh: EncryptedExtensions,     *)
(* CertificateRequest, Certificate, CertificateVerify, Finished), says that  *)
(* the trace is a run of the machine of RFC 8446, A.2 that has sent the      *)
(* ServerHello: it has messages, a ServerHello that is not a                 *)
(* HelloRetryRequest is the last hello among them (tls_sent_sh), and its     *)
(* messages are long enough for the prefix up to the ServerHello             *)
(* (tls_prefix_len). TLS_NEXT_AFTER_SH, the lemma that the lifts of the      *)
(* senders after the ServerHello use, has e0, a message of the kind r, as a  *)
(* witness (the message that the handler writes).                            *)
(* ------------------------------------------------------------------------- *)

let tls_srv_after_sh = new_definition
 `tls_srv_after_sh (r:tls_server_record_event) <=>
    (?b. r = HandshakeEvent (SendEncryptedExtensions b)) \/
    r = HandshakeEvent SendCertificateRequest \/
    r = HandshakeEvent SendCertificate \/
    r = HandshakeEvent SendCertificateVerify \/
    r = HandshakeEvent SendFinished`;;

let tls_flight1_state = new_definition
 `tls_flight1_state (s:tls_server_state) <=>
    s = S_SENT_SH \/ (?x. s = S_SENT_EE x) \/ (?x. s = S_SENT_CR x) \/
    (?x y. s = S_SENT_CERT x y) \/ (?x y. s = S_SENT_CV x y)`;;

let tls_post_flight1 = new_definition
 `tls_post_flight1 (s:tls_server_state) <=>
    (?x. s = S_WAIT_EOED x) \/ s = S_WAIT_CERT \/ s = S_WAIT_CV \/
    s = S_WAIT_FINISHED \/ s = S_CONNECTED`;;

let tls_nonhello_events = new_definition
 `tls_nonhello_events (es:tls_server_event list) <=>
    ALL (\e. ~(e = RecvClientHello) /\ ~(e = SendHelloRetryRequest) /\
             ~(e = SendServerHello)) es`;;

(* the states in which an event after the ServerHello is possible *)

let TLS_STEP_AFTER_SH = prove
 (`!s e s'. tls_server_step s e s' /\ tls_srv_after_sh (HandshakeEvent e)
            ==> tls_flight1_state s`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[TLS_SERVER_STEP_FROM; tls_srv_after_sh; tls_flight1_state;
              TLS_SERVER_RECORD_EVENT_INJECTIVE; TLS_SERVER_EVENT_DISTINCT;
              TLS_SERVER_EVENT_INJECTIVE; TLS_SERVER_STATE_DISTINCT;
              TLS_SERVER_STATE_INJECTIVE] THEN
  MESON_TAC[TLS_SERVER_EVENT_DISTINCT]);;

let TLS_STEP_POST_F1 = prove
 (`!s e s1. tls_post_flight1 s /\ tls_server_step s e s1
            ==> tls_post_flight1 s1`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `s:tls_server_state` (cases "tls_server_state")) THEN
  REWRITE_TAC[tls_post_flight1; TLS_SERVER_STEP_FROM;
              TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE] THEN
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_post_flight1; tls_server_flight2;
                  TLS_SERVER_STATE_DISTINCT] THEN
  TRY(COND_CASES_TAC) THEN
  ASM_REWRITE_TAC[TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE] THEN
  MESON_TAC[TLS_SERVER_STATE_DISTINCT]);;

let TLS_RUN_POST_F1 = prove
 (`!es s s'. tls_server_run s es s' /\ tls_post_flight1 s
             ==> tls_post_flight1 s'`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[TLS_SERVER_RUN_CLAUSES] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[TLS_SERVER_RUN_CLAUSES] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `s1:tls_server_state` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s1:tls_server_state`;
                                  `s':tls_server_state`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TLS_STEP_POST_F1 THEN
      MAP_EVERY EXISTS_TAC [`s:tls_server_state`; `h:tls_server_event`] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN ACCEPT_TAC]]);;

let TLS_POST_F1_NOT_F1 = prove
 (`!s. tls_post_flight1 s ==> ~tls_flight1_state s`,
  GEN_TAC THEN REWRITE_TAC[tls_post_flight1; tls_flight1_state] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[TLS_SERVER_STATE_DISTINCT;
                                 NOT_EXISTS_THM]);;

let TLS_POST_F1_FINISHED = prove
 (`!e r. tls_post_flight1 (tls_server_finished e r)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_server_finished; tls_server_flight2; tls_post_flight1] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let TLS_F1_NONFIN_TAC =
  SUBGOAL_THEN `tls_flight1_state s1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[tls_flight1_state; TLS_SERVER_STATE_INJECTIVE;
                    TLS_SERVER_STATE_DISTINCT] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s1:tls_server_state`;
                                `s':tls_server_state`]) THEN
  ASM_REWRITE_TAC[];;

let TLS_F1_FIN_TAC =
  SUBGOAL_THEN `tls_post_flight1 s1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[TLS_POST_F1_FINISHED]; ALL_TAC] THEN
  MP_TAC(SPECL [`t:tls_server_event list`; `s1:tls_server_state`;
                `s':tls_server_state`] TLS_RUN_POST_F1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP TLS_POST_F1_NOT_F1) THEN
  ASM_REWRITE_TAC[];;

let TLS_RUN_F1_NONHELLO = prove
 (`!es s s'. tls_server_run s es s' /\ tls_flight1_state s /\
             tls_flight1_state s'
             ==> tls_nonhello_events es`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_nonhello_events; ALL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[TLS_SERVER_RUN_CLAUSES] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `s1:tls_server_state` STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2
      (fun th -> STRIP_ASSUME_TAC(REWRITE_RULE[tls_flight1_state] th))
      ASSUME_TAC)) THEN
  REWRITE_TAC[tls_nonhello_events; ALL] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    has_const_named "tls_server_step" (concl th))) THEN
  ASM_REWRITE_TAC[TLS_SERVER_STEP_FROM] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT] THEN
  REWRITE_TAC[GSYM tls_nonhello_events] THENL
   [TLS_F1_NONFIN_TAC; TLS_F1_NONFIN_TAC; TLS_F1_NONFIN_TAC;
    TLS_F1_FIN_TAC; TLS_F1_NONFIN_TAC; TLS_F1_FIN_TAC;
    TLS_F1_NONFIN_TAC; TLS_F1_FIN_TAC]);;

let tls_run_shape1 = new_definition
 `tls_run_shape1 (es:tls_server_event list) <=>
    ?n hs2. es = APPEND (tls_server_retries n)
                  (CONS RecvClientHello (CONS SendServerHello hs2)) /\
                tls_nonhello_events hs2`;;

let tls_run_shape2 = new_definition
 `tls_run_shape2 (es:tls_server_event list) <=>
    (?hs2. es = CONS SendServerHello hs2 /\ tls_nonhello_events hs2) \/
    (?es'. es = CONS SendHelloRetryRequest es' /\ tls_run_shape1 es')`;;

let TLS_RUN_START_F1_AUX = prove
 (`!es. (!s'. tls_server_run S_START es s' /\ tls_flight1_state s'
              ==> tls_run_shape1 es) /\
        (!s'. tls_server_run S_RECVD_CH es s' /\ tls_flight1_state s'
              ==> tls_run_shape2 es)`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[TLS_SERVER_RUN_CLAUSES] THEN CONJ_TAC THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      has_const_named "tls_flight1_state" (concl th))) THEN
    ASM_REWRITE_TAC[tls_flight1_state; TLS_SERVER_STATE_DISTINCT;
                    NOT_EXISTS_THM];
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
                          `s':tls_server_state`] TLS_RUN_F1_NONHELLO) THEN
      ASM_REWRITE_TAC[tls_flight1_state]]]);;

let TLS_RUN_START_F1 = prove
 (`!es s'. tls_server_run S_START es s' /\ tls_flight1_state s'
           ==> ?n hs2. es = APPEND (tls_server_retries n)
                         (CONS RecvClientHello (CONS SendServerHello hs2)) /\
                       tls_nonhello_events hs2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(CONJUNCT1(SPEC `es:tls_server_event list`
                        TLS_RUN_START_F1_AUX)) THEN
  DISCH_THEN(MP_TAC o SPEC `s':tls_server_state`) THEN
  ASM_REWRITE_TAC[tls_run_shape1]);;

let TLS_SH_TYPE_NE = prove
 (`~(tls_msg_server_hello = tls_msg_client_hello) /\
   ~(tls_msg_server_hello = tls_msg_end_of_early_data) /\
   ~(tls_msg_server_hello = tls_msg_certificate) /\
   ~(tls_msg_server_hello = tls_msg_certificate_verify) /\
   ~(tls_msg_server_hello = tls_msg_finished)`,
  REWRITE_TAC[tls_msg_server_hello; tls_msg_client_hello;
              tls_msg_end_of_early_data; tls_msg_certificate;
              tls_msg_certificate_verify; tls_msg_finished] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV));;

let TLS_CERT_EVENT_NOT_HELLO = prove
 (`!(x:(byte list#(byte list#tls_exts)list)option) e.
     tls_server_certificate_event x = SOME e
     ==> ~(e = SendHelloRetryRequest) /\ ~(e = SendServerHello)`,
  GEN_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:(byte list#(byte list#tls_exts)list)option`
                     (cases "option")) THEN
  REWRITE_TAC[tls_server_certificate_event; option_DISTINCT] THEN
  MP_TAC(ISPEC `a:byte list#(byte list#tls_exts)list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:byte list` (X_CHOOSE_THEN
    `cs:(byte list#tls_exts)list` SUBST_ALL_TAC)) THEN
  REWRITE_TAC[tls_server_certificate_event; option_INJ] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]);;

let TLS_EE_EVENT_NOT_HELLO = prove
 (`!(x:tls_exts option) e.
     tls_server_ee_event x = SOME e
     ==> ~(e = SendHelloRetryRequest) /\ ~(e = SendServerHello)`,
  GEN_TAC THEN GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:tls_exts option` (cases "option")) THEN
  REWRITE_TAC[tls_server_ee_event; option_DISTINCT; option_INJ] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT]);;

(* the typed decoder of the ServerHello and the event of a message: a hello *)
(* event is that of a ServerHello, and no other event is                    *)

let TLS_EVENT_OF_SH = prove
 (`!b m e.
     tls_server_event_of b m = SOME e
     ==> ((e = SendHelloRetryRequest \/ e = SendServerHello)
          ==> ?sh. tls_dec_typed tls_msg_server_hello tls_get_server_hello m =
                   SOME sh /\ (e = SendHelloRetryRequest <=> tls_sh_is_hrr sh))
         /\
         (~(e = SendHelloRetryRequest) /\ ~(e = SendServerHello)
          ==> tls_dec_typed tls_msg_server_hello tls_get_server_hello m =
              NONE)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_server_event_of; tls_dec_typed] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `x:byte#byte list` ASSUME_TAC)
   (ISPEC `tls_decode tls_get_handshake m` (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_server_handshake_event; tls_dec_typed_aux;
                    option_DISTINCT];
    MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:byte` (X_CHOOSE_THEN `body:byte list`
      ASSUME_TAC)) THEN
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = `x:byte#byte list`
      then SUBST_ALL_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[tls_server_handshake_event; tls_dec_typed_aux] THEN
    ASM_CASES_TAC `u = tls_msg_server_hello` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      BOOL_CASES_TAC `b:bool` THENL
       [REWRITE_TAC[TLS_SH_TYPE_NE; option_DISTINCT; COND_CLAUSES];
        ALL_TAC] THEN
      REWRITE_TAC[COND_CLAUSES] THEN
      DISJ_CASES_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `sh:tls_server_hello` ASSUME_TAC)
        (ISPEC `tls_decode tls_get_server_hello body` (cases "option")) THENL
       [ASM_REWRITE_TAC[tls_server_hello_event; option_DISTINCT];
        ASM_REWRITE_TAC[tls_server_hello_event; option_DISTINCT] THEN
        STRUCT_CASES_TAC(ISPEC `sh:tls_server_hello`
                               (cases "tls_server_hello")) THEN
        REWRITE_TAC[tls_server_hello_event; option_INJ] THEN
        DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
        REWRITE_TAC[tls_sh_is_hrr; tls_server_hello_random; UNWIND_THM2;
                    option_DISTINCT] THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT] THENL
         [EXISTS_TAC `ServerHello a0 tls_hello_retry_request_random a2 a3
                                  a4 a5` THEN
          REWRITE_TAC[tls_server_hello_random];
          EXISTS_TAC `ServerHello a0 a1 a2 a3 a4 a5` THEN
          ASM_REWRITE_TAC[tls_server_hello_random]]];
      ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th ->
        has_const_named "COND" (concl th))) THEN
      BOOL_CASES_TAC `b:bool` THEN REWRITE_TAC[COND_CLAUSES] THEN
      REPEAT COND_CASES_TAC THEN
      REWRITE_TAC[option_INJ; option_DISTINCT; TLS_SERVER_EVENT_DISTINCT] THEN
      TRY(DISCH_THEN(MP_TAC o MATCH_MP TLS_CERT_EVENT_NOT_HELLO) THEN
          REWRITE_TAC[]) THEN
      TRY(DISCH_THEN(MP_TAC o MATCH_MP TLS_EE_EVENT_NOT_HELLO) THEN
          REWRITE_TAC[]) THEN
      REPEAT STRIP_TAC THEN
      FIRST [ASM_REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT] THEN NO_TAC;
             ASM_MESON_TAC[TLS_SERVER_EVENT_DISTINCT]]]]);;

let TLS_HRR_EVENT = prove
 (`!b m e. tls_hello_retry_request m /\ tls_server_event_of b m = SOME e
           ==> e = SendHelloRetryRequest`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_EVENT_OF_SH) THEN
  UNDISCH_TAC `tls_hello_retry_request m` THEN
  REWRITE_TAC[TLS_HRR_EVAL] THEN
  DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `sh:tls_server_hello` ASSUME_TAC)
   (ISPEC `tls_dec_typed tls_msg_server_hello tls_get_server_hello m`
          (cases "option")) THENL
   [ASM_REWRITE_TAC[tls_opt_all];
    ASM_REWRITE_TAC[tls_opt_all] THEN DISCH_TAC THEN
    ASM_CASES_TAC `e = SendHelloRetryRequest` THENL
     [ASM_REWRITE_TAC[];
      ASM_CASES_TAC `e = SendServerHello` THENL
       [DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[option_INJ; UNWIND_THM1; tls_sh_is_hrr] THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[];
        DISCH_THEN(MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[option_DISTINCT]]]]);;

let TLS_HEVS_CONS_L = prove
 (`!r rs. tls_server_handshake_events (CONS r rs) =
          APPEND (tls_server_record_handshake r)
                 (tls_server_handshake_events rs)`,
  REWRITE_TAC[tls_server_handshake_events; MAP; ITLIST]);;

let TLS_EV_EVENT_MSG = prove
 (`!b m r. tls_ev_event (EvMsg b m) = SOME r
           ==> ?e. tls_server_event_of b m = SOME e /\
                   r = HandshakeEvent e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_ev_event] THEN
  STRUCT_CASES_TAC(ISPEC `tls_server_event_of b m` (cases "option")) THEN
  REWRITE_TAC[tls_opt_map; option_DISTINCT; option_INJ] THEN
  MESON_TAC[]);;

let TLS_EV_EVENT_CCS = prove
 (`!b r. tls_ev_event (EvCcs b) = SOME r
         ==> tls_server_record_handshake r = []`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `b:bool` (cases "bool")) THEN
  REWRITE_TAC[tls_ev_event; option_INJ] THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[tls_server_record_handshake]);;

let TLS_EV_LENGTHS = prove
 (`!tr rs. MAP tls_ev_event tr = MAP SOME rs
           ==> LENGTH (tls_ev_msgs tr) =
               LENGTH (tls_server_handshake_events rs)`,
  LIST_INDUCT_TAC THENL
   [GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; tls_ev_msgs; LENGTH;
                tls_server_handshake_events; ITLIST];
    GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THEN
    STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t':tls_server_record_event list`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o MATCH_MP TLS_EV_EVENT_MSG) THEN
      DISCH_THEN(X_CHOOSE_THEN `e1:tls_server_event` STRIP_ASSUME_TAC) THEN
      ASM_REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS_L;
                      tls_server_record_handshake; LENGTH; APPEND] THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o MATCH_MP TLS_EV_EVENT_CCS) THEN
      DISCH_TAC THEN
      ASM_REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS_L; APPEND]]]);;


let TLS_EV_INDEX = prove
 (`!tr rs k.
     MAP tls_ev_event tr = MAP SOME rs /\ k < LENGTH (tls_ev_msgs tr)
     ==> ?b. tls_server_event_of b (EL k (tls_ev_msgs tr)) =
             SOME (EL k (tls_server_handshake_events rs))`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_ev_msgs; LENGTH; LT]; ALL_TAC] THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `rs:tls_server_record_event list` list_CASES) THENL
   [REWRITE_TAC[MAP; NOT_CONS_NIL]; ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `k:num` num_CASES) THEN
  REWRITE_TAC[MAP; CONS_11] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP TLS_EV_EVENT_MSG) THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:tls_server_event` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS_L; tls_server_record_handshake;
                    APPEND; EL; HD] THEN
    EXISTS_TAC `a0:bool` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP TLS_EV_EVENT_MSG) THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:tls_server_event` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS_L; tls_server_record_handshake;
                    APPEND; EL; TL] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_server_record_event list`;
                                  `n:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SUC n < LENGTH (tls_ev_msgs (CONS (EvMsg a0 a1) t))` THEN
    REWRITE_TAC[tls_ev_msgs; LENGTH; LT_SUC] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP TLS_EV_EVENT_CCS) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS_L; APPEND] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_server_record_event list`;
                                  `0`]) THEN
    UNDISCH_TAC `0 < LENGTH (tls_ev_msgs (CONS (EvCcs a) t))` THEN
    REWRITE_TAC[tls_ev_msgs] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o MATCH_MP TLS_EV_EVENT_CCS) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[tls_ev_msgs; TLS_HEVS_CONS_L; APPEND] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`t':tls_server_record_event list`;
                                  `SUC n`]) THEN
    UNDISCH_TAC `SUC n < LENGTH (tls_ev_msgs (CONS (EvCcs a) t))` THEN
    REWRITE_TAC[tls_ev_msgs] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[]]);;

let TLS_LAST_DEC_ALL_NONE = prove
 (`!(f:byte list->A option) ms.
     (!k. k < LENGTH ms ==> f (EL k ms) = NONE)
     ==> tls_last_dec f ms = NONE`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[tls_last_dec] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `tls_last_dec (f:byte list->A option) t = NONE` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC k`) THEN
    REWRITE_TAC[LENGTH; LT_SUC; EL; TL] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tls_orelse] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
  REWRITE_TAC[LENGTH; LT_0; EL; HD]);;

let TLS_LAST_DEC_INDEX = prove
 (`!(f:byte list->A option) ms j x.
     j < LENGTH ms /\ f (EL j ms) = SOME x /\
     (!k. j < k /\ k < LENGTH ms ==> f (EL k ms) = NONE)
     ==> tls_last_dec f ms = SOME x`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH; LT]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `j:num` num_CASES) THEN
  REWRITE_TAC[tls_last_dec; LENGTH; LT_SUC; EL; HD; TL; LT_0] THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `tls_last_dec (f:byte list->A option) t = NONE`
      (fun th -> ASM_REWRITE_TAC[th; tls_orelse]) THEN
    MATCH_MP_TAC TLS_LAST_DEC_ALL_NONE THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC k`) THEN
    REWRITE_TAC[LENGTH; LT_SUC; EL; TL; LT_0] THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:A`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC k`) THEN
      REWRITE_TAC[LENGTH; LT_SUC; EL; TL] THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[tls_orelse]]]);;

let TLS_LENGTH_RETRIES = prove
 (`!n. LENGTH (tls_server_retries n) = 2 * n`,
  INDUCT_TAC THEN REWRITE_TAC[TLS_SERVER_RETRIES; LENGTH; MULT_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let TLS_HEVS_APPEND = prove
 (`!l1 l2. tls_server_handshake_events (APPEND l1 l2) =
           APPEND (tls_server_handshake_events l1)
                  (tls_server_handshake_events l2)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[APPEND; TLS_HEVS_CONS_L; tls_server_handshake_events; ITLIST;
              MAP] THEN
  ASM_REWRITE_TAC[GSYM tls_server_handshake_events; APPEND_ASSOC] THEN
  REWRITE_TAC[tls_server_handshake_events; ITLIST; MAP; APPEND_NIL]);;

let TLS_MAP_SNOC = prove
 (`!(f:A->B option) l x rs r.
     MAP f (APPEND l [x]) = MAP SOME rs /\ f x = SOME r
     ==> ?rs1. rs = APPEND rs1 [r] /\ MAP f l = MAP SOME rs1`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:B list` list_CASES) THEN
    REWRITE_TAC[APPEND; MAP; NOT_CONS_NIL; CONS_11] THEN
    STRUCT_CASES_TAC(ISPEC `t:B list` list_CASES) THEN
    REWRITE_TAC[MAP; NOT_CONS_NIL; CONS_11; injectivity "option"] THEN
    STRIP_TAC THEN EXISTS_TAC `[]:B list` THEN REWRITE_TAC[APPEND; MAP] THEN
    ASM_MESON_TAC[option_INJ];
    REPEAT GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `rs:B list` list_CASES) THEN
    REWRITE_TAC[APPEND; MAP; NOT_CONS_NIL; CONS_11] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `t':B list`; `r:B`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `rs1:B list` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `CONS (h':B) rs1` THEN ASM_REWRITE_TAC[APPEND; MAP; CONS_11]]);;

let TLS_AFTER_SH_EVENT = prove
 (`!r. tls_srv_after_sh r ==> ?e. r = HandshakeEvent e /\
                                  tls_srv_after_sh (HandshakeEvent e)`,
  GEN_TAC THEN REWRITE_TAC[tls_srv_after_sh] THEN MESON_TAC[]);;

let TLS_NEXT_AFTER_SH_A = prove
 (`!tr r e0.
     tls_srv_next_event tr r /\ tls_ev_event e0 = SOME r /\
     tls_srv_after_sh r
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
                 `r:tls_server_record_event`] TLS_MAP_SNOC) THEN
  REWRITE_TAC[MAP_APPEND; MAP] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `rs:tls_server_record_event list`)) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TLS_AFTER_SH_EVENT) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:tls_server_event` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `r:tls_server_record_event`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    has_const_named "tls_server_run" (concl th))) THEN
  REWRITE_TAC[TLS_HEVS_APPEND; TLS_HEVS_CONS_L; tls_server_record_handshake;
              APPEND; TLS_SERVER_RUN_APPEND; TLS_SERVER_RUN_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `s1:tls_server_state` (CONJUNCTS_THEN2
    ASSUME_TAC (X_CHOOSE_THEN `s2:tls_server_state` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `tls_flight1_state s1` ASSUME_TAC THENL
   [MATCH_MP_TAC TLS_STEP_AFTER_SH THEN
    MAP_EVERY EXISTS_TAC [`e:tls_server_event`; `s2:tls_server_state`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`tls_server_handshake_events rs1`; `s1:tls_server_state`]
               TLS_RUN_START_F1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `hs2:tls_server_event list`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`rs1:tls_server_record_event list`; `n:num`;
                        `hs2:tls_server_event list`] THEN
  ASM_REWRITE_TAC[]);;

let ALL_EL_L = prove
 (`!(P:A->bool) l i. ALL P l /\ i < LENGTH l ==> P (EL i l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ALL; LENGTH; LT]; ALL_TAC] THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `i:num` num_CASES) THEN
  REWRITE_TAC[ALL; LENGTH; EL; HD; TL; LT_SUC; LT_0] THENL
   [STRIP_TAC THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ASM_REWRITE_TAC[]]);;

let EL_1_CONS = prove
 (`!(a:A) b l. EL 1 (CONS a (CONS b l)) = b`,
  REWRITE_TAC[num_CONV `1`; EL; HD; TL]);;

let EL_APPEND_ADD = prove
 (`!(l1:A list) l2 i. EL (LENGTH l1 + i) (APPEND l1 l2) = EL i l2`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; EL; TL] THEN
  ASM_REWRITE_TAC[]);;

let EL_SUC2 = prove
 (`!(a:A) b l i. EL (SUC (SUC i)) (CONS a (CONS b l)) = EL i l`,
  REWRITE_TAC[EL; HD; TL]);;

(* the events of a handshake that is cut before the ServerHello is over:    *)
(* the shape of the events (n retries, a ClientHello, the ServerHello, and   *)
(* events that are not hellos), at an index                                  *)

let TLS_SHAPE_EL_SH = prove
 (`!n hs2. EL (2 * n + 1)
            (APPEND (tls_server_retries n)
               (CONS RecvClientHello (CONS SendServerHello hs2))) =
           SendServerHello`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`tls_server_retries n`;
                 `CONS RecvClientHello (CONS SendServerHello hs2)`; `1`]
                EL_APPEND_ADD) THEN
  REWRITE_TAC[TLS_LENGTH_RETRIES; EL_1_CONS]);;

let TLS_SHAPE_EL_AFTER = prove
 (`!n hs2 d.
     d < LENGTH hs2 /\ tls_nonhello_events hs2
     ==> ~(EL (2 * n + SUC (SUC d))
             (APPEND (tls_server_retries n)
                (CONS RecvClientHello (CONS SendServerHello hs2))) =
           SendHelloRetryRequest) /\
         ~(EL (2 * n + SUC (SUC d))
             (APPEND (tls_server_retries n)
                (CONS RecvClientHello (CONS SendServerHello hs2))) =
           SendServerHello)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`tls_server_retries n`;
                 `CONS RecvClientHello (CONS SendServerHello hs2)`;
                 `SUC (SUC d)`] EL_APPEND_ADD) THEN
  REWRITE_TAC[TLS_LENGTH_RETRIES; EL_SUC2] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`\e. ~(e = RecvClientHello) /\ ~(e = SendHelloRetryRequest) /\
                      ~(e = SendServerHello)`; `hs2:tls_server_event list`;
                 `d:num`] ALL_EL_L) THEN
  ASM_REWRITE_TAC[GSYM tls_nonhello_events] THEN
  BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let TLS_ARITH_IDX = prove
 (`!n m k. 2 * n + 1 < k /\ k < 2 * n + SUC (SUC m)
           ==> ?d. k = 2 * n + SUC (SUC d) /\ d < m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?d. k = (2 * n + 2) + d` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LE_EXISTS] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `d:num` THEN ASM_ARITH_TAC);;

let TLS_NEXT_AFTER_SH_B = prove
 (`!tr rs1 n hs2.
     MAP tls_ev_event tr = MAP SOME rs1 /\
     tls_server_handshake_events rs1 =
       APPEND (tls_server_retries n)
              (CONS RecvClientHello (CONS SendServerHello hs2)) /\
     tls_nonhello_events hs2
     ==> ~(tls_ev_msgs tr = []) /\ tls_sent_sh (tls_ev_msgs tr) /\
         tls_prefix_len (tls_ev_msgs tr)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`]
               TLS_EV_LENGTHS) THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; TLS_LENGTH_RETRIES] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `tls_sent_sh (tls_ev_msgs tr)` ASSUME_TAC THENL
   [REWRITE_TAC[tls_sent_sh] THEN
    MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                  `2 * n + 1`] TLS_EV_INDEX) THEN
    ASM_REWRITE_TAC[TLS_SHAPE_EL_SH] THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `b:bool` MP_TAC) THEN
    DISCH_THEN(MP_TAC o MATCH_MP TLS_EVENT_OF_SH) THEN
    REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT] THEN
    DISCH_THEN(X_CHOOSE_THEN `sh:tls_server_hello` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `sh:tls_server_hello` THEN ASM_REWRITE_TAC[tls_ms_sh] THEN
    MATCH_MP_TAC(ISPECL [`tls_dec_typed tls_msg_server_hello
                                        tls_get_server_hello`;
                         `tls_ev_msgs tr`; `2 * n + 1`;
                         `sh:tls_server_hello`] TLS_LAST_DEC_INDEX) THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `LENGTH (tls_ev_msgs tr) =
                   2 * n + SUC (SUC (LENGTH (hs2:tls_server_event list)))` THEN
      ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`n:num`; `LENGTH (hs2:tls_server_event list)`; `k:num`]
                   TLS_ARITH_IDX) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        UNDISCH_TAC `k < LENGTH (tls_ev_msgs tr)` THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `d:num` STRIP_ASSUME_TAC) THEN
      MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                    `2 * n + SUC (SUC d)`] TLS_EV_INDEX) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `d < LENGTH (hs2:tls_server_event list)` THEN ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `b':bool` MP_TAC) THEN
      DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP TLS_EVENT_OF_SH) THEN
      MP_TAC(SPECL [`n:num`; `hs2:tls_server_event list`; `d:num`]
                   TLS_SHAPE_EL_AFTER) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th])];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP TLS_MS_NONNIL_OF_SENT_SH) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[tls_prefix_len] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `LENGTH (tls_ev_msgs tr) =
                 2 * n + SUC (SUC (LENGTH (hs2:tls_server_event list)))` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[tls_has_hrr] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`; `1`]
               TLS_EV_INDEX) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `2 <= LENGTH (tls_ev_msgs tr)` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:bool` ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_HRR_EVENT o CONJ
    (ASSUME `tls_hello_retry_request (EL 1 (tls_ev_msgs tr))`)) THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[TLS_SERVER_RETRIES; APPEND; EL_1_CONS;
                    TLS_SERVER_EVENT_DISTINCT];
    UNDISCH_TAC `~(n = 0)` THEN
    UNDISCH_TAC `LENGTH (tls_ev_msgs tr) =
                 2 * n + SUC (SUC (LENGTH (hs2:tls_server_event list)))` THEN
    ARITH_TAC]);;

let TLS_NEXT_AFTER_SH = prove
 (`!tr r e0.
     tls_srv_next_event tr r /\ tls_ev_event e0 = SOME r /\
     tls_srv_after_sh r
     ==> ~(tls_ev_msgs tr = []) /\ tls_sent_sh (tls_ev_msgs tr) /\
         tls_prefix_len (tls_ev_msgs tr)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `r:tls_server_record_event`; `e0:tls_ev`]
               TLS_NEXT_AFTER_SH_A) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `rs1:tls_server_record_event list`
    (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `hs2:tls_server_event list`
      STRIP_ASSUME_TAC))) THEN
  MP_TAC(SPECL [`tr:tls_ev list`; `rs1:tls_server_record_event list`;
                `n:num`; `hs2:tls_server_event list`]
               TLS_NEXT_AFTER_SH_B) THEN
  ASM_REWRITE_TAC[]);;
