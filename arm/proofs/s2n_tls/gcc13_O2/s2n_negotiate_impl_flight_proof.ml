(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE MESSAGE IN FLIGHT AT THE LOOP BODY OF s2n_negotiate_impl: the proof   *)
(* of S2N_IMR_FLIGHT_SENDER (s2n_negotiate_impl_loop_spec.ml): at a head of  *)
(* the loop with an event in flight, the entry of the table of the           *)
(* handshake type (35 or 51) at the message number is one that the server    *)
(* writes (the writer 'S', 83).                                              *)
(*                                                                           *)
(* The head has at most one event in flight and it is an event of the        *)
(* server (tls_head_ok), and the events of the trace and of the trace with   *)
(* the event appended are those of the first mn and the first mn + 1 entries *)
(* of the row (s2n_rel_progress, without the client's change_cipher_spec     *)
(* records). The proof is a finite check over the positions of the two rows  *)
(* as in s2n_entry_flight_proof.ml (the libraries s2n_entry_event_lib.ml):   *)
(* at an entry that the server writes there is nothing to show; at the end   *)
(* of the messages (no events) and at an entry of the client the two         *)
(* equations give that the event appended is the event that the entry        *)
(* contributes (or none), which cannot be an event of the server: the events *)
(* of the messages that the server sends are Send events.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_loop_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib2.ml";;

(* ------------------------------------------------------------------------- *)
(* Events of the server.                                                     *)
(* ------------------------------------------------------------------------- *)

(* an event of the server that is not the client's change_cipher_spec *)
let S2N_IMR_ENT_NO_RCCS_NOT = prove
 (`!(z:(tls_server_record_event)option).
     ~(z = SOME RecvChangeCipherSpec) ==> tls_no_rccs [z] = [z]`,
  REWRITE_TAC[tls_no_rccs; FILTER] THEN MESON_TAC[]);;

let S2N_IMR_ENT_EV_NOT_RCCS = prove
 (`!e. ((?m. e = EvMsg F m) \/ e = EvCcs F)
       ==> ~(tls_ev_event e = SOME RecvChangeCipherSpec)`,
  GEN_TAC THEN
  DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `m:byte list` SUBST1_TAC)
    SUBST1_TAC) THENL
   [REWRITE_TAC[tls_ev_event] THEN
    SPEC_TAC(`tls_server_event_of F m`,`w:tls_server_event option`) THEN
    GEN_TAC THEN
    STRUCT_CASES_TAC(ISPEC `w:tls_server_event option` (cases "option")) THEN
    REWRITE_TAC[tls_opt_map; option_DISTINCT; option_INJ;
                TLS_SERVER_RECORD_EVENT_DISTINCT];
    REWRITE_TAC[tls_ev_event; option_INJ;
                TLS_SERVER_RECORD_EVENT_DISTINCT]]);;


(* ------------------------------------------------------------------------- *)
(* The events of the messages that the server sends are Send events.         *)
(* ------------------------------------------------------------------------- *)

(* the events of the messages that the server sends are Send events *)
let S2N_IMR_SH_EVENT_SENT = prove
 (`!x y. tls_server_hello_event x = SOME y
         ==> y = SendHelloRetryRequest \/ y = SendServerHello`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_server_hello_event; option_DISTINCT] THEN
  MATCH_MP_TAC tls_server_hello_INDUCT THEN
  REWRITE_TAC[tls_server_hello_event] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_INJ] THEN MESON_TAC[]);;

let S2N_IMR_EE_EVENT_SENT = prove
 (`!x y. tls_server_ee_event x = SOME y ==> ?b. y = SendEncryptedExtensions b`,
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:tls_exts option` (cases "option")) THEN
  REWRITE_TAC[tls_server_ee_event; option_DISTINCT; option_INJ] THEN
  GEN_TAC THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  REWRITE_TAC[injectivity "tls_server_event"; S2N_ENT_EX_EQ2]);;

let S2N_IMR_EVENT_OF_SENT = prove
 (`!m y. tls_server_event_of F m = SOME y
         ==> y = SendHelloRetryRequest \/ y = SendServerHello \/
             (?b. y = SendEncryptedExtensions b) \/
             y = SendCertificateRequest \/ y = SendCertificate \/
             y = SendCertificateVerify \/ y = SendFinished`,
  GEN_TAC THEN REWRITE_TAC[tls_server_event_of] THEN
  SPEC_TAC(`tls_decode tls_get_handshake m`,`xo:(byte#byte list)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_server_handshake_event;
              option_DISTINCT] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT; option_INJ] THEN
  TRY(DISCH_THEN(fun th -> MP_TAC(MATCH_MP S2N_IMR_SH_EVENT_SENT th))) THEN
  TRY(DISCH_THEN(fun th -> MP_TAC(MATCH_MP S2N_IMR_EE_EVENT_SENT th))) THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The finite check: the entry of the row at the position of an event that   *)
(* the server appended to the trace is one that the server writes.           *)
(* ------------------------------------------------------------------------- *)

let S2N_IMR_FSEND_E_STMT =
 `!(t:num) (mn:num) (tr:tls_ev list) (e:tls_ev).
    (t = 35 \/ t = 51) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    s2n_rel_progress 2 t mn tr /\
    s2n_rel_progress 2 t (mn + 1) (APPEND tr [e]) /\
    ((?m. e = EvMsg F m) \/ e = EvCcs F)
    ==> tls13_sm_writer_gcc13_O2 (EL mn (tls13_handshake_row_gcc13_O2 t)) =
        83`;;

let s2n_imr_fsend_case t mn : tactic =
  CONV_TAC S2N_ENT_CONV THEN
  REWRITE_TAC[s2n_ent_rel_th t mn; s2n_ent_rel_th t (mn + 1)] THEN
  REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  (fun (asl,w) ->
    let dj = snd(find (fun (_,th) -> is_disj(concl th)) asl) in
    let nr = MATCH_MP S2N_IMR_ENT_NO_RCCS_NOT
               (MATCH_MP S2N_IMR_ENT_EV_NOT_RCCS dj) in
    let isno th = is_eq(concl th) &&
                  s2n_ent_has_const "tls_no_rccs" (lhs(concl th)) in
    let eqA = snd(find (fun (_,th) -> isno th &&
      not (s2n_ent_has_const "APPEND" (lhs(concl th)))) asl) in
    let eqB = snd(find (fun (_,th) -> isno th &&
      s2n_ent_has_const "APPEND" (lhs(concl th))) asl) in
    let eqB1 = REWRITE_RULE[MAP_APPEND; MAP; S2N_ENT_NO_RCCS_APPEND; eqA; nr]
                 eqB in
    let eqB2 = REWRITE_RULE[APPEND; MAP; CONS_11; NOT_CONS_NIL] eqB1 in
    ASSUME_TAC eqB2 (asl,w)) THEN
  TRY(FIRST_X_ASSUM(fun th ->
        if concl th = `F` then CONTR_TAC th else NO_TAC)) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC)
    SUBST_ALL_TAC o check (fun th -> is_disj(concl th))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_ev_event; S2N_ENT_OPT_MAP_HE;
    S2N_ENT_OPT_MAP_CCS; option_INJ; TLS_SERVER_RECORD_EVENT_DISTINCT]) THEN
  TRY(FIRST_X_ASSUM(fun th ->
        if concl th = `F` then CONTR_TAC th else NO_TAC)) THEN
  FIRST_X_ASSUM(fun th ->
    if s2n_ent_has_const "tls_server_event_of" (concl th)
    then MP_TAC(MATCH_MP S2N_IMR_EVENT_OF_SENT th) else NO_TAC) THEN
  REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT];;

let S2N_IMR_FSEND_E = prove(S2N_IMR_FSEND_E_STMT,
  S2N_ENT_TYPES_TAC s2n_imr_fsend_case);;

(* ------------------------------------------------------------------------- *)
(* The statement of the loop spec.                                           *)
(* ------------------------------------------------------------------------- *)

(* the flight of the head is one event of the server (tls_head_ok); with the *)
(* two equations of the position (before and after the entry) the entry is  *)
(* one that the server writes                                                *)
let S2N_IMR_FLIGHT_SENDER = prove(S2N_IMR_FLIGHT_SENDER_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    has_const_named "tls_head_ok" (concl th))) THEN
  REWRITE_TAC[tls_head_ok] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:tls_ev` (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  RULE_ASSUM_TAC(fun th ->
    if has_const_named "s2n_rel_progress" (concl th) &&
       has_const_named "APPEND" (concl th)
    then REWRITE_RULE[ASSUME `tls_g_fl g = [e:tls_ev]`] th else th) THEN
  MP_TAC(SPECL [`t:num`; `mn:num`; `tls_g_tr g`; `e:tls_ev`]
               S2N_IMR_FSEND_E) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN ACCEPT_TAC]);;
