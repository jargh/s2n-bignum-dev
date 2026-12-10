(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_L972_ENT_CLASS (s2n_l972_ent_class_spec.ml): the class of    *)
(* the entry of the tables at the event of the server in flight. At each of  *)
(* the 22 positions of the rows 35 and 51 the two relations to the row are   *)
(* evaluated (s2n_entry_event_lib.ml): the events of the trace are those of  *)
(* the first mn entries and the events of the trace with e appended are      *)
(* those of the first mn + 1 entries. Without the change_cipher_spec         *)
(* records of the client (which the relation does not compare) the second    *)
(* list is the first with the event of e appended (S2N_L972_ENT_STEP), and   *)
(* the equation of the two explicit lists gives the event of e: a position   *)
(* whose entry adds no event (the change_cipher_spec record of the client)   *)
(* gives a false equation; a position of the client gives the event of a     *)
(* received message, which a message sent by the server never has            *)
(* (S2N_L972_SENT_IS_SEND: the events of the messages that the server sends  *)
(* are among the seven sent events), and the event of a change_cipher_spec   *)
(* record that is a sent record is not that of a message.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_ent_class_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib2.ml";;

(* the events of the messages that the server sends are send events *)
let S2N_L972_SH_IS_SEND = prove
 (`!x e. tls_server_hello_event x = SOME e
         ==> e = SendHelloRetryRequest \/ e = SendServerHello`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_server_hello_event; option_DISTINCT] THEN
  MATCH_MP_TAC tls_server_hello_INDUCT THEN
  REWRITE_TAC[tls_server_hello_event] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[option_INJ] THEN MESON_TAC[]);;

let S2N_L972_EE_IS_SEND = prove
 (`!x e. tls_server_ee_event x = SOME e
         ==> ?b. e = SendEncryptedExtensions b`,
  REWRITE_TAC[FORALL_OPTION_THM; tls_server_ee_event; option_DISTINCT;
              option_INJ] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[injectivity "tls_server_event"] THEN
  W(fun (asl,w) -> EXISTS_TAC (lhand(snd(dest_exists w)))) THEN
  REWRITE_TAC[]);;

let S2N_L972_SENT_IS_SEND = prove
 (`!m e. tls_server_event_of F m = SOME e
         ==> e = SendHelloRetryRequest \/ e = SendServerHello \/
             (?b. e = SendEncryptedExtensions b) \/
             e = SendCertificateRequest \/ e = SendCertificate \/
             e = SendCertificateVerify \/ e = SendFinished`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_server_event_of] THEN
  SPEC_TAC(`tls_decode tls_get_handshake m`,`xo:(byte#byte list)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_server_handshake_event;
              option_DISTINCT] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THENL
   [DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP S2N_L972_SH_IS_SEND) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `b:bool` ASSUME_TAC o
               MATCH_MP S2N_L972_EE_IS_SEND) THEN
    DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN EXISTS_TAC `b:bool` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[option_INJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[];
    REWRITE_TAC[option_INJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[];
    REWRITE_TAC[option_INJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[];
    REWRITE_TAC[option_INJ] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[];
    REWRITE_TAC[option_DISTINCT]]);;

(* the events of the trace with the event e appended *)
let S2N_L972_NO_RCCS_NOT = prove
 (`!(z:(tls_server_record_event)option).
     ~(z = SOME RecvChangeCipherSpec) ==> tls_no_rccs [z] = [z]`,
  REWRITE_TAC[tls_no_rccs; FILTER] THEN MESON_TAC[]);;

let S2N_L972_EV_NOT_RCCS = prove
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

let S2N_L972_ENT_STEP = prove
 (`!(tr:tls_ev list) e (es0:tls_server_record_event list) es1.
     tls_no_rccs (MAP tls_ev_event tr) = MAP SOME es0 /\
     tls_no_rccs (MAP tls_ev_event (APPEND tr [e])) = MAP SOME es1 /\
     ~(tls_ev_event e = SOME RecvChangeCipherSpec)
     ==> APPEND (MAP SOME es0) [tls_ev_event e] = MAP SOME es1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    (ASSUME_TAC o MATCH_MP S2N_L972_NO_RCCS_NOT))) THEN
  REWRITE_TAC[MAP_APPEND; MAP; S2N_ENT_NO_RCCS_APPEND] THEN
  ASM_REWRITE_TAC[]);;

(* the position t, mn of the rows: the equation of the explicit lists of the *)
(* events gives the event of e, and the cases of e are closed or reduced to  *)
(* the witness of the message                                                *)
let s2n_l972_class_case t mn : tactic =
  CONV_TAC S2N_ENT_CONV THEN
  REWRITE_TAC[s2n_ent_rel_th t mn; s2n_ent_rel_th t (mn + 1)] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  (fun (asl,w) ->
    let dj = snd(find (fun (_,th) -> is_disj(concl th)) asl) in
    let eqs = filter (fun (_,th) -> is_eq(concl th) &&
      s2n_ent_has_const "tls_no_rccs" (lhs(concl th))) asl in
    let has_app th = s2n_ent_has_const "APPEND" (lhs(concl th)) in
    let eq1 = snd(find (fun (_,th) -> has_app th) eqs) in
    let eq0 = snd(find (fun (_,th) -> not (has_app th)) eqs) in
    let st = MATCH_MP S2N_L972_ENT_STEP
      (end_itlist CONJ [eq0; eq1; MATCH_MP S2N_L972_EV_NOT_RCCS dj]) in
    ASSUME_TAC (REWRITE_RULE[MAP; APPEND; CONS_11; option_INJ; NOT_CONS_NIL;
                  TLS_SERVER_RECORD_EVENT_DISTINCT] st) (asl,w)) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2
    (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC) SUBST_ALL_TAC o
    check (fun th -> is_disj(concl th))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_ev_event; S2N_ENT_OPT_MAP_HE;
    S2N_ENT_OPT_MAP_CCS; option_INJ; TLS_SERVER_RECORD_EVENT_DISTINCT]) THEN
  TRY(FIRST_X_ASSUM(fun th ->
        if concl th = `F` then CONTR_TAC th else NO_TAC)) THEN
  TRY(FIRST_X_ASSUM(fun th ->
        if s2n_ent_has_const "tls_server_event_of" (concl th) then
          MP_TAC(MATCH_MP S2N_L972_SENT_IS_SEND th) THEN
          REWRITE_TAC[TLS_SERVER_EVENT_DISTINCT;
                      injectivity "tls_server_event"]
        else NO_TAC)) THEN
  TRY(TRY DISCH_TAC THEN
      FIRST [REWRITE_TAC[] THEN NO_TAC;
             EXISTS_TAC `m:byte list` THEN REWRITE_TAC[]]);;

let S2N_L972_ENT_CLASS = prove(S2N_L972_ENT_CLASS_STMT,
  S2N_ENT_TYPES_TAC s2n_l972_class_case);;
