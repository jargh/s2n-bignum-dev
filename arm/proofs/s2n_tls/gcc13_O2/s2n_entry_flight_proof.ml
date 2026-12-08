(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of four pure lemmas of the write pass of s2n_negotiate_impl (the   *)
(* statements are in s2n_negotiate_impl_write_spec.ml): the entry of the     *)
(* table at the message in flight (S2N_IMW_ENTRY_FLIGHT), the incomplete     *)
(* tail of the handshake bytes and the number of Finished messages at the    *)
(* entries that the server writes (S2N_IMW_HB_NIL), the end of the table and *)
(* the machine in CONNECTED (S2N_IMW_IN_DONE), and the message in flight is  *)
(* not empty (S2N_IMW_FLIGHT_NONNIL).                                        *)
(*                                                                           *)
(* The first three are finite checks over the 22 positions of the rows 35    *)
(* and 51 as in s2n_entry_event_proof.ml (s2n_entry_event_lib.ml). In the    *)
(* first, the equation of the events of the trace with the event e appended  *)
(* to the first mn + 1 entries of the row fixes e as the last event of those *)
(* entries (S2N_ENT_FLIGHT_LAST: it is not a change_cipher_spec record of    *)
(* the client). In the second and third, the state of the machine after the  *)
(* events of the trace is that of the run on the explicit list of the        *)
(* position (S2N_ENT_RUN_OF_TRACE, and S2N_ENT_TRACE_DET: a trace has one    *)
(* state); the server does not read at an entry that it writes, as the state *)
(* is not one that waits for the client, except after the HelloRetryRequest  *)
(* (position 2 of the row 51), where the change_cipher_spec record of the    *)
(* server is owed (S2N_ENT_OWED: the trace is a ClientHello and a            *)
(* HelloRetryRequest, whose message is one, S2N_ENT_ALIGN, and has no        *)
(* change_cipher_spec record of the server); the number of Finished messages *)
(* is that of the state (tls13_server_nfin.ml). The last is by the legality  *)
(* of the trace with the message appended: a message decodes, so it is not   *)
(* empty.                                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib2.ml";;

(* ------------------------------------------------------------------------- *)
(* S2N_IMW_ENTRY_FLIGHT.                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_ENT_NO_RCCS_NOT = prove
 (`!(z:(tls_server_record_event)option).
     ~(z = SOME RecvChangeCipherSpec) ==> tls_no_rccs [z] = [z]`,
  REWRITE_TAC[tls_no_rccs; FILTER] THEN MESON_TAC[]);;

let S2N_ENT_SNOC_LAST = prove
 (`!(l:A list) z m. APPEND l [z] = m ==> ~(m = []) /\ LAST m = z`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[APPEND_EQ_NIL; NOT_CONS_NIL; LAST_APPEND; LAST]);;

let S2N_ENT_FLIGHT_LAST = prove
 (`!(tr:tls_ev list) e (es:tls_server_record_event list).
     tls_no_rccs (MAP tls_ev_event (APPEND tr [e])) = MAP SOME es /\
     ~(tls_ev_event e = SOME RecvChangeCipherSpec)
     ==> ~(es = []) /\ tls_ev_event e = LAST (MAP SOME es)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (ASSUME_TAC o MATCH_MP S2N_ENT_NO_RCCS_NOT)) THEN
  REWRITE_TAC[MAP_APPEND; MAP; S2N_ENT_NO_RCCS_APPEND] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_ENT_SNOC_LAST) THEN
  STRUCT_CASES_TAC(ISPEC `es:tls_server_record_event list` list_CASES) THEN
  REWRITE_TAC[MAP; NOT_CONS_NIL] THEN MESON_TAC[]);;

let S2N_ENT_EV_NOT_RCCS = prove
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

let s2n_ent_flight_case t mn : tactic =
  CONV_TAC S2N_ENT_CONV THEN
  REWRITE_TAC[s2n_ent_rel_th t (mn + 1)] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  (fun (asl,w) ->
    let dj = snd(find (fun (_,th) -> is_disj(concl th)) asl) in
    let eqth = snd(find (fun (_,th) -> is_eq(concl th) &&
      s2n_ent_has_const "tls_no_rccs" (lhs(concl th))) asl) in
    let th1 = MATCH_MP S2N_ENT_FLIGHT_LAST
      (CONJ eqth (MATCH_MP S2N_ENT_EV_NOT_RCCS dj)) in
    ASSUME_TAC (REWRITE_RULE[MAP; LAST; NOT_CONS_NIL] th1) (asl,w)) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 (X_CHOOSE_THEN `m:byte list` SUBST_ALL_TAC)
    SUBST_ALL_TAC o check (fun th -> is_disj(concl th))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[tls_ev_event; S2N_ENT_OPT_MAP_HE;
    S2N_ENT_OPT_MAP_CCS; option_INJ; TLS_SERVER_RECORD_EVENT_DISTINCT]) THEN
  ASM_REWRITE_TAC[injectivity "tls_ev"; tls_ev_event] THEN
  TRY(FIRST_X_ASSUM(fun th ->
        if concl th = `F` then CONTR_TAC th else NO_TAC)) THEN
  TRY(EXISTS_TAC `m:byte list` THEN REWRITE_TAC[]);;

let S2N_IMW_ENTRY_FLIGHT = prove(S2N_IMW_ENTRY_FLIGHT_STMT,
  S2N_ENT_TYPES_TAC s2n_ent_flight_case);;

(* ------------------------------------------------------------------------- *)
(* S2N_IMW_IN_DONE.                                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_ent_indone_case t mn : tactic =
  CONV_TAC S2N_ENT_CONV THEN
  REWRITE_TAC[s2n_ent_rel_th t mn] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  S2N_ENT_GET_TRACE_TAC THEN
  (fun (asl,w) ->
    let trth = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(rator(rator(rator(concl th))))))) =
          "tls_srv_trace"
      with Failure _ -> false) asl) in
    let eqth = snd(find (fun (_,th) -> is_eq(concl th) &&
      s2n_ent_has_const "tls_no_rccs" (lhs(concl th))) asl) in
    let run_th = MATCH_MP S2N_ENT_RUN_OF_TRACE (CONJ trth eqth) in
    let st_th = PURE_REWRITE_RULE s2n_ent_eval_rules run_th in
    let iff_th = MATCH_MP S2N_ENT_DONE_IFF trth in
    (REWRITE_TAC[tls_in_done; iff_th; st_th] THEN
     REWRITE_TAC[TLS_SERVER_STATE_DISTINCT]) (asl,w));;

let S2N_IMW_IN_DONE = prove(S2N_IMW_IN_DONE_STMT,
  S2N_ENT_TYPES_TAC s2n_ent_indone_case);;

(* ------------------------------------------------------------------------- *)
(* S2N_IMW_FLIGHT_NONNIL.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_ENT_DEC_NONNIL = prove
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

let S2N_ENT_LEGAL_LAST = prove
 (`!tr P cfg ss ms b m.
     tls_srv_legal P cfg ss ms (APPEND tr [EvMsg b m])
     ==> ?ms'. tls_srv_ok P cfg ss ms' b m`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[APPEND; tls_srv_legal] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[tls_srv_legal] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]);;

let S2N_IMW_FLIGHT_NONNIL = prove(S2N_IMW_FLIGHT_NONNIL_STMT,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `g:tls_ghost` TLS_GHOST_EX) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_g_tr; tls_g_fl; tls_g_ss;
              tls_g_ri; tls_g_ro; tls_g_R; tls_g_rest; tls_g_S;
              tls_srv_view; TLS_SRV_TRACE_ORDER] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_ENT_LEGAL_LAST) THEN
  REWRITE_TAC[tls_srv_ok] THEN
  DISCH_THEN(X_CHOOSE_THEN `ms':(byte list)list` MP_TAC) THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_ENT_OPT_ALL_SOME) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_ENT_DEC_NONNIL o
    check (fun th -> is_eq(concl th) &&
      s2n_ent_has_const "tls_decode" (lhs(concl th)))) THEN
  REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* S2N_IMW_HB_NIL.                                                           *)
(* ------------------------------------------------------------------------- *)

let s2n_ent_hbnil_case t mn : tactic =
  CONV_TAC S2N_ENT_CONV THEN
  REWRITE_TAC[s2n_ent_rel_th t mn] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  S2N_ENT_GET_TRACE_TAC THEN
  (fun (asl,w) ->
    let trth = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(rator(rator(rator(concl th))))))) =
          "tls_srv_trace"
      with Failure _ -> false) asl) in
    let eqth = snd(find (fun (_,th) -> is_eq(concl th) &&
      s2n_ent_has_const "tls_no_rccs" (lhs(concl th))) asl) in
    let headth = snd(find (fun (_,th) ->
      try fst(dest_const(rator(rator(rator(concl th))))) = "tls_head_ok"
      with Failure _ -> false) asl) in
    let exitth = snd(find (fun (_,th) -> is_neg(concl th) &&
      s2n_ent_has_const "tls_srv_exit" (concl th)) asl) in
    let st = rand(concl trth) in
    let st_th = PURE_REWRITE_RULE s2n_ent_eval_rules
      (MATCH_MP S2N_ENT_RUN_OF_TRACE (CONJ trth eqth)) in
    let nfin_th = MATCH_MP TLS_SRV_TRACE_NFIN_CONNECTED trth in
    let owed_tm = `tls_hrr_ccs_owed (tls_g_tr g)` in
    let nw = REWRITE_CONV[tls_srv_waits; st_th; TLS_SERVER_STATE_DISTINCT]
      (mk_neg(mk_comb(`tls_srv_waits`,st))) in
    let disj =
      if rand(concl nw) = `T` then DISJ1 (EQT_ELIM nw) owed_tm
      else DISJ2 (mk_neg(mk_comb(`tls_srv_waits`,st)))
                 (MATCH_MP S2N_ENT_OWED (CONJ trth eqth)) in
    let nr = MATCH_MP S2N_ENT_NOT_READS (CONJ trth disj) in
    let hb = MATCH_MP S2N_ENT_HB_GEN (CONJ headth (CONJ exitth nr)) in
    (CONJ_TAC THENL
      [ACCEPT_TAC hb;
       REWRITE_TAC[nfin_th; st_th; TLS_SERVER_STATE_DISTINCT]]) (asl,w));;

let S2N_IMW_HB_NIL = prove(S2N_IMW_HB_NIL_STMT,
  S2N_ENT_TYPES_TAC s2n_ent_hbnil_case);;
