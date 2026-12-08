(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_ENT_READS (s2n_entry_reads_spec.ml): at each of the 22       *)
(* positions of the rows 35 and 51 whose entry has the writer 'C' the events *)
(* of the trace without the client's change_cipher_spec records are an       *)
(* explicit list (s2n_ent_rel_th), the machine is in S_START or              *)
(* S_WAIT_FINISHED after them (the run on the list, S2N_ENT_RUN_OF_TRACE,    *)
(* and the uniqueness of the state of a trace), and the server's             *)
(* change_cipher_spec record is not owed: the list has it (position 3, 4     *)
(* and 10 of the row 51, 7 and 8 of the row 35) or has no two handshake      *)
(* events (the first position of both rows).                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_reads_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib2.ml";;

let s2n_ent_reads_case t mn : tactic =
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
    let flth = snd(find (fun (_,th) ->
      try lhs(concl th) = `tls_g_fl g` with Failure _ -> false) asl) in
    let st = rand(concl trth) in
    let es = rand(rand(concl eqth)) in
    let st_th = PURE_REWRITE_RULE s2n_ent_eval_rules
      (MATCH_MP S2N_ENT_RUN_OF_TRACE (CONJ trth eqth)) in
    let w_th = EQT_ELIM(REWRITE_CONV[tls_srv_waits; st_th;
                 TLS_SERVER_STATE_DISTINCT; TLS_SERVER_STATE_INJECTIVE]
                 (mk_comb(`tls_srv_waits`,st))) in
    let inw = EXISTS (`?st. tls_srv_trace P cfg (tls_g_ss g) (tls_g_tr g) st
                           /\ tls_srv_waits st`, st) (CONJ trth w_th) in
    let memc = mk_comb(mk_comb(`MEM:tls_server_record_event->
                       (tls_server_record_event)list->bool`,
                       `SendChangeCipherSpec`),es) in
    let nowed =
      let mth = REWRITE_CONV[MEM; TLS_SERVER_RECORD_EVENT_DISTINCT;
                             TLS_SERVER_RECORD_EVENT_INJECTIVE;
                             TLS_SERVER_EVENT_DISTINCT] memc in
      if rand(concl mth) = `T` then
        MATCH_MP S2N_ENT_NOT_OWED_A (CONJ eqth (EQT_ELIM mth))
      else
        let lth = REWRITE_CONV[S2N_ENT_EVENTS_NIL; TLS_HEVS_CONS;
                    tls_server_record_handshake; APPEND; LENGTH]
          (mk_comb(`LENGTH:(tls_server_event)list->num`,
             mk_comb(`tls_server_handshake_events`,es))) in
        let lth2 = CONV_RULE(RAND_CONV NUM_REDUCE_CONV) lth in
        let lne = EQT_ELIM(REWRITE_CONV[lth2; ARITH]
          (mk_neg(mk_eq(lhs(concl lth2),`2`)))) in
        MATCH_MP S2N_ENT_NOT_OWED_B (CONJ trth (CONJ eqth lne)) in
    (REWRITE_TAC[tls_srv_reads] THEN
     REPEAT CONJ_TAC THENL
      [ACCEPT_TAC flth;
       REWRITE_TAC[tls_in_wait] THEN ACCEPT_TAC inw;
       ACCEPT_TAC nowed]) (asl,w));;

let S2N_ENT_READS = prove(S2N_ENT_READS_STMT,
  S2N_ENT_TYPES_TAC s2n_ent_reads_case);;
