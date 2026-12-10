(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* NO PROTECTED RECORD IS READ BEFORE THE SERVER'S FINISHED (D1b-xv, a249):  *)
(* the pure lemmas about the last conjunct of s2n_int_misc,                  *)
(*                                                                           *)
(*   s2n_int_noprot g <=> tls_nfin (tls_ev_msgs (tls_g_tr g)) = 0            *)
(*                        ==> FILTER tls_rec_prot (tls_g_ri g) = [],         *)
(*                                                                           *)
(* for the proofs that build the invariant at a new ghost state:             *)
(*  - S2N_NOPROT_FIELDS: the predicate on a ghost state in pieces;           *)
(*  - S2N_NOPROT_OF_MISC: it is a conjunct of s2n_int_misc;                 *)
(*  - S2N_NOPROT_SAME: it does not depend on the flight, the records         *)
(*    written, the bytes read and sent and the shared secret (the handlers   *)
(*    that do not read a record keep it: their ghost state has the same     *)
(*    trace and the same records read);                                      *)
(*  - S2N_NOPROT_MSGS: messages appended to the trace (a handler adds the    *)
(*    message in flight to the trace at the end of the iteration of the      *)
(*    write pass; a received message joins the trace): the number of         *)
(*    Finished messages can only grow, so the premise is no more often true; *)
(*  - S2N_NOPROT_READ: records read (the read driver at an outcome that      *)
(*    reads records): while the trace has no Finished message the new        *)
(*    records are plaintext. An ok outcome of the record read at that point  *)
(*    is a record of the null cipher (the client's read parameters are the   *)
(*    initial ones: s2n_int_misc, s2n_int_suite, s2n_lib_init), which the    *)
(*    parse accepts only for the types of a plaintext record (the type 23    *)
(*    with the null cipher is S2N_ERR_DECRYPT, a failure of the read);       *)
(*  - S2N_NOPROT_ALL: the form with the list of the records read;            *)
(*  - S2N_NOPROT_READ1: one record TlsRec t d prot read (the form of the     *)
(*    records of the read driver): while the trace has no Finished message   *)
(*    the record is not protected, prot = F.                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let S2N_NOPROT_FIELDS = prove
 (`!ss tr fl ri ro R rest S inp.
     s2n_int_noprot (TlsGhost ss tr fl ri ro R rest S inp) <=>
     (tls_nfin (tls_ev_msgs tr) = 0 ==> FILTER tls_rec_prot ri = [])`,
  REWRITE_TAC[s2n_int_noprot; tls_g_tr; tls_g_ri]);;

let S2N_NOPROT_OF_MISC = prove
 (`!(conn:int64) (g:tls_ghost) (s:armstate).
     s2n_int_misc conn g s ==> s2n_int_noprot g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_int_misc; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> ACCEPT_TAC(last(CONJUNCTS th))));;

let S2N_NOPROT_SAME = prove
 (`!ss ss' tr fl fl' ri ro ro' R R' rest rest' S S' inp inp'.
     s2n_int_noprot (TlsGhost ss' tr fl' ri ro' R' rest' S' inp') <=>
     s2n_int_noprot (TlsGhost ss tr fl ri ro R rest S inp)`,
  REWRITE_TAC[S2N_NOPROT_FIELDS]);;

let S2N_NOPROT_MSGS = prove
 (`!ss ss' tr (e:tls_ev) fl fl' ri ro ro' R R' rest rest' S S' inp inp'.
     s2n_int_noprot (TlsGhost ss tr fl ri ro R rest S inp)
     ==> s2n_int_noprot (TlsGhost ss' (APPEND tr [e]) fl' ri ro' R' rest' S'
                                  inp')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_NOPROT_FIELDS] THEN
  REWRITE_TAC[TLS_EV_MSGS_APPEND; tls_nfin; FILTER_APPEND; LENGTH_APPEND] THEN
  STRIP_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `LENGTH (FILTER (\m:byte list. ~(m = []) /\
                                  HD m = tls_msg_finished) (tls_ev_msgs tr)) +
               LENGTH (FILTER (\m:byte list. ~(m = []) /\
                                  HD m = tls_msg_finished)
                        (tls_ev_msgs [e])) = 0` THEN
  REWRITE_TAC[tls_nfin] THEN ARITH_TAC);;

let S2N_NOPROT_ALL = prove
 (`!(rs:tls_rec list). ALL (\r. ~tls_rec_prot r) rs <=>
                       FILTER tls_rec_prot rs = []`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; FILTER] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[NOT_CONS_NIL]);;

let S2N_NOPROT_READ = prove
 (`!ss ss' tr fl fl' ri (rs:tls_rec list) ro ro' R R' rest rest' S S' inp inp'.
     s2n_int_noprot (TlsGhost ss tr fl ri ro R rest S inp) /\
     (tls_nfin (tls_ev_msgs tr) = 0 ==> ALL (\r. ~tls_rec_prot r) rs)
     ==> s2n_int_noprot (TlsGhost ss' tr fl' (APPEND ri rs) ro' R' rest' S'
                                  inp')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_NOPROT_FIELDS; FILTER_APPEND; APPEND_EQ_NIL;
              S2N_NOPROT_ALL] THEN
  CONV_TAC TAUT);;

let S2N_NOPROT_READ1 = prove
 (`!ss ss' tr fl fl' ri t (d:byte list) (prot:bool) ro ro' R R' rest rest'
    S S' inp inp'.
     s2n_int_noprot (TlsGhost ss tr fl ri ro R rest S inp) /\
     (tls_nfin (tls_ev_msgs tr) = 0 ==> ~prot)
     ==> s2n_int_noprot (TlsGhost ss' tr fl' (APPEND ri [TlsRec t d prot])
                                  ro' R' rest' S' inp')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_NOPROT_FIELDS; FILTER_APPEND] THEN
  REWRITE_TAC[FILTER; tls_rec_prot] THEN
  ASM_CASES_TAC `prot:bool` THEN
  ASM_REWRITE_TAC[APPEND_NIL; NOT_CONS_NIL; APPEND_EQ_NIL] THEN
  CONV_TAC TAUT);;
