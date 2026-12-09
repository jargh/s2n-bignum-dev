(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE EXIT CLASS OF THE CLOSE_NOTIFY IN THE PIECE T21 OF                    *)
(* s2n_handshake_read_io, PROVED.                                            *)
(*                                                                           *)
(* S2N_RT21_CLOSE_STMT of s2n_rio_t21_spec.ml: an alert record of two bytes  *)
(* whose description is 0 (close_notify), read by the driver from the head   *)
(* state of the abstract machine (the server waits for the client), is in    *)
(* the exit class X13 of the abstract machine (tls_x13 of                    *)
(* common/tls13_server_machine.ml), and so the driver may leave through the  *)
(* escape disjunct of its postcondition at the state where the callbacks'    *)
(* region has the input left and the bytes sent of the ghost state of the    *)
(* record. The tie of the record (s2n_rio_tie of rdok) gives the bytes of    *)
(* the record read, as a plaintext record or as a record that the client     *)
(* handshake traffic key opens (tls_close_notify_rec of X13); the view of    *)
(* the head state is extended by the bytes consumed (TLS_VIEW_MORE) and      *)
(* TLS_X13_OF_VIEW gives the exit; S2N_RRS_ESCAPE (s2n_rrs_pure.ml) turns    *)
(* the exit into the escape of the driver with k bytes consumed.             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t21_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_pure.ml";;

let S2N_RT21C_NPROT = prove
 (`!ri. s2n_rio_nprot ri = tls_n_prot ri`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_rio_nprot; tls_n_prot] THEN
  STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
  ASM_REWRITE_TAC[s2n_rio_nprot; tls_n_prot]);;

let S2N_RT21C_LIST2 = prove
 (`!(d:byte list). LENGTH d = 2 /\ EL 1 d = word 0
                   ==> ?lv:byte. d = [lv; word 0]`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `LENGTH (d:byte list) = 2` THEN
  REWRITE_TAC[TWO; ONE; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:byte` (X_CHOOSE_THEN `t:byte list`
    (CONJUNCTS_THEN2 SUBST_ALL_TAC
      (X_CHOOSE_THEN `b:byte` (X_CHOOSE_THEN `t2:byte list`
        (CONJUNCTS_THEN2 SUBST_ALL_TAC SUBST_ALL_TAC)))))) THEN
  UNDISCH_TAC `EL 1 [a:byte; b] = word 0` THEN
  REWRITE_TAC[ONE; EL; TL; HD] THEN DISCH_TAC THEN
  EXISTS_TAC `a:byte` THEN ASM_REWRITE_TAC[]);;

(* the bytes consumed so far are the bytes of the record of the new state *)
let S2N_RT21C_G1_R = prove
 (`!(g:tls_ghost) ty d p k.
     tls_g_R (s2n_rio_g1 g ty d p k) =
     APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g))`,
  REWRITE_TAC[s2n_rio_g1; tls_g_R]);;

(* the exit class of the bytes read *)
let S2N_RT21C_EXIT = prove
 (`!P cfg (g:tls_ghost) (ty:byte) (d:byte list) (p:bool) (k:num).
     tls_inv_abs P cfg g /\ tls_srv_reads P cfg g /\
     tls_g_S g = tls_g_wire P g /\ s2n_rio_tie P g ty d p k /\
     ty = word 21 /\ LENGTH d = 2 /\ EL 1 d = word 0
     ==> tls_srv_exit P cfg
           (APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g))) (tls_g_S g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`] S2N_RRS_HD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPEC `SUB_LIST(0,k) (tls_g_inp g)` o
    MATCH_MP TLS_VIEW_MORE o check (fun th ->
      can (find_term (fun t -> t = `tls_srv_view`)) (concl th))) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g`; `tls_g_tr g`;
    `tls_g_ri g`; `tls_g_ro g`;
    `APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g))`;
    `APPEND (tls_g_rest g) (SUB_LIST(0,k) (tls_g_inp g))`; `[]:byte list`;
    `tls_g_S g`; `tls_g_S g`; `st:tls_server_state`] TLS_X13_OF_VIEW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[APPEND_NIL] THEN FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(SPEC `d:byte list` S2N_RT21C_LIST2) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `lv:byte` SUBST_ALL_TAC) THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o
        check (fun th -> concl th = `ty:byte = word 21`)) THEN
      UNDISCH_TAC `s2n_rio_tie P g (word 21:byte) [lv:byte; word 0] p k` THEN
      REWRITE_TAC[s2n_rio_tie] THEN
      ASM_CASES_TAC `p:bool` THEN ASM_REWRITE_TAC[] THENL
       [DISCH_TAC THEN MATCH_MP_TAC TLS_CLOSE_NOTIFY_PROT THEN
        EXISTS_TAC `lv:byte` THEN
        RULE_ASSUM_TAC(REWRITE_RULE[S2N_RT21C_NPROT]) THEN
        FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN(X_CHOOSE_THEN `v:int16` SUBST1_TAC) THEN
        MATCH_ACCEPT_TAC TLS_CLOSE_NOTIFY_PLAIN];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `[]:byte list` THEN
      REWRITE_TAC[APPEND_NIL]];
    DISCH_THEN ACCEPT_TAC]);;

(* the facts of rdok that the escape needs *)
let S2N_RT21C_RDOK_TIE = prove
 (list_mk_forall(frees s2n_rt21_rdok,
    mk_imp(s2n_rt21_rdok,
      parse_term
       "s2n_rio_tie P (g:tls_ghost) (ty:byte) (d:byte list) (p:bool) (k:num)
        /\\ k <= LENGTH (tls_g_inp g)")),
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_rio_rdok] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_RT21_CLOSE_PROVED = prove(S2N_RT21_CLOSE_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_ASSUM(fun rd ->
    if has_const_named "s2n_rio_rdok" (concl rd) &&
       not(is_conj(concl rd))
    then STRIP_ASSUME_TAC(MATCH_MP S2N_RT21C_RDOK_TIE rd)
    else NO_TAC) THEN
  MATCH_MP_TAC S2N_RRS_ESCAPE THEN EXISTS_TAC `k:num` THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP S2N_RRS_FL_NIL th)) THEN REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC S2N_RT21C_EXIT THEN EXISTS_TAC `ty:byte` THEN
    EXISTS_TAC `d:byte list` THEN EXISTS_TAC `p:bool` THEN
    ASM_REWRITE_TAC[];
    UNDISCH_TAC `inpf (read (memory :> bytes(io,iol)) s') =
                 tls_g_inp (s2n_rio_g1 g (ty:byte) (d:byte list) (p:bool)
                              (k:num))` THEN
    REWRITE_TAC[s2n_rio_g1; tls_g_inp];
    UNDISCH_TAC `outpf (read (memory :> bytes(io,iol)) s') =
                 tls_g_S (s2n_rio_g1 g (ty:byte) (d:byte list) (p:bool)
                            (k:num))` THEN
    REWRITE_TAC[s2n_rio_g1; tls_g_S]]);;
