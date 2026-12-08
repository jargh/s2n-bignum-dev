(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The abstract part of the proof of the write iteration of                  *)
(* s2n_negotiate_impl (s2n_negotiate_impl_write_proof.ml): lemmas about the  *)
(* ghost state of the handshake that need no code.                           *)
(*                                                                           *)
(*  - s2n_imw_with_S g S': the ghost state g with the bytes sent S' (a flush *)
(*    makes it the whole wire of g, tls_g_wire; a failed flush a prefix of   *)
(*    what was pending): the invariant, the step to it, the failed and the   *)
(*    blocked outcomes and tls_head_ok follow from S' being between the      *)
(*    bytes sent and the wire;                                               *)
(*  - s2n_imw_done g: the ghost state when the event in flight is absorbed   *)
(*    into the trace;                                                        *)
(*  - s2n_imw_mid g g1: g1 is on the way from the entry state g of an        *)
(*    iteration that writes an event e (in flight, or resumed) to the state  *)
(*    after e, and S2N_IMW_MID_CONT: from a state gS with everything sent    *)
(*    and the invariant of the absorbed state, the iteration is a            *)
(*    continuation of g (tls_cont) of the shape tls_wr_shape.                *)
(* ========================================================================= *)

needs "common/tls13_server_iter.ml";;

(* the ghost state with another S (the bytes sent) *)

let s2n_imw_with_S = new_definition
 `s2n_imw_with_S (g:tls_ghost) (S':byte list) : tls_ghost =
    TlsGhost (tls_g_ss g) (tls_g_tr g) (tls_g_fl g) (tls_g_ri g) (tls_g_ro g)
             (tls_g_R g) (tls_g_rest g) S' (tls_g_inp g)`;;

let S2N_IMW_WITH_S_FIELDS = prove
 (`!g S'. tls_g_ss (s2n_imw_with_S g S') = tls_g_ss g /\
          tls_g_tr (s2n_imw_with_S g S') = tls_g_tr g /\
          tls_g_fl (s2n_imw_with_S g S') = tls_g_fl g /\
          tls_g_ri (s2n_imw_with_S g S') = tls_g_ri g /\
          tls_g_ro (s2n_imw_with_S g S') = tls_g_ro g /\
          tls_g_R (s2n_imw_with_S g S') = tls_g_R g /\
          tls_g_rest (s2n_imw_with_S g S') = tls_g_rest g /\
          tls_g_S (s2n_imw_with_S g S') = S' /\
          tls_g_inp (s2n_imw_with_S g S') = tls_g_inp g`,
  REWRITE_TAC[s2n_imw_with_S; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri;
              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp]);;

let S2N_IMW_WIRE_WITH_S = prove
 (`!P g S'. tls_g_wire P (s2n_imw_with_S g S') = tls_g_wire P g`,
  REWRITE_TAC[tls_g_wire; S2N_IMW_WITH_S_FIELDS]);;

let S2N_IMW_INV_ABS_WITH_S = prove
 (`!P cfg g S'.
     tls_inv_abs P cfg g /\ tls_is_prefix S' (tls_g_wire P g)
     ==> tls_inv_abs P cfg (s2n_imw_with_S g S')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view; S2N_IMW_WITH_S_FIELDS;
              tls_g_wire] THEN
  STRIP_TAC THEN EXISTS_TAC `st:tls_server_state` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`R0:byte list`; `hb:byte list`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_IMW_S_PREFIX_WIRE = prove
 (`!P cfg g. tls_inv_abs P cfg g
             ==> tls_is_prefix (tls_g_S g) (tls_g_wire P g)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view; tls_g_wire] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMW_ADV_WITH_S = prove
 (`!g S'. tls_is_prefix (tls_g_S g) S' ==> tls_adv g (s2n_imw_with_S g S')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tls_adv; S2N_IMW_WITH_S_FIELDS; TLS_IS_PREFIX_REFL] THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `0` THEN
  REWRITE_TAC[LE_0; SUB_LIST_CLAUSES; APPEND_NIL; SUB_0; SUB_LIST_LENGTH]);;

let S2N_IMW_STEP_FAILED_S = prove
 (`!P cfg fr fw g S'.
     tls_inv_abs P cfg g /\ tls_is_prefix (tls_g_S g) S' /\
     tls_is_prefix S' (tls_g_wire P g)
     ==> tls_step P cfg fr fw g (s2n_imw_with_S g S') OcFailed`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TLS_STEP_ADV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMW_ADV_WITH_S THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC TLS_FAILED_OF_INV THEN
    MATCH_MP_TAC S2N_IMW_INV_ABS_WITH_S THEN ASM_REWRITE_TAC[]]);;

let S2N_IMW_STEP_BLOCKED_S = prove
 (`!P cfg fr fw g S'.
     tls_inv_abs P cfg g /\ ~fw /\ tls_is_prefix (tls_g_S g) S' /\
     tls_is_prefix S' (tls_g_wire P g) /\ ~(S' = tls_g_wire P g)
     ==> tls_step P cfg fr fw g (s2n_imw_with_S g S') OcBlockedWrite`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[TLS_STEP_ADV; tls_oc_post] THEN CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMW_ADV_WITH_S THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[S2N_IMW_WITH_S_FIELDS; S2N_IMW_WIRE_WITH_S] THEN
    MATCH_MP_TAC S2N_IMW_INV_ABS_WITH_S THEN ASM_REWRITE_TAC[]]);;

let S2N_IMW_READS_WITH_S = prove
 (`!P cfg g S'. tls_srv_reads P cfg (s2n_imw_with_S g S') <=>
                tls_srv_reads P cfg g`,
  REWRITE_TAC[tls_srv_reads; tls_in_wait; S2N_IMW_WITH_S_FIELDS]);;

let S2N_IMW_HEAD_OK_WITH_S = prove
 (`!P cfg g S'.
     tls_head_ok P cfg g /\ tls_is_prefix (tls_g_S g) S'
     ==> tls_head_ok P cfg (s2n_imw_with_S g S')`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_head_ok P cfg g` THEN
  REWRITE_TAC[tls_head_ok; S2N_IMW_WITH_S_FIELDS; S2N_IMW_READS_WITH_S] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN MATCH_MP_TAC TLS_SRV_EXIT_MONO_PREFIX THEN
    MAP_EVERY EXISTS_TAC [`tls_g_R g`; `tls_g_S g`] THEN
    ASM_REWRITE_TAC[TLS_IS_PREFIX_REFL]]);;

(* the ghost state when the message in flight is absorbed into the trace *)

let s2n_imw_done = new_definition
 `s2n_imw_done (g:tls_ghost) : tls_ghost =
    TlsGhost (tls_g_ss g) (APPEND (tls_g_tr g) (tls_g_fl g)) []
             (tls_g_ri g) (tls_g_ro g) (tls_g_R g) (tls_g_rest g)
             (tls_g_S g) (tls_g_inp g)`;;

let S2N_IMW_DONE_FIELDS = prove
 (`!g. tls_g_ss (s2n_imw_done g) = tls_g_ss g /\
       tls_g_tr (s2n_imw_done g) = APPEND (tls_g_tr g) (tls_g_fl g) /\
       tls_g_fl (s2n_imw_done g) = [] /\
       tls_g_ri (s2n_imw_done g) = tls_g_ri g /\
       tls_g_ro (s2n_imw_done g) = tls_g_ro g /\
       tls_g_R (s2n_imw_done g) = tls_g_R g /\
       tls_g_rest (s2n_imw_done g) = tls_g_rest g /\
       tls_g_S (s2n_imw_done g) = tls_g_S g /\
       tls_g_inp (s2n_imw_done g) = tls_g_inp g`,
  REWRITE_TAC[s2n_imw_done; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri;
              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp]);;

let S2N_IMW_WIRE_DONE = prove
 (`!P g. tls_g_wire P (s2n_imw_done g) = tls_g_wire P g`,
  REWRITE_TAC[tls_g_wire; S2N_IMW_DONE_FIELDS; APPEND_NIL]);;

(* g1 is on the way from g (the entry ghost state of an iteration that      *)
(* writes the event e of this side) to the state after the event: the       *)
(* records read and the bytes read are those of g, the trace is that of g   *)
(* and the event e is in flight (it was already, for a message that is      *)
(* resumed), what is sent and the records written only grow                 *)

let s2n_imw_mid = new_definition
 `s2n_imw_mid (g:tls_ghost) (g1:tls_ghost) <=>
    tls_g_ri g1 = tls_g_ri g /\ tls_g_R g1 = tls_g_R g /\
    tls_g_rest g1 = tls_g_rest g /\ tls_g_inp g1 = tls_g_inp g /\
    tls_g_tr g1 = tls_g_tr g /\
    (?e. (tls_g_fl g = [] \/ tls_g_fl g = [e]) /\ tls_g_fl g1 = [e] /\
         ((?m. e = EvMsg F m) \/ e = EvCcs F)) /\
    tls_is_prefix (tls_g_S g) (tls_g_S g1) /\
    tls_is_prefix (tls_g_ro g) (tls_g_ro g1) /\
    (tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
     ==> tls_g_ss g1 = tls_g_ss g)`;;

let S2N_IMW_MID_CONT = prove
 (`!P cfg g gS.
     s2n_imw_mid g gS /\
     tls_inv_abs P cfg (s2n_imw_done gS) /\
     tls_g_S gS = tls_g_wire P gS
     ==> tls_cont P cfg g (s2n_imw_done gS) /\
         tls_wr_shape P g (s2n_imw_done gS)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_imw_mid] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `e:tls_ev`
    (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) o
    check (fun th -> is_exists(concl th))) THEN
  REWRITE_TAC[tls_cont; tls_wr_shape; tls_adv; S2N_IMW_DONE_FIELDS;
              S2N_IMW_WIRE_DONE] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if is_disj(concl th) &&
      can (find_term (fun t -> t = `tls_g_fl g`)) (concl th) then
      DISJ_CASES_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[APPEND_NIL; TLS_IS_PREFIX_REFL; APPEND] THEN
  REPEAT CONJ_TAC THEN
  TRY(EXISTS_TAC `0` THEN
      REWRITE_TAC[LE_0; SUB_LIST_CLAUSES; APPEND_NIL; SUB_0; SUB_LIST_LENGTH]
      THEN NO_TAC) THEN
  TRY(EXISTS_TAC `e:tls_ev` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `[e:tls_ev]` THEN
      REWRITE_TAC[] THEN NO_TAC));;

(* g1 is on the way from g, with or without the event in flight: the same  *)
(* as s2n_imw_mid except that g1 may have nothing in flight (when g has     *)
(* none: before the handler of the message has run)                         *)

let s2n_imw_rel = new_definition
 `s2n_imw_rel (g:tls_ghost) (g1:tls_ghost) <=>
    tls_g_ri g1 = tls_g_ri g /\ tls_g_R g1 = tls_g_R g /\
    tls_g_rest g1 = tls_g_rest g /\ tls_g_inp g1 = tls_g_inp g /\
    tls_g_tr g1 = tls_g_tr g /\
    (?e. (tls_g_fl g = [] \/ tls_g_fl g = [e]) /\
         (tls_g_fl g1 = [] \/ tls_g_fl g1 = [e]) /\
         ((?m. e = EvMsg F m) \/ e = EvCcs F)) /\
    (tls_g_fl g = [] \/ tls_g_fl g1 = tls_g_fl g) /\
    tls_is_prefix (tls_g_S g) (tls_g_S g1) /\
    tls_is_prefix (tls_g_ro g) (tls_g_ro g1) /\
    (tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
     ==> tls_g_ss g1 = tls_g_ss g)`;;

(* ------------------------------------------------------------------------- *)
(* The relation to the entry ghost state: its consequences.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_IMW_REL_ADV = prove
 (`!g g1. s2n_imw_rel g g1 ==> tls_adv g g1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_imw_rel; tls_adv] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[LE_0; SUB_LIST_CLAUSES; APPEND_NIL; SUB_0;
                    SUB_LIST_LENGTH] THEN NO_TAC;
    ASM_REWRITE_TAC[TLS_IS_PREFIX_REFL; APPEND_NIL] THEN NO_TAC;
    ASM_REWRITE_TAC[APPEND_NIL] THEN MATCH_MP_TAC TLS_IS_PREFIX_APPEND_R THEN
    REWRITE_TAC[TLS_IS_PREFIX_REFL] THEN NO_TAC;
    ASM_MESON_TAC[NOT_CONS_NIL]]);;

let S2N_IMW_MID_REL = prove
 (`!g g1. s2n_imw_mid g g1 ==> s2n_imw_rel g g1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_imw_mid; s2n_imw_rel] THEN
  MESON_TAC[]);;

let S2N_IMW_REL_REFL = prove
 (`!P cfg g. tls_head_ok P cfg g ==> s2n_imw_rel g g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_head_ok; s2n_imw_rel] THEN
  MESON_TAC[TLS_IS_PREFIX_REFL]);;

let S2N_IMW_REL_WITH_S = prove
 (`!g gk W. s2n_imw_rel g gk /\ tls_is_prefix (tls_g_S gk) W
            ==> s2n_imw_rel g (s2n_imw_with_S gk W)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_imw_rel; S2N_IMW_WITH_S_FIELDS] THEN
  MESON_TAC[TLS_IS_PREFIX_TRANS]);;

let S2N_IMW_REL_STEP = prove
 (`!P cfg fr fw g g1 g' oc.
     s2n_imw_rel g g1 /\ tls_inv_abs P cfg g1 /\
     tls_step P cfg fr fw g1 g' oc
     ==> tls_step P cfg fr fw g g' oc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TLS_STEP_ADV] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TLS_ADV_TRANS THEN
  EXISTS_TAC `g1:tls_ghost` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_IMW_REL_ADV THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                  `g1:tls_ghost`] TLS_ADV_SENT_SH) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC S2N_IMW_REL_ADV THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC]]);;

let S2N_IMW_REL_MID = prove
 (`!P cfg g g1 g2.
     s2n_imw_rel g g1 /\ tls_inv_abs P cfg g1 /\ s2n_imw_mid g1 g2
     ==> s2n_imw_mid g g2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
                ==> tls_sent_sh (tls_ev_msgs
                      (APPEND (tls_g_tr g1) (tls_g_fl g1)))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                  `g1:tls_ghost`] TLS_ADV_SENT_SH) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC S2N_IMW_REL_ADV THEN ASM_REWRITE_TAC[];
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `tls_inv_abs P cfg g1` then ALL_TAC else NO_TAC) THEN
  UNDISCH_TAC `s2n_imw_rel g g1` THEN UNDISCH_TAC `s2n_imw_mid g1 g2` THEN
  UNDISCH_TAC `tls_sent_sh (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
                ==> tls_sent_sh (tls_ev_msgs
                      (APPEND (tls_g_tr g1) (tls_g_fl g1)))` THEN
  REWRITE_TAC[s2n_imw_mid; s2n_imw_rel] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    (EXISTS_TAC `e:tls_ev` THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (EXISTS_TAC `e':tls_ev` THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (MATCH_MP_TAC TLS_IS_PREFIX_TRANS THEN
     EXISTS_TAC `tls_g_S g1` THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    (MATCH_MP_TAC TLS_IS_PREFIX_TRANS THEN
     EXISTS_TAC `tls_g_ro g1` THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    ASM_MESON_TAC[NOT_CONS_NIL; CONS_11]]);;
