(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE PIECE S2N_RIO_RD_SPECIAL OF THE READ DRIVER s2n_handshake_read_io:    *)
(* the call of s2n_read_full_record when the stream starts with a byte of    *)
(* 128 or more (an SSLv2 record) or its record header has a length above     *)
(* 16384 (the cases of the statement of s2n_rio_stmts_spec.ml).              *)
(*                                                                           *)
(* The proof is in two cases. When the connection already holds the first    *)
(* byte of the special stream (rest not empty, the first byte of an SSLv2    *)
(* record) or the five bytes of a header with a long length, the escape of   *)
(* the driver holds at the entry (S2N_RRS_ESCAPE0: no code runs; the ghost   *)
(* state g itself is the witness: the abstract machine leaves by the exit    *)
(* class X0 or X11 when the bytes are read). Otherwise fewer than five       *)
(* bytes are pending and the code runs: the four instructions that set the   *)
(* arguments and call (S2N_RRS_ENTRY, s2n_rrs_entry_proof.ml) and the call   *)
(* (S2N_RRS_CALL, s2n_rrs_call_spec.ml: assumed there), joined by the        *)
(* sequencing at the entry of the callee. The theorem has as hypotheses the  *)
(* blindness lemma of the head invariant of the entry segment and the        *)
(* statement of the call.                                                    *)
(*                                                                           *)
(* The first part of this file is pure: the lemmas about the ghost state of  *)
(* the abstract machine that the two cases and the call need (the view of a  *)
(* head state, the exits X0 and X11 after some more bytes have been read,    *)
(* the steps to the ghost state s2n_rio_gf g m that has m more bytes of the  *)
(* input, the escape with m bytes consumed).                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_call_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Pure lemmas about the ghost states.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_RRS_GF_FIELDS = prove
 (`!(g:tls_ghost) k.
     tls_g_ss (s2n_rio_gf g k) = tls_g_ss g /\
     tls_g_tr (s2n_rio_gf g k) = tls_g_tr g /\
     tls_g_fl (s2n_rio_gf g k) = [] /\
     tls_g_ri (s2n_rio_gf g k) = tls_g_ri g /\
     tls_g_ro (s2n_rio_gf g k) = tls_g_ro g /\
     tls_g_R (s2n_rio_gf g k) =
       APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g)) /\
     tls_g_rest (s2n_rio_gf g k) =
       APPEND (tls_g_rest g) (SUB_LIST(0,k) (tls_g_inp g)) /\
     tls_g_S (s2n_rio_gf g k) = tls_g_S g /\
     tls_g_inp (s2n_rio_gf g k) =
       SUB_LIST(k,LENGTH (tls_g_inp g) - k) (tls_g_inp g)`,
  REWRITE_TAC[s2n_rio_gf; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro;
              tls_g_R; tls_g_rest; tls_g_S; tls_g_inp]);;

let S2N_RRS_VIEW_TRACE = prove
 (`!P cfg ss tr ri ro R rest S pend st part.
     tls_srv_view P cfg ss tr ri ro R rest S pend st part
     ==> tls_srv_trace P cfg ss tr st`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_view] THEN MESON_TAC[]);;

let S2N_RRS_IS_PREFIX_REFL = prove
 (`!(a:A list). tls_is_prefix a a`,
  GEN_TAC THEN REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `[]:A list` THEN
  REWRITE_TAC[APPEND_NIL]);;

(* the facts of a head ghost state: the view (with part F and nothing      *)
(* pending), its state waits, the bytes sent are the wire                  *)

let S2N_RRS_HD = prove
 (`!P cfg (g:tls_ghost).
     tls_srv_reads P cfg g /\ tls_inv_abs P cfg g /\
     tls_g_S g = tls_g_wire P g
     ==> ?st. tls_srv_view P cfg (tls_g_ss g) (tls_g_tr g) (tls_g_ri g)
                (tls_g_ro g) (tls_g_R g) (tls_g_rest g) (tls_g_S g) [] st F /\
              tls_rec_incomplete (tls_g_rest g) /\ tls_srv_waits st /\
              tls_g_S g = tls_srv_wire P (tls_g_tr g) (tls_g_ss g)
                            (tls_g_ro g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_srv_reads; tls_in_wait; tls_inv_abs;
    tls_inv_st; tls_g_wire] THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `tls_g_fl g = ([]:tls_ev list)`]) THEN
  REWRITE_TAC[APPEND_NIL] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[APPEND_NIL]) THEN
  EXISTS_TAC `st':tls_server_state` THEN
  SUBGOAL_THEN `st':tls_server_state = st` ASSUME_TAC THENL
   [MATCH_MP_TAC TLS_SRV_TRACE_DET THEN
    MAP_EVERY EXISTS_TAC [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g`;
                          `tls_g_tr g`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      if can (find_term (fun t -> t = `tls_srv_view`)) (concl th)
      then ACCEPT_TAC(MATCH_MP S2N_RRS_VIEW_TRACE th) else NO_TAC);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_RRS_LENGTH_PREFIX = prove
 (`!(inp:byte list) m. m <= LENGTH inp ==> LENGTH(SUB_LIST(0,m) inp) = m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LENGTH_SUB_LIST] THEN ASM_ARITH_TAC);;

let S2N_RRS_HD_PREFIX = prove
 (`!(inp:byte list) m. 1 <= m /\ m <= LENGTH inp
    ==> ~(SUB_LIST(0,m) inp = []) /\ HD(SUB_LIST(0,m) inp) = HD inp`,
  GEN_TAC THEN STRUCT_CASES_TAC(ISPEC `inp:byte list` list_CASES) THEN
  X_GEN_TAC `m:num` THEN REWRITE_TAC[LENGTH] THENL
   [ARITH_TAC;
    STRUCT_CASES_TAC(SPEC `m:num` num_CASES) THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; NOT_CONS_NIL; HD] THEN ARITH_TAC]);;

let S2N_RRS_EL_PREFIX = prove
 (`!(x:byte list) (inp:byte list) m i.
     m <= LENGTH inp /\ i < LENGTH x + m
     ==> EL i (APPEND x (SUB_LIST(0,m) inp)) = EL i (APPEND x inp)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`inp:byte list`; `m:num`] SUB_LIST_TOPSPLIT) THEN
  ABBREV_TAC `y = SUB_LIST(0,m) (inp:byte list)` THEN
  ABBREV_TAC `z = SUB_LIST(m,LENGTH(inp:byte list) - m) inp` THEN
  DISCH_THEN(fun th ->
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [SYM th]) THEN
  REWRITE_TAC[APPEND_ASSOC] THEN
  MP_TAC(ISPECL [`APPEND (x:byte list) y`; `z:byte list`; `i:num`]
                TLS_EL_APPEND_LT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND] THEN
    SUBGOAL_THEN `LENGTH(y:byte list) = m` ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN MATCH_MP_TAC S2N_RRS_LENGTH_PREFIX THEN
      ASM_REWRITE_TAC[];
      ASM_ARITH_TAC];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let S2N_RRS_SSL2_REST = prove
 (`!(rest:byte list) (inp:byte list) m.
     ~(APPEND rest inp = []) /\ 128 <= val(HD(APPEND rest inp)) /\
     m <= LENGTH inp /\ (rest = [] ==> 1 <= m)
     ==> ~(APPEND rest (SUB_LIST(0,m) inp) = []) /\
         128 <= val(HD(APPEND rest (SUB_LIST(0,m) inp)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `rest:byte list = []` THENL
   [FIRST_X_ASSUM(fun th -> if concl th = `rest:byte list = []`
                            then SUBST_ALL_TAC th else NO_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th))) THEN
    REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`inp:byte list`; `m:num`] S2N_RRS_HD_PREFIX) THEN
    ASM_REWRITE_TAC[APPEND] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `128 <= val(HD(APPEND ([]:byte list) inp))` THEN
    ASM_REWRITE_TAC[APPEND];
    UNDISCH_TAC `128 <= val(HD(APPEND (rest:byte list) inp))` THEN
    ASM_REWRITE_TAC[APPEND_EQ_NIL; HD_APPEND]]);;

let S2N_RRS_X0 = prove
 (`!P cfg (g:tls_ghost) m.
     tls_srv_reads P cfg g /\ tls_inv_abs P cfg g /\
     tls_g_S g = tls_g_wire P g /\ s2n_rio_cond_ssl2 g /\
     m <= LENGTH (tls_g_inp g) /\ (tls_g_rest g = [] ==> 1 <= m)
     ==> tls_srv_exit P cfg
           (APPEND (tls_g_R g) (SUB_LIST(0,m) (tls_g_inp g))) (tls_g_S g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`] S2N_RRS_HD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`tls_g_rest g`; `tls_g_inp g`; `m:num`] S2N_RRS_SSL2_REST) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `s2n_rio_cond_ssl2 g` THEN
    REWRITE_TAC[s2n_rio_cond_ssl2; s2n_rio_stream] THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]);
    ALL_TAC] THEN
  STRIP_TAC THEN
  REWRITE_TAC[tls_srv_exit] THEN DISJ1_TAC THEN REWRITE_TAC[tls_x0] THEN
  MAP_EVERY EXISTS_TAC [`tls_g_ss g`; `tls_g_tr g`; `tls_g_ri g`;
    `tls_g_ro g`;
    `APPEND (tls_g_rest g) (SUB_LIST(0,m) (tls_g_inp g))`;
    `st:tls_server_state`; `tls_g_S g`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TLS_VIEW_MORE THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[S2N_RRS_IS_PREFIX_REFL]]);;

let S2N_RRS_X11 = prove
 (`!P cfg (g:tls_ghost) m.
     tls_srv_reads P cfg g /\ tls_inv_abs P cfg g /\
     tls_g_S g = tls_g_wire P g /\ s2n_rio_cond_x11 g /\
     m <= LENGTH (tls_g_inp g) /\ 5 <= LENGTH (tls_g_rest g) + m
     ==> tls_srv_exit P cfg
           (APPEND (tls_g_R g) (SUB_LIST(0,m) (tls_g_inp g))) (tls_g_S g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`] S2N_RRS_HD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_g_ss g`; `tls_g_tr g`;
    `tls_g_ri g`; `tls_g_ro g`;
    `APPEND (tls_g_R g) (SUB_LIST(0,m) (tls_g_inp g))`;
    `APPEND (tls_g_rest g) (SUB_LIST(0,m) (tls_g_inp g))`;
    `tls_g_S g`; `st:tls_server_state`] TLS_X11_OF_VIEW) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN ACCEPT_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC TLS_VIEW_MORE THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[LENGTH_APPEND] THEN
    SUBGOAL_THEN `LENGTH(SUB_LIST(0,m) (tls_g_inp g)) = m` SUBST1_TAC THENL
     [MATCH_MP_TAC S2N_RRS_LENGTH_PREFIX THEN ASM_REWRITE_TAC[];
      ASM_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `s2n_rio_cond_x11 g` THEN
  REWRITE_TAC[s2n_rio_cond_x11; s2n_rio_stream] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `EL 3 (APPEND (tls_g_rest g) (SUB_LIST(0,m) (tls_g_inp g))) =
    EL 3 (APPEND (tls_g_rest g) (tls_g_inp g)) /\
    EL 4 (APPEND (tls_g_rest g) (SUB_LIST(0,m) (tls_g_inp g))) =
    EL 4 (APPEND (tls_g_rest g) (tls_g_inp g))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_RRS_EL_PREFIX THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* the steps *)

let S2N_RRS_STEP_EXIT = prove
 (`!P cfg fr fw (g:tls_ghost) m.
     tls_g_fl g = [] /\ m <= LENGTH (tls_g_inp g) /\
     tls_srv_exit P cfg
       (APPEND (tls_g_R g) (SUB_LIST(0,m) (tls_g_inp g))) (tls_g_S g)
     ==> tls_step P cfg fr fw g (s2n_rio_gf g m) OcExit`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_step; S2N_RRS_GF_FIELDS; tls_oc_post] THEN
  ASM_REWRITE_TAC[APPEND_NIL; S2N_RRS_IS_PREFIX_REFL] THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]);;

let S2N_RRS_FL_NIL = prove
 (`!P cfg (g:tls_ghost). tls_srv_reads P cfg g ==> tls_g_fl g = []`,
  REWRITE_TAC[tls_srv_reads] THEN MESON_TAC[]);;

let S2N_RRS_STEP_FAILED = prove
 (`!P cfg fr fw (g:tls_ghost) m.
     tls_srv_reads P cfg g /\ tls_inv_abs P cfg g /\
     tls_g_S g = tls_g_wire P g /\
     m <= LENGTH (tls_g_inp g) /\ LENGTH (tls_g_rest g) + m < 5
     ==> tls_step P cfg fr fw g (s2n_rio_gf g m) OcFailed`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`] S2N_RRS_HD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
              S2N_RRS_FL_NIL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN DISCH_TAC THEN
  REWRITE_TAC[tls_step; S2N_RRS_GF_FIELDS; tls_oc_post] THEN
  REWRITE_TAC[ASSUME `tls_g_fl g = ([]:tls_ev list)`; APPEND_NIL;
              S2N_RRS_IS_PREFIX_REFL] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`[]:byte list`; `st:tls_server_state`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC TLS_VIEW_MORE THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[tls_rec_atmost_one; LENGTH_APPEND] THEN DISJ1_TAC THEN
    SUBGOAL_THEN `LENGTH(SUB_LIST(0,m) (tls_g_inp g)) = m` SUBST1_TAC THENL
     [MATCH_MP_TAC S2N_RRS_LENGTH_PREFIX THEN ASM_REWRITE_TAC[];
      ASM_ARITH_TAC]]);;

let S2N_RRS_STEP_BLOCKED = prove
 (`!P cfg fr fw (g:tls_ghost) m.
     tls_srv_reads P cfg g /\ tls_inv_abs P cfg g /\
     tls_g_S g = tls_g_wire P g /\
     m <= LENGTH (tls_g_inp g) /\ LENGTH (tls_g_rest g) + m < 5 /\
     (fr ==> SUB_LIST(m,LENGTH (tls_g_inp g) - m) (tls_g_inp g) = [])
     ==> tls_step P cfg fr fw g (s2n_rio_gf g m) OcBlockedRead`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`] S2N_RRS_HD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
              S2N_RRS_FL_NIL) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN DISCH_TAC THEN
  REWRITE_TAC[tls_step; S2N_RRS_GF_FIELDS; tls_oc_post; tls_inv_st;
              tls_g_wire] THEN
  REWRITE_TAC[ASSUME `tls_g_fl g = ([]:tls_ev list)`; APPEND_NIL;
              S2N_RRS_IS_PREFIX_REFL] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `st:tls_server_state` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TLS_VIEW_MORE THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[tls_rec_incomplete; LENGTH_APPEND] THEN DISJ1_TAC THEN
      SUBGOAL_THEN `LENGTH(SUB_LIST(0,m) (tls_g_inp g)) = m` SUBST1_TAC THENL
       [MATCH_MP_TAC S2N_RRS_LENGTH_PREFIX THEN ASM_REWRITE_TAC[];
        ASM_ARITH_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

let S2N_RRS_GF_INV = prove
 (`!P cfg (g:tls_ghost) m.
     tls_srv_reads P cfg g /\ tls_inv_abs P cfg g /\
     tls_g_S g = tls_g_wire P g /\
     m <= LENGTH (tls_g_inp g) /\ LENGTH (tls_g_rest g) + m < 5
     ==> tls_inv_abs P cfg (s2n_rio_gf g m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `F`; `F`;
                `g:tls_ghost`; `m:num`] S2N_RRS_STEP_BLOCKED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[tls_step; tls_oc_post; tls_inv_abs] THEN MESON_TAC[]);;

let S2N_RRS_GF_READS = prove
 (`!P cfg (g:tls_ghost) m.
     tls_srv_reads P cfg g
     ==> tls_srv_reads P cfg (s2n_rio_gf g m) /\
         tls_head_ok P cfg (s2n_rio_gf g m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `tls_srv_reads P cfg (s2n_rio_gf g m)` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_srv_reads P cfg (g:tls_ghost)` THEN
    REWRITE_TAC[tls_srv_reads; tls_in_wait; S2N_RRS_GF_FIELDS] THEN
    MESON_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TLS_HEAD_OK_READS THEN
    ASM_REWRITE_TAC[]]);;

(* the escape of a state in which m bytes of the input have been consumed *)

let S2N_RRS_ESCAPE = prove
 (`!P cfg fr fw io iol (inpf:num->byte list) (outpf:num->byte list)
    (g:tls_ghost) m (s:armstate).
     tls_g_fl g = [] /\ m <= LENGTH (tls_g_inp g) /\
     tls_srv_exit P cfg
       (APPEND (tls_g_R g) (SUB_LIST(0,m) (tls_g_inp g))) (tls_g_S g) /\
     inpf (read (memory :> bytes(io,iol)) s) =
       SUB_LIST(m,LENGTH (tls_g_inp g) - m) (tls_g_inp g) /\
     outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g
     ==> s2n_drv_escape P cfg fr fw io iol inpf outpf g s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[s2n_drv_escape] THEN
  EXISTS_TAC `s2n_rio_gf g m` THEN REWRITE_TAC[S2N_RRS_GF_FIELDS] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_RRS_STEP_EXIT THEN ASM_REWRITE_TAC[]);;

(* the escape already holds at the entry (nothing consumed): the first byte *)
(* is in rest (>= 128), or rest has 5 bytes with the length above 16384     *)

let S2N_RRS_ESCAPE0 = prove
 (`!P cfg fr fw io iol (inpf:num->byte list) (outpf:num->byte list)
    (g:tls_ghost) (s:armstate).
     tls_srv_reads P cfg g /\ tls_inv_abs P cfg g /\
     tls_g_S g = tls_g_wire P g /\
     (s2n_rio_cond_ssl2 g /\ ~(tls_g_rest g = []) \/
      s2n_rio_cond_x11 g /\ 5 <= LENGTH (tls_g_rest g)) /\
     inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
     outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g
     ==> s2n_drv_escape P cfg fr fw io iol inpf outpf g s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MATCH_MP_TAC S2N_RRS_ESCAPE THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
              S2N_RRS_FL_NIL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN DISCH_TAC THEN
  EXISTS_TAC `0` THEN
  REWRITE_TAC[LE_0; SUB_LIST_CLAUSES; APPEND_NIL; SUB_0] THEN
  MP_TAC(ISPECL [`tls_g_inp g`; `0`] SUB_LIST_TOPSPLIT) THEN
  REWRITE_TAC[SUB_LIST_CLAUSES; APPEND; SUB_0] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
    check (fun th -> is_disj(concl th))) THENL
   [MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `0`]
                 S2N_RRS_X0) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_0]; ALL_TAC] THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; APPEND_NIL] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`; `0`]
                 S2N_RRS_X11) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[LE_0; ADD_0]; ALL_TAC] THEN
    REWRITE_TAC[SUB_LIST_CLAUSES; APPEND_NIL] THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The facts of the head invariant that the piece uses: the ghost state has  *)
(* nothing in flight, its abstract invariant and the bytes of the region of  *)
(* the callbacks are those of the ghost state, the pending input is its      *)
(* rest, and the status of the record is 0.                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_RRS_HEAD_TIES = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_head pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P
       cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> tls_g_fl g = [] /\ tls_inv_abs P cfg g /\ tls_head_ok P cfg g /\
         inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
         outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
         s2n_srv_env pc imp hs12 sm12 s /\
         s2n_srv_pending_in conn s = tls_g_rest g /\
         s2n_srv_in_status conn s /\
         MEM (conn,s2n_connection_size) (live h) /\
         tls_g_S g = tls_g_wire P g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_drv_head; s2n_drv_inv; s2n_drv_core; s2n_drv_mem;
              s2n_srv_heap; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th))) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The cases of the piece: the escape already holds at the entry (E0), or    *)
(* fewer than five bytes are pending.                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_rrs_e0_t =
  `s2n_rio_cond_ssl2 g /\ ~(tls_g_rest g = []) \/
   s2n_rio_cond_x11 g /\ 5 <= LENGTH (tls_g_rest g)`;;

let S2N_RRS_NOT_E0 = prove
 (`!a b (rest:byte list).
     (a \/ b) /\ ~(a /\ ~(rest = []) \/ b /\ 5 <= LENGTH rest)
     ==> LENGTH rest < 5`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `rest:byte list = []` THEN
  ASM_REWRITE_TAC[LENGTH] THEN
  TRY ARITH_TAC THEN MESON_TAC[NOT_LE]);;

let rec s2n_rrs_flat th =
  if is_conj(concl th) then
    s2n_rrs_flat(CONJUNCT1 th) @ s2n_rrs_flat(CONJUNCT2 th)
  else [th];;

let S2N_RRS_SPLIT_TAC =
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (s2n_rrs_flat th));;

let S2N_RRS_FOLD_RULE =
  CONV_RULE(DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_ADD_CONV);;

(* from a statement ensures P Q C (the instance of a lemma of a segment at   *)
(* the hypotheses) to the goal whose precondition and postcondition imply    *)
(* those of the instance                                                     *)

let S2N_RRS_LIFT_TAC (mk_th: (string*thm) list -> thm) : tactic =
  W(fun (asl,w) ->
    let th = S2N_RRS_FOLD_RULE (mk_th asl) in
    let args = snd(strip_comb(concl th)) in
    let ps = el 1 args and qs = el 2 args in
    let fold = CONV_TAC(DEPTH_CONV BETA_CONV THENC
                        DEPTH_CONV NUM_ADD_CONV) in
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
    EXISTS_TAC ps THEN EXISTS_TAC qs THEN
    REPEAT CONJ_TAC THENL
     [GEN_TAC THEN fold THEN CONV_TAC TAUT;
      GEN_TAC THEN fold THEN CONV_TAC TAUT;
      ACCEPT_TAC th]);;

let s2n_rrs_newpre =
  list_mk_conj (conjuncts s2n_rio_rd_pre_t @ [s2n_rrs_case_t]);;

let s2n_rrs_fold t = rand(concl(DEPTH_CONV NUM_ADD_CONV t));;

(* the state at the entry of the callee without its first two conjuncts      *)
(* (the program and the pc), with the case                                   *)

let s2n_rrs_q_body =
  s2n_rrs_fold (list_mk_conj (tl (tl (conjuncts s2n_rrs_mid_t)) @
                              [s2n_rrs_case_t]));;

(* ------------------------------------------------------------------------- *)
(* The piece.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_RD_SPECIAL = prove(S2N_RIO_RD_SPECIAL_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_RIO_ENSURES_CASES THEN
  EXISTS_TAC (mk_abs(`s:armstate`,s2n_rrs_e0_t)) THEN CONJ_TAC THENL
   [(* the escape holds at the entry *)
    MATCH_MP_TAC ENSURES_ALREADY THEN CONJ_TAC THENL
     [X_GEN_TAC `s:armstate` THEN BETA_TAC THEN S2N_RRS_SPLIT_TAC THEN
      DISJ1_TAC THEN MATCH_MP_TAC S2N_RRS_ESCAPE0 THEN
      FIRST_ASSUM(fun th ->
        if has_const_named "s2n_drv_head" (concl th) then
          STRIP_ASSUME_TAC(MATCH_MP S2N_RRS_HEAD_TIES th) else NO_TAC) THEN
      ASM_REWRITE_TAC[];
      CONV_TAC(RAND_CONV ALLOC_FRAME_CANON_CONV) THEN
      ALLOC_SUBSUMED_ID_TAC];
    (* the call *)
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC (mk_abs(`s:armstate`,s2n_rrs_newpre)) THEN CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN S2N_RRS_SPLIT_TAC THEN
      REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MATCH_MP_TAC S2N_RRS_NOT_E0 THEN
      EXISTS_TAC `s2n_rio_cond_ssl2 g` THEN
      EXISTS_TAC `s2n_rio_cond_x11 g` THEN
      ASM_REWRITE_TAC[];
      CONV_TAC(DEPTH_CONV BETA_CONV THENC DEPTH_CONV NUM_ADD_CONV) THEN
      S2N_RRS_SEQ_TAC `pc + 513616` (mk_abs(`s:armstate`,s2n_rrs_q_body)) THEN
      CONJ_TAC THENL
       [S2N_RRS_LIFT_TAC
          (fun asl -> S2N_RRS_INST S2N_RRS_ENTRY [s2n_rrs_case_t] asl);
        S2N_RRS_LIFT_TAC
          (fun asl -> S2N_RRS_INST S2N_RRS_CALL [] asl)]]]);;
