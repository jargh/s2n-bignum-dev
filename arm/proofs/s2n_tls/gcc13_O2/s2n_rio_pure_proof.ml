(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE ABSTRACT LEMMAS OF THE TAIL OF THE HANDSHAKE RECORDS of              *)
(* s2n_handshake_read_io: the proofs of the statements of                    *)
(* s2n_rio_pure_spec.ml (no hypotheses, no memory).                          *)
(*                                                                           *)
(* The ghost state g1 = s2n_rio_g1 g ty d p k that the tail of a handshake   *)
(* record holds after the record has been read is an advance of g (tls_adv:  *)
(* the k bytes consumed go to R, the record to ri; the trace, the shared     *)
(* secret, the records written and the bytes sent are those of g):           *)
(*  - STEP, ESCAPE, UFAIL, CONT: a step (an escape, a failure, a             *)
(*    continuation) of g1 is one of g (TLS_ADV_TRANS);                       *)
(*  - RD_SHAPE: tls_mp_shape of g1 for the bytes hb ++ d is tls_rd_shape of  *)
(*    g (TLS_RD_OF_MP);                                                      *)
(*  - READS, WIRE: the entry conditions of s2n_handshake_message_process     *)
(*    that depend on the fields that the read keeps;                         *)
(*  - VIEW_MID: the view with unprocessed bytes of g1, from the view of g    *)
(*    and the wire part of g1: the witness of the bytes read is all of R1    *)
(*    (nothing is left in rest), the handshake data of the records is that   *)
(*    of g followed by the fragment, the places of the change_cipher_spec    *)
(*    records are those of g (the new record is the last one and carries     *)
(*    handshake data).                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_pure_spec.ml";;

(* the advance from g to the state after the read *)

let S2N_RPU_ADV = prove
 (`!(g:tls_ghost) ty d p k.
     tls_g_fl g = [] /\ k <= LENGTH (tls_g_inp g)
     ==> tls_adv g (s2n_rio_g1 g ty d p k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_adv; s2n_rio_g1; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri;
              tls_g_ro; tls_g_R; tls_g_rest; tls_g_S; tls_g_inp] THEN
  ASM_REWRITE_TAC[APPEND_NIL; TLS_IS_PREFIX_REFL] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[tls_is_prefix] THEN EXISTS_TAC `[TlsRec ty d p]` THEN
    REFL_TAC]);;

let S2N_RIO_PURE_STEP = prove(S2N_RIO_PURE_STEP_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_step P cfg fr fw (s2n_rio_g1 g ty d p k) g' oc` THEN
  REWRITE_TAC[TLS_STEP_ADV] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TLS_ADV_TRANS THEN EXISTS_TAC `s2n_rio_g1 g ty d p k` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_RPU_ADV THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[s2n_rio_g1; tls_g_tr; tls_g_fl] THEN ASM_REWRITE_TAC[]]);;

(* the fields of the state after the read *)

let S2N_RPU_G1_FIELDS = prove
 (`!(g:tls_ghost) ty d p k.
     tls_g_ss (s2n_rio_g1 g ty d p k) = tls_g_ss g /\
     tls_g_tr (s2n_rio_g1 g ty d p k) = tls_g_tr g /\
     tls_g_fl (s2n_rio_g1 g ty d p k) = [] /\
     tls_g_ri (s2n_rio_g1 g ty d p k) =
       APPEND (tls_g_ri g) [TlsRec ty d p] /\
     tls_g_ro (s2n_rio_g1 g ty d p k) = tls_g_ro g /\
     tls_g_R (s2n_rio_g1 g ty d p k) =
       APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g)) /\
     tls_g_rest (s2n_rio_g1 g ty d p k) = [] /\
     tls_g_S (s2n_rio_g1 g ty d p k) = tls_g_S g /\
     tls_g_inp (s2n_rio_g1 g ty d p k) =
       SUB_LIST(k,LENGTH (tls_g_inp g) - k) (tls_g_inp g)`,
  REWRITE_TAC[s2n_rio_g1; tls_g_ss; tls_g_tr; tls_g_fl; tls_g_ri; tls_g_ro;
              tls_g_R; tls_g_rest; tls_g_S; tls_g_inp]);;

let S2N_RIO_PURE_ESCAPE = prove(S2N_RIO_PURE_ESCAPE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_drv_escape P cfg fr fw io iol inpf outpf
                 (s2n_rio_g1 g ty d p k) s` THEN
  REWRITE_TAC[s2n_drv_escape] THEN
  DISCH_THEN(X_CHOOSE_THEN `g':tls_ghost` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `g':tls_ghost` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_RIO_PURE_STEP THEN
  MAP_EVERY EXISTS_TAC [`ty:byte`; `d:byte list`; `p:bool`; `k:num`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_RIO_PURE_UFAIL = prove(S2N_RIO_PURE_UFAIL_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_drv_ufail pc P cfg fr fw io iol inpf outpf
                 (s2n_rio_g1 g ty d p k) s` THEN
  REWRITE_TAC[s2n_drv_ufail] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `g':tls_ghost` STRIP_ASSUME_TAC))) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `g':tls_ghost` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_RIO_PURE_STEP THEN
  MAP_EVERY EXISTS_TAC [`ty:byte`; `d:byte list`; `p:bool`; `k:num`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_RIO_PURE_CONT = prove(S2N_RIO_PURE_CONT_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `tls_cont P cfg (s2n_rio_g1 g ty d p k) g'` THEN
  REWRITE_TAC[tls_cont] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC TLS_ADV_TRANS THEN EXISTS_TAC `s2n_rio_g1 g ty d p k` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_RPU_ADV THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[S2N_RPU_G1_FIELDS] THEN ASM_REWRITE_TAC[]]);;

let S2N_RIO_PURE_READS = prove(S2N_RIO_PURE_READS_STMT,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                `s2n_rio_g1 g ty d p k`] TLS_SRV_READS_EQ) THEN
  REWRITE_TAC[S2N_RPU_G1_FIELDS] THEN
  UNDISCH_TAC `tls_srv_reads P cfg g` THEN
  REWRITE_TAC[tls_srv_reads] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_srv_reads] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[tls_srv_reads]);;

let S2N_RIO_PURE_WIRE = prove(S2N_RIO_PURE_WIRE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_g_wire; S2N_RPU_G1_FIELDS; APPEND_NIL] THEN
  UNDISCH_TAC `tls_g_S g = tls_g_wire P g` THEN
  ASM_REWRITE_TAC[tls_g_wire; APPEND_NIL]);;

let S2N_RIO_PURE_RD_SHAPE = prove(S2N_RIO_PURE_RD_SHAPE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC TLS_RD_OF_MP THEN
  MAP_EVERY EXISTS_TAC [`s2n_rio_g1 g (word 22) d p k`;
                        `tls_g_hb g`; `d:byte list`; `p:bool`] THEN
  ASM_REWRITE_TAC[S2N_RPU_G1_FIELDS; tls_g_hb] THEN
  REWRITE_TAC[tls_hb; LENGTH_SUB_LIST] THEN
  REWRITE_TAC[ARITH_RULE `MIN a a = a`] THEN ASM_ARITH_TAC);;

let S2N_RPU_CCS_OFF_APPEND22 = prove
 (`!(ri:tls_rec list) n d p.
     tls_in_ccs_off n (APPEND ri [TlsRec (word 22) d p]) =
     tls_in_ccs_off n ri`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[APPEND; tls_in_ccs_off];
    X_GEN_TAC `n:num` THEN X_GEN_TAC `d:byte list` THEN
    X_GEN_TAC `p:bool` THEN
    STRUCT_CASES_TAC(SPEC `h:tls_rec` (cases "tls_rec")) THEN
    REWRITE_TAC[APPEND; tls_in_ccs_off] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_RPU_HB = prove
 (`!g:tls_ghost. tls_hb (tls_g_tr g) (tls_g_ri g) = tls_g_hb g`,
  REWRITE_TAC[tls_g_hb; tls_hb]);;

let S2N_RIO_PURE_VIEW_MID = prove(S2N_RIO_PURE_VIEW_MID_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tls_g_fl g = []` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_srv_reads P cfg g` THEN REWRITE_TAC[tls_srv_reads] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
               TLS_HB_OF_VIEW) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_RPU_HB]) THEN
  UNDISCH_TAC `tls_inv_abs P cfg g` THEN
  REWRITE_TAC[tls_inv_abs; tls_inv_st; tls_srv_view] THEN
  DISCH_THEN(X_CHOOSE_THEN `st:tls_server_state`
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `R0:byte list`
      (X_CHOOSE_THEN `hb0:byte list` STRIP_ASSUME_TAC)) ASSUME_TAC)) THEN
  FIRST_ASSUM(fun fl_th ->
    if concl fl_th = `tls_g_fl g = []` then
      RULE_ASSUM_TAC(fun th ->
        if concl th = concl fl_th then th
        else REWRITE_RULE[fl_th; APPEND_NIL] th)
    else NO_TAC) THEN
  EXISTS_TAC `st:tls_server_state` THEN
  FIRST_X_ASSUM(fun th -> if lhand(concl th) = `g1:tls_ghost`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  REWRITE_TAC[tls_view_mid; S2N_RPU_G1_FIELDS] THEN
  EXISTS_TAC `APPEND (tls_g_R g) (SUB_LIST(0,k) (tls_g_inp g))` THEN
  UNDISCH_TAC `s2n_rio_wire P (s2n_rio_g1 g (word 22) d p k)` THEN
  REWRITE_TAC[s2n_rio_wire; S2N_RPU_G1_FIELDS] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[APPEND_NIL; TLS_IN_HS_APPEND; S2N_RPU_CCS_OFF_APPEND22;
                  APPEND_ASSOC]);;
