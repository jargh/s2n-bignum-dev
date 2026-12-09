(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN s2n_handshake_read_io, FOR THE        *)
(* STREAMS THAT ARE NOT OF THE SPECIAL CLASSES: the steps of the abstract    *)
(* machine of the outcomes that fail or block, with the bytes read that the  *)
(* record may complete (the lemmas S2N_RRS_STEP_FAILED and S2N_RRS_STEP_     *)
(* BLOCKED of s2n_rrs_pure.ml are the cases of fewer than five bytes):       *)
(*  - S2N_RRT_STEP_FAILED_G: the call fails when the bytes pending and the m *)
(*    bytes read are at most one record (the library reads one record at a   *)
(*    time);                                                                 *)
(*  - S2N_RRT_STEP_BLOCKED_G: the call blocks when they are not yet a record *)
(*    (with the input left empty when the callback is fair);                 *)
(*  - the length field of the header of the bytes read is that of the        *)
(*    stream (S2N_RRT_LEN_FIELD), as a 16-bit word (S2N_RRT_VAL_U16).        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_pure.ml";;

let S2N_RRT_STEP_FAILED_G = prove
 (`!P cfg fr fw (g:tls_ghost) m.
     tls_srv_reads P cfg g /\ tls_inv_abs P cfg g /\
     tls_g_S g = tls_g_wire P g /\
     m <= LENGTH (tls_g_inp g) /\
     tls_rec_atmost_one
       (APPEND (tls_g_rest g) (SUB_LIST(0,m) (tls_g_inp g)))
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
    FIRST_ASSUM ACCEPT_TAC]);;

let S2N_RRT_STEP_BLOCKED_G = prove
 (`!P cfg fr fw (g:tls_ghost) m.
     tls_srv_reads P cfg g /\ tls_inv_abs P cfg g /\
     tls_g_S g = tls_g_wire P g /\
     m <= LENGTH (tls_g_inp g) /\
     tls_rec_incomplete
       (APPEND (tls_g_rest g) (SUB_LIST(0,m) (tls_g_inp g))) /\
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
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC]);;

(* a record that is not complete is at most one record *)

let S2N_RRT_ATMOST_OF_INCOMPLETE = prove
 (`!r:byte list. tls_rec_incomplete r ==> tls_rec_atmost_one r`,
  GEN_TAC THEN REWRITE_TAC[tls_rec_incomplete; tls_rec_atmost_one] THEN
  ARITH_TAC);;

(* the length field of the header of the bytes read is that of the stream   *)

let S2N_RRT_LEN_FIELD = prove
 (`!(rest:byte list) (inp:byte list) m.
     m <= LENGTH inp /\ 5 <= LENGTH rest + m
     ==> tls_num [EL 3 (APPEND rest (SUB_LIST(0,m) inp));
                  EL 4 (APPEND rest (SUB_LIST(0,m) inp))] =
         tls_num [EL 3 (APPEND rest inp); EL 4 (APPEND rest inp)]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`rest:byte list`; `inp:byte list`; `m:num`; `3`]
              S2N_RRS_EL_PREFIX) THEN
  MP_TAC(SPECL [`rest:byte list`; `inp:byte list`; `m:num`; `4`]
              S2N_RRS_EL_PREFIX) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* the 16-bit word of the length field has its value *)

let S2N_RRT_VAL_U16 = prove
 (`!a b:byte. val (word(tls_num [a;b]):int16) = tls_num [a;b]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPEC `[a;b:byte]` TLS_NUM_BOUND) THEN
  REWRITE_TAC[LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;
