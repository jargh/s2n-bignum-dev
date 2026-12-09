(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* PURE FACTS about the position of the loop of s2n_negotiate_impl in the    *)
(* tables, shared by the proofs of the read pass, the loop and the entry     *)
(* (the S2N_IMR_ prefix; no code).                                           *)
(*                                                                           *)
(*  - S2N_IMR_FIELDS_T0: with the TLS 1.2 machine the handshake type is 0.   *)
(*  - S2N_IMR_TLS12_WRITER: the first entry of the TLS 1.2 tables (the       *)
(*    ClientHello, written by the client: s2n_drv_t12) is not the end of the *)
(*    handshake.                                                             *)
(*  - S2N_IMR_COMPLETE_IFF: the result of s2n_handshake_is_complete (its     *)
(*    condition on the tables, s2n_handshake_is_complete_gcc13_O2) is        *)
(*    tls_in_done of the ghost state, for both machines.                     *)
(*  - S2N_IMR_INV_WIRE, S2N_IMR_STEP_EXIT, S2N_IMR_ROW_WRITER_CASES: at a    *)
(*    head the bytes sent are the bytes written; the exit class as a step;   *)
(*    the writers of the entries of the rows of the table of handshakes;     *)
(*  - S2N_IMR_NONNULL: a block apart from the first page is not at NULL.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imr_defs.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_complete_x67_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;

let S2N_IMR_FIELDS_T0 = prove
 (`!conn tr (s:armstate).
     s2n_srv_fields_in conn tr s
     ==> (~(val(read (memory :> bytes32 (word_add conn (word 2060))) s) = 2)
          ==> val(read (memory :> bytes32 (word_add conn (word 2028))) s)
              = 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_fields_in; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_IMR_TLS12_WRITER = prove
 (`!hs12 sm12. s2n_drv_t12 hs12 sm12
     ==> ~(s2n_handshake_is_complete_tls12_writer_gcc13_O2 sm12
            (s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 0 0) = 66)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_t12] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_handshake_is_complete_tls12_writer_gcc13_O2;
              s2n_conn_tls12_handshake_entry_gcc13_O2] THEN
  SUBGOAL_THEN `(hs12 DIV 2 EXP (8 * (128 * 0 + 4 * 0))) MOD 2 EXP 32 = 0`
   (fun th -> REWRITE_TAC[th]) THENL
   [FIRST_X_ASSUM(fun th -> if is_forall(concl th) then MP_TAC(SPEC `0` th)
                            else NO_TAC) THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; EXP; DIV_1; ARITH_RULE `0 < 256`];
    ALL_TAC] THEN
  REWRITE_TAC[DIV_MOD] THEN CONV_TAC NUM_REDUCE_CONV THEN
  RULE_ASSUM_TAC(CONV_RULE NUM_REDUCE_CONV) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_IMR_COMPLETE_IFF = prove
 (`!P cfg (g:tls_ghost) (sm:int32) (ht:int32) (mn:int32) hs12 sm12.
     tls_inv_abs P cfg g /\ tls_g_fl g = [] /\ s2n_drv_t12 hs12 sm12 /\
     s2n_rel_progress (val sm) (val ht) (val mn) (tls_g_tr g) /\
     (val sm = 2 ==> (val ht = 35 \/ val ht = 51) /\
                     val mn < LENGTH(tls13_handshake_gcc13_O2 (val ht))) /\
     (~(val sm = 2) ==> val ht = 0)
     ==> (s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12 (val ht) (val mn) <=>
          tls_in_done P cfg g)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `val(sm:int32) = 2` THENL
   [FIRST_X_ASSUM(fun smf ->
      if concl smf = `val(sm:int32) = 2` then
        RULE_ASSUM_TAC(REWRITE_RULE[smf]) THEN ASSUME_TAC smf
      else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if is_conj(concl th) && has_const_named "LENGTH" (concl th)
      then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
    SUBGOAL_THEN `sm = word 2:int32`
     (fun th -> REWRITE_TAC[s2n_handshake_is_complete_gcc13_O2; th]) THENL
     [ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
      ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`;
                  `val(ht:int32)`; `val(mn:int32)`] S2N_IMW_IN_DONE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    MP_TAC(SPECL [`val(sm:int32)`; `val(ht:int32)`; `val(mn:int32)`;
                  `tls_g_tr g`] S2N_IMR_PROGRESS_NOT2B) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `val(ht:int32) = 0` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_imp(concl th) && lhand(concl th) = `~(val(sm:int32) = 2)`)) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(sm = word 2:int32)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `~(val(word 2:int32) = 2)` THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    SUBGOAL_THEN `~tls_in_done P cfg g` ASSUME_TAC THENL
     [DISCH_TAC THEN
      MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `g:tls_ghost`]
                   S2N_IMR_IN_DONE_NIL) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[s2n_handshake_is_complete_gcc13_O2] THEN
    MP_TAC(SPECL [`hs12:num`; `sm12:num`] S2N_IMR_TLS12_WRITER) THEN
    ASM_REWRITE_TAC[]]);;

(* the entry of the first position of the TLS 1.2 tables is 0 *)
let S2N_IMR_TLS12_ENTRY0 = prove
 (`!hs12 sm12. s2n_drv_t12 hs12 sm12
     ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 0 0 = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_t12] THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_conn_tls12_handshake_entry_gcc13_O2] THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) then MP_TAC(SPEC `0` th)
                          else NO_TAC) THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; EXP; DIV_1; ARITH_RULE `0 < 256`]);;

(* a 32-bit state machine word is 2 exactly when its value is *)
let S2N_IMR_VAL2 = prove
 (`!x:int32. val x = 2 <=> x = word 2`,
  GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

(* the bytes sent are all the bytes written at a state of the invariant with *)
(* nothing in flight (a conjunct of the invariant of the drivers)            *)
let S2N_IMR_INV_WIRE = prove
 (`!pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv (cipv:num->int64->C option)
    kv P cfg conn recvf sendf rctx sctx io iol inpf outpf
    (live:H->(int64#num)list) (h:H) g s.
     s2n_drv_inv pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s
     ==> (tls_g_fl g = [] ==> tls_g_S g = tls_g_wire P g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_drv_inv; s2n_drv_core] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* the exit class is a step of the call that leaves the ghost state alone *)
let S2N_IMR_STEP_EXIT = prove
 (`!P cfg fr fw (g:tls_ghost).
     tls_srv_exit P cfg (tls_g_R g) (tls_g_S g)
     ==> tls_step P cfg fr fw g g OcExit`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[TLS_STEP_ADV; TLS_ADV_REFL; tls_oc_post] THEN
  ASM_REWRITE_TAC[]);;

(* the writers of the entries of the rows of the table of handshakes of the *)
(* two handshake types of the scope (35 and 51): the end of the messages    *)
(* (APPLICATION_DATA, 20) has the writer 'B' (66), any other entry the      *)
(* writer 'S' (83) or 'C' (67)                                              *)
let s2n_imr_wconv tm = match tm with
    Comb(Const("tls13_sm_writer_gcc13_O2",_),n) when is_numeral n ->
      TLS13_TABLES_CONV_GCC13_O2 tm
  | _ -> failwith "s2n_imr_wconv";;
let S2N_IMR_HS_WRITER_ALL = prove
 (`!t. (t = 35 \/ t = 51)
       ==> ALL (\i. (i = 20 /\ tls13_sm_writer_gcc13_O2 i = 66) \/
                    (~(i = 20) /\ (tls13_sm_writer_gcc13_O2 i = 83 \/
                                   tls13_sm_writer_gcc13_O2 i = 67)))
               (tls13_handshake_gcc13_O2 t)`,
  GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC(RAND_CONV TLS13_TABLES_CONV_GCC13_O2) THEN
  REWRITE_TAC[ALL] THEN
  CONV_TAC(DEPTH_CONV s2n_imr_wconv) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;
let S2N_IMR_ROW_WRITER_CASES = prove
 (`!t k. (t = 35 \/ t = 51) /\ k < LENGTH(tls13_handshake_gcc13_O2 t)
         ==> (EL k (tls13_handshake_row_gcc13_O2 t) = 20 /\
              tls13_sm_writer_gcc13_O2 (EL k (tls13_handshake_row_gcc13_O2 t))
              = 66) \/
             (~(EL k (tls13_handshake_row_gcc13_O2 t) = 20) /\
              (tls13_sm_writer_gcc13_O2 (EL k (tls13_handshake_row_gcc13_O2 t))
               = 83 \/
               tls13_sm_writer_gcc13_O2 (EL k (tls13_handshake_row_gcc13_O2 t))
               = 67))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `EL k (tls13_handshake_row_gcc13_O2 t) =
                EL k (tls13_handshake_gcc13_O2 t)` SUBST1_TAC THENL
   [REWRITE_TAC[tls13_handshake_row_gcc13_O2; EL_APPEND] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `t:num` S2N_IMR_HS_WRITER_ALL) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_EL] THEN DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
  ASM_REWRITE_TAC[]);;

(* a block that is apart from the first page is not at NULL: a live block   *)
(* of the allocator (a connection, a configuration) is apart from it by the *)
(* environment (S2N_IMW_APART_TAC gives the fact for each live block)       *)
let S2N_IMR_NONNULL = prove
 (`!(x:int64) n. 0 < n /\ nonoverlapping_modulo (2 EXP 64) (val x,n) (0,4096)
                 ==> ~(x = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nonoverlapping_modulo] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th))) THEN
  ASM_REWRITE_TAC[VAL_WORD_0] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN
  REWRITE_TAC[CONG_REFL] THEN ASM_ARITH_TAC);;
