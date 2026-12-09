(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The lemma S2N_IMX_ENV_BLIND_AUX of s2n_imx_ck.ml: the blindness to the    *)
(* window of the callees of the write pass (the stack window, the            *)
(* thread-local block, *blocked and errno) of the invariant inside a call    *)
(* (as S2N_IMW_ENV_BLIND_SINV) with, as the blind predicate, the parts of    *)
(* the invariant between calls that the invariant inside a call does not     *)
(* have (s2n_imw_drvonly), the message in handshake.io (the header and the   *)
(* body: s2n_srv_io_hmsg) and the kept values of out, of the handshake       *)
(* state, of the input side and of the status of the record                  *)
(* (s2n_hsl_keepo conn s = kepto).                                           *)
(*                                                                           *)
(* The transfer lemmas of the parts (s2n_inv_xfer.ml) do the parts of        *)
(* s2n_imw_drvonly; the other two need a read set, an agreement lemma and a  *)
(* classification of the read set in the zone, which are new here: the 17    *)
(* fields of the kept values (S2N_AGREE_KEEPO_EQ, S2N_ZC_FPL_KEEPO) and the  *)
(* message in handshake.io (S2N_AGREE_IO_HMSG, S2N_ZC_FPL_IO_MSG: the        *)
(* blob of handshake.io is a live block that the connection owns, and the    *)
(* length of the message is below 2^32 by the bound on the body).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_env_blind_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imx_ck.ml";;

(* The read set of the kept values (the fields of out, the handshake state, *)
(* the input side and the status of the record), its agreement lemma and   *)
(* its classification in the zone.                                         *)

let s2n_fpl_keepo = new_definition
 `s2n_fpl_keepo (conn:int64) : (int64#num)list =
    [word_add conn (word s2n_connection__out__blob__data),8;
     word_add conn (word s2n_connection__out__blob__size),4;
     word_add conn (word s2n_connection__out__blob__allocated),4;
     word_add conn (word s2n_connection__out__blob__growable),1;
     word_add conn (word s2n_connection__out__read_cursor),4;
     word_add conn (word s2n_connection__out__write_cursor),4;
     word_add conn (word s2n_connection__out__high_water_mark),4;
     word_add conn (word s2n_connection__out__alloced),1;
     word_add conn (word s2n_connection__handshake__handshake_type),4;
     word_add conn (word s2n_connection__handshake__message_number),4;
     word_add conn (word s2n_connection__handshake__state_machine),4;
     word_add conn (word s2n_connection__header_in__write_cursor),4;
     word_add conn (word s2n_connection__in__blob__data),8;
     word_add conn (word s2n_connection__in__read_cursor),4;
     word_add conn (word s2n_connection__in__write_cursor),4;
     word_add conn (word s2n_connection__buffer_in__read_cursor),4;
     word_add conn (word s2n_connection__in_status),4;
     word_add conn (word s2n_connection__buffer_in__blob__data),8;
     word_add conn (word s2n_connection__buffer_in__write_cursor),4]`;;

let S2N_AGREE_KEEPO_EQ = prove
 (`!(conn:int64) (k:num list) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_keepo conn) s s'
     ==> (s2n_hsl_keepo conn s' = k <=> s2n_hsl_keepo conn s = k)`,
  S2N_AGREE_LEAF_TAC [s2n_fpl_keepo] [s2n_hsl_keepo] []);;

let S2N_ZC_FPL_KEEPO = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H).
     s2n_zc pc ka kl io iol conn live h (s2n_fpl_keepo conn)`,
  REPEAT GEN_TAC THEN S2N_ZC_FIELDS_TAC [s2n_fpl_keepo]);;

(* The message in handshake.io (the header and the body): the agreement    *)
(* lemma, the classification of its read set in the zone, and the two      *)
(* transfer lemmas that the blindness lemma uses.                          *)

let S2N_AGREE_IO_HMSG = prove
 (`!(conn:int64) (mt:byte) (body:byte list) (s:armstate) (s':armstate).
     s2n_agree (s2n_fpl_io_msg conn (APPEND [mt; word 0; word 0; word 0] body)
                  s) s s'
     ==> (s2n_srv_io_hmsg conn mt body s' <=> s2n_srv_io_hmsg conn mt body s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_io_hmsg] THEN
  MATCH_ACCEPT_TAC(SPECL [`conn:int64`;
    `APPEND [mt; word 0; word 0; word 0] (body:byte list)`; `s:armstate`;
    `s':armstate`] S2N_AGREE_IO_MSG));;

let S2N_ZC_FPL_IO_MSG = prove
 (`!pc ka kl io iol (conn:int64) (live:H->(int64#num)list) (h:H) cfg ms
    (s:armstate) (m:byte list).
     s2n_int_heap pc cfg conn live h ms s /\ s2n_int_bufs conn live h s /\
     s2n_srv_heap conn live h s /\ LENGTH m < 4294967296 /\
     s2n_srv_io_msg conn m s
     ==> s2n_zc pc ka kl io iol conn live h (s2n_fpl_io_msg conn m s)`,
  REPEAT GEN_TAC THEN S2N_ZC_FACTS_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_srv_io_msg]) THEN
  FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) &&
       can (find_term (fun t -> t = `word(LENGTH (m:byte list)):int32`))
           (concl th)
    then MAP_EVERY ASSUME_TAC (CONJUNCTS th) else NO_TAC) THEN
  SUBGOAL_THEN
   `val(read (memory :> bytes32 (word_add (conn:int64) (word 1900)))
          (s:armstate)) = LENGTH (m:byte list)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    CONV_TAC NUM_REDUCE_CONV THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_fpl_io_msg; S2N_ZC_NIL; S2N_ZC_CONS; S2N_ZC_APPEND;
              S2N_WORD_ADD_NEST; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THENL
   [S2N_ZC_ATOM2_TAC; S2N_ZC_ATOM2_TAC; S2N_ZC_ATOM2_TAC;
    FIRST_ASSUM(fun th ->
      if (try rand(concl th) = `LENGTH (m:byte list)` with Failure _ -> false)
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    MATCH_MP_TAC S2N_ZC_RANGE0 THEN
    EXISTS_TAC `val(read (memory :> bytes32 (word_add conn (word 1880))) s)`
      THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `val(read (memory :> bytes32 (word_add conn (word 1904)))
                        (s:armstate))` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      REWRITE_TAC[S2N_RD32_LT];
      REWRITE_TAC[VAL_EQ_0] THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN
                                   FIRST_ASSUM ACCEPT_TAC)]]]);;

let S2N_XF_KEEPO_EQ = s2n_xf_build S2N_AGREE_KEEPO_EQ S2N_ZC_FPL_KEEPO;;
let S2N_XF_IO_HMSG = s2n_xf_build S2N_AGREE_IO_HMSG S2N_ZC_FPL_IO_MSG;;

(* The blindness lemma: the goals of the parts, the table of the transfer *)
(* lemmas with the message in handshake.io, and the proof.                 *)

let () = s2n_xf_table_b :=
  ("s2n_srv_io_hmsg", S2N_XF_IO_HMSG) :: !s2n_xf_table_b;;

(* the goals: the parts of drvonly, the message in handshake.io and the     *)
(* equation of the kept values                                               *)
let aux_goal_tac : tactic =
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    S2N_XFER_TAC S2N_XF_TIE;
    S2N_XFER_TAC S2N_XF_PENDING_IN_EQ;
    S2N_XFER_TAC S2N_XF_KEEPO_EQ;
    S2N_XFER_ANY_B_TAC;
    negw_fl_imp_tac THEN S2N_XFER_ANY_B_TAC];;

let S2N_IMX_ENV_BLIND_AUX_PROVED = prove(S2N_IMX_ENV_BLIND_AUX_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  EVERY (map (fun (hd_,defs) -> negw_fl_unfold hd_ defs)
    [("s2n_srv_inv_send_in",[s2n_srv_inv_send_in]);
     ("s2n_srv_mem_in",[s2n_srv_mem_in]);
     ("s2n_srv_int_core",[s2n_srv_int_core]);
     ("s2n_imw_drvonly",[s2n_imw_drvonly])]) THEN
  SUBGOAL_THEN
   `s2n_srv_io_msg (conn:int64)
      (APPEND [mt:byte; word 0; word 0; word 0] (body:byte list))
      (s:armstate)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if negw_has_head "s2n_srv_io_hmsg" th
      then ACCEPT_TAC(REWRITE_RULE[s2n_srv_io_hmsg] th) else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `LENGTH (APPEND [mt:byte; word 0; word 0; word 0] (body:byte list))
    < 4294967296` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN
    FIRST_ASSUM(fun th ->
      if (try rand(concl th) = `2 EXP 24` with Failure _ -> false)
      then MP_TAC th else NO_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[s2n_hsl_blind] THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `s2n_negw_agree [word_sub (stackpointer:int64) (word(sk + n)),sk + n;
                    tlsb:int64,libs2n_tls_size; blocked:int64,4;
                    eloc:int64,4] (s:armstate) (s':armstate)` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_negw_agree] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  blind_mem_tac THEN
  MP_TAC(SPEC_ALL S2N_NEGW_ZONE_APART2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun th ->
        if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    STRIP_TAC] THEN
  REWRITE_TAC[s2n_imw_drvonly] THEN
  REPEAT CONJ_TAC THEN aux_goal_tac);;
