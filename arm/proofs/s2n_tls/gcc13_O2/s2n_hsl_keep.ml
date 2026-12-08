(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* What the driver gets from the postcondition of a receive contract: from   *)
(* s2n_hsl_keepv conn s' = s2n_hsl_keepv conn s (s2n_hsl_defs.ml: the values *)
(* kept by a handler) the facts about handshake.io, `in` and buffer_in that  *)
(* hold at s and that the call of s2n_finish_read needs at s' (the           *)
(* precondition of S2N_HSL_FINISH_READ_CONTRACT): the message is still in    *)
(* handshake.io (s2n_srv_io_sending: the write cursor and the bytes up to it *)
(* are kept, the read cursor is below it by the invariant of the stuffer),   *)
(* the record is consumed (s2n_drv_in_rec with no bytes left: the cursors    *)
(* and the flags of `in` and the write cursor of header_in are kept) and     *)
(* buffer_in has nothing left to read (s2n_drv_buf_in).                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;

let S2N_HSL_LENGTH_BYTELIST = prove
 (`!(a:int64) k (s:armstate). LENGTH (read (memory :> bytelist(a,k)) s) = k`,
  SUBGOAL_THEN
   `!k (a:int64) (m:int64->byte). LENGTH (read (bytelist(a,k)) m) = k`
   (fun th -> REWRITE_TAC[READ_COMPONENT_COMPOSE; th]) THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[bytelist_clauses; LENGTH]);;

let S2N_HSL_BYTELIST_0 = prove
 (`!(a:int64) (s:armstate). read (memory :> bytelist(a,0)) s = []`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses]);;

(* the message is still in handshake.io *)

let S2N_HSL_KEEPV_IO_SENDING = prove
 (`!(conn:int64) (m:byte list) (s:armstate) (s':armstate).
     s2n_hsl_keepv conn s' = s2n_hsl_keepv conn s /\
     s2n_srv_io_sending conn m s /\
     val(read (memory :> bytes32 (word_add conn
           (word s2n_connection__handshake__io__read_cursor))) s') <=
     val(read (memory :> bytes32 (word_add conn
           (word s2n_connection__handshake__io__write_cursor))) s')
     ==> s2n_srv_io_sending conn m s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hsl_keepv; s2n_srv_io_sending; LET_DEF; LET_END_DEF;
              PAIR_EQ; CONS_11; VAL_EQ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `val(read (memory :> bytes32 (word_add conn
      (word s2n_connection__handshake__io__write_cursor))) s') =
    LENGTH (m:byte list)`
   ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  W(fun (asl,w) ->
    let ths = map snd asl in
    let is_bl c =
      can (find_term (fun t -> is_const t && fst(dest_const t) = "bytelist"))
          c in
    let th9 = find (fun th -> let c = concl th in
                    is_eq c && is_bl c && free_in `s':armstate` (lhand c))
                   ths in
    let others = filter (fun th -> not (concl th = concl th9)) ths in
    let th9' = REWRITE_RULE others th9 in
    ASM_REWRITE_TAC[th9']));;

(* the record is consumed *)

let S2N_HSL_KEEPV_IN_REC = prove
 (`!(conn:int64) (ri:tls_rec list) (s:armstate) (s':armstate).
     s2n_hsl_keepv conn s' = s2n_hsl_keepv conn s /\
     s2n_drv_in_rec conn ri [] s
     ==> s2n_drv_in_rec conn ri [] s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hsl_keepv; s2n_drv_in_rec; LET_DEF; LET_END_DEF;
              PAIR_EQ; CONS_11; VAL_EQ] THEN
  STRIP_TAC THEN
  W(fun (asl,w) ->
    let ths = map snd asl in
    let is_bl c =
      can (find_term (fun t -> is_const t && fst(dest_const t) = "bytelist"))
          c in
    let thn = find (fun th -> let c = concl th in
                    is_eq c && is_bl c && rand c = `[]:byte list`) ths in
    let others = filter (fun th -> not (concl th = concl thn)) ths in
    let thl = REWRITE_RULE (S2N_HSL_LENGTH_BYTELIST :: LENGTH :: others)
                (AP_TERM `LENGTH:(byte list)->num` thn) in
    ASM_REWRITE_TAC[thl; S2N_HSL_BYTELIST_0] THEN ASM_ARITH_TAC));;

(* buffer_in has nothing left to read *)

let S2N_HSL_KEEPV_BUF_IN = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_hsl_keepv conn s' = s2n_hsl_keepv conn s /\
     s2n_drv_buf_in conn s
     ==> s2n_drv_buf_in conn s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hsl_keepv; s2n_drv_buf_in; LET_DEF; LET_END_DEF;
              PAIR_EQ; CONS_11; VAL_EQ] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* what a send handler keeps of the output stuffer: the fields, each as a    *)
(* word of the width of the field                                            *)

let S2N_HSL_KEEPO_FIELDS = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_hsl_keepo conn s' = s2n_hsl_keepo conn s
     ==> read (memory :> bytes64 (word_add conn
           (word s2n_connection__out__blob__data))) s' =
         read (memory :> bytes64 (word_add conn
           (word s2n_connection__out__blob__data))) s /\
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__out__blob__size))) s' =
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__out__blob__size))) s /\
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__out__blob__allocated))) s' =
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__out__blob__allocated))) s /\
         read (memory :> bytes8 (word_add conn
           (word s2n_connection__out__blob__growable))) s' =
         read (memory :> bytes8 (word_add conn
           (word s2n_connection__out__blob__growable))) s /\
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__out__read_cursor))) s' =
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__out__read_cursor))) s /\
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__out__write_cursor))) s' =
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__out__write_cursor))) s /\
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__out__high_water_mark))) s' =
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__out__high_water_mark))) s /\
         read (memory :> bytes8 (word_add conn
           (word s2n_connection__out__alloced))) s' =
         read (memory :> bytes8 (word_add conn
           (word s2n_connection__out__alloced))) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hsl_keepo; CONS_11; VAL_EQ] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[]);;

(* out was empty (drained by the flush) and still is *)

let S2N_HSL_KEEPO_DRAINED = prove
 (`!(conn:int64) (s:armstate) (s':armstate).
     s2n_hsl_keepo conn s' = s2n_hsl_keepo conn s /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__out__read_cursor))) s = word 0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__out__write_cursor))) s = word 0 /\
     read (memory :> bytes32 (word_add conn
       (word s2n_connection__out__high_water_mark))) s = word 0
     ==> read (memory :> bytes32 (word_add conn
           (word s2n_connection__out__read_cursor))) s' = word 0 /\
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__out__write_cursor))) s' = word 0 /\
         read (memory :> bytes32 (word_add conn
           (word s2n_connection__out__high_water_mark))) s' = word 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `s':armstate`]
                S2N_HSL_KEEPO_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;
