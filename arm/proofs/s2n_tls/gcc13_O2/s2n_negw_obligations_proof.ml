(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The obligations S2N_NEGW_OBL_FL1 and S2N_NEGW_OBL_FL2 of the wrapper      *)
(* s2n_negotiate: the parts of the invariant at a state that differs from    *)
(* another one only in the window of the wrapper (the flag negotiate_in_use  *)
(* and the embedded event are the only fields that the wrapper writes in     *)
(* the connection) are transferred part by part (s2n_inv_xfer.ml): the       *)
(* invariant between calls with the flag set is the invariant of the         *)
(* driver (FL1), and the parts of the invariant after the call with the      *)
(* flag clear are the parts of the invariant between calls (FL2).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_inv_xfer.ml";;

let fl1_goal_tac : tactic =
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    S2N_XFER_TAC S2N_XF_TIE;
    S2N_XFER_TAC S2N_XF_PENDING_IN_EQ;
    S2N_XFER_ANY_TAC;
    REWRITE_TAC[s2n_drv_secrets] THEN DISJ1_TAC THEN S2N_XFER_ANY_TAC;
    negw_fl_imp_tac THEN S2N_XFER_ANY_TAC];;

let S2N_NEGW_OBL_FL1_PROVED = prove(S2N_NEGW_OBL_FL1_STMT,
  STRIP_TAC THEN
  negw_fl_unfold "s2n_srv_inv" [s2n_srv_inv] THEN
  negw_fl_unfold "s2n_srv_mem" [s2n_srv_mem] THEN
  negw_fl_unfold "s2n_srv_int2" [s2n_srv_int2] THEN
  negw_fl_unfold "s2n_srv_int_core" [s2n_srv_int_core] THEN
  negw_fl_zf_tac THEN
  REWRITE_TAC[s2n_drv_inv; s2n_drv_core; s2n_drv_mem; s2n_drv_int_core] THEN
  REPEAT CONJ_TAC THEN fl1_goal_tac);;

let negw_fl2_zf_tac : tactic =
  SUBGOAL_THEN
   `MEM (conn:int64,s2n_connection_size) ((live:H->(int64#num)list) (h':H))`
   ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if negw_has_head "s2n_srv_heap" th
      then ACCEPT_TAC(CONJUNCT1(REWRITE_RULE[s2n_srv_heap] th))
      else NO_TAC);
    ALL_TAC] THEN
  negw_fl_nonnull_tac negw_h' THEN
  SUBGOAL_THEN
   `s2n_zf pc ka kl io iol conn (live:H->(int64#num)list) (h':H)
      (s2n_negw_win stackpointer conn tlsb eloc)` ASSUME_TAC THENL
   [MP_TAC(SPECL (map (fun v -> if v = negw_V "h" then negw_h' else v) wr_vs
                   @ [`s:armstate`]) S2N_NEGW_ZONE_APART) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM(fun th ->
          if negw_has_head "s2n_srv_env_hyp" th then ACCEPT_TAC th
          else NO_TAC);
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC];;

let fl2_goal_tac : tactic =
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    S2N_XFER_TAC S2N_XF_PENDING_IN_EQ;
    S2N_XFER_ANY_TAC;
    negw_fl_imp_tac THEN S2N_XFER_ANY_TAC];;

let S2N_NEGW_OBL_FL2_PROVED = prove(S2N_NEGW_OBL_FL2_STMT,
  STRIP_TAC THEN
  negw_fl_unfold "s2n_negw_dparts" [s2n_negw_dparts] THEN
  negw_fl_unfold "s2n_drv_mem" [s2n_drv_mem] THEN
  negw_fl_unfold "s2n_srv_int2" [s2n_srv_int2] THEN
  negw_fl_unfold "s2n_srv_int_core" [s2n_srv_int_core] THEN
  negw_fl2_zf_tac THEN
  REWRITE_TAC[s2n_negw_sparts; s2n_srv_mem; s2n_srv_int2;
              s2n_srv_int_core] THEN
  REPEAT CONJ_TAC THEN fl2_goal_tac);;
