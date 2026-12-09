(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness lemma S2N_RIO_KBLIND_R of s2n_rrt_kbo_spec.ml: the relation *)
(* of the record layer (s2n_rel_rec) holds at every state that agrees with   *)
(* the state before the call outside the regions of N, for the records ri'   *)
(* of the ghost state, if the client's sequence number of the secure block   *)
(* is that of the clauses of the relation for the trace with one or two      *)
(* Finished messages. The proof is that of S2N_RIO_KBLIND_N (the same zone   *)
(* and facts) with the transfer lemma of s2n_rio_kzone_r.ml.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_kbo_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kzone_r.ml";;

(* the piece of the secure block that holds the IVs is in the list of the   *)
(* zone; the state s' that agrees, with the clauses on the client's         *)
(* sequence number as assumptions (the ghost state without ri' tied to g)   *)
let s2n_rkr_prep6 : tactic =
  MP_TAC(SPECL [`conn:int64`; `live:H->(int64#num)list`; `h:H`;
                `hd:int64`; `hs:num`; `s:armstate`] S2N_RKR_PIECE_MEM) THEN
  DISCH_TAC THEN
  REWRITE_TAC[S2N_RKZ_BLIND_UNFOLD] THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC
      (map (REWRITE_RULE[ASSUME s2n_rkz_t_gtr]) (CONJUNCTS th))) THEN
  REWRITE_TAC[ASSUME s2n_rkz_t_gtr; ASSUME s2n_rkz_t_gss;
              ASSUME s2n_rkz_t_gro];;

(* ------------------------------------------------------------------------- *)
(* S2N_RIO_KBLIND_R.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_KBLIND_R_PROVED = prove(S2N_RIO_KBLIND_R_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  s2n_rkz_k_split_tac THEN
  s2n_rkn_prep1 THEN s2n_rkn_prep2 THEN s2n_rkn_prep3 THEN s2n_rkn_prep4 THEN
  s2n_rkn_prep5 THEN s2n_rkr_prep6 THEN
  S2N_XFER_TAC S2N_RKR_XF);;
