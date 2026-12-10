(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The proof of the lift of s2n_finish_read to the invariant of the drivers: *)
(* the theorem S2N_HSL_FINISH_READ_CONTRACT2 of                              *)
(* s2n_hsl_finish_read2_spec.ml.                                             *)
(*                                                                           *)
(* The proof splits on the kind of the message (the first byte of the        *)
(* message is that of the client's Finished or not), instantiates the        *)
(* theorem of the five callees (s2n_hsl_finish_read_glue_spec.ml) at the     *)
(* ghost state, and proves its precondition (the ENTRY goal,                 *)
(* s2n_hsl_finish_read_entry.ml) and the invariant and the frame at the      *)
(* return (the AFTER goal, s2n_hsl_finish_read_after.ml, with the closers of *)
(* the atoms of the client's Finished of s2n_hsl_finish_read_cf_after.ml).   *)
(* The statements that the proof assumes are discharged in                   *)
(* s2n_contracts_discharged_hsfr.ml, s2n_hsl_finish_read_kept_proof.ml and   *)
(* s2n_hsl_finish_read_kept_cfg_proof.ml.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_cf_after.ml";;

(* ------------------------------------------------------------------------- *)
(* The proof of the lift of s2n_finish_read: the two kinds of message (the   *)
(* client's Finished, and the ClientHello), each with the entry goal (the    *)
(* precondition of the glue) and the goal after the call (the invariant at   *)
(* the return).                                                              *)
(* ------------------------------------------------------------------------- *)

let hfr_set_entry : tactic = fun g ->
  hfr_frame_states := (`u0:armstate`,`u1:armstate`);
  hfr_blk_extra := [];
  ALL_TAC g;;

let hfr_set_after : tactic = fun g ->
  hfr_frame_states := (`s:armstate`,`s':armstate`);
  hfr_blk_extra := [];
  ALL_TAC g;;

let hfr_entry_tac (is_cf:bool) : tactic =
  hfr_set_entry THEN
  (if is_cf then hfr_prep_cf_tac else hfr_prep_ch_tac) THEN
  REPEAT CONJ_TAC THEN hfr_entry_close;;

(* the facts of the trace at the final state, from the assumptions *)
let hfr_with_facts (is_cf:bool) (f:thm list -> tactic) : tactic = fun g ->
  f (if is_cf then hfr_trace_facts_of_cf (fst g) else hfr_trace_facts_of (fst
    g)) g;;

let hfr_after_chain_ch : tactic =
  let r1 = S2N_HFR_FRAME_BYTES_R1 in
  hfr_after_q_tac THEN hfr_expand_lists_tac THEN hfr_fields_facts_tac r1 THEN
  hfr_ini_facts_tac THEN hfr_trace_facts_ch_tac THEN
  hfr_with_facts false hfr_norm_trace_asl_tac THEN hfr_geq_norm_asl_tac THEN
  hfr_pkv_eq_tac THEN hfr_kblind_gen_tac S2N_HFR_KBLIND_CFG_PROVED THEN
  hfr_cfg_facts_tac THEN
  hfr_with_facts false (hfr_hio_facts_tac r1) THEN
  hfr_p0_facts_tac THEN hfr_suite_eq_tac r1 THEN
  hfr_with_facts false (hfr_hashes_facts_tac r1) THEN
  hfr_after_unfold2_tac THEN
  hfr_with_facts false (hfr_atom_all r1);;

(* the closers of the atoms of the Finished kind that are not those of the
   generic dispatcher (a list that the files of the clusters extend) *)
let hfr_cf_atom_closers : (thm -> thm list -> tactic) list ref = ref [];;

let hfr_atom_all_cf2 (flem:thm) (facts:thm list) : tactic = fun g ->
  FIRST (hfr_atom_all_cf flem facts ::
         map (fun f -> (f flem facts THEN NO_TAC)) !hfr_cf_atom_closers) g;;

let () = hfr_cf_atom_closers :=
  [hfrcf_kex_tac; hfrcf_aead_tac; hfrcf_rec_tac; hfrcf_ptr_tac;
   hfrcf_out_tac];;

let hfr_after_chain_cf : tactic =
  let r1 = S2N_HFR_FRAME_BYTES_R1 in
  hfr_after_q_cf_tac THEN hfr_expand_lists_tac THEN hfr_trace_facts_cf_tac THEN
  hfr_dec_compose_cf_tac THEN hfr_fields_facts_tac r1 THEN
  hfr_ini_facts_tac THEN
  hfr_with_facts true hfr_norm_trace_asl_tac THEN hfr_geq_norm_asl_tac THEN
  hfr_pkv_eq_tac THEN hfr_kblind_gen_tac S2N_HFR_KBLIND_CFG_PROVED THEN
  hfr_cfg_facts_tac THEN
  hfr_with_facts true (hfr_hio_facts_tac r1) THEN
  hfr_p0_facts_tac THEN hfr_suite_eq_tac r1 THEN
  (fun g ->
     let nf1 = snd (find (fun (_,t) ->
       concl t = `tls_nfin (tls_ev_msgs (tr:tls_ev list)) = 1`) (fst g)) in
     let nonempty = MP (SPEC `tls_ev_msgs (tr:tls_ev list)`
                          S2N_HFR_NFIN1_NONEMPTY) nf1 in
     hfr_with_facts true (hfr_hashes_facts_gen_tac [nonempty] r1) g) THEN
  hfrcf_klen_fact_tac THEN hfrcf_facts_tac THEN
  hfr_after_unfold2_tac THEN
  hfr_with_facts true (hfr_atom_all_cf2 r1);;

let hfr_after_mt_cf =
 `s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
    (val (mn:int32)) = 13`;;

let hfr_after_mt_ch =
 `s2n_conn_message_type_gcc13_O2 (word 2) hs12 (val (htype:int32))
    (val (mn:int32)) = 0`;;

let hfr_after_tac (is_cf:bool) : tactic =
  hfr_set_after THEN
  (if is_cf then hfr_after_prep_cf_tac else hfr_after_prep_ch_tac) THEN
  (if is_cf then hfr_after_frame_cf_tac hfr_after_mt_cf
   else hfr_after_frame_tac hfr_after_mt_ch) THEN
  (if is_cf then hfr_after_ex_live_tac hfr_cf_pairs
   else (hfr_after_ex_tac THEN hfr_after_live_tac)) THEN
  CONJ_TAC THENL
   [hfr_after_stage1 THEN (if is_cf then hfr_after_chain_cf
                           else hfr_after_chain_ch);
    hfr_after_frame_goal_tac];;

let hfr_kind_tac (is_cf:bool) : tactic = fun g ->
  let gth = SPECL (hfr_inst_terms (hfr_ik2 is_cf) hfr_pa (hfr_q2 is_cf)
                     (hfr_nl2 is_cf) (hfr_ws2 is_cf)) S2N_HFR_GLUE in
  (HSL_LIFT_TAC gth THEN CONJ_TAC THENL
    [hfr_entry_tac is_cf; hfr_after_tac is_cf]) g;;

let hfr_top_tac : tactic =
  hfr_intro_tac THEN hfr_intro2_tac THEN hfr_ghost_tac THEN
  ASM_CASES_TAC `HD (m:byte list) = word 20:byte` THENL
   [hfr_kind_tac true; hfr_kind_tac false];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HSL_FINISH_READ_CONTRACT2 = prove
 (S2N_HSL_FINISH_READ_CONTRACT2_STMT, hfr_top_tac);;
