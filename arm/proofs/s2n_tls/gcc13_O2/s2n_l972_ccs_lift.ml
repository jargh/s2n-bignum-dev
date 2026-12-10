(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TAIL L972 OF THE WRITE PASS OF s2n_negotiate_impl FOR A               *)
(* change_cipher_spec RECORD OF THE SERVER: the label lemma S2N_IMW_L972_B   *)
(* (the case B of s2n_l972_cases.ml), proved from the glue theorem           *)
(* S2N_L972CC_GLUE (s2n_l972_ccs_glue_spec.ml) with the tactics of           *)
(* s2n_l972_ccs_lift_lib.ml.                                                 *)
(*                                                                           *)
(* The proof introduces the ghost values of the entry state, splits on the   *)
(* case (the event in flight is the record of the server, the record type is *)
(* 20), instantiates the glue at them (the stack pointer of the glue is the  *)
(* one of the pass lowered by 96 bytes; the blocks of the connection, of the *)
(* hashes, of the crypto parameters, of the configuration and of the blobs   *)
(* of handshake.io and out are carved out of the model of the allocator) and *)
(* proves the two goals of the lift: the entry goal (the hypotheses of the   *)
(* glue, from the invariant at the entry), and the goal after the call (the  *)
(* postcondition and the frame of the lemma, from those of the glue).        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_ccs_lift_lib.ml";;

(* the frame facts that the tactics of the closers use, for the states of    *)
(* the entry goal (u0 and u1: the key schedule contract) and of the goal     *)
(* after the call (s and s')                                                 *)
let l972cc_set_entry : tactic = fun g ->
  hfr_frame_states := (`u0:armstate`,`u1:armstate`);
  hfr_blk_extra := [`obdata:int64`, `val(osize:int32)`];
  ALL_TAC g;;

let l972cc_set_after : tactic = fun g ->
  hfr_frame_states := (`s:armstate`,`s':armstate`);
  hfr_blk_extra := [`obdata:int64`, `val(osize:int32)`];
  ALL_TAC g;;

(* the facts of the invariant at the entry state, the position in the        *)
(* tables, the kind of the message (entry 14), the blocks of the connection  *)
let l972cc_prep : tactic =
  l972cc_facts_tac THEN hfr_prims_tac THEN hfr_env_tac THEN hfr_flags_tac THEN
  hfr_ghostvals_tac THEN l972cc_abs_unfold_tac THEN l972cc_derive_tac THEN
  l972cc_msgs_tac THEN l972cc_len2_tac THEN hfr_nfin2_tac THEN
  hfr_split_tac THEN hfr_resolve_tac THEN hfr_split_tac THEN
  hfr_resolve_tac THEN hfr_split_tac THEN hfr_resolve_tac THEN
  hfr_split_tac THEN l972cc_regs_tac THEN l972cc_io_tac THEN
  hfr_misc_tac THEN l972cc_sne_tac THEN l972cc_obnz_tac THEN
  hfr_split_tac THEN hfr_resolve_tac THEN hfr_split_tac THEN
  l972cc_nest_norm_tac THEN hfr_geq_norm_asl_tac THEN l972cc_blocks_tac THEN
  l972cc_carve_tac THEN hfr_pairwise_tac THEN hfr_block_fixed_tac THEN
  l972cc_stuffer_tac THEN l972cc_bounds_tac THEN l972cc_bit8_tac THEN
  l972cc_mt_tac THEN l972ccx_cipher_tac THEN l972cc_secrets_tac;;

let l972cc_entry_tac : tactic =
  l972cc_set_entry THEN hfr_entry_start_tac THEN l972cc_prep THEN
  l972cc_entry_run;;

let l972cc_after_tac : tactic =
  l972cc_set_after THEN hfr_after_start_tac THEN l972cc_prep THEN
  l972cc_after_frame_tac THEN l972cc_reg_facts_tac THEN
  l972cc_kblind_tac S2N_L972CC_BLIND THEN l972cc_pos_tac THEN
  l972cc_kept_facts_tac THEN l972cc_ghost_facts_tac THEN
  l972cc_pos_prep THEN
  l972cc_kblind_tac2 S2N_L972_KBLIND0_CFG `s2n_l972_W` s2n_l972_W THEN
  l972cc_slot_facts_tac THEN l972cc_live_facts_tac THEN
  l972cc_ex_facts_tac THEN l972cc_after_post;;

let S2N_IMW_L972_B = prove(S2N_IMW_L972_B_STMT,
  l972cc_intro_tac THEN l972cc_case_tac THEN l972cc_env_unfold_tac THEN
  l972cc_ghost_tac THEN
  (fun g -> HSL_LIFT_TAC (l972cc_gth ()) g) THEN CONJ_TAC THENL
   [l972cc_entry_tac; l972cc_after_tac]);;
