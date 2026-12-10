(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE TAIL L972 OF THE WRITE PASS OF s2n_negotiate_impl FOR THE             *)
(* EncryptedExtensions, THE Certificate AND THE CertificateVerify OF THE     *)
(* SERVER (the case A0 of s2n_l972_cases.ml: the entry of the table at the   *)
(* position is 16, 2 or 17, the secrets of the type 0, nothing is derived):  *)
(* the label lemma S2N_IMW_L972_A0, proved from the glue theorem             *)
(* S2N_L972_GLUE0 (s2n_l972_glue_spec.ml) with the tactics of                *)
(* s2n_l972_lift_lib.ml.                                                     *)
(*                                                                           *)
(* The glue theorem says what the six calls of the tail do relative to the   *)
(* theorems of their callees, for the facts of the state that it has as      *)
(* hypotheses: the handshake hashes are updated with the message in flight   *)
(* (the transcript of the trace with it), the secrets update and the key     *)
(* schedule update change nothing for these messages, the stuffers out and   *)
(* handshake.io are emptied and filled with a fixed byte, the message number *)
(* is advanced (one entry of the table), and the library keeps the rest. The *)
(* proof instantiates the glue at the ghost values of the entry state and    *)
(* has two goals: the entry goal (the hypotheses of the glue, from the       *)
(* invariant at the entry and the facts of the position in the tables) and   *)
(* the goal after the call (the postcondition and the frame of the lemma,    *)
(* from those of the glue). In the second the three exits of the glue are    *)
(* the exit of the loop with the invariant of the absorbed message, the      *)
(* error exit with the failure of the hash update, and the exit at the       *)
(* failure of the key schedule; the invariant at the first is carried to     *)
(* the final state by the kept parts (the blindness lemmas of s2n_l972k_     *)
(* spec.ml for the memory outside the regions that the tail writes), and by  *)
(* lemmas for the parts that it writes or that depend on the trace: the      *)
(* transcript hashes, the stuffers out and handshake.io, the position fields *)
(* and the unchanged secrets, keys and key exchange.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_l972_lift_lib.ml";;

(* the lift of the case A0 of the tail L972: the entry goal and the goal after
   the call, as tactics *)

let l972_set_entry : tactic = fun g ->
  hfr_frame_states := (`u0:armstate`,`u1:armstate`);
  hfr_blk_extra := [];
  ALL_TAC g;;

let l972_set_after : tactic = fun g ->
  hfr_frame_states := (`s:armstate`,`s':armstate`);
  hfr_blk_extra := [];
  ALL_TAC g;;

(* the facts of the invariant at the entry state, the position in the tables,
   the kind of the message, the blocks of the connection (entry goal) *)
let l972_a0_entry_prep : tactic =
  l972_named "e_start" (hfr_entry_start_tac) THEN
  l972_named "e_facts" (l972_facts_tac) THEN
  l972_named "e_prims" (hfr_prims_tac) THEN
  l972_named "e_env" (hfr_env_tac) THEN
  l972_named "e_flags" (hfr_flags_tac) THEN
  l972_named "e_ghostvals" (hfr_ghostvals_tac) THEN
  l972_named "e_abs_unfold" (l972_abs_unfold_tac) THEN
  l972_named "e_derive" (l972_derive_tac) THEN
  l972_named "e_nfin2" (hfr_nfin2_tac) THEN
  l972_named "e_split1" (hfr_split_tac) THEN
  l972_named "e_resolve1" (hfr_resolve_tac) THEN
  l972_named "e_split2" (hfr_split_tac) THEN
  l972_named "e_msgsne" ((MAP_EVERY ASSUME_TAC
      [SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972_MSGS_NE;
       SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972_MSGS_NE2])) THEN
  l972_named "e_resolve2" (hfr_resolve_tac) THEN
  l972_named "e_split3" (hfr_split_tac) THEN
  l972_named "e_resolve3" (hfr_resolve_tac) THEN
  l972_named "e_split4" (hfr_split_tac) THEN
  l972_named "e_regs" (l972_regs_tac) THEN
  l972_named "e_misc" (hfr_misc_tac) THEN
  l972_named "e_out_facts" (l972_out_facts_tac) THEN
  l972_named "e_obnz" (l972_obnz_tac) THEN
  l972_named "e_split5" (hfr_split_tac) THEN
  l972_named "e_resolve4" (hfr_resolve_tac) THEN
  l972_named "e_split6" (hfr_split_tac) THEN
  l972_named "e_nest_norm" (l972_nest_norm_tac) THEN
  l972_named "e_geq" (hfr_geq_norm_asl_tac) THEN
  l972_named "e_blocks" (l972_blocks_tac) THEN
  l972_named "e_carve" (l972_carve_tac) THEN
  l972_named "e_pairwise" (hfr_pairwise_tac) THEN
  l972_named "e_block_fixed" (hfr_block_fixed_tac) THEN
  l972_named "e_stuffer" (l972_stuffer_tac) THEN
  l972_named "e_bounds" (l972_bounds_tac) THEN
  l972_named "e_ch" (l972_ch_tac) THEN
  l972_named "e_bit8" (l972_bit8_tac) THEN
  l972_named "e_upd" (l972_upd_tac) THEN
  l972_named "e_trace" (l972_trace_tac) THEN
  l972_named "e_bounds7" (l972_bounds7_tac) THEN
  l972_named "e_mt" (l972_mt_tac) THEN
  l972_named "e_secrets" (l972_secrets_tac) THEN
  l972_named "e_cipher" (l972x_cipher_tac);;

let l972_a0_entry_tac : tactic =
  l972_set_entry THEN l972_a0_entry_prep THEN
  l972_named "e_conj" (CONV_TAC(DEPTH_CONV BETA_CONV) THEN REPEAT CONJ_TAC)
    THEN
  l972_named "e_close" l972_entry_close;;

(* the same for the goal after the call *)
let l972_a0_after_prep : tactic =
  l972_named "a_after_start" (l972_after_start_tac) THEN
  l972_named "a_facts" (l972_facts_tac) THEN
  l972_named "a_prims" (hfr_prims_tac) THEN
  l972_named "a_env" (hfr_env_tac) THEN
  l972_named "a_flags" (hfr_flags_tac) THEN
  l972_named "a_ghostvals" (hfr_ghostvals_tac) THEN
  l972_named "a_abs_unfold" (l972_abs_unfold_tac) THEN
  l972_named "a_derive" (l972_derive_tac) THEN
  l972_named "a_nfin2" (hfr_nfin2_tac) THEN
  l972_named "a_split1" (hfr_split_tac) THEN
  l972_named "a_resolve1" (hfr_resolve_tac) THEN
  l972_named "a_split2" (hfr_split_tac) THEN
  l972_named "a_msgsne" ((MAP_EVERY ASSUME_TAC
      [SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972_MSGS_NE;
       SPECL [`tr:tls_ev list`; `m:byte list`] S2N_L972_MSGS_NE2])) THEN
  l972_named "a_resolve2" (hfr_resolve_tac) THEN
  l972_named "a_split3" (hfr_split_tac) THEN
  l972_named "a_resolve3" (hfr_resolve_tac) THEN
  l972_named "a_split4" (hfr_split_tac) THEN
  l972_named "a_regs" (l972_regs_tac) THEN
  l972_named "a_misc" (hfr_misc_tac) THEN
  l972_named "a_out_facts" (l972_out_facts_tac) THEN
  l972_named "a_obnz" (l972_obnz_tac) THEN
  l972_named "a_split5" (hfr_split_tac) THEN
  l972_named "a_resolve4" (hfr_resolve_tac) THEN
  l972_named "a_split6" (hfr_split_tac) THEN
  l972_named "a_nest_norm" (l972_nest_norm_tac) THEN
  l972_named "a_geq" (hfr_geq_norm_asl_tac) THEN
  l972_named "a_blocks" (l972_blocks_tac) THEN
  l972_named "a_carve" (l972_carve_tac) THEN
  l972_named "a_pairwise" (hfr_pairwise_tac) THEN
  l972_named "a_block_fixed" (hfr_block_fixed_tac) THEN
  l972_named "a_stuffer" (l972_stuffer_tac) THEN
  l972_named "a_bounds" (l972_bounds_tac) THEN
  l972_named "a_ch" (l972_ch_tac) THEN
  l972_named "a_bit8" (l972_bit8_tac) THEN
  l972_named "a_upd" (l972_upd_tac) THEN
  l972_named "a_trace" (l972_trace_tac) THEN
  l972_named "a_bounds7" (l972_bounds7_tac) THEN
  l972_named "a_mt" (l972_mt_tac) THEN
  l972_named "a_secrets" (l972_secrets_tac) THEN
  l972_named "a_cipher" (l972x_cipher_tac);;


(* the three outcomes of the glue: success, the error exit at the offset 1040,
   the failure of the key schedule at 1024 *)
let l972_cases_tac : tactic =
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) &&
       can (find_term (fun t -> t = `read X0 s' = word 0`)) (lhand(concl th))
    then (REPEAT_TCL DISJ_CASES_THEN
            (fun th' -> MAP_EVERY ASSUME_TAC (CONJUNCTS th'))) th
    else NO_TAC);;

(* the invariant at the final state of the success exit: the facts of the
   glue and of the kept parts, then the atoms *)
let l972_a0_inv_facts : tactic =
  l972_named "q" hfr_after_q_tac THEN
  l972_named "expand_lists" hfr_expand_lists_tac THEN
  l972_named "facts2" l972_facts2_tac THEN
  l972_named "trace_facts" l972_trace_facts_tac THEN
  l972_named "oflags" l972_oflags_tac THEN
  l972_named "kblind" (l972_kblind_gen_tac S2N_L972K_BLIND0 []) THEN
  l972_named "kept_facts" l972_kept_facts_tac THEN
  l972_named "pkv_eq" l972_pkv_eq_tac THEN
  l972_named "kblind_cfg" (l972_kblind_gen_tac S2N_L972_KBLIND0_CFG []) THEN
  l972_named "mn_fact" l972_mn_fact_tac THEN
  l972_named "fields" (l972_fields_facts_tac S2N_L972_FRAME_BYTES_R2) THEN
  l972_named "ghost_facts" l972_ghost_facts_tac THEN
  l972_named "kept_norm" l972_kept_norm_tac THEN
  l972_named "nfin_norm" l972_nfin_norm_tac THEN
  l972_named "ini_owned" l972_ini_owned_tac THEN
  l972_named "ini_apart" l972_ini_apart_tac THEN
  l972_named "p0" l972_p0_facts_tac THEN
  l972_named "kex_facts" l972_kex_facts_tac THEN
  l972_named "suite_eq" (l972_suite_eq_tac S2N_L972_FRAME_BYTES_R2) THEN
  l972_named "hashes" (fun g -> l972_hashes_facts_tac S2N_L972_FRAME_BYTES_R2
              (l972_tfacts_of (fst g)) g);;

let l972_a0_inv : tactic =
  l972_a0_inv_facts THEN l972_named "atoms" l972_atoms_unfold_tac THEN
  l972_named "atom_close" l972_a0_atom_tac;;

let l972_a0_d0_tac : tactic =
  l972_d0_top THEN
  (CONJ_TAC THENL [l972x_keep_tac S2N_L972_FRAME_BYTES_R2; ALL_TAC]) THEN
  (CONJ_TAC THENL [l972_d0_mn; ALL_TAC]) THEN
  (CONJ_TAC THENL [l972x_keep_tac S2N_L972_FRAME_BYTES_R2; ALL_TAC]) THEN
  CONJ_TAC THENL [l972_a0_inv; l972_d0_measure];;

let l972_a0_after_tac : tactic =
  l972_set_after THEN l972_a0_after_prep THEN
  l972_frame_simp_tac THEN l972_after_ex_tac THEN l972_after_live_tac THEN
  CONJ_TAC THENL
   [CONJ_TAC THENL
     [l972x_keep_tac S2N_L972_FRAME_BYTES_R2;
      l972_inv_abs_tac THEN l972_cases_tac THENL
       [l972_named "d0" l972_a0_d0_tac; l972_named "d1" l972_d1_tac;
        l972_named "d2" l972_d2_tac]];
    l972_named "frame_goal" l972_frame_goal_tac];;

let S2N_IMW_L972_A0 = prove(S2N_IMW_L972_A0_STMT,
  l972_intro_tac THEN l972_case_tac s2n_l972_case_a0 "s2n_l972_case_a0" THEN
  l972_env_unfold_tac THEN l972_ghost_tac THEN
  HSL_LIFT_TAC (l972_gth0 ()) THEN
  CONJ_TAC THENL [l972_a0_entry_tac; l972_a0_after_tac]);;
