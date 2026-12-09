(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_HSL_CH_KT_FACTS of s2n_hsl_ch_kt_spec.ml: the types of the   *)
(* extensions of list 0 have the fields of S2N_KT_EXTT (the facts of         *)
(* s2n_lib_static_ch of the environment of the invariant, in the form of a   *)
(* list), and the slot of list 0 and the slots of its array are the          *)
(* relocated pointers of the loader (s2n_srv_env_relocated).                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_kt_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_ghosts_proof.ml";;

let S2N_HSL_CH_KT_FACTS_TAC =
  S2N_HSL_CH_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                    s2n_lib_static; s2n_lib_static_ch; LET_DEF; LET_END_DEF]
    THEN
  ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
    ~select:(elf_slots_at (1048888 :: map (fun j -> 1028416 + 8 * j) (0--19)))
    THEN
  RULE_ASSUM_TAC s2n_hsl_ch_slot_norm THEN
  RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV)))
    THEN
  REWRITE_TAC[S2N_KT_STATIC_CH; S2N_KT_LIST_RELOC; S2N_KT_EXTT; ALL] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  CONV_TAC(DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV)) THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV(EL_CONV ORELSEC NUM_ADD_CONV ORELSEC
                        NUM_MULT_CONV)) THEN
    REWRITE_TAC[FST] THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let S2N_HSL_CH_KT_FACTS =
  let th = prove(S2N_HSL_CH_KT_FACTS_STMT, S2N_HSL_CH_KT_FACTS_TAC) in
  fun () -> th;;
