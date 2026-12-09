(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the statement of s2n_hsl_ch_hrr_spec.ml (package D3b of the      *)
(* lift of s2n_establish_session). It is the proof of the choices file       *)
(* (s2n_hsl_ch_choices_proof.ml), whose lemmas S2N_HCC_LEGAL_TWO and         *)
(* S2N_HCC_HRR_OK it uses, repeated here: a session that loaded the spec     *)
(* of this file after the choices file has the assumed theorem under the     *)
(* name S2N_HCC_HRR_FACTS, and the proof of this file binds it again to the  *)
(* proved one whatever the order of loading.                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_hrr_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_choices_proof.ml";;

let S2N_HCC_HRR_FACTS = prove
 (S2N_HCC_HRR_FACTS_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `S2N_HCP_MS_SHAPE (tls_ev_msgs tr)` THEN
  REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> ASM_MESON_TAC[th])
    (X_CHOOSE_THEN `c:byte list` (X_CHOOSE_THEN `h:byte list`
       STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[TLS_HRR_EVAL]) THEN
  MP_TAC(ISPEC `tls_dec_typed tls_msg_server_hello tls_get_server_hello h`
              (cases "option")) THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[tls_opt_all]; ALL_TAC] THEN
  ASM_REWRITE_TAC[tls_opt_all] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`c:byte list`; `h:byte list`;
                        `a:tls_server_hello`] THEN
  ASM_REWRITE_TAC[tls_sh_is_hrr] THEN
  (SUBGOAL_THEN `tls_srv_legal P cfg ss [] tr` ASSUME_TAC THENL
    [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[TLS_SRV_TRACE_ORDER] o
       check (fun th -> can (find_term (fun t ->
         try fst(dest_const t) = "tls_srv_trace" with _ -> false))
         (concl th))) THEN
     STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `[]:(byte list)list`; `c:byte list`;
                `h:byte list`] S2N_HCC_LEGAL_TWO) THEN
  ASM_REWRITE_TAC[APPEND] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`; `c:byte list`;
                `h:byte list`; `r2:bool`; `a:tls_server_hello`]
         S2N_HCC_HRR_OK) THEN
  ASM_REWRITE_TAC[tls_sh_is_hrr] THEN STRIP_TAC THEN
  EXISTS_TAC `g0:int16` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `tls_hrr_nocookie (tls_ev_msgs tr)` THEN
  ASM_REWRITE_TAC[tls_hrr_nocookie; tls_has_hrr; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[EL; HD; TL] THEN
  (SUBGOAL_THEN `EL 1 [c:byte list; h] = h` SUBST1_TAC THENL
    [REWRITE_TAC[num_CONV `1`; EL; TL; HD]; ALL_TAC]) THEN
  ASM_REWRITE_TAC[tls_opt_all]);;
