(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorems of s2n_client_key_share_recv_spec.ml from those of  *)
(* s2n_client_key_share_recv_kv_spec.ml: the statement of the latter is that *)
(* of the former with two more conjuncts in the outcome in which the vector  *)
(* of shares is well formed (the exact value of the client's key, and the    *)
(* fields that are kept when a share is kept), so the postcondition of the   *)
(* former is implied by that of the latter state by state, and the           *)
(* preconditions and the frames are the same (ENSURES_POSTCONDITION_THM).    *)
(* The proof of the simulation, the loop over the entries and the            *)
(* allocator is in s2n_client_key_share_recv_kv_proof.ml.                    *)
(*                                                                           *)
(* The implication of the postconditions splits the conditionals of the      *)
(* outcome (the NULL tests, the checks of the length and of the vector, the  *)
(* kept share) on the goal and rewrites the assumption (the postcondition of *)
(* the stronger statement) with each case, until both are the same, and      *)
(* then for the entries ks that the function reads takes the verdicts vc and *)
(* vk of the stronger statement and unfolds the lets.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_kv_proof.ml";;

(* Split the first conditional of the goal on its condition and rewrite the  *)
(* assumptions with the case                                                 *)

let S2N_KSR_CASE : tactic =
  COND_CASES_TAC THEN
  W(fun (asl,w) ->
    let cs = snd(hd asl) in RULE_ASSUM_TAC(REWRITE_RULE[cs]));;

let S2N_KSR_STEP : tactic =
  S2N_KSR_CASE THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC];;

let S2N_KSR_CLOSE : tactic =
  FIRST_ASSUM ACCEPT_TAC ORELSE
  (REPEAT S2N_KSR_CASE THEN ASM_REWRITE_TAC[]);;

(* The theorem of s2n_client_key_share_recv_spec.ml from the stronger one   *)
(* (kvth) of the same function                                              *)

let S2N_KSR_FROM_KV_TAC kvth =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL kvth) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
    EXISTS_TAC (rand(rator(concl th))) THEN
    CONJ_TAC THENL [ALL_TAC; ACCEPT_TAC th]) THEN
  GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  S2N_KSR_CASE THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  S2N_KSR_STEP THEN S2N_KSR_STEP THEN S2N_KSR_STEP THEN
  S2N_KSR_STEP THEN S2N_KSR_STEP THEN
  X_GEN_TAC `ks:(int16#byte list)list` THEN X_GEN_TAC `r:byte list` THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o
    SPECL [`ks:(int16#byte list)list`; `r:byte list`]) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `vc:bool list`
   (X_CHOOSE_THEN `vk:bool list`
     (fun th -> STRIP_ASSUME_TAC(REWRITE_RULE[LET_DEF; LET_END_DEF] th)))) THEN
  MAP_EVERY EXISTS_TAC [`vc:bool list`; `vk:bool list`] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN S2N_KSR_CLOSE;;

let S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_KSR_FROM_KV_TAC
   S2N_CLIENT_KEY_SHARE_RECV_KV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

(* The theorem with the contracts of the callees discharged                  *)

let S2N_CLIENT_KEY_SHARE_RECV_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CLIENT_KEY_SHARE_RECV_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_KSR_FROM_KV_TAC
   S2N_CLIENT_KEY_SHARE_RECV_KV_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;
