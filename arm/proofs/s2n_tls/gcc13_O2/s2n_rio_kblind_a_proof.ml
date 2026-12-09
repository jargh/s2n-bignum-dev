(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness lemma S2N_RIO_KBLIND_A of s2n_rio_kblind_a_spec.ml: the     *)
(* parts of Ka (the configuration, the AEAD and cipher contexts, the key     *)
(* exchange objects and the hashes without the HMAC state of the initial     *)
(* parameters) hold at every state that agrees with the state before the     *)
(* call outside the regions of N, whatever the contents of the region of     *)
(* AWS-LC, if the decoders of the new contents are those of the old ones.    *)
(* The proof is that of S2N_RIO_KBLIND_N (the same zone, the same facts),    *)
(* with the agreement lemmas of s2n_rio_kzone_a.ml for the four parts.       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kblind_a_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_kzone_a.ml";;

(* the state s' that agrees, with the equalities of the decoders as          *)
(* assumptions, and the parts at the ghost state of s                        *)
let s2n_rka_prep6 : tactic =
  REWRITE_TAC[S2N_RKZ_BLIND_UNFOLD] THEN
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REWRITE_TAC[ASSUME s2n_rkz_t_gtr; ASSUME s2n_rkz_t_gfl;
              ASSUME s2n_rkz_t_gss] THEN
  REPEAT CONJ_TAC;;

(* the hashes: the part without the HMAC state is transferred, the HMAC     *)
(* state is the hypothesis                                                  *)
let s2n_rka_hashes_tac : tactic =
  DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if negw_has_head "s2n_int_hashes" th
    then ASSUME_TAC(CONJUNCT1(REWRITE_RULE[S2N_RKA_HASHES_SPLIT] th))
    else NO_TAC) THEN
  REWRITE_TAC[S2N_RKA_HASHES_SPLIT] THEN
  CONJ_TAC THENL [S2N_RKA_XFER_ANY_TAC; FIRST_ASSUM ACCEPT_TAC];;

(* ------------------------------------------------------------------------- *)
(* S2N_RIO_KBLIND_A.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_RIO_KBLIND_A_PROVED = prove(S2N_RIO_KBLIND_A_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  s2n_rkz_k_split_tac THEN
  s2n_rkn_prep1 THEN s2n_rkn_prep2 THEN s2n_rkn_prep3 THEN s2n_rkn_prep4 THEN
  s2n_rkn_prep5 THEN s2n_rka_prep6 THEN
  (fun (asl,w) ->
     if is_imp w then s2n_rka_hashes_tac (asl,w)
     else S2N_RKA_XFER_ANY_TAC (asl,w)));;
