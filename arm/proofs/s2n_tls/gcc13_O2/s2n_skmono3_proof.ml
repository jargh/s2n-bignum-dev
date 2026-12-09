(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the lemmas of s2n_skmono3_spec.ml: the tactic                    *)
(* S2N_SKM_CONTRACT_TAC of s2n_skmono_proof.ml proves the first two; the     *)
(* third is the same proof for the window sk + 112 of s2n_public_random      *)
(* (its frame, and the regions that are apart from it), with the contract    *)
(* of RAND_public_bytes for sk as an assumption instead of the one for w.    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_skmono3_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_skmono_proof.ml";;

let S2N_SKM3_RAND_PUBLIC_BYTES = prove
 (S2N_SKM3_RAND_PUBLIC_BYTES_STMT,
  S2N_SKM_CONTRACT_TAC rand_public_bytes_contract);;

let S2N_SKM3_NANOSLEEP = prove
 (S2N_SKM3_NANOSLEEP_STMT,
  S2N_SKM_CONTRACT_TAC nanosleep_contract);;

(* the facts about the window sk + 112 of s2n_public_random *)

let S2N_SKM3_PR_NONOV_TAC =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         MATCH_MP_TAC S2N_SKM_NONOV THEN EXISTS_TAC `w + 112` THEN
         ASM_REWRITE_TAC[LE_ADD_RCANCEL];
         MATCH_MP_TAC S2N_SKM_NONOV_RIGHT THEN EXISTS_TAC `w + 112` THEN
         ASM_REWRITE_TAC[LE_ADD_RCANCEL]];;

let S2N_SKM3_PUBLIC_RANDOM_EK_MONO = prove
 (S2N_SKM3_PUBLIC_RANDOM_EK_MONO_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[s2n_public_random_contract_ek_gcc13_O2;
                              ALL]) THEN
  REWRITE_TAC[s2n_public_random_contract_ek_gcc13_O2; ALL] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) then MP_TAC(SPEC_ALL th) else failwith "") THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN S2N_SKM3_PR_NONOV_TAC;
    DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
    FIRST_ASSUM(fun th ->
      if s2n_skm_is_ensures th then EXISTS_TAC(rand(concl th))
      else failwith "") THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`stackpointer:int64`; `sk + 112`; `w + 112`]
                  S2N_SKM_CONTAINED) THEN
    ASM_REWRITE_TAC[LE_ADD_RCANCEL] THEN DISCH_TAC THEN
    REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN CONJ_TAC THENL
            [FIRST [MATCH_ACCEPT_TAC SUBSUMED_REFL;
                    S2N_SKM_SUBSUMED_MAYCHANGE_TAC];
             ALL_TAC]) THEN
    (MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
     S2N_SKM_SUBSUMED_MAYCHANGE_TAC)]);;
