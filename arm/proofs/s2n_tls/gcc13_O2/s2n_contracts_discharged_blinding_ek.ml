(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contract s2n_blinding_contract_ek_gcc13_O2 of                         *)
(* s2n_connection_apply_error_blinding_ek_spec.ml is met by the code of      *)
(* s2n_connection_apply_error_blinding, for every connection, configuration, *)
(* clock callback, GOT slot and region: it is the theorem of                 *)
(* s2n_connection_apply_error_blinding_ek_proof.ml (the committed contract's *)
(* discharge lemma, S2N_BLINDING_CONTRACT_DISCHARGE of                       *)
(* s2n_contracts_discharged_blinding.ml, with the clause that the code       *)
(* afterwards is the one at the call or is not ignored by the blinding),     *)
(* with the ghosts of the fields that the code reads as the variables bound  *)
(* by the contract. The hypotheses of the lemma are the theorems of the      *)
(* callees of the function that are proved (s2n_calculate_stacktrace,        *)
(* s2n_error_get_type, s2n_atomic_flag_set, and the EK variants              *)
(* s2n_stuffer_wipe_ek, s2n_timer_start_ek and                               *)
(* s2n_connection_calculate_blinding_ek); the contracts of the library       *)
(* functions and the contract s2n_public_random_contract_ek_gcc13_O2 of      *)
(* s2n_public_random are antecedents of the contract, as they are of the     *)
(* theorem (the lemma holds for every s2n_public_random that meets that      *)
(* contract: an environment hypothesis, see                                  *)
(* s2n_public_random_contract_ek.ml and s2n_connection_apply_error_blinding_ *)
(* callees_spec.ml). The EK contract does not imply the committed contract   *)
(* s2n_blinding_contract_gcc13_O2 (its antecedent is the stronger EK         *)
(* contract of s2n_public_random), so the committed contract keeps its own   *)
(* lemma.                                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_ek_proof.ml";;

let S2N_BLINDING_CONTRACT_EK_DISCHARGE = prove
 (`!pc tga msf nsf rpf tlsb ea el ev conn cfg clk ctx fr frl ka kl
    (ko:num->K) cgf.
     s2n_blinding_contract_ek_gcc13_O2
      (word(pc + s2n_connection_apply_error_blinding)) pc tga msf nsf rpf
      tlsb ea el ev conn cfg clk ctx fr frl ka kl ko cgf`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blinding_contract_ek_gcc13_O2] THEN
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC
   S2N_CONNECTION_APPLY_ERROR_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;
