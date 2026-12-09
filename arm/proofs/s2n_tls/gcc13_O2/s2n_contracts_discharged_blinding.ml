(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The contract s2n_blinding_contract_gcc13_O2 of                            *)
(* s2n_connection_apply_error_blinding_spec.ml is met by the code of         *)
(* s2n_connection_apply_error_blinding, for every connection, configuration, *)
(* clock callback, GOT slot and region: it is the theorem of                 *)
(* s2n_connection_apply_error_blinding_proof.ml, with the ghosts of the      *)
(* fields that the code reads as the variables bound by the contract. The    *)
(* hypotheses of the lemma are the theorems of the callees of the function   *)
(* that are proved (s2n_calculate_stacktrace, s2n_error_get_type,            *)
(* s2n_atomic_flag_set, s2n_stuffer_wipe, s2n_timer_start and                *)
(* s2n_connection_calculate_blinding); the contracts of the library          *)
(* functions and the contract s2n_public_random_contract_gcc13_O2 of         *)
(* s2n_public_random are antecedents of the contract, as they are of the     *)
(* theorem (the lemma holds for every s2n_public_random that meets the       *)
(* contract). That contract cannot be discharged: the rejection loop of      *)
(* s2n_public_random ends only if the generator does not return rejected     *)
(* numbers for ever (see                                                     *)
(* s2n_connection_apply_error_blinding_callees_spec.ml), so that a final     *)
(* claim that uses this lemma needs that hypothesis.                         *)
(*                                                                           *)
(* The contract that this one corrects, s2n_read_full_record_blinding_       *)
(* contract_gcc13_O2 of s2n_read_full_record_spec.ml, is not met (see        *)
(* CONTRACT_AUDIT.md): it fixes nothing of the connection and nothing of     *)
(* the environment, and its frame is the whole connection.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_proof.ml";;

let S2N_BLINDING_CONTRACT_DISCHARGE = prove
 (`!pc tga msf nsf rpf tlsb ea el ev conn cfg clk ctx fr frl ka kl
    (ko:num->K) cgf.
     s2n_blinding_contract_gcc13_O2
      (word(pc + s2n_connection_apply_error_blinding)) pc tga msf nsf rpf
      tlsb ea el ev conn cfg clk ctx fr frl ka kl ko cgf`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blinding_contract_gcc13_O2] THEN
  REPEAT GEN_TAC THEN
  MATCH_ACCEPT_TAC
   S2N_CONNECTION_APPLY_ERROR_BLINDING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;
