(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the two statements of s2n_handshake_message_process_spec.ml:     *)
(* S2N_HANDSHAKE_MESSAGE_PROCESS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT (the      *)
(* entry of the function) and S2N_HANDSHAKE_MESSAGE_PROCESS_LOOP_GCC13_O2    *)
(* (the loop over the messages, the label at offset 80).                     *)
(*                                                                           *)
(* The loop is proved by the paths of the code (the statements of            *)
(* s2n_mp_parts_spec.ml, each with its proof file s2n_mp_<path>_proof.ml,    *)
(* and the glue lemma in s2n_handshake_message_process_loop_proof.ml); the   *)
(* entry follows from the loop and from the blindness of the invariant to    *)
(* the frame of the prologue (s2n_handshake_message_process_call_proof.ml,   *)
(* S2N_MP_MIDBLIND in s2n_mp_midblind_proof.ml). This file only loads them:  *)
(* the two theorems are bound by the files that prove them.                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_process_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_message_process_call_proof.ml";;
