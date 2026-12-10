(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_MP_L12_T1A_STMT of s2n_mp_parts_spec.ml, a path of the loop  *)
(* of s2n_handshake_message_process with TLS 1.2 (state_machine <> 2): the   *)
(* header of the message is complete in handshake.io and nothing is left in  *)
(* `in`: the incomplete message stays in handshake.io, the record is wiped   *)
(* and the call returns 0.                                                   *)
(*                                                                           *)
(* The path is selected by its conditions, which are conjuncts of the        *)
(* precondition: the tree of the proof of the whole loop (s2n_mp_lib_10.ml)  *)
(* takes each case split that a condition decides.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_10.ml";;

let S2N_MP_L12_T1A = prove
 (S2N_MP_L12_T1A_STMT,
  S2N_MP_PART12_TREE S2N_MP_M6P12_TREE S2N_MP_T2BP12_TREE);;
