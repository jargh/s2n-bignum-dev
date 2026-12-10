(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_MP_L12_T2BCH_STMT of s2n_mp_parts_spec.ml, a path of the     *)
(* loop of s2n_handshake_message_process with TLS 1.2 (state_machine <> 2):  *)
(* T2b and the message is a complete ClientHello that passes the checks: the *)
(* handler, the event checkpoint and s2n_finish_read.                        *)
(*                                                                           *)
(* The path is selected by its conditions, which are conjuncts of the        *)
(* precondition: the tree of the proof of the whole loop (s2n_mp_lib_NN.ml)  *)
(* takes each case split that a condition decides.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_11.ml";;

let S2N_MP_L12_T2BCH = prove
 (S2N_MP_L12_T2BCH_STMT,
  S2N_MP_PART12_TREE S2N_MP_M6P12_TREE S2N_MP_T2BP12_TREE);;
