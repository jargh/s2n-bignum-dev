(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_MP_L12_T2BINC_STMT of s2n_mp_parts_spec.ml, a path of the    *)
(* loop of s2n_handshake_message_process with TLS 1.2 (state_machine <> 2):  *)
(* the bytes of `in` complete the header of the message in handshake.io      *)
(* (T2b) and do not complete the message: the bytes are copied, the record   *)
(* is wiped and the call returns 0.                                          *)
(*                                                                           *)
(* The path is selected by its conditions, which are conjuncts of the        *)
(* precondition: the tree of the proof of the whole loop (s2n_mp_lib_NN.ml)  *)
(* takes each case split that a condition decides.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_lib_11.ml";;

let S2N_MP_L12_T2BINC = prove
 (S2N_MP_L12_T2BINC_STMT,
  S2N_MP_PART12_TREE S2N_MP_M6P12_TREE S2N_MP_T2BP12_TREE);;
