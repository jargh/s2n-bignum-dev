(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN THE SPECIAL CASES OF THE READ DRIVER: *)
(* the proof of S2N_RRS_HEAD_EXTRA of s2n_rrs_ant_spec.ml. None of the facts *)
(* is about the stream of the call: they follow from the head invariant and  *)
(* the premises of the driver, which the precondition of the call of this    *)
(* piece has as well, by the tactic of the proof of S2N_RRT_HEAD_EXTRA       *)
(* (s2n_rrt_head_extra_proof.ml), whose description gives the facts.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_ant_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrt_head_extra_proof.ml";;

let S2N_RRS_HEAD_EXTRA = prove(S2N_RRS_HEAD_EXTRA_STMT,
  rrt_hx_setup THEN rrt_hx_main);;
