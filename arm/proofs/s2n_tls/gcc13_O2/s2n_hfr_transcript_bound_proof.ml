(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The bound of the transcript of a legal trace: the discharge of the        *)
(* assumed statement S2N_HFR_TRANSCRIPT_BOUND of the lift of s2n_finish_read *)
(* (s2n_hsl_finish_read_static_spec.ml) from the pure lemma of the RFC side  *)
(* (common/tls13_server_bound.ml).                                           *)
(* ========================================================================= *)

needs "common/tls13_server_bound.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_finish_read_static_spec.ml";;

let S2N_HFR_TRANSCRIPT_BOUND_PROVED = prove
 (S2N_HFR_TRANSCRIPT_BOUND_STMT,
  MATCH_ACCEPT_TAC TLS_TRANSCRIPT_BOUND);;
