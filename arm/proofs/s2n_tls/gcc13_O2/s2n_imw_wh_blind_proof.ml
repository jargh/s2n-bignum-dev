(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness lemma S2N_IWH_BLIND of s2n_imw_wh_lift_spec.ml (the foot of *)
(* the lift of s2n_handshake_write_header): the lemma of the record of the   *)
(* change cipher spec with the four bytes of the header of the message in    *)
(* place of the one byte of the record. It is the instance m = 4 of          *)
(* S2N_IKC_BLIND                                                             *)
(* (s2n_imw_kblind_ccs_proof.ml): the first four bytes of the blob of        *)
(* handshake.io, which has at least 17413 bytes, are read by no part of the  *)
(* invariant outside handshake.io.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_wh_lift_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_kblind_ccs_proof.ml";;

let S2N_IWH_BLIND_PROVED =
  let vs = fst(strip_forall S2N_IWH_BLIND_STMT) in
  let th = MP (SPECL (vs @ [`4`]) S2N_IKC_BLIND) (ARITH_RULE `4 <= 17413`) in
  if aconv (concl (GENL vs th)) S2N_IWH_BLIND_STMT
  then GENL vs th else failwith "S2N_IWH_BLIND_PROVED";;

let S2N_IWH_BLIND = S2N_IWH_BLIND_PROVED;;
