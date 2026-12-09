(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The lemma S2N_IMR_ENV_BLIND_DONE of s2n_negotiate_impl_tail_spec.ml: the  *)
(* invariant of the end of the call (s2n_imt_done: the abstract invariant    *)
(* and its head, the ties of the callbacks' region, the memory part, the     *)
(* internal part of a boundary, the heap and the application keys) holds at  *)
(* every state whose memory agrees with that of a state of the invariant     *)
(* outside the window of the code between the lifts of the tail (the stack   *)
(* window of the call, the thread-local block, *blocked and errno).          *)
(*                                                                           *)
(* By the transfer lemmas of the parts of the invariant (s2n_inv_xfer.ml),   *)
(* as the blindness lemmas of the write pass (s2n_imw_env_blind_proof.ml):   *)
(* the window is a part of the zone (S2N_NEGW_ZONE_APART2). The part that    *)
(* the invariants of the write pass do not have is s2n_rel_keys, the keys    *)
(* of the connection against the decoder of AWS-LC's region: its read set is *)
(* the region (ka,kl), the pointer to the crypto parameters and the fields   *)
(* of the crypto parameters, which the heap part puts in the zone.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_tail_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_env_blind_proof.ml";;

let S2N_IMR_ENV_BLIND_DONE_PROVED = prove(S2N_IMR_ENV_BLIND_DONE_STMT,
  blind_tac
   [("s2n_imt_done",[s2n_imt_done]);
    ("s2n_drv_mem",[s2n_drv_mem]);
    ("s2n_srv_int2",[s2n_srv_int2]);
    ("s2n_srv_int_core",[s2n_srv_int_core])]
   [s2n_imt_done; s2n_drv_mem; s2n_srv_int2; s2n_srv_int_core]);;
