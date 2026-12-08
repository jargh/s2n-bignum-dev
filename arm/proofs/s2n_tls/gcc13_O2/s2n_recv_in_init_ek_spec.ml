(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The EK variant (errno kept, s2n_ek.ml) of the statement of                *)
(* s2n_recv_in_init (s2n_recv_in_init_spec.ml: read its header for what the  *)
(* function does): the same hypotheses, precondition, postcondition and      *)
(* frame, with one more ghost e0 (the last variable), the precondition       *)
(* conjunct that the 32-bit word at tlsb + tls_s2n_errno (the error code     *)
(* s2n_errno) is e0, and the postcondition conjunct                          *)
(*                                                                           *)
(*     read X0 s = word 0 ==> that word is e0                                *)
(*                                                                           *)
(* (the function that succeeds does not touch the error code: the frame of   *)
(* the committed statement has the thread-local block on every path, so the  *)
(* committed statement cannot say it). The clause needs no condition on the  *)
(* regions written: the 80 bytes of the connection from buffer_in, which     *)
(* contain everything that the function writes besides its stack frame, are  *)
(* apart from the thread-local block in the statement (for a connection that *)
(* is not NULL), so the plain variant of ek_variant is true. s2n_read_full_  *)
(* record uses it: after a failed s2n_recv_buffer_in has set the code        *)
(* (IO_BLOCKED, CLOSED or IO), the view of the bytes received is made        *)
(* (s2n_recv_in_init is called whatever the outcome of the receive) and the  *)
(* code is the one of the receive. The committed statement follows from this *)
(* one (ek_discharge of s2n_ek.ml).                                          *)
(*                                                                           *)
(* The variant is proved as the committed statement, with the callees that   *)
(* succeed on its success path called by their EK variants                   *)
(* (s2n_blob_validate_ek, s2n_stuffer_raw_read_ek, s2n_blob_init_ek and      *)
(* s2n_stuffer_skip_write_ek) and the call of s2n_stuffer_free, which the    *)
(* statement makes for a stuffer that is not alloced (it releases nothing),  *)
(* by a lemma of the proof of the variant; the error reports are not on the  *)
(* success path.                                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_in_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

let S2N_RECV_IN_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  ek_variant S2N_RECV_IN_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees S2N_RECV_IN_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_RECV_IN_INIT_EK_..._STMT";;

let S2N_RECV_IN_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECV_IN_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
