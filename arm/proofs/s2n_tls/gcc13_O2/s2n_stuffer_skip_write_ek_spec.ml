(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The EK variant (errno kept, s2n_ek.ml) of the statement of                *)
(* s2n_stuffer_skip_write (s2n_stuffer_skip_write_spec.ml: read its header   *)
(* for what the function does and for the cases that the statement covers):  *)
(* the same hypotheses, precondition, postcondition and frame, with one more *)
(* ghost e0 (the last variable), the precondition conjunct that the 32-bit   *)
(* word at tlsb + tls_s2n_errno (the error code s2n_errno) is e0, and the    *)
(* postcondition conjunct                                                    *)
(*                                                                           *)
(*     read X0 s = word 0 ==> that word is e0                                *)
(*                                                                           *)
(* (the bytes that fit are skipped with no error report: the function        *)
(* writes only the write cursor and the high water mark of the stuffer and   *)
(* its stack frame, which the statement keeps apart from the thread-local    *)
(* block for a stuffer that is not NULL). The committed statement follows    *)
(* from this one (ek_discharge of s2n_ek.ml).                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

let S2N_STUFFER_SKIP_WRITE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  ek_variant S2N_STUFFER_SKIP_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees S2N_STUFFER_SKIP_WRITE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_STUFFER_SKIP_WRITE_EK_..._STMT";;

let S2N_STUFFER_SKIP_WRITE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_STUFFER_SKIP_WRITE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
