(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The EK variant (errno kept, s2n_ek.ml) of the statement of s2n_blob_init  *)
(* (s2n_blob_init_spec.ml: read its header for what the function does): the  *)
(* same hypotheses, precondition, postcondition and frame, with one more     *)
(* ghost e0 (the last variable), the precondition conjunct that the 32-bit   *)
(* word at tlsb + tls_s2n_errno (the error code s2n_errno) is e0, and the    *)
(* postcondition conjunct                                                    *)
(*                                                                           *)
(*     read X0 s = word 0 ==> that word is e0                                *)
(*                                                                           *)
(* (the blob that is initialised leaves the code alone: the function writes  *)
(* only the 24 bytes of the blob, which the statement keeps apart from the   *)
(* thread-local block for a blob that is not NULL, and its stack frame). The *)
(* committed statement follows from this one (ek_discharge of s2n_ek.ml).    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

let S2N_BLOB_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  ek_variant S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees S2N_BLOB_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_BLOB_INIT_EK_..._STMT";;

let S2N_BLOB_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_BLOB_INIT_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
