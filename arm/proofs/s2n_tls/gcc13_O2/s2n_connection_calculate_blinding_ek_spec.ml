(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The EK variant (errno kept, s2n_ek.ml) of the statement of                *)
(* s2n_connection_calculate_blinding                                         *)
(* (s2n_connection_calculate_blinding_spec.ml: read its header for what the  *)
(* function does): the same hypotheses, precondition and frame, with one     *)
(* more ghost e0 (the last variable), the precondition conjunct that the     *)
(* 32-bit word at tlsb + tls_s2n_errno (the error code s2n_errno) is e0, and *)
(* the postcondition conjunct that the result 0 (the bounds are computed)    *)
(* leaves that word at e0: the function reports an error only for a NULL     *)
(* connection, bound pointer or configuration, and the frame of the          *)
(* committed statement has the thread-local block on every path, so that     *)
(* statement cannot say it. The two stores of the bounds are in regions      *)
(* that the committed hypotheses keep apart from the block. The committed    *)
(* statement follows from this one (ek_discharge).                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_calculate_blinding_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

let S2N_CONNECTION_CALCULATE_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
 =
  ek_variant
   S2N_CONNECTION_CALCULATE_BLINDING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees
   S2N_CONNECTION_CALCULATE_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_CONNECTION_CALCULATE_BLINDING_EK_..._STMT";;

let S2N_CONNECTION_CALCULATE_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_CALCULATE_BLINDING_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
