(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The EK variant (errno kept, s2n_ek.ml) of the statement of                *)
(* s2n_add_overflow (s2n_add_overflow_spec.ml: read its header for what the  *)
(* function does): the same hypotheses, precondition, postcondition and      *)
(* frame, with one more ghost e0 (the last variable), the precondition       *)
(* conjunct that the 32-bit word at tlsb + tls_s2n_errno (the error code     *)
(* s2n_errno) is e0, and the postcondition conjunct                          *)
(*                                                                           *)
(*     read X0 s = word 0 /\ (out,4) apart from the thread-local block       *)
(*     ==> that word is e0                                                   *)
(*                                                                           *)
(* (the sum that fits is stored at out and nothing else is written: the      *)
(* function reports an error only when it fails). The committed statement   *)
(* keeps out apart from the image and the stack frame only, so that out      *)
(* may be the code itself and the variant of ek_variant would be false: the  *)
(* clause says that out is apart from the block, which the callers that      *)
(* pass a slot of their own stack frame know. The committed statement        *)
(* follows from this one (ek_discharge of s2n_ek.ml).                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_add_overflow_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

let S2N_ADD_OVERFLOW_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  ek_variant_gen
   (Some `read X0 s = word 0 /\
          nonoverlapping (out:int64,4) (tlsb:int64,libs2n_tls_size)`)
   S2N_ADD_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees S2N_ADD_OVERFLOW_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_ADD_OVERFLOW_EK_..._STMT";;

let S2N_ADD_OVERFLOW_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_ADD_OVERFLOW_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
