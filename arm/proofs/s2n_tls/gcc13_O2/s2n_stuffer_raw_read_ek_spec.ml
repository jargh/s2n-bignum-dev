(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The EK variant (errno kept, s2n_ek.ml) of the statement of                *)
(* s2n_stuffer_raw_read (s2n_stuffer_raw_read_spec.ml: read its header for   *)
(* what the function does): the same hypotheses, precondition,               *)
(* postcondition and frame, with one more ghost e0 (the last variable), the  *)
(* precondition conjunct that the 32-bit word at tlsb + tls_s2n_errno (the   *)
(* error code s2n_errno) is e0, and the postcondition conjunct               *)
(*                                                                           *)
(*     read X0 s <> word 0 ==> that word is e0                               *)
(*                                                                           *)
(* (the result of this function is a pointer, NULL after an error report or  *)
(* for a NULL data pointer: its success is a result that is not NULL; the    *)
(* function writes only the read cursor and the flags of the stuffer and its *)
(* stack frame, which the statement keeps apart from the thread-local        *)
(* block). The committed statement follows from this one (ek_discharge of    *)
(* s2n_ek.ml).                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

let S2N_STUFFER_RAW_READ_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  ek_variant_gen (Some `~(read X0 s = word 0)`)
   S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees S2N_STUFFER_RAW_READ_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_STUFFER_RAW_READ_EK_..._STMT";;

let S2N_STUFFER_RAW_READ_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_RAW_READ_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
