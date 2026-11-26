(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The proofs of this build in one session: each proof file proves its       *)
(* theorems relative to the contracts of the callees, which relative_close   *)
(* discharges with the proved theorems for them; relative_report checks that *)
(* every stated contract has been proved.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_add_overflow_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_slice_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_zero_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_bytes_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_proof.ml";;

let S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_ADD_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_ADD_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_BLOB_SLICE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_BLOB_SLICE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_READ_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;
let S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  relative_close S2N_STUFFER_READ_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

relative_report ();;
