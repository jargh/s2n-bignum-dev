(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The EK variant (errno kept, s2n_ek.ml) of the statement of                *)
(* s2n_ensure_memmove_trace (s2n_ensure_memmove_trace_spec.ml: read its      *)
(* header for what the function does): the same hypotheses, precondition,    *)
(* postcondition and frame, with one more ghost e0 (the last variable), the  *)
(* precondition conjunct that the 32-bit word at tlsb + tls_s2n_errno (the   *)
(* error code s2n_errno) is e0, and the postcondition conjunct               *)
(*                                                                           *)
(*     dst and src not NULL /\ (dst,len) apart from the thread-local block   *)
(*     ==> that word is e0                                                   *)
(*                                                                           *)
(* (the result of this function is dst, and NULL after the error report: its *)
(* success is not a result 0; the memmove that it calls has no thread-local  *)
(* block in its contract, and writes only the len bytes at dst, which the    *)
(* committed statement does not keep apart from the block, so that the       *)
(* clause says it). The committed statement follows from this one            *)
(* (ek_discharge of s2n_ek.ml).                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

let S2N_ENSURE_MEMMOVE_TRACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  ek_variant_gen
   (Some `~(dst:int64 = word 0 \/ src:int64 = word 0) /\
          nonoverlapping (dst,val(len:int64)) (tlsb:int64,libs2n_tls_size)`)
   S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees
   S2N_ENSURE_MEMMOVE_TRACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_ENSURE_MEMMOVE_TRACE_EK_..._STMT";;

let S2N_ENSURE_MEMMOVE_TRACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ENSURE_MEMMOVE_TRACE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
