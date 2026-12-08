(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The EK variant (errno kept, s2n_ek.ml) of the statement of                *)
(* s2n_stuffer_copy (s2n_stuffer_copy_spec.ml: read its header for what the  *)
(* function does): the same hypotheses, precondition, postcondition and      *)
(* frame, with one more ghost e0 (the last variable), the precondition       *)
(* conjunct that the 32-bit word at tlsb + tls_s2n_errno (the error code     *)
(* s2n_errno) is e0, and the postcondition conjunct                          *)
(*                                                                           *)
(*     read X0 s = word 0 /\ the len bytes written at the write cursor of    *)
(*     to apart from the thread-local block ==> that word is e0              *)
(*                                                                           *)
(* (the copy that succeeds does not touch the error code: the frame of the   *)
(* committed statement has the thread-local block on every path, so the      *)
(* committed statement cannot say it). The committed statement keeps the     *)
(* cursors of the two stuffers apart from the block, but not the bytes       *)
(* that it writes in the data of to, which may be the code itself, so that   *)
(* the clause says it (the plain variant of ek_variant would be false).      *)
(* s2n_read_full_record uses it: after a failed s2n_recv_buffer_in has set   *)
(* the code (IO_BLOCKED, CLOSED or IO), the missing header bytes are copied  *)
(* to header_in and the code is the one of the receive. The committed        *)
(* statement follows from this one (ek_discharge of s2n_ek.ml).              *)
(*                                                                           *)
(* The chain of variants used (each is the variant of the committed          *)
(* statement of its spec file, proved by the committed proof with the new    *)
(* conjuncts; the error reports are not on the success path):                *)
(*   s2n_blob_validate_ek (called twice), s2n_stuffer_reserve_space_ek       *)
(*   and s2n_ensure_memmove_trace_ek (with the same clause on the bytes      *)
(*   that it copies).                                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_copy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

let S2N_STUFFER_COPY_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  ek_variant_gen
   (Some `read X0 s = word 0 /\
          nonoverlapping (word_add (tdata:int64) (word(val(twc:int32))),
                          val(len:int32)) (tlsb:int64,libs2n_tls_size)`)
   S2N_STUFFER_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees S2N_STUFFER_COPY_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_STUFFER_COPY_EK_..._STMT";;

let S2N_STUFFER_COPY_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_COPY_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
