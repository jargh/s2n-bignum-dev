(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The EK variant (errno kept, s2n_ek.ml) of the statement of                *)
(* s2n_stuffer_wipe (s2n_stuffer_wipe_spec.ml: read its header for what the  *)
(* function does): the same hypotheses, precondition and frame, with one     *)
(* more ghost e0 (the last variable), the precondition conjunct that the     *)
(* 32-bit word at tlsb + tls_s2n_errno (the error code s2n_errno) is e0, and *)
(* the postcondition conjunct                                                *)
(*                                                                           *)
(*     read X0 s = word 0 /\ nonoverlapping (bdata,val hwm)                  *)
(*                                      (tlsb,libs2n_tls_size)               *)
(*     ==> that word is e0                                                   *)
(*                                                                           *)
(* The function reports an error only for a NULL stuffer or a NULL data      *)
(* pointer with a high water mark that is not 0, and the frame of the        *)
(* committed statement has the thread-local block on every path, so that     *)
(* statement cannot say that the wipe that succeeds leaves the code. The     *)
(* clause has the separation as a condition because the committed            *)
(* hypotheses do not keep the region that the wipe overwrites, the high      *)
(* water mark bytes at the data pointer (memset), apart from the             *)
(* thread-local block: if they overlapped, the wipe would write the code.    *)
(* The callers that know the separation (the error blinding, for the         *)
(* stuffer in of a connection) use the clause; the committed statement       *)
(* follows from this one (ek_discharge). The callee s2n_blob_validate is the *)
(* EK variant of its statement (s2n_blob_validate_ek_spec.ml); memset has no *)
(* thread-local block in its frame.                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;

let S2N_STUFFER_WIPE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  ek_variant_gen
   (Some `read X0 s = word 0 /\
          nonoverlapping (bdata:int64,val(hwm:int32)) (tlsb:int64,
                                                       libs2n_tls_size)`)
   S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees S2N_STUFFER_WIPE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_STUFFER_WIPE_EK_..._STMT";;

let S2N_STUFFER_WIPE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_WIPE_EK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
