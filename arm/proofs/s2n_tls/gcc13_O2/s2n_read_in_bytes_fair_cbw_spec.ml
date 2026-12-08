(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The fair variant of the statement of s2n_read_in_bytes                    *)
(* (s2n_read_in_bytes_fair_spec.ml: read its header for what the function    *)
(* does and for the fair callback) for a receive callback whose contract is  *)
(* at the stack window cbw (see s2n_connection_recv_stuffer_fair_cbw_spec.ml *)
(* for why the window 256 of the committed statement does not do).           *)
(*                                                                           *)
(* The statement is that of s2n_read_in_bytes_fair_spec.ml with these        *)
(* changes only: a new variable cbw:num (the last one), the hypothesis       *)
(* 256 <= cbw (the first one), the callback contract s2n_recv_contract_of1   *)
(* at the window cbw in place of 256, and the stack window 144 + cbw (the    *)
(* frame of 80 bytes of the function, the frame of 64 bytes of               *)
(* s2n_connection_recv_stuffer and the window cbw of the callback) in place  *)
(* of 400, in the preconditions and in the frame (the region of 80 bytes of  *)
(* the paths that call nothing is unchanged). The statement for cbw = 256 is *)
(* the committed one. Its callee is s2n_connection_recv_stuffer at the       *)
(* window cbw (s2n_connection_recv_stuffer_fair_cbw_spec.ml).                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_fair_cbw_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_in_bytes_fair_spec.ml";;

let () = ignore(layout "s2n_read_in_bytes");;

let S2N_READ_IN_BYTES_FAIR_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  s2n_rfc_variant 144
    S2N_READ_IN_BYTES_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees S2N_READ_IN_BYTES_FAIR_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_READ_IN_BYTES_FAIR_CBW_..._STMT";;

let S2N_READ_IN_BYTES_FAIR_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_READ_IN_BYTES_FAIR_CBW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
