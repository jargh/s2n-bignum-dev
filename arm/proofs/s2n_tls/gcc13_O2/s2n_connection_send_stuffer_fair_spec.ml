(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The fair variant (s2n_send_fair.ml) of the statement of                   *)
(* s2n_connection_send_stuffer (s2n_connection_send_stuffer_spec.ml: read    *)
(* its header for what the function does): the same precondition and frame,  *)
(* with three more variables inp:num->byte list, fair:bool and n:num (in     *)
(* this order, the last), the hypothesis that the send callback meets the    *)
(* contract s2n_send_contract_of1 fair f n .. inp outp intr (the committed   *)
(* contract with the clause that a call leaves inp of its region as it was   *)
(* if fair is false, the fair contract, a single ensures, if it is true) in  *)
(* place of the committed contract, the stack window of the function (64     *)
(* bytes of frame and below it the 256 of the committed statement) as 64 + n *)
(* bytes, the window n of the callback being a parameter (the environment of *)
(* the drivers instantiates it with cbw) with the hypothesis 48 <= n as the  *)
(* first conjunct of the antecedent (s2n_stuffer_skip_read writes the 48     *)
(* bytes below the frame of the function, which the stack region must        *)
(* cover), and two more conjuncts in the postcondition:                      *)
(*                                                                           *)
(*     inp(read (memory :> bytes(io,iol)) s) = inp st       (on every path)  *)
(*                                                                           *)
(* and, in the outcome of a failed callback (the error                       *)
(* S2N_ERR_SEND_STUFFER_TO_CONN):                                            *)
(*                                                                           *)
(*     fair /\ len != 0 ==> errno (at eloc) is not 11 (EAGAIN)               *)
(*                                                                           *)
(* (the callback is called as many times as it is interrupted, always with   *)
(* the same length; the last call, which fails with a negative result and an *)
(* errno other than EINTR, is the one of the fair clause: a fair callback    *)
(* that is asked for something sends a byte or fails with an errno other     *)
(* than EAGAIN). s2n_iow_flush_fair (s2n_iow_flush_fair_spec.ml) uses it to  *)
(* give, for a fair callback, that a flush that fails is not blocked (the    *)
(* code IO), and that the bytes read are not changed by a send. The callees  *)
(* of this function (s2n_stuffer_skip_read, the __errno_location contract)   *)
(* are those of the committed proof. The failed outcome keeps the flags word *)
(* of the connection except for the bit write_fd_broken (bit 6), which the   *)
(* function sets for the errno EPIPE (32): the statement says it already.    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_send_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_send_fair.ml";;

let s2n_ssf_export (fair:term) (inp:term) (qb:term) : term =
  let x0 = `read X0 s = word 0xffffffff` in
  let extra = vsubst [fair,`fair:bool`]
   `fair /\ ~((len:int32) = word 0)
    ==> ~(read (memory :> bytes32(eloc:int64)) s = word 11)` in
  fair_replace
   (fun t -> is_conj t && lhand t = x0 && is_conj(rand t) &&
             rand(lhand(rand t)) =
             `word S2N_ERR_SEND_STUFFER_TO_CONN:int32`)
   (fun t -> fair_append_conj t extra) qb;;

let S2N_CONNECTION_SEND_STUFFER_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  s2n_sfv_variant 64 s2n_ssf_export
   S2N_CONNECTION_SEND_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees
   S2N_CONNECTION_SEND_STUFFER_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_CONNECTION_SEND_STUFFER_FAIR_..._STMT: free variables";;

let S2N_CONNECTION_SEND_STUFFER_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_SEND_STUFFER_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
