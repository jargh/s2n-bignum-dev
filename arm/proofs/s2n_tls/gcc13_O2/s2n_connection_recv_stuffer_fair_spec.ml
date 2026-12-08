(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The fair variant (s2n_io_fair.ml) of the statement of                     *)
(* s2n_connection_recv_stuffer (s2n_connection_recv_stuffer_spec.ml: read    *)
(* its header for what the function does): the same precondition and frame,  *)
(* with two more variables outp:num->byte list and fair:bool (in this order, *)
(* the last), the hypothesis that the receive callback meets the contract    *)
(* s2n_recv_contract_of1 fair .. inp outp intr (the committed contract with  *)
(* the clause that a call leaves outp of its region as it was if fair is     *)
(* false, the fair contract, a single ensures, if it is true) in place of    *)
(* the committed contract, and two more conjuncts in the postcondition:      *)
(*                                                                           *)
(*     outp(read (memory :> bytes(io,iol)) s) = outp st     (on every path)  *)
(*                                                                           *)
(* and, in the outcome of a failed callback (the error                       *)
(* S2N_ERR_RECV_STUFFER_FROM_CONN):                                          *)
(*                                                                           *)
(*     fair /\ val len != 0 /\ errno (at eloc) = 11 ==> the input of the     *)
(*     callback (inp of its region) is empty                                 *)
(*                                                                           *)
(* (the callback is called as many times as it is interrupted: the input is  *)
(* that of the entry in every call, because a failure does not change it,    *)
(* and the last call, which fails with a negative result and errno other     *)
(* than EINTR, is the one of the clause: with input left it would have       *)
(* delivered a byte or failed with an errno other than EAGAIN; the bytes     *)
(* sent are unchanged by each call, and by the paths that do not call it,    *)
(* whose frame has not the region). s2n_read_full_record uses the chain to   *)
(* give, for a fair callback, that a receive that is blocked (the code       *)
(* IO_BLOCKED) leaves no input, and that no bytes are sent by a receive.     *)
(*                                                                           *)
(* The chain of the fair variants is this statement, s2n_read_in_bytes_fair  *)
(* (s2n_read_in_bytes_fair_spec.ml, which calls this function in a loop) and *)
(* s2n_recv_buffer_in_fair (s2n_recv_buffer_in_fair_spec.ml). The callees of *)
(* this function (s2n_stuffer_reserve_space, s2n_stuffer_skip_write, the     *)
(* __errno_location contract) are those of the committed proof.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_io_fair.ml";;

let s2n_rsf_export (fair:term) (outp:term) (qb:term) : term =
  let x0 = `read X0 s = word 0xffffffff` in
  let extra = vsubst [fair,`fair:bool`]
   `fair /\ ~(val(len:int32) = 0) /\
    read (memory :> bytes32(eloc:int64)) s = word 11
    ==> inp(read (memory :> bytes(io:int64,iol:num)) s) = ([]:byte list)` in
  fair_replace
   (fun t -> is_conj t && lhand t = x0 && is_conj(rand t) &&
             rand(lhand(rand t)) =
             `word S2N_ERR_RECV_STUFFER_FROM_CONN:int32`)
   (fun t -> fair_append_conj t extra) qb;;

let S2N_CONNECTION_RECV_STUFFER_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  fair_variant s2n_rsf_export
   S2N_CONNECTION_RECV_STUFFER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees
   S2N_CONNECTION_RECV_STUFFER_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_CONNECTION_RECV_STUFFER_FAIR_..._STMT";;

let S2N_CONNECTION_RECV_STUFFER_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_RECV_STUFFER_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
