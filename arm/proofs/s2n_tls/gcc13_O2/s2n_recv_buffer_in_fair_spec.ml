(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The fair variant (s2n_io_fair.ml) of the statement of                     *)
(* s2n_recv_buffer_in (s2n_recv_buffer_in_spec.ml: read its header for what  *)
(* the function does): the same precondition and frame, with two more        *)
(* variables outp:num->byte list and fair:bool (in this order, the last),    *)
(* the hypothesis that the receive callback meets the contract               *)
(* s2n_recv_contract_of1 fair .. inp outp intr in place of the committed     *)
(* contract, and two more conjuncts in the postcondition:                    *)
(*                                                                           *)
(*     outp(read (memory :> bytes(io,iol)) s) = outp st     (on every path)  *)
(*                                                                           *)
(* and, in the failing outcome (the result -1 with the code CLOSED,          *)
(* IO_BLOCKED or IO):                                                        *)
(*                                                                           *)
(*     fair /\ the code is S2N_ERR_IO_BLOCKED ==> the input of the callback  *)
(*     (inp of its region) is empty                                          *)
(*                                                                           *)
(* (from the fair variant of s2n_read_in_bytes, whose failure is the one of  *)
(* this function; the paths that return before a receive have the region     *)
(* out of their frame). s2n_read_full_record uses it: a header or a fragment *)
(* that is incomplete because the callback is blocked leaves no input to a   *)
(* fair callback, which the handshake driver needs for the outcome "blocked  *)
(* on read", and a receive does not send.                                    *)
(*                                                                           *)
(* The chain of the fair variants is s2n_connection_recv_stuffer_fair        *)
(* (s2n_connection_recv_stuffer_fair_spec.ml), s2n_read_in_bytes_fair        *)
(* (s2n_read_in_bytes_fair_spec.ml, called by this function) and this        *)
(* statement.                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_io_fair.ml";;

let s2n_rbi_export (fair:term) (outp:term) (qb:term) : term =
  let x0 = `read X0 s = word 0xffffffff` in
  let extra = vsubst [fair,`fair:bool`]
   `fair /\ read (memory :> bytes32(word_add (tlsb:int64)
                                      (word tls_s2n_errno))) s =
            word S2N_ERR_IO_BLOCKED
    ==> inp(read (memory :> bytes(io:int64,iol:num)) s) = ([]:byte list)` in
  fair_replace
   (fun t -> is_conj t && lhand t = x0 && is_disj(rand t) &&
             can (find_term ((=) `word S2N_ERR_CLOSED:int32`)) t)
   (fun t -> mk_conj(lhand t,mk_conj(rand t,extra))) qb;;

let S2N_RECV_BUFFER_IN_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  fair_variant s2n_rbi_export
   S2N_RECV_BUFFER_IN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let () =
  if frees S2N_RECV_BUFFER_IN_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT <> []
  then failwith "S2N_RECV_BUFFER_IN_FAIR_..._STMT";;

let S2N_RECV_BUFFER_IN_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECV_BUFFER_IN_FAIR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
