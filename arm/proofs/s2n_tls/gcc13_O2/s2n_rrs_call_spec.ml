(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CALL OF s2n_read_full_record IN THE SPECIAL CASES OF THE READ DRIVER *)
(* s2n_handshake_read_io (the second segment of the proof of the piece       *)
(* S2N_RIO_RD_SPECIAL of s2n_rio_stmts_spec.ml).                             *)
(*                                                                           *)
(* The piece is for a stream whose first byte is 128 or more (the framing of *)
(* an SSLv2 record) or whose record header of five bytes has a length above  *)
(* 16384. Its proof is in two segments: the four instructions that set the   *)
(* arguments of the call and make it (S2N_RRS_ENTRY, s2n_rrs_entry_proof.ml) *)
(* and the call itself, from the entry of the callee to the instruction      *)
(* after the call in the driver. S2N_RRS_CALL is the statement of the second *)
(* segment: the statement of S2N_RIO_RD_SPECIAL with the precondition at the *)
(* entry of the callee (the registers set for the call, s2n_rrs_mid_t) and   *)
(* the condition s2n_rrs_case_t: the stream is of the special kind and the   *)
(* connection holds fewer than five pending bytes of it. (When it already    *)
(* holds the first byte of an SSLv2 record or five bytes with a long length  *)
(* the escape holds at the entry of the driver, with no code to run: the     *)
(* proof of the piece decides that before the call.)                         *)
(*                                                                           *)
(* What the call does with such a stream, in words: it reads from the        *)
(* callback until the header of five bytes is complete or the callback does  *)
(* not give more. When the header is complete (at least five bytes pending   *)
(* and read) the header or its first byte is the one of the special kind and *)
(* the outcome is the escape of the driver (the exit classes X0 and X11 of   *)
(* the abstract machine); when fewer than five bytes can be had the call     *)
(* returns -1, because the callback blocked, the connection was closed, the  *)
(* callback failed, or the allocation of the input buffer failed, and the    *)
(* outcome is the failed or the blocked outcome of s2n_rio_rdf, with the     *)
(* bytes read added to the ghost state (s2n_rio_gf). The statement is        *)
(* assumed here, as the piece uses it; it is proved in s2n_rrs_call_proof.ml *)
(* from the statement of the callee and three statements about its instance  *)
(* (s2n_rrs_call_stmts_spec.ml).                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_stmts_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rrs_entry_proof.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_read_full_record"; "s2n_handshake_read_io"];;

(* the case of the call: a special stream, fewer than 5 bytes pending *)

let s2n_rrs_case_t =
  `(s2n_rio_cond_ssl2 g \/ s2n_rio_cond_x11 g) /\ LENGTH (tls_g_rest g) < 5`;;

(* the statement of S2N_RIO_RD_SPECIAL with another precondition *)

let s2n_rrs_with_pre (newpre:term) : term =
  let (vs,bd) = strip_forall S2N_RIO_RD_SPECIAL_STMT in
  let (hy,ens) = dest_imp bd in
  let (c,args) = strip_comb ens in
  list_mk_forall(vs, mk_imp(hy, list_mk_comb(c,
    [el 0 args; mk_abs(`s:armstate`,newpre); el 2 args; el 3 args])));;

let S2N_RRS_CALL_STMT =
  s2n_rrs_with_pre (mk_conj(s2n_rrs_mid_t,s2n_rrs_case_t));;

let () = if frees S2N_RRS_CALL_STMT <> [] then
  failwith "S2N_RRS_CALL_STMT has frees";;

let S2N_RRS_CALL = assume_spec S2N_RRS_CALL_STMT;;
