(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE BLINDNESS OF THE MEMORY PART K OF THE INVARIANT TO THE WRITES OF THE  *)
(* ALERT CALL AND THE WIPE OF THE PIECE T21 OF s2n_handshake_read_io         *)
(* (assumed lemma).                                                          *)
(*                                                                           *)
(* The ignored alert (user_canceled after the ServerHello) is copied into    *)
(* the stuffer alert_in by s2n_stuffer_copy (the read cursor of `in` moves   *)
(* by 2 and the write cursor of alert_in), wiped there (s2n_stuffer_wipe),   *)
(* and the record is wiped (s2n_record_wipe: the stuffers header_in, in and  *)
(* buffer_in, the field in_status and the bytes of the blobs of header_in    *)
(* and in). The regions are those of s2n_rio_ah_w (s2n_rio_t21_spec.ml: the  *)
(* stack window, the thread-local block, the five pieces of the connection   *)
(* that the alert fragment writes, the cursors and flags of the three        *)
(* stuffers, the stuffer in and in_status, and the two blobs). The lemma is  *)
(* that of S2N_MP_KBLIND (s2n_mp_kblind_spec.ml, for the callees of the      *)
(* message processing) and S2N_RT20_KBLIND (s2n_rio_t20_spec.ml, for the     *)
(* change_cipher_spec tail) for this list: the part K holds at every state   *)
(* that agrees with the state of the label outside the regions, and has the  *)
(* bits of the flags bytes (s2n_mp_bits). K does not read the alert fields   *)
(* (the stuffer alert_in is described by the stuffer part of the head        *)
(* invariant: s2n_int_bufs, s2n_int_shape, s2n_int_blobs), nor read_closed,  *)
(* write_closed and error_alert_received. The invariant owner proves it from *)
(* the footprints of the conjuncts of s2n_mp_K, as the other two.            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t21_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_kblind_spec.ml";;

let S2N_RT21_KBLIND_STMT =
  let (vs,body) = strip_forall S2N_MP_KBLIND_STMT in
  let (ant,con) = dest_imp body in
  let (c,args) = strip_comb con in
  let wsub = `s2n_rio_ah_w conn stackpointer sk tlsb s` in
  let con' = list_mk_comb(c,[el 0 args; wsub; el 2 args]) in
  let ant' = vsubst [`130832`,`w:num`] ant in
  list_mk_forall(subtract vs [`w:num`],mk_imp(ant',con'));;

let () = if frees S2N_RT21_KBLIND_STMT <> [] then
  failwith ("S2N_RT21_KBLIND_STMT has frees: " ^ String.concat " "
    (map (fun v -> fst(dest_var v)) (frees S2N_RT21_KBLIND_STMT)));;

let S2N_RT21_KBLIND = assume_spec S2N_RT21_KBLIND_STMT;;
