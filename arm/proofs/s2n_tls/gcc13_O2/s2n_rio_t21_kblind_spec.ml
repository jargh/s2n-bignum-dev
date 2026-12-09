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
(* bits of the flags bytes (s2n_rt21_bits: bit 0 of the flags bytes of       *)
(* header_in, buffer_in and in, which are those of s2n_mp_bits, and of       *)
(* alert_in). K reads the stuffer alert_in only through the blocks that the  *)
(* connection owns (s2n_owned has the blob of every stuffer whose flags byte *)
(* has bit 0 set, five stuffers), and the region of the cursors of alert_in  *)
(* in s2n_rio_ah_w contains its flags byte: without the bit of alert_in the  *)
(* lemma is false (a state that agrees outside the regions with the bit set  *)
(* owns the inline buffer of the alert, inside the connection block; found   *)
(* by the prover of the lemma). Otherwise K does not read the alert fields   *)
(* (the stuffer alert_in is described by the stuffer part of the head        *)
(* invariant: s2n_int_bufs, s2n_int_shape, s2n_int_blobs), nor read_closed,  *)
(* write_closed and error_alert_received. The invariant owner proves it from *)
(* the footprints of the conjuncts of s2n_mp_K, as the other two. The last   *)
(* two regions of s2n_rio_ah_w are read through pointers of the state (the   *)
(* data and the high water mark of header_in and of `in`): the antecedent    *)
(* has the stuffer part of the head invariant that fixes them (s2n_int_bufs, *)
(* s2n_int_shape, s2n_int_blobs: header_in is the inline buffer of the       *)
(* connection and `in` a view inside the live block of buffer_in), so that   *)
(* the regions are apart from what K reads (second defect, found by the      *)
(* prover of the lemma). S2N_MP_KBLIND_STMT has the same facts since         *)
(* D1b-xiv: they are taken out of its antecedent and put last, once, so that *)
(* the statement is the one that is proved (s2n_rio_t21_kblind_proof.ml).    *)
(* The proof of S2N_RIO_ALERT_HEAD (s2n_rio_t21_head_proof.ml) shows the     *)
(* bits from the values that the callees leave (the wipes keep bit 0 of the  *)
(* flags bytes).                                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_rio_t21_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_kblind_spec.ml";;

(* bit 0 of the flags bytes of header_in, buffer_in, in and alert_in is the  *)
(* same at s' as at s                                                        *)

let s2n_rt21_bits = new_definition
 `s2n_rt21_bits (conn:int64) (s:armstate) (s':armstate) <=>
    s2n_mp_bits conn s s' /\
    (bit 0 (read (memory :> bytes8
       (word_add conn (word s2n_connection__alert_in__alloced))) s') <=>
     bit 0 (read (memory :> bytes8
       (word_add conn (word s2n_connection__alert_in__alloced))) s))`;;

let S2N_RT21_KBLIND_STMT =
  let (vs,body) = strip_forall S2N_MP_KBLIND_STMT in
  let (ant,con) = dest_imp body in
  let (c,args) = strip_comb con in
  let wsub = `s2n_rio_ah_w conn stackpointer sk tlsb s` in
  let (sv,lb) = dest_abs (el 0 args) in
  let lam = mk_abs(sv,
    subst [`s2n_rt21_bits conn s s'`,`s2n_mp_bits conn s s'`] lb) in
  let con' = list_mk_comb(c,[lam; wsub; el 2 args]) in
  let stuf = `s2n_int_bufs (conn:int64) (live:H->(int64#num)list) (h:H)
                (s:armstate) /\
              s2n_int_shape conn s /\ s2n_int_blobs conn live h s` in
  let is_stuf c =
    try mem (fst(dest_const(fst(strip_comb c))))
            ["s2n_int_bufs"; "s2n_int_shape"; "s2n_int_blobs"]
    with Failure _ -> false in
  let ant0 = filter (fun c -> not (is_stuf c))
                    (conjuncts (vsubst [`130832`,`w:num`] ant)) in
  let ant' = list_mk_conj(ant0 @ conjuncts stuf) in
  list_mk_forall(subtract vs [`w:num`],mk_imp(ant',con'));;

let () = if frees S2N_RT21_KBLIND_STMT <> [] then
  failwith ("S2N_RT21_KBLIND_STMT has frees: " ^ String.concat " "
    (map (fun v -> fst(dest_var v)) (frees S2N_RT21_KBLIND_STMT)));;

let () = if not (has_const_named "s2n_rt21_bits" S2N_RT21_KBLIND_STMT) ||
            has_const_named "s2n_mp_bits" S2N_RT21_KBLIND_STMT then
  failwith "S2N_RT21_KBLIND_STMT: the bits of the lambda were not replaced";;

let S2N_RT21_KBLIND = assume_spec S2N_RT21_KBLIND_STMT;;
