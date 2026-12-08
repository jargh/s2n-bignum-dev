(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The "flags kept" variant (FL) of the statement of                         *)
(* s2n_server_key_share_send(conn, out) in the image                         *)
(* (s2n_server_key_share_send_spec.ml, which describes the function): the    *)
(* data of the key_share extension of the server (RFC 8446, 4.2.8) written   *)
(* to the struct s2n_stuffer at out (data bdata, size bsize, read cursor rc, *)
(* write cursor wc, high water mark hwm and flags byte fl) for the group     *)
(* chosen in the connection conn.                                            *)
(*                                                                           *)
(* The frame of the statement contains the 9 bytes of the stuffer at out +   *)
(* 28 (write cursor, high water mark, flags byte), and its postcondition     *)
(* gives the new write cursor and high water mark in the success cases but   *)
(* not the flags byte (the byte at out + 36: bit 0 alloced, bit 1 growable,  *)
(* bit 2 tainted). A caller that needs the stuffer to keep owning its blob   *)
(* (bit 0 of the byte) after the call therefore could not conclude. The FL   *)
(* variant is the statement with one more conjunct at the end of each of its *)
(* three success cases (the HelloRetryRequest, the ECDHE curve and the KEM   *)
(* group), the value that the byte has afterwards, read off the callees:     *)
(*                                                                           *)
(*  - for the HelloRetryRequest (only the group is written, by               *)
(*    s2n_stuffer_write_uint16) and for a curve (s2n_ecdhe_parameters_send,  *)
(*    which writes the group, the share size and the public value with       *)
(*    s2n_stuffer_write_uint16 and the writer of the point) the byte is      *)
(*    unchanged, fl: the frames of those callees contain the 8 bytes of the  *)
(*    cursors at out + 28 but not the byte at out + 36;                      *)
(*  - for a KEM group the byte is word_or fl (word 4): s2n_kem_send_         *)
(*    ciphertext writes the ciphertext through s2n_stuffer_raw_write, which  *)
(*    sets the tainted bit 2 (its statement says word_or fl (word 4) once    *)
(*    its checks pass, and the call succeeds only then), and the other       *)
(*    writers of the path (s2n_stuffer_write_uint16, s2n_stuffer_reserve_    *)
(*    uint16, s2n_stuffer_write_vector_size and s2n_server_key_share_send_   *)
(*    hybrid_partial_ecc, whose frames have the cursors only) keep the byte, *)
(*    in whichever order the ciphertext and the public value of a hybrid     *)
(*    group are written.                                                     *)
(*                                                                           *)
(* In every case bit 0 (and bit 1) of the byte is that of fl afterwards.     *)
(* Nothing else changes: the variables, the hypotheses, the precondition,    *)
(* the other conjuncts of the postcondition and the frame are those of the   *)
(* statement, which is built from it by s2n_kssf_add_clauses below, so that  *)
(* a user of the statement can use the variant in its place.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_spec.ml";;

let () = ignore(layout "s2n_server_key_share_send");;

(* ------------------------------------------------------------------------- *)
(* The statement with the clause on the flags byte after each conjunct that  *)
(* gives the new high water mark (the last conjunct of each success case,    *)
(* and the only equations of the postcondition about the 32-bit word at out  *)
(* + 32): the equation of the KEM case is recognised by the function kct of  *)
(* the KEM's ciphertext in its right side.                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_kssf_add_clauses (stmt:term) : term =
  let vs,bod = strip_forall stmt in
  let hyp,ens = dest_imp bod in
  let c,args = strip_comb ens in
  if length args <> 4 || not(is_const c && fst(dest_const c) = "ensures")
  then failwith "s2n_kssf_add_clauses: not an ensures statement" else
  let sq,qb = dest_abs(el 2 args) in
  let hwm_read = vsubst [sq,`s:armstate`]
    `read (memory :> bytes32(word_add out (word 32))) s`
  and fl_read = vsubst [sq,`s:armstate`]
    `read (memory :> bytes8(word_add out (word 36))) s` in
  let is_kct t = is_var t && fst(dest_var t) = "kct" in
  let n = ref 0 and nkem = ref 0 in
  let rec walk tm =
    match tm with
      Comb(Comb(Const("=",_),l),r) when l = hwm_read ->
        incr n;
        let v = if can (find_term is_kct) r
                then (incr nkem; `word_or fl (word 4):byte`)
                else `fl:byte` in
        mk_conj(tm,mk_eq(fl_read,v))
    | Comb(l,r) -> let l' = walk l in mk_comb(l',walk r)
    | Abs(v,b) -> mk_abs(v,walk b)
    | _ -> tm in
  let qb' = walk qb in
  if !n <> 3 || !nkem <> 1
  then failwith "s2n_kssf_add_clauses: unexpected postcondition" else
  list_mk_forall(vs,
    mk_imp(hyp,list_mk_comb(c,[el 0 args; el 1 args; mk_abs(sq,qb');
                               el 3 args])));;

let S2N_SERVER_KEY_SHARE_SEND_FL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  s2n_kssf_add_clauses
   S2N_SERVER_KEY_SHARE_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let S2N_SERVER_KEY_SHARE_SEND_FL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_KEY_SHARE_SEND_FL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
