(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_read_full_record(conn, record_type, isSSLv2) in the image, as in      *)
(* s2n_read_full_record_keep_spec.ml (whose statement it extends: read the   *)
(* header of s2n_read_full_record_spec.ml for what the function does), with  *)
(* the error code of every way in which it fails (the 32-bit s2n_errno at    *)
(* tlsb + tls_s2n_errno in the TLS block).                                   *)
(*                                                                           *)
(* The failing outcomes, as the statement gives them (m is the number of     *)
(* bytes received from the callback, hwc + (bwc - brc) + m the bytes of the  *)
(* stream that are there, as in the statement of the keep file):             *)
(*                                                                           *)
(*  - the header is incomplete (fewer than 5 bytes) or the fragment is       *)
(*    incomplete: the receive failed, and the code is S2N_ERR_CLOSED with    *)
(*    read_closed set to 1 (the callback reported the end of the input), or  *)
(*    S2N_ERR_IO_BLOCKED or S2N_ERR_IO with read_closed unchanged (the       *)
(*    callback failed: blocked when its errno was EAGAIN). When the callback *)
(*    is FAIR (the flag fair, whose contract is s2n_recv_contract_of1 of     *)
(*    s2n_io_fair.ml: it delivers a byte or fails with an errno other than   *)
(*    EAGAIN when it is asked for something and has input), a receive that   *)
(*    is blocked has consumed all the input: the code is S2N_ERR_IO_BLOCKED  *)
(*    only if the state of the callback has an empty input. The facts of the *)
(*    keep file are unchanged: the partial header and the bytes received are *)
(*    kept in header_in and buffer_in, the input is the rest after m bytes;  *)
(*  - the header parses badly (once the version is established, a content    *)
(*    type other than 20 to 23, or a version that is not the negotiated one) *)
(*    or the record parses badly (a failed decryption, or the sequence       *)
(*    number or the length at its limit): the error blinding is applied and  *)
(*    the code is not of the blocked type, whatever the blinding did to it   *)
(*    (its contract s2n_blinding_contract_ek_gcc13_O2: the code afterwards   *)
(*    is that of the failure or a code that the blinding reports itself,     *)
(*    never of the type OK or BLOCKED), except that, if trial decryption of  *)
(*    early data is allowed, the code is S2N_ERR_EARLY_DATA_TRIAL_DECRYPT    *)
(*    (and no blinding is applied);                                          *)
(*  - the inner content type of a TLS 1.3 application data record is         *)
(*    rejected: the codes S2N_ERR_MAX_INNER_PLAINTEXT_SIZE and               *)
(*    S2N_ERR_STUFFER_OUT_OF_DATA, as in the keep file.                      *)
(* The type of a code is its value divided by 2^26 (s2n_rfc_blocked_type:    *)
(* the type 3, blocked, is that of S2N_ERR_IO_BLOCKED only among the codes   *)
(* of this function and of its callees; IO is of the type 1, CLOSED of the   *)
(* type 2, the codes of the parsers of the types 5 and 6): the statement     *)
(* says that a failure is blocked on read (code IO_BLOCKED) or has a code    *)
(* that is not of the blocked type, which the handshake driver needs to      *)
(* classify the outcome of a call.                                           *)
(*                                                                           *)
(* The bytes sent are unchanged on every path (outp of the region of the     *)
(* callbacks (io,iol), a new variable outp:num->byte list, is as it was: the *)
(* receive callback does not send: s2n_recv_contract_of1 of s2n_io_fair.ml). *)
(*                                                                           *)
(* The hypotheses are those of the keep file with these changes (the callee  *)
(* statements that must say what the code is after a call that succeeds are  *)
(* variants that keep it): the receive callback contract is                  *)
(* s2n_recv_contract_of1 fair of s2n_io_fair.ml (the committed contract with *)
(* the clause that the bytes sent are unchanged if fair is false, the fair   *)
(* contract if it is true), the contract of the error blinding is            *)
(* s2n_blinding_contract_ek_gcc13_O2 (with the contract of s2n_public_random *)
(* s2n_public_random_contract_ek_gcc13_O2 in place of the committed one,     *)
(* which that contract takes), and the proof uses the variants               *)
(* S2N_RECV_BUFFER_IN_FAIR_..., S2N_STUFFER_COPY_EK_... and                  *)
(* S2N_RECV_IN_INIT_EK_... of the callee theorems (s2n_recv_buffer_in_fair_  *)
(* spec.ml, s2n_stuffer_copy_ek_spec.ml, s2n_recv_in_init_ek_spec.ml).       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_keep_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ek.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_io_fair.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_copy_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_in_init_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_public_random_contract_ek.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_fair_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["S2N_ERR_CLOSED"; "S2N_ERR_IO_BLOCKED"; "S2N_ERR_IO";
   "S2N_ERR_EARLY_DATA_TRIAL_DECRYPT"; "tls_s2n_errno";
   "s2n_connection__read_closed"];;

(* ------------------------------------------------------------------------- *)
(* The code of the error is of the type "blocked" (the 6 bits above the 26   *)
(* low ones: the type of s2n_error_get_type), as s2n_drv_blocked_type of     *)
(* toplevel_drivers.ml (which this file must not need).                      *)
(* ------------------------------------------------------------------------- *)

let s2n_rfc_blocked_type = new_definition
 `s2n_rfc_blocked_type (e:int32) <=> val e DIV 2 EXP 26 = 3`;;

(* ------------------------------------------------------------------------- *)
(* The statement: that of the keep file with the changes of the header, made *)
(* on the term (so that the rest of the hypotheses and of the conclusion are *)
(* those of the keep statement, in the same places): fair_variant of         *)
(* s2n_io_fair.ml adds the variable fair and the contract of the callback    *)
(* chosen by it, rfc_codes_export changes the postcondition.                 *)
(* ------------------------------------------------------------------------- *)

let rfc_errno s =
  vsubst [s,`s:armstate`]
   `read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s`;;

(* All the subterms that satisfy p replaced by f of them (not below them)  *)

let rec rfc_map (p:term->bool) (f:term->term) (t:term) : term =
  if p t then f t else
  match t with
    Comb(l,r) -> mk_comb(rfc_map p f l,rfc_map p f r)
  | Abs(v,b) -> mk_abs(v,rfc_map p f b)
  | _ -> t;;

let rfc_codes_export (fair:term) (outp:term) (post:term) : term =
  let s = `s:armstate` in
  let x0m1 = `read X0 s = word 0xffffffff` in
  let err = rfc_errno s in
  let rcl1 =
    `read (memory :> bytes32(word_add conn (word s2n_connection__read_closed)))
          s = word 1`
  and rcleq =
    `read (memory :> bytes32(word_add conn (word s2n_connection__read_closed)))
          s = rcl` in
  let codes = vsubst [fair,`fair:bool`]
   `(read (memory :> bytes32(word_add conn
            (word s2n_connection__read_closed))) s = word 1 /\
     read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
     word S2N_ERR_CLOSED \/
     read (memory :> bytes32(word_add conn
            (word s2n_connection__read_closed))) s = rcl /\
     (read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
      word S2N_ERR_IO_BLOCKED \/
      read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
      word S2N_ERR_IO)) /\
    (fair /\
     read (memory :> bytes32(word_add tlsb (word tls_s2n_errno))) s =
     word S2N_ERR_IO_BLOCKED
     ==> inp(read (memory :> bytes(io,iol)) s) = ([]:byte list))` in
  let nb = mk_neg(mk_comb(`s2n_rfc_blocked_type`,err)) in
  (* the header or the fragment is incomplete: the code of the receive *)
  let post1 = rfc_map
   (fun t -> is_disj t && lhand t = rcl1 && rand t = rcleq)
   (fun _ -> codes) post in
  (* the header parses badly: the code is not of the blocked type *)
  let post2 = rfc_map
   (fun t -> is_cond t &&
             (let _,(a,_) = dest_cond t in a = x0m1))
   (fun t -> let c,(a,b) = dest_cond t in
             mk_cond(c,mk_conj(a,nb),b)) post1 in
  (* the record parses badly: the code is not of the blocked type *)
  rfc_map
   (fun t -> is_disj t && is_conj(lhand t) && lhand(lhand t) = x0m1 &&
             is_imp(rand(lhand t)) &&
             can (find_term ((=)
                  `word S2N_ERR_EARLY_DATA_TRIAL_DECRYPT:int32`))
                 (rand(lhand t)))
   (fun t -> mk_disj(mk_conj(lhand(lhand t),
                             mk_conj(rand(lhand t),nb)),rand t)) post2;;

let S2N_READ_FULL_RECORD_CODES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  let stmt = fair_variant rfc_codes_export
   S2N_READ_FULL_RECORD_KEEP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  s2n_blinding_ek_pubrand
   (rfc_map (fun t -> is_const t &&
                      fst(dest_const t) = "s2n_blinding_contract_gcc13_O2")
            (fun t ->
               let n = "s2n_blinding_contract_ek_gcc13_O2" in
               mk_const(n,type_match (get_const_type n) (type_of t) []))
            stmt);;

let () =
  if frees S2N_READ_FULL_RECORD_CODES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_READ_FULL_RECORD_CODES_..._STMT";;

let S2N_READ_FULL_RECORD_CODES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_READ_FULL_RECORD_CODES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
