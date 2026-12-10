(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE CASES OF THE TAIL L972 OF THE WRITE PASS of s2n_negotiate_impl        *)
(* (the label lemma S2N_IMW_L972 of s2n_negotiate_impl_write_spec.ml,        *)
(* offsets 972 to 1036: the transcript update for a handshake record, the    *)
(* wipes of out and of handshake.io, the secrets update, the key schedule    *)
(* update and the advance of the message number).                            *)
(*                                                                           *)
(* The tail runs the same six calls for every message that the server sends, *)
(* but what they do depends on the message: the state of the machine of the  *)
(* entry of the table at the position of the connection, s2n_conn_get_       *)
(* current_message_type, which the secrets update and the key schedule read: *)
(*                                                                           *)
(*  case A: a handshake record whose entry is the EncryptedExtensions       *)
(*          (ENCRYPTED_EXTENSIONS, 16), the Certificate (SERVER_CERT, 2) or  *)
(*          the CertificateVerify (SERVER_CERT_VERIFY, 17) (A0: the secrets  *)
(*          of the type 0, nothing is derived), the HelloRetryRequest        *)
(*          (HELLO_RETRY_MSG, 18; A1: the type 0 as well, but its statement  *)
(*          has one more premise, the one that S2N_L972_HRR_NOCOOKIE below   *)
(*          supplies) or the ServerHello (SERVER_HELLO, 1; A2: the type 2,   *)
(*          the handshake secrets); A is the union of the three;             *)
(*  case B: the change_cipher_spec record of the server (the record type 20, *)
(*          the entry SERVER_CHANGE_CIPHER_SPEC, 14): the hashes are not     *)
(*          updated (the transcript update is for handshake records only);   *)
(*  case C: the Finished (SERVER_FINISHED, 15): the secrets of the type 3    *)
(*          (the application secrets and the exporter master secret).        *)
(*                                                                           *)
(* The statement of a case lemma is that of S2N_IMW_L972 with the case as an *)
(* extra conjunct of the antecedent (s2n_l972_case_stmt below builds it from *)
(* the statement in the specification file); S2N_L972_COVER says that every  *)
(* state of the antecedent is in one of the cases, so that S2N_IMW_L972 is   *)
(* assembled from the three case lemmas (s2n_imw_l972_proof.ml).             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_negotiate_impl_write_spec.ml";;

(* the state of the entry of the table of handshakes (TLS 1.3) at the        *)
(* position (t0, m0) of the connection: the 32-bit fields read from it       *)
let s2n_l972_entry = new_definition
 `s2n_l972_entry (t0:num) (m0:num) =
    EL (val(word m0:int32))
       (tls13_handshake_row_gcc13_O2 (val(word t0:int32)))`;;

(* the states: 18 HELLO_RETRY_MSG, 1 SERVER_HELLO, 16 ENCRYPTED_EXTENSIONS,  *)
(* 2 SERVER_CERT, 17 SERVER_CERT_VERIFY, 14 SERVER_CHANGE_CIPHER_SPEC,       *)
(* 15 SERVER_FINISHED                                                        *)
let s2n_l972_case_a0 = new_definition
 `s2n_l972_case_a0 (t0:num) (m0:num) (e:tls_ev) (ct:num) <=>
    (?m. e = EvMsg F m) /\ ct = 22 /\
    (s2n_l972_entry t0 m0 = 16 \/ s2n_l972_entry t0 m0 = 2 \/
     s2n_l972_entry t0 m0 = 17)`;;

let s2n_l972_case_a1 = new_definition
 `s2n_l972_case_a1 (t0:num) (m0:num) (e:tls_ev) (ct:num) <=>
    (?m. e = EvMsg F m) /\ ct = 22 /\ s2n_l972_entry t0 m0 = 18`;;

let s2n_l972_case_a2 = new_definition
 `s2n_l972_case_a2 (t0:num) (m0:num) (e:tls_ev) (ct:num) <=>
    (?m. e = EvMsg F m) /\ ct = 22 /\ s2n_l972_entry t0 m0 = 1`;;

let s2n_l972_case_a = new_definition
 `s2n_l972_case_a (t0:num) (m0:num) (e:tls_ev) (ct:num) <=>
    s2n_l972_case_a0 t0 m0 e ct \/ s2n_l972_case_a1 t0 m0 e ct \/
    s2n_l972_case_a2 t0 m0 e ct`;;

let s2n_l972_case_b = new_definition
 `s2n_l972_case_b (t0:num) (m0:num) (e:tls_ev) (ct:num) <=>
    e = EvCcs F /\ ct = 20`;;

let s2n_l972_case_c = new_definition
 `s2n_l972_case_c (t0:num) (m0:num) (e:tls_ev) (ct:num) <=>
    (?m. e = EvMsg F m) /\ ct = 22 /\ s2n_l972_entry t0 m0 = 15`;;

(* the statement of S2N_IMW_L972 with the case as an extra conjunct *)
let s2n_l972_case_stmt (cname:string) =
  let vs,body = strip_forall S2N_IMW_L972_STMT in
  let ant,conc = dest_imp body in
  let case = parse_term (cname ^ " (t0:num) (m0:num) (e:tls_ev) (ct:num)") in
  list_mk_forall(vs,mk_imp(mk_conj(ant,case),conc));;

let S2N_IMW_L972_A0_STMT = s2n_l972_case_stmt "s2n_l972_case_a0";;
let S2N_IMW_L972_A2_STMT = s2n_l972_case_stmt "s2n_l972_case_a2";;

(* the case of the HelloRetryRequest has one more premise: the message in    *)
(* flight has no cookie extension (the tail adds it to the trace, and the    *)
(* invariant of the loop requires it of the trace, tls_hrr_nocookie in       *)
(* s2n_srv_fields_in)                                                        *)
let s2n_l972_hrr_premise =
 `tls_hrr_nocookie (tls_ev_msgs (APPEND (tls_g_tr gS) (tls_g_fl gS)))`;;

let S2N_IMW_L972_A1_STMT =
  let vs,body = strip_forall S2N_IMW_L972_STMT in
  let ant,conc = dest_imp body in
  let case = parse_term
    "s2n_l972_case_a1 (t0:num) (m0:num) (e:tls_ev) (ct:num)" in
  list_mk_forall(vs,mk_imp(mk_conj(mk_conj(ant,case),s2n_l972_hrr_premise),
                           conc));;

(* THE GAP OF THE HelloRetryRequest (ASSUMED; it is not provable from the    *)
(* antecedent of S2N_IMW_L972, which has nothing about the extensions of the *)
(* message in flight: the legality of the trace, tls_srv_hrr_ok, accepts a   *)
(* HelloRetryRequest with a cookie, the library never sends one, and the     *)
(* contract of the send handler gives the bytes of the message only). The    *)
(* repair is an item of D1b-xv: the postcondition of the send contract of    *)
(* the HelloRetryRequest gives tls_hrr_nocookie of the trace with the flight *)
(* and the antecedents of the label lemmas up to S2N_IMW_L972 carry it; then *)
(* this statement is no longer needed (it is the one place where the         *)
(* assembled lemma uses it).                                                 *)
let S2N_L972_HRR_NOCOOKIE_STMT =
  let vs,body = strip_forall S2N_IMW_L972_STMT in
  let ant,_ = dest_imp body in
  let case = parse_term
    "s2n_l972_case_a1 (t0:num) (m0:num) (e:tls_ev) (ct:num)" in
  list_mk_forall(vs,mk_imp(mk_conj(ant,case),s2n_l972_hrr_premise));;
let S2N_IMW_L972_A_STMT = s2n_l972_case_stmt "s2n_l972_case_a";;
let S2N_IMW_L972_B_STMT = s2n_l972_case_stmt "s2n_l972_case_b";;
let S2N_IMW_L972_C_STMT = s2n_l972_case_stmt "s2n_l972_case_c";;

let () = if frees S2N_IMW_L972_A0_STMT <> [] ||
            frees S2N_IMW_L972_A1_STMT <> [] ||
            frees S2N_IMW_L972_A2_STMT <> [] ||
            frees S2N_L972_HRR_NOCOOKIE_STMT <> [] ||
            frees S2N_IMW_L972_A_STMT <> [] ||
            frees S2N_IMW_L972_B_STMT <> [] ||
            frees S2N_IMW_L972_C_STMT <> []
         then failwith "S2N_IMW_L972_A_STMT: free variables";;

(* the case lemmas: assumed here, proved in their own files (the files bind  *)
(* the same names to the proved theorems)                                    *)
let S2N_IMW_L972_A0 = assume_spec S2N_IMW_L972_A0_STMT;;
let S2N_IMW_L972_A1 = assume_spec S2N_IMW_L972_A1_STMT;;
let S2N_IMW_L972_A2 = assume_spec S2N_IMW_L972_A2_STMT;;
let S2N_L972_HRR_NOCOOKIE = assume_spec S2N_L972_HRR_NOCOOKIE_STMT;;
let S2N_IMW_L972_A = assume_spec S2N_IMW_L972_A_STMT;;
let S2N_IMW_L972_B = assume_spec S2N_IMW_L972_B_STMT;;
let S2N_IMW_L972_C = assume_spec S2N_IMW_L972_C_STMT;;

(* every state of the antecedent of S2N_IMW_L972 is in a case: the position  *)
(* in the table of the message in flight (the entries of the rows 35 and 51  *)
(* that the server writes, s2n_rel_progress with the event in flight) fixes  *)
(* its state. ASSUMED here (a finite check over the two rows, the lemma      *)
(* S2N_IMW_ENTRY_FLIGHT of the specification file is its first half).        *)
let S2N_L972_COVER_STMT =
 `!(t0:num) (m0:num) (e:tls_ev) (ct:num) (tr:tls_ev list) (sm:num) (ht:num)
   (mn:num).
    sm = 2 /\ ht = val(word t0:int32) /\ mn = val(word m0:int32) /\
    (ht = 35 \/ ht = 51) /\ mn < LENGTH(tls13_handshake_gcc13_O2 ht) /\
    s2n_rel_progress sm ht mn tr /\
    s2n_rel_progress sm ht (mn + 1) (APPEND tr [e]) /\
    ((?m. e = EvMsg F m) /\ ct = 22 \/ e = EvCcs F /\ ct = 20)
    ==> s2n_l972_case_a t0 m0 e ct \/ s2n_l972_case_b t0 m0 e ct \/
        s2n_l972_case_c t0 m0 e ct`;;

let () = if frees S2N_L972_COVER_STMT <> []
         then failwith "S2N_L972_COVER_STMT: free variables";;

let S2N_L972_COVER = assume_spec S2N_L972_COVER_STMT;;
