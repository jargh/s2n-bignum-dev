(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The class of the entry of the tables of the state machine of TLS 1.3 at   *)
(* the event that the server has in flight (a message sent, or a             *)
(* change_cipher_spec record sent), for the tail of the write pass of        *)
(* s2n_negotiate_impl (the label lemma at the offset 972): the handshake     *)
(* type t is 35 or 51, the message number mn is in the row of t, the events  *)
(* of the trace tr are those of the first mn entries of the row              *)
(* (s2n_rel_progress 2 t mn tr) and the events of the trace with the event e *)
(* of the server appended are those of the first mn + 1 entries              *)
(* (s2n_rel_progress 2 t (mn + 1) (APPEND tr [e])). Then the entry at mn is  *)
(* an entry that the server writes, whatever the writer field says: for a    *)
(* message (EvMsg F m) its state is one of the messages of the server        *)
(* (18 HELLO_RETRY_MSG, 1 SERVER_HELLO, 16 ENCRYPTED_EXTENSIONS, 2           *)
(* SERVER_CERT, 17 SERVER_CERT_VERIFY, 15 SERVER_FINISHED), and for a        *)
(* change_cipher_spec record (EvCcs F) it is 14 SERVER_CHANGE_CIPHER_SPEC.   *)
(* The entries of the client are refuted by the event: the event of the      *)
(* entry is the last event of the trace with e appended, and a message sent  *)
(* by the server is never the receipt of a message; the entry that the       *)
(* client's change_cipher_spec record has adds no event to the trace, so the *)
(* trace with e appended would have as many events as the trace.             *)
(* S2N_IMW_ENTRY_FLIGHT (s2n_negotiate_impl_write_spec.ml) is the version    *)
(* that assumes the writer of the entry, with the record type in place of    *)
(* the state; the proof is a finite check over the 22 positions of the two   *)
(* rows as in s2n_entry_event_proof.ml.                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let S2N_L972_ENT_CLASS_STMT =
 `!(t:num) (mn:num) (tr:tls_ev list) (e:tls_ev).
    (t = 35 \/ t = 51) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    s2n_rel_progress 2 t mn tr /\
    s2n_rel_progress 2 t (mn + 1) (APPEND tr [e]) /\
    ((?m. e = EvMsg F m) \/ e = EvCcs F)
    ==> ((?m. e = EvMsg F m) /\
         (EL mn (tls13_handshake_row_gcc13_O2 t) = 18 \/
          EL mn (tls13_handshake_row_gcc13_O2 t) = 1 \/
          EL mn (tls13_handshake_row_gcc13_O2 t) = 16 \/
          EL mn (tls13_handshake_row_gcc13_O2 t) = 2 \/
          EL mn (tls13_handshake_row_gcc13_O2 t) = 17 \/
          EL mn (tls13_handshake_row_gcc13_O2 t) = 15) \/
         e = EvCcs F /\ EL mn (tls13_handshake_row_gcc13_O2 t) = 14)`;;

let () = if frees S2N_L972_ENT_CLASS_STMT <> []
         then failwith "S2N_L972_ENT_CLASS_STMT: free variables";;

let S2N_L972_ENT_CLASS = assume_spec S2N_L972_ENT_CLASS_STMT;;
