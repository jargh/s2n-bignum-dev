(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The position of the table after a message of the client: the ClientHello  *)
(* and the Finished are the entries of a handshake record that the client    *)
(* writes in the rows of the scope (the handshake type 35 or 51; the lemma   *)
(* S2N_MP_ENTRY_EVENT of s2n_mp_entry_spec.ml gives the handler and the      *)
(* event of such an entry). When the handler has returned and the message    *)
(* is in the trace (s2n_handshake_message_process: the handler, then         *)
(* s2n_finish_read, which advances the message number), the trace with the   *)
(* event e of the message appended is related to the row by the next message *)
(* number: s2n_rel_progress 2 t (mn + 1) (APPEND tr [e]), if it was related  *)
(* by mn before and e is the event of the type of the entry (s2n_hsl_recv_ev *)
(* of the message type of the entry: the event that tls_srv_next_event asks  *)
(* for). It covers the first ClientHello (the type t that the handler        *)
(* chooses, at the message number 0 and the empty trace: the new position    *)
(* has the message number 1 and the trace [e]), the second ClientHello       *)
(* after a HelloRetryRequest and the Finished of the client. The lemma is a  *)
(* finite check over the 22 positions of the two rows, like S2N_ENT_SEND     *)
(* (s2n_entry_event_spec.ml) for the entries that the server writes.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let S2N_ENT_RECV_PS_STMT =
 `!(t:num) (mn:num) (tr:tls_ev list) (e:tls_ev).
    (t = 35 \/ t = 51) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    s2n_rel_progress 2 t mn tr /\
    tls13_sm_record_type_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = TLS_HANDSHAKE /\
    tls13_sm_writer_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67 /\
    tls_ev_event e =
      SOME (s2n_hsl_recv_ev
             (word(tls13_sm_message_type_gcc13_O2
                     (EL mn (tls13_handshake_row_gcc13_O2 t)))))
    ==> s2n_rel_progress 2 t (mn + 1) (APPEND tr [e])`;;

let () = if frees S2N_ENT_RECV_PS_STMT <> []
         then failwith "S2N_ENT_RECV_PS_STMT: free variables";;

let S2N_ENT_RECV_PS = assume_spec S2N_ENT_RECV_PS_STMT;;
