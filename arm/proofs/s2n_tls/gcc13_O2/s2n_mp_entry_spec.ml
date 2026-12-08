(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The entry of the tables of the state machine of TLS 1.3 that              *)
(* s2n_handshake_message_process reads as the next message of the client     *)
(* (S2N_MP_ENTRY_EVENT, assumed: the lemma TLS13_ENTRY_EVENT that the        *)
(* comment of toplevel_mem.ml announces, for the entries of the record type  *)
(* handshake (22) that the client writes ('C' = 67)).                        *)
(*                                                                           *)
(* WHAT IT SAYS. The server waits for the client (tls_in_wait: the state of  *)
(* the trace is S_START or S_WAIT_FINISHED), the position of the connection  *)
(* in the tables (the handshake type t and the message number mn of          *)
(* s2n_srv_fields_in, with the facts of that predicate for the state machine *)
(* of TLS 1.3: t is 35 (the full handshake in the middlebox compatibility    *)
(* mode) or 51 (the same after a HelloRetryRequest), the row of t has        *)
(* entries, the full handshake and the middlebox compatibility mode, mn is   *)
(* in the row) is related to the trace by s2n_rel_progress, and the entry of *)
(* the row at mn is a message of the client in a handshake record. Then the  *)
(* entry is the ClientHello (message type 1, handler s2n_establish_session)  *)
(* or the Finished of the client (message type 20, handler                   *)
(* s2n_tls13_client_finished_recv: the two receive handlers of the contracts *)
(* of the drivers), and the event of the abstract machine of that message    *)
(* type can come next after the trace (tls_srv_next_event: the antecedent of *)
(* the contract of the handler).                                             *)
(*                                                                           *)
(* WHO USES IT. The path of s2n_handshake_message_process that calls the     *)
(* handler through the relocated pointer of the entry: the table entry names *)
(* the handler (the offset of the entry for the server) and the message      *)
(* type, which the code compares with that of the message of the record, and *)
(* the contract of the handler asks for tls_srv_next_event.                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_establish_session"; "s2n_tls13_client_finished_recv"];;

let S2N_MP_ENTRY_EVENT_STMT =
 `!(P:tls_prims) (cfg:tls_cfg) (g:tls_ghost) (t:num) (mn:num).
    tls_in_wait P cfg g /\
    (t = 35 \/ t = 51) /\
    ~(tls13_handshake_gcc13_O2 t = []) /\
    ODD(t DIV FULL_HANDSHAKE) /\ ODD(t DIV MIDDLEBOX_COMPAT) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    s2n_rel_progress 2 t mn (tls_g_tr g) /\
    tls13_sm_record_type_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = TLS_HANDSHAKE /\
    tls13_sm_writer_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67
    ==> (tls13_sm_message_type_gcc13_O2
           (EL mn (tls13_handshake_row_gcc13_O2 t)) = 1 /\
         tls13_sm_handler_offset_gcc13_O2
           (EL mn (tls13_handshake_row_gcc13_O2 t)) 0 =
         s2n_establish_session \/
         tls13_sm_message_type_gcc13_O2
           (EL mn (tls13_handshake_row_gcc13_O2 t)) = 20 /\
         tls13_sm_handler_offset_gcc13_O2
           (EL mn (tls13_handshake_row_gcc13_O2 t)) 0 =
         s2n_tls13_client_finished_recv) /\
        tls_srv_next_event (tls_g_tr g)
          (s2n_hsl_recv_ev
            (word(tls13_sm_message_type_gcc13_O2
                    (EL mn (tls13_handshake_row_gcc13_O2 t)))))`;;

let S2N_MP_ENTRY_EVENT = assume_spec S2N_MP_ENTRY_EVENT_STMT;;
