(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_MP_ENTRY_EVENT (s2n_mp_entry_spec.ml): the entry of the      *)
(* table of TLS 1.3 that s2n_handshake_message_process reads as the next     *)
(* message of the client. The handshake type is 35 or 51, the rows have 10   *)
(* and 12 entries, and the entries of a handshake record that the client     *)
(* writes are the ClientHello (position 0 of both rows, position 4 of the    *)
(* row 51) and the Finished (positions 8 and 10); at each of the 22          *)
(* positions the fields of the entry and the events of the first mn entries *)
(* are evaluated (s2n_entry_event_lib.ml), the other entries contradict the  *)
(* antecedent, and the event of the message can follow the trace             *)
(* (S2N_ENT_NEXT).                                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mp_entry_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib.ml";;

let S2N_MP_ENTRY_EVENT = prove(S2N_MP_ENTRY_EVENT_STMT,
  S2N_ENT_TYPES_TAC s2n_ent_recv_case);;
