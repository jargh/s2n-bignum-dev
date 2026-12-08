(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the statements of s2n_entry_event_spec.ml: the entries that     *)
(* the server writes (S2N_ENT_SEND), the change_cipher_spec record of the    *)
(* client (S2N_ENT_CCS_RECV, S2N_ENT_CCS_APPEND, S2N_ENT_SKIP). The          *)
(* handshake type is 35 or 51; at each of the 22 positions of the two rows   *)
(* the fields of the entry and the events of the first mn entries are        *)
(* evaluated and the order of the abstract machine is checked by the core    *)
(* S2N_ENT_NEXT (s2n_entry_event_lib.ml). S2N_ENT_CCS_APPEND needs no       *)
(* table: the record of the client is not among the events that the          *)
(* relation to the row compares.                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_entry_event_lib.ml";;

let S2N_ENT_SEND = prove(S2N_ENT_SEND_STMT,
  S2N_ENT_TYPES_TAC s2n_ent_send_case);;

let S2N_ENT_CCS_RECV = prove(S2N_ENT_CCS_RECV_STMT,
  S2N_ENT_TYPES_TAC s2n_ent_ccsrecv_case);;

let S2N_ENT_CCS_APPEND = prove(S2N_ENT_CCS_APPEND_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_rel_progress; COND_CLAUSES; EQ_REFL] THEN
  SPEC_TAC(`tls13_rfc_records_of_gcc13_O2 t 0
              (SUB_LIST (0,mn) (tls13_handshake_row_gcc13_O2 t))`,
           `x:(tls_server_record_event list)option`) THEN
  GEN_TAC THEN
  STRUCT_CASES_TAC(ISPEC `x:(tls_server_record_event list)option`
    (cases "option")) THEN
  REWRITE_TAC[tls_opt_all] THEN
  REWRITE_TAC[MAP_APPEND; MAP; S2N_ENT_NO_RCCS_APPEND; tls_ev_event;
              S2N_ENT_NO_RCCS_SING; APPEND_NIL]);;

let S2N_ENT_SKIP = prove(S2N_ENT_SKIP_STMT,
  S2N_ENT_TYPES_TAC s2n_ent_skip_case);;
