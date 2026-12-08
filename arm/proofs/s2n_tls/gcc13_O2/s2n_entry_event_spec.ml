(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The entries of the tables of the state machine of TLS 1.3 that the        *)
(* drivers read at the position of the connection, for the server in the     *)
(* scope of the statements: the handshake type t is 35 (a full handshake in  *)
(* the middlebox compatibility mode) or 51 (the same after a                 *)
(* HelloRetryRequest), the message number mn is in the row of t, and         *)
(* s2n_rel_progress 2 t mn relates the trace to the row (the events of the   *)
(* trace, without the change_cipher_spec records of the client, are those    *)
(* of the first mn entries of the row). All of these are finite checks over  *)
(* the 22 positions of the two rows and the abstract machine of RFC 8446,    *)
(* A.2 with the windows of the change_cipher_spec records (RFC 8446, 5 and   *)
(* D.4): tls_srv_next_event tr r says that the event r can follow the trace  *)
(* as far as the order is concerned. The statement of the entry of the       *)
(* client (the handshake messages that s2n_handshake_message_process reads)  *)
(* is S2N_MP_ENTRY_EVENT of s2n_mp_entry_spec.ml; this file has the rest of  *)
(* the family, which s2n_negotiate_impl (the write pass) and                 *)
(* s2n_handshake_read_io use:                                                *)
(*                                                                           *)
(*  - S2N_ENT_SEND: the entry that the server writes (the writer is 'S' =    *)
(*    83) is the HelloRetryRequest, the ServerHello, the EncryptedExtensions,*)
(*    the Certificate, the CertificateVerify or the Finished (a handshake    *)
(*    record), with the message type and the handler of the entry for the    *)
(*    server (the relocated pointer of the table) that the contracts of the  *)
(*    handlers have as parameters, or the change_cipher_spec record of the   *)
(*    server (s2n_ccs_send). In each case the event of the message can come  *)
(*    next after the trace (tls_srv_next_event: the antecedent of the        *)
(*    contract of the handler, s2n_hsl_send_ev), and a message with that     *)
(*    event appended to the trace is what the table has after mn entries     *)
(*    (s2n_rel_progress with mn + 1: the clause of a message in flight).     *)
(*    The trace is that of a state of the invariant with nothing in flight   *)
(*    (tls_inv_abs, tls_g_fl g = []).                                        *)
(*                                                                           *)
(*  - S2N_ENT_CCS_RECV: a change_cipher_spec record of the client may come   *)
(*    next at a position where the client writes (the entry has the writer   *)
(*    'C' = 67) after the first ClientHello (1 <= mn; the TLS 1.3 machine is *)
(*    chosen by the handler of the ClientHello, which advances the message   *)
(*    number): RFC 8446, 5 allows it between the first ClientHello and the   *)
(*    client's Finished, and at the entries of the client the server's       *)
(*    change_cipher_spec record, which the compatibility mode requires right *)
(*    after the first ServerHello or HelloRetryRequest, has been sent. The   *)
(*    handler of the receive does not depend on the position: the code of    *)
(*    s2n_handshake_read_io copies a fixed entry of the table of the state   *)
(*    machine (its handler for the server is s2n_basic_ccs_recv).            *)
(*                                                                           *)
(*  - S2N_ENT_CCS_APPEND and S2N_ENT_SKIP: the relation of the trace to the  *)
(*    row survives the change_cipher_spec record of the client appended to   *)
(*    the trace (EvCcs T: the records of the client are not in the events    *)
(*    that the relation compares), and it is the same for the number of an   *)
(*    entry that is a change_cipher_spec record of the client and for the    *)
(*    number after it: s2n_handshake_read_io advances over the entry when it *)
(*    is the current one, and s2n_advance_message skips it (mn + 2 when the  *)
(*    entry at mn + 1 is a change_cipher_spec record of the peer).           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_hello_retry_send"; "s2n_server_hello_send";
   "s2n_encrypted_extensions_send"; "s2n_server_cert_send";
   "s2n_tls13_cert_verify_send"; "s2n_tls13_server_finished_send";
   "s2n_ccs_send"];;

(* ------------------------------------------------------------------------- *)
(* The entries that the server writes.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_ENT_SEND_STMT =
 `!(P:tls_prims) (cfg:tls_cfg) (g:tls_ghost) (t:num) (mn:num).
    tls_inv_abs P cfg g /\ tls_g_fl g = [] /\
    (t = 35 \/ t = 51) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    s2n_rel_progress 2 t mn (tls_g_tr g) /\
    tls13_sm_writer_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = 83
    ==> (tls13_sm_record_type_gcc13_O2
           (EL mn (tls13_handshake_row_gcc13_O2 t)) = TLS_HANDSHAKE /\
         ((tls13_sm_message_type_gcc13_O2
             (EL mn (tls13_handshake_row_gcc13_O2 t)) = 2 /\
           tls13_sm_handler_offset_gcc13_O2
             (EL mn (tls13_handshake_row_gcc13_O2 t)) 0 =
           s2n_server_hello_retry_send /\
           tls_srv_next_event (tls_g_tr g)
             (s2n_hsl_send_ev (word 2) F) /\
           (!e. tls_ev_event e = SOME (s2n_hsl_send_ev (word 2) F)
                ==> s2n_rel_progress 2 t (mn + 1)
                      (APPEND (tls_g_tr g) [e]))) \/
          (tls13_sm_message_type_gcc13_O2
             (EL mn (tls13_handshake_row_gcc13_O2 t)) = 2 /\
           tls13_sm_handler_offset_gcc13_O2
             (EL mn (tls13_handshake_row_gcc13_O2 t)) 0 =
           s2n_server_hello_send /\
           tls_srv_next_event (tls_g_tr g)
             (s2n_hsl_send_ev (word 2) T) /\
           (!e. tls_ev_event e = SOME (s2n_hsl_send_ev (word 2) T)
                ==> s2n_rel_progress 2 t (mn + 1)
                      (APPEND (tls_g_tr g) [e]))) \/
          (tls13_sm_message_type_gcc13_O2
             (EL mn (tls13_handshake_row_gcc13_O2 t)) = 8 /\
           tls13_sm_handler_offset_gcc13_O2
             (EL mn (tls13_handshake_row_gcc13_O2 t)) 0 =
           s2n_encrypted_extensions_send /\
           tls_srv_next_event (tls_g_tr g)
             (s2n_hsl_send_ev (word 8) F) /\
           (!e. tls_ev_event e = SOME (s2n_hsl_send_ev (word 8) F)
                ==> s2n_rel_progress 2 t (mn + 1)
                      (APPEND (tls_g_tr g) [e]))) \/
          (tls13_sm_message_type_gcc13_O2
             (EL mn (tls13_handshake_row_gcc13_O2 t)) = 11 /\
           tls13_sm_handler_offset_gcc13_O2
             (EL mn (tls13_handshake_row_gcc13_O2 t)) 0 =
           s2n_server_cert_send /\
           tls_srv_next_event (tls_g_tr g)
             (s2n_hsl_send_ev (word 11) F) /\
           (!e. tls_ev_event e = SOME (s2n_hsl_send_ev (word 11) F)
                ==> s2n_rel_progress 2 t (mn + 1)
                      (APPEND (tls_g_tr g) [e]))) \/
          (tls13_sm_message_type_gcc13_O2
             (EL mn (tls13_handshake_row_gcc13_O2 t)) = 15 /\
           tls13_sm_handler_offset_gcc13_O2
             (EL mn (tls13_handshake_row_gcc13_O2 t)) 0 =
           s2n_tls13_cert_verify_send /\
           tls_srv_next_event (tls_g_tr g)
             (s2n_hsl_send_ev (word 15) F) /\
           (!e. tls_ev_event e = SOME (s2n_hsl_send_ev (word 15) F)
                ==> s2n_rel_progress 2 t (mn + 1)
                      (APPEND (tls_g_tr g) [e]))) \/
          (tls13_sm_message_type_gcc13_O2
             (EL mn (tls13_handshake_row_gcc13_O2 t)) = 20 /\
           tls13_sm_handler_offset_gcc13_O2
             (EL mn (tls13_handshake_row_gcc13_O2 t)) 0 =
           s2n_tls13_server_finished_send /\
           tls_srv_next_event (tls_g_tr g)
             (s2n_hsl_send_ev (word 20) F) /\
           (!e. tls_ev_event e = SOME (s2n_hsl_send_ev (word 20) F)
                ==> s2n_rel_progress 2 t (mn + 1)
                      (APPEND (tls_g_tr g) [e])))) \/
         tls13_sm_record_type_gcc13_O2
           (EL mn (tls13_handshake_row_gcc13_O2 t)) = TLS_CHANGE_CIPHER_SPEC /\
         tls13_sm_handler_offset_gcc13_O2
           (EL mn (tls13_handshake_row_gcc13_O2 t)) 0 = s2n_ccs_send /\
         tls_srv_next_event (tls_g_tr g) SendChangeCipherSpec /\
         (!e. tls_ev_event e = SOME SendChangeCipherSpec
              ==> s2n_rel_progress 2 t (mn + 1) (APPEND (tls_g_tr g) [e])))`;;

let S2N_ENT_SEND = assume_spec S2N_ENT_SEND_STMT;;

(* ------------------------------------------------------------------------- *)
(* The change_cipher_spec record of the client.                              *)
(* ------------------------------------------------------------------------- *)

let S2N_ENT_CCS_RECV_STMT =
 `!(P:tls_prims) (cfg:tls_cfg) (g:tls_ghost) (t:num) (mn:num).
    tls_in_wait P cfg g /\
    (t = 35 \/ t = 51) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    1 <= mn /\
    s2n_rel_progress 2 t mn (tls_g_tr g) /\
    tls13_sm_writer_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67
    ==> tls_srv_next_event (tls_g_tr g) RecvChangeCipherSpec`;;

let S2N_ENT_CCS_RECV = assume_spec S2N_ENT_CCS_RECV_STMT;;

let S2N_ENT_CCS_APPEND_STMT =
 `!(t:num) (mn:num) (tr:tls_ev list).
    s2n_rel_progress 2 t mn tr
    ==> s2n_rel_progress 2 t mn (APPEND tr [EvCcs T])`;;

let S2N_ENT_CCS_APPEND = assume_spec S2N_ENT_CCS_APPEND_STMT;;

let S2N_ENT_SKIP_STMT =
 `!(t:num) (mn:num) (tr:tls_ev list).
    (t = 35 \/ t = 51) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    tls13_sm_record_type_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = TLS_CHANGE_CIPHER_SPEC /\
    tls13_sm_writer_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67
    ==> (s2n_rel_progress 2 t (mn + 1) tr <=> s2n_rel_progress 2 t mn tr)`;;

let S2N_ENT_SKIP = assume_spec S2N_ENT_SKIP_STMT;;
