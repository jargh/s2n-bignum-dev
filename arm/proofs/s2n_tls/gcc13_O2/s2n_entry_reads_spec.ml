(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The entries of the tables of the state machine of TLS 1.3 that the client *)
(* writes are the positions at which the server reads (the loop of           *)
(* s2n_negotiate_impl branches on the writer of the entry of the table at    *)
(* the position of the connection and calls s2n_handshake_read_io when it is *)
(* the peer's). For the handshake type t of the scope (35, a full handshake  *)
(* in the middlebox compatibility mode, or 51, the same after a              *)
(* HelloRetryRequest) and a message number mn in the row whose entry has the *)
(* writer 'C' = 67, the trace of the invariant (tls_inv_abs, nothing in      *)
(* flight) that s2n_rel_progress 2 t mn relates to the row is one at which   *)
(* the server reads (tls_srv_reads: the state of A.2 is S_START or           *)
(* S_WAIT_FINISHED, and the change_cipher_spec record of the server that the *)
(* image sends after a HelloRetryRequest is not owed). It is the claim that  *)
(* a147's plan calls TLS_PEER_WRITES_WAIT, a finite check over the 22        *)
(* positions of the two rows with the abstract machine of RFC 8446, A.2      *)
(* (s2n_entry_event_lib.ml, s2n_entry_event_lib2.ml).                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_drivers.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_defs.ml";;

let S2N_ENT_READS_STMT =
 `!(P:tls_prims) (cfg:tls_cfg) (g:tls_ghost) (t:num) (mn:num).
    tls_inv_abs P cfg g /\ tls_g_fl g = [] /\
    (t = 35 \/ t = 51) /\
    mn < LENGTH(tls13_handshake_gcc13_O2 t) /\
    s2n_rel_progress 2 t mn (tls_g_tr g) /\
    tls13_sm_writer_gcc13_O2
      (EL mn (tls13_handshake_row_gcc13_O2 t)) = 67
    ==> tls_srv_reads P cfg g`;;

let () = if frees S2N_ENT_READS_STMT <> []
         then failwith "S2N_ENT_READS_STMT: free variables";;

let S2N_ENT_READS = assume_spec S2N_ENT_READS_STMT;;
