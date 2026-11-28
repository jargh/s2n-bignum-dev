(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The handshake types that a TLS 1.3 server connection chooses have         *)
(* complete rows in s2n-tls's tables, and so are server handshakes of RFC    *)
(* 8446, Appendix A.2 (tls13_tables_rfc.ml), given the invariant that        *)
(* s2n_early_data_accept_or_reject keeps (early data requested or accepted   *)
(* means no HelloRetryRequest, accepted means a PSK chosen) and the one that *)
(* s2n_setup_middlebox_compat_for_early_data keeps (EARLY_CLIENT_CCS only    *)
(* with MIDDLEBOX_COMPAT or without QUIC): s2n_conn_set_handshake_type       *)
(* applied after s2n_early_data_accept_or_reject.                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_set_handshake_type_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_accept_or_reject_proof.ml";;

let S2N_EARLY_DATA_ACCEPT_OR_REJECT_COMPLETE_GCC13_O2 = prove
 (`!eds async secure psk widx maxed pv ver cs scs ap psz pdata pal mode fl
    cfg cb e htype auth quic.
     s2n_early_data_invariant_gcc13_O2 eds psk htype /\
     (bit 7 htype ==> bit 5 htype \/ ~quic)
     ==> MEM APPLICATION_DATA (tls13_handshake_row_gcc13_O2
          (val(s2n_conn_tls13_handshake_type_gcc13_O2 htype psk
                (s2n_early_data_aor_state_gcc13_O2 eds async
                  (s2n_early_data_ok_gcc13_O2 secure psk widx maxed pv ver
                    cs scs ap psz pdata pal) mode fl cfg cb e)
                mode auth quic)))`,
  REWRITE_TAC[S2N_CONN_SET_HANDSHAKE_TYPE_TLS13_COMPLETE_GCC13_O2] THEN
  MESON_TAC[S2N_EARLY_DATA_ACCEPT_OR_REJECT_TLS13_GCC13_O2]);;
