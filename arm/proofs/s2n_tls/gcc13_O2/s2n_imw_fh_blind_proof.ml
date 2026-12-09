(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE BLINDNESS LEMMA S2N_IFH_BLIND OF s2n_imw_fh_lift_spec.ml (THE FOOT OF *)
(* THE LIFT OF s2n_handshake_finish_header).                                 *)
(*                                                                           *)
(* The completion of the header of a handshake message writes the three      *)
(* length bytes after the type at the start of the blob of handshake.io,     *)
(* rewinds the read cursor and sets the write cursor and the high water mark *)
(* (the three 4-byte fields from the read cursor, offset 1896). It is the    *)
(* instance off 1, m 3, ck 1896, cn 12 of S2N_IKH_BLIND_HIO                  *)
(* (s2n_ikh_hio_proof.ml): the bytes 1 to 3 of the blob of handshake.io,     *)
(* which has at least 17413 bytes, and the three cursor fields are read by   *)
(* no part of the invariant outside handshake.io. The hypothesis             *)
(* s2n_srv_io_hmsg of the statement is not needed.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_imw_fh_lift_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ikh_hio_proof.ml";;

let S2N_IFH_BLIND_PROVED =
  prove(S2N_IFH_BLIND_STMT,
        ikh_hio_inst_tac (ikh_hio_inst `1` `3` `1896` `12`));;

let S2N_IFH_BLIND = S2N_IFH_BLIND_PROVED;;
