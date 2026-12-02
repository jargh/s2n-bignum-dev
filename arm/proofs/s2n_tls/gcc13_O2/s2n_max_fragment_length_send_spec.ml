(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_max_fragment_length_send(conn, out) in the image, the send callback   *)
(* of the extension type data_s2n_server_max_fragment_length_extension (the  *)
(* max_fragment_length extension of a server, RFC 6066, 4, whose data is the *)
(* code of the maximum fragment length, one byte): for a struct              *)
(* s2n_connection at conn and a stuffer out as the contracts require, it     *)
(* writes the byte that the connection has negotiated (at                    *)
(* s2n_connection__negotiated_mfl_code) to out with s2n_stuffer_write_uint8  *)
(* (see its spec) and returns 0 if that succeeds and -1 otherwise (the sign  *)
(* of its result).                                                           *)
(*                                                                           *)
(* The statement is the contracts of the send callbacks of                   *)
(* s2n_extension_send_spec.ml, for the bytes cc of the connection: the data  *)
(* is s2n_mfls_tls_max_fragment_length m below for the byte m of cc at the   *)
(* offset of the code, and if the byte does not fit (and the stuffer is not  *)
(* growable) the error is S2N_ERR_STUFFER_IS_FULL. It uses 16 bytes of stack *)
(* for its frame and 160 more for its callee.                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_max_fragment_length_send"; "s2n_connection__negotiated_mfl_code";
   "S2N_ERR_STUFFER_IS_FULL"];;

(* ------------------------------------------------------------------------- *)
(* The data of a max_fragment_length extension (RFC 6066, 4): the code of    *)
(* the MaxFragmentLength, one byte.                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_mfls_tls_max_fragment_length = new_definition
 `s2n_mfls_tls_max_fragment_length (m:byte) = [m]`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_MAX_FRAGMENT_LENGTH_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc.
     s2n_extension_send_send_contract_gcc13_O2
      (word(pc + s2n_max_fragment_length_send)) 256 pc
      tga mmf msf tlsb ea el ev conn cc
      (s2n_mfls_tls_max_fragment_length
        (word(cc DIV 2 EXP (8 * s2n_connection__negotiated_mfl_code)))) /\
     s2n_extension_send_send_error_contract_gcc13_O2
      (word(pc + s2n_max_fragment_length_send)) 256 pc
      tga mmf msf tlsb ea el ev conn cc
      (s2n_mfls_tls_max_fragment_length
        (word(cc DIV 2 EXP (8 * s2n_connection__negotiated_mfl_code))))
      S2N_ERR_STUFFER_IS_FULL`;;

let S2N_MAX_FRAGMENT_LENGTH_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_MAX_FRAGMENT_LENGTH_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The extended contracts of s2n_extension_send_spec.ml, for a stuffer       *)
(* anywhere (ins: also handshake.io, as the lists pass it) and the second    *)
(* region (xa,xl), with the same data and error.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_MAX_FRAGMENT_LENGTH_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc tga mmf msf tlsb ea el ev xa xl xv ins conn cc.
     s2n_extension_send_send_xcontract_gcc13_O2
      (word(pc + s2n_max_fragment_length_send)) 256 pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn cc
      (s2n_mfls_tls_max_fragment_length
        (word(cc DIV 2 EXP (8 * s2n_connection__negotiated_mfl_code)))) /\
     s2n_extension_send_send_error_xcontract_gcc13_O2
      (word(pc + s2n_max_fragment_length_send)) 256 pc
      tga mmf msf tlsb ea el ev xa xl xv ins conn cc
      (s2n_mfls_tls_max_fragment_length
        (word(cc DIV 2 EXP (8 * s2n_connection__negotiated_mfl_code))))
      S2N_ERR_STUFFER_IS_FULL`;;

let S2N_MAX_FRAGMENT_LENGTH_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_MAX_FRAGMENT_LENGTH_SEND_X_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
