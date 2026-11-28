(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_alpn_should_send(conn) in the image, the should_send callback  *)
(* of the extension type data_s2n_server_alpn_extension (the                 *)
(* application_layer_protocol_negotiation extension of a server, RFC 7301,   *)
(* 3.1): for a struct s2n_connection at conn (not NULL, as the contract      *)
(* requires), its result, a C bool, is true if the first byte of the         *)
(* protocol that the connection has selected (the NUL-terminated string at   *)
(* s2n_connection__application_protocol) is not 0, i.e. a protocol has been  *)
(* selected, and false otherwise. The statement is the contract of the       *)
(* should_send callbacks of s2n_extension_send_spec.ml, for the bytes cc of  *)
(* the connection and that condition on its byte at the offset of the        *)
(* protocol. The function uses no stack and writes no memory.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_alpn_should_send"; "s2n_connection__application_protocol"];;

let S2N_SERVER_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc.
     s2n_extension_send_should_send_contract_gcc13_O2
      (word(pc + s2n_server_alpn_should_send)) 256 pc
      tga mmf msf tlsb ea el ev conn cc
      (~(word(cc DIV 2 EXP (8 * s2n_connection__application_protocol)):byte =
         word 0))`;;

let S2N_SERVER_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_ALPN_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
