(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_max_fragment_length_should_send(conn) in the image, the should_send   *)
(* callback of the extension type                                            *)
(* data_s2n_server_max_fragment_length_extension (the max_fragment_length    *)
(* extension of a server, RFC 6066, 4): for a struct s2n_connection at conn  *)
(* (not NULL, as the contract requires), its result, a C bool, is true if    *)
(* the code of the maximum fragment length that the connection has           *)
(* negotiated (the byte at s2n_connection__negotiated_mfl_code) is not 0,    *)
(* and false otherwise. The statement is the contract of the should_send     *)
(* callbacks of s2n_extension_send_spec.ml, for the bytes cc of the          *)
(* connection and that condition on its byte at the offset of the code. The  *)
(* function uses no stack and writes no memory.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_max_fragment_length_should_send";
   "s2n_connection__negotiated_mfl_code"];;

let S2N_MAX_FRAGMENT_LENGTH_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc.
     s2n_extension_send_should_send_contract_gcc13_O2
      (word(pc + s2n_max_fragment_length_should_send)) 256 pc
      tga mmf msf tlsb ea el ev conn cc
      (~(word(cc DIV 2 EXP (8 * s2n_connection__negotiated_mfl_code)):byte =
         word 0))`;;

let S2N_MAX_FRAGMENT_LENGTH_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_MAX_FRAGMENT_LENGTH_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
