(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_name_should_send(conn) in the image, the should_send callback  *)
(* of the extension type data_s2n_server_server_name_extension (the          *)
(* server_name extension of a server, RFC 6066, 3): for a struct             *)
(* s2n_connection at conn (not NULL, as the contract requires), its result,  *)
(* a C bool, is true if the server has used the name of the client (the flag *)
(* server_name_used, bit 5 of the byte at s2n_connection__server_name_used)  *)
(* and the handshake is not a resumption, i.e. its type (the 32-bit set of   *)
(* flags at s2n_connection__handshake__handshake_type) has the flag          *)
(* FULL_HANDSHAKE (2) set or the flag NEGOTIATED (1) clear, as two calls of  *)
(* s2n_handshake_type_check_flag (see its spec) find, and false otherwise.   *)
(*                                                                           *)
(* The statement is the contract of the should_send callbacks of             *)
(* s2n_extension_send_spec.ml, for the bytes cc of the connection and that   *)
(* condition on its bytes at the offsets of the two fields. The function     *)
(* uses 32 bytes of stack for its frame.                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_check_flag_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_name_should_send"; "s2n_connection__server_name_used";
   "s2n_connection__handshake__handshake_type"];;

let S2N_SERVER_NAME_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc.
     s2n_extension_send_should_send_contract_gcc13_O2
      (word(pc + s2n_server_name_should_send)) 256 pc
      tga mmf msf tlsb ea el ev conn cc
      (bit 5 (word(cc DIV 2 EXP (8 * s2n_connection__server_name_used)):
              byte) /\
       (bit 1 (word(cc DIV 2 EXP
                (8 * s2n_connection__handshake__handshake_type)):int32) \/
        ~bit 0 (word(cc DIV 2 EXP
                 (8 * s2n_connection__handshake__handshake_type)):int32)))`;;

let S2N_SERVER_NAME_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_NAME_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
