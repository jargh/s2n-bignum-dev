(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_early_data_indication_send(conn, out) in the image, the send   *)
(* callback of the extension type                                            *)
(* data_s2n_server_early_data_indication_extension (the early_data extension *)
(* of the EncryptedExtensions of a server that accepts the early data of the *)
(* client, RFC 8446, 4.2.10, whose data there is empty): it returns 0 at     *)
(* once and writes nothing. The statement is the contracts of the send       *)
(* callbacks of s2n_extension_send_spec.ml for the empty data, for any       *)
(* connection: s2n_extension_send_send_contract_gcc13_O2 (no bytes are       *)
(* written and the cursors and the flags of the stuffer do not change), and  *)
(* s2n_extension_send_send_error_contract_gcc13_O2 for any error code (its   *)
(* precondition, no room for no bytes, never holds). The function uses no    *)
(* stack.                                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;

let () = ignore(layout "s2n_server_early_data_indication_send");;

let S2N_SERVER_EARLY_DATA_INDICATION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc err.
     s2n_extension_send_send_contract_gcc13_O2
      (word(pc + s2n_server_early_data_indication_send)) 256 pc
      tga mmf msf tlsb ea el ev conn cc [] /\
     s2n_extension_send_send_error_contract_gcc13_O2
      (word(pc + s2n_server_early_data_indication_send)) 256 pc
      tga mmf msf tlsb ea el ev conn cc [] err`;;

let S2N_SERVER_EARLY_DATA_INDICATION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_EARLY_DATA_INDICATION_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
