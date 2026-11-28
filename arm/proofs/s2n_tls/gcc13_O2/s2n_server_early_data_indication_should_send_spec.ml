(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_early_data_indication_should_send(conn) in the image, the      *)
(* should_send callback of the extension type                                *)
(* data_s2n_server_early_data_indication_extension (the early_data extension *)
(* of the EncryptedExtensions, RFC 8446, 4.2.10): for a struct               *)
(* s2n_connection at conn (not NULL, as the contract requires), its result,  *)
(* a C bool, is true if the state of early data of the connection (the       *)
(* 32-bit field at s2n_connection__early_data_state) is 3, the state in      *)
(* which the server has accepted the early data of the client (see           *)
(* s2n_connection_set_early_data_state_spec.ml for the states), and false    *)
(* otherwise. The statement is the contract of the should_send callbacks of  *)
(* s2n_extension_send_spec.ml, for the bytes cc of the connection and that   *)
(* condition on its 4 bytes at the offset of the state. The function uses no *)
(* stack and writes no memory.                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_early_data_indication_should_send";
   "s2n_connection__early_data_state"];;

let S2N_SERVER_EARLY_DATA_INDICATION_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc.
     s2n_extension_send_should_send_contract_gcc13_O2
      (word(pc + s2n_server_early_data_indication_should_send)) 256 pc
      tga mmf msf tlsb ea el ev conn cc
      (word(cc DIV 2 EXP (8 * s2n_connection__early_data_state)):int32 =
       word 3)`;;

let S2N_SERVER_EARLY_DATA_INDICATION_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_EARLY_DATA_INDICATION_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
