(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_psk_should_send(conn) in the image: the should_send callback   *)
(* of the pre_shared_key extension of a ServerHello (RFC 8446, 4.2.11),      *)
(* which the server sends when it has selected a pre-shared key. The result  *)
(* is 1 if the struct s2n_connection at conn is not NULL and the pointer to  *)
(* the chosen PSK of its PSK parameters (the field at                        *)
(* s2n_connection__psk_params__chosen_psk) is not NULL, and 0 otherwise. It  *)
(* uses no stack and writes no memory.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;

let () = ignore(layout "s2n_connection__psk_params__chosen_psk");;

let S2N_SERVER_PSK_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn psk pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_psk_should_send) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__psk_params__chosen_psk))) s =
               psk)
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(conn = word 0) /\ ~(psk = word 0) then word 1
                else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_SERVER_PSK_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_PSK_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
