(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_quic_transport_params_should_send(conn) in the image, the should_send *)
(* callback of the extension type                                            *)
(* data_s2n_quic_transport_parameters_extension (the                         *)
(* quic_transport_parameters extension, RFC 9001, 8.2): a tail call of       *)
(* s2n_connection_is_quic_enabled(conn) (see its spec), so that, for a       *)
(* struct s2n_connection at conn (not NULL, as the contract requires), its   *)
(* result, a C bool, is true if QUIC is enabled for the connection (its own  *)
(* flag, bit 2 of its byte at s2n_connection__quic_enabled, or the flag of   *)
(* its configuration, bit 1 of the byte at the pointer config at             *)
(* s2n_connection__config, when that is not NULL) and false otherwise.       *)
(*                                                                           *)
(* The statement is the contract of the should_send callbacks of             *)
(* s2n_extension_send_spec.ml, for the bytes cc of the connection. That      *)
(* contract fixes only the bytes of the connection and the region (ea,el) of *)
(* fixed contents ev of the environment, but the code reads the flags of the *)
(* configuration, outside the connection, when the flag of the connection is *)
(* clear and config is not NULL: the statement then assumes that the         *)
(* environment fixes that byte, as fflags (in every state in which the       *)
(* region (ea,el) has the contents ev, the byte at config is fflags), i.e.   *)
(* that the configuration is part of the memory that nothing writes. The     *)
(* function uses no stack and writes no memory.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_quic_transport_params_should_send"; "s2n_connection__quic_enabled";
   "s2n_connection__config"];;

let S2N_QUIC_TRANSPORT_PARAMS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc fflags.
     (~bit 2 (word(cc DIV 2 EXP (8 * s2n_connection__quic_enabled)):byte) /\
      ~(word(cc DIV 2 EXP (8 * s2n_connection__config)):int64 = word 0)
      ==> !s. read (memory :> bytes(ea,el)) s = ev
              ==> read (memory :> bytes8
                     (word(cc DIV 2 EXP (8 * s2n_connection__config)))) s =
                  fflags)
     ==> s2n_extension_send_should_send_contract_gcc13_O2
          (word(pc + s2n_quic_transport_params_should_send)) 256 pc
          tga mmf msf tlsb ea el ev conn cc
          (bit 2 (word(cc DIV 2 EXP (8 * s2n_connection__quic_enabled)):
                  byte) \/
           ~(word(cc DIV 2 EXP (8 * s2n_connection__config)):int64 =
             word 0) /\
           bit 1 fflags)`;;

let S2N_QUIC_TRANSPORT_PARAMS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_QUIC_TRANSPORT_PARAMS_SHOULD_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
