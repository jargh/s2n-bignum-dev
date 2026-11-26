(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_get_protocol_version(conn) in the image: the protocol      *)
(* version of the struct s2n_connection at conn, as s2n-tls numbers them     *)
(* (one byte: 30 + m for the version 3.m, from SSLv3, 30, to TLS 1.3, 34,    *)
(* and 0 for an unknown version). It is the actual protocol version (the     *)
(* byte at s2n_connection__actual_protocol_version) if that is not 0;        *)
(* otherwise, depending on the 32-bit mode at s2n_connection__mode, the      *)
(* client protocol version for a client (mode 1, S2N_CLIENT) and the server  *)
(* protocol version otherwise (the bytes at                                  *)
(* s2n_connection__client_protocol_version and                               *)
(* s2n_connection__server_protocol_version). For a NULL conn the result is 0 *)
(* (and the fields are not read). The function uses no stack and writes no   *)
(* memory.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

(* The protocol version from the actual one, the mode and the client and     *)
(* server ones, as the function chooses it for a connection that is not      *)
(* NULL.                                                                     *)

let s2n_connection_protocol_version_gcc13_O2 = new_definition
 `s2n_connection_protocol_version_gcc13_O2
    (actual:byte) (mode:int32) (cv:byte) (sv:byte) =
    if ~(actual = word 0) then actual else if mode = word 1 then cv else sv`;;

let S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
 = `!conn actual mode cv sv pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_get_protocol_version) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    actual /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__client_protocol_version))) s =
                    cv /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__server_protocol_version))) s =
                    sv))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if conn = word 0 then word 0
                else word_zx(s2n_connection_protocol_version_gcc13_O2
                              actual mode cv sv)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_GET_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
