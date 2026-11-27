(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_send_if_tls13_connection(conn) in the image, the            *)
(* should_send callback of the extension types that are sent in TLS 1.3      *)
(* only: whether the protocol version of the struct s2n_connection at conn,  *)
(* as s2n_connection_get_protocol_version(conn) computes it (see its         *)
(* statement for the fields), is above TLS 1.2 (33). The result is the C     *)
(* bool, 1 if it is and 0 otherwise (always for a NULL conn, whose fields    *)
(* are not read). It uses 16 bytes of stack for its frame, which the         *)
(* connection must not overlap.                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_version_spec.ml";;

let S2N_EXTENSION_SEND_IF_TLS13_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
 = `!conn actual mode cv sv pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     nonoverlapping (word_sub stackpointer (word 16),16)
                    (word pc,libs2n_size) /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 16),16))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_send_if_tls13_connection) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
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
               (if ~(conn = word 0) /\
                   33 < val(s2n_connection_protocol_version_gcc13_O2
                             actual mode cv sv)
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let S2N_EXTENSION_SEND_IF_TLS13_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EXTENSION_SEND_IF_TLS13_CONNECTION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
