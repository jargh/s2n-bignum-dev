(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_is_hello_retry_handshake(conn) in the image: whether the handshake of *)
(* the struct s2n_connection at conn is a TLS 1.3 handshake with a           *)
(* HelloRetryRequest. It jumps to s2n_handshake_type_check_tls13_flag(conn,  *)
(* 16) (a tail call; 16 is the flag HELLO_RETRY_REQUEST of the TLS 1.3       *)
(* handshake types), so the result is 1 if conn is not NULL, its protocol    *)
(* version (see s2n_connection_get_protocol_version_spec.ml) is above TLS    *)
(* 1.2 (33) and bit 4 of the 32-bit handshake type at                        *)
(* s2n_connection__handshake__handshake_type is set, and 0 otherwise. It     *)
(* uses the 32 bytes of stack of the frame of the callee, which the          *)
(* connection must not overlap.                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_check_tls13_flag_spec.ml";;

let S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn actual mode cv sv htype pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     nonoverlapping (word_sub stackpointer (word 32),32)
                    (word pc,libs2n_size) /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 32),32))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_is_hello_retry_handshake) /\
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
                    sv /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(conn = word 0) /\
                   33 < val(s2n_connection_protocol_version_gcc13_O2
                             actual mode cv sv) /\
                   bit 4 htype
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_IS_HELLO_RETRY_HANDSHAKE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
