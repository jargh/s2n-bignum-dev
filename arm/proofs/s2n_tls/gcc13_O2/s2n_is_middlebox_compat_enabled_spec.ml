(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_is_middlebox_compat_enabled(conn) in the image: whether the TLS 1.3   *)
(* handshake of the struct s2n_connection at conn uses the middlebox         *)
(* compatibility mode (RFC 8446, Appendix D.4), a C bool. It calls           *)
(* s2n_connection_get_protocol_version(conn) (see its statement for the      *)
(* fields read); if that version (as a byte) is at most TLS 1.2 (33), the    *)
(* result is false (0). Otherwise it calls s2n_connection_is_quic_enabled    *)
(* (conn) (see its statement: bit 2 of the byte at conn, or bit 1 of the     *)
(* byte at the configuration, the pointer at s2n_connection__config, if that *)
(* is not NULL), and the result is true (1) exactly if QUIC is not enabled.  *)
(* For a NULL conn the version is 0 and the result is false. The function    *)
(* uses 32 bytes of stack for its frame (its callees use none) and writes no *)
(* other memory.                                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_version_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_is_middlebox_compat_enabled"; "s2n_connection__config";
   "s2n_connection__actual_protocol_version"; "s2n_connection__mode";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version"; "s2n_connection_size";
   "s2n_config_size"];;

let S2N_IS_MIDDLEBOX_COMPAT_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn actual mode cv sv cflags config fflags pc returnaddress
   stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     nonoverlapping (word_sub stackpointer (word 32),32)
                    (word pc,libs2n_size) /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 32),32) /\
          (~(config = word 0)
           ==> nonoverlapping (config,s2n_config_size)
                              (word_sub stackpointer (word 32),32)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_is_middlebox_compat_enabled) /\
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
                    read (memory :> bytes8 conn) s = cflags /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    (~(config = word 0)
                     ==> read (memory :> bytes8 config) s = fflags)))
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(conn = word 0) /\
                   33 < val(s2n_connection_protocol_version_gcc13_O2
                              actual mode cv sv) /\
                   ~(bit 2 cflags \/ ~(config = word 0) /\ bit 1 fflags)
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let S2N_IS_MIDDLEBOX_COMPAT_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_IS_MIDDLEBOX_COMPAT_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
