(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_quic_transport_params_if_missing(conn) in the image: the if_missing   *)
(* callback of the extension type s2n_quic_transport_parameters_extension,   *)
(* called when a received message has no quic_transport_parameters extension *)
(* (RFC 9001, 8.2), for the struct s2n_connection at conn. If conn or its    *)
(* configuration (the pointer config at s2n_connection__config) is NULL, the *)
(* error S2N_ERR_NULL is reported and the result is -1. Otherwise, if QUIC   *)
(* is enabled for the connection, as s2n_connection_is_quic_enabled_spec.ml  *)
(* says (bit 2 of the byte cflags at conn, or bit 1 of the byte fflags at    *)
(* config), the missing extension is an error: S2N_ERR_MISSING_EXTENSION is  *)
(* reported and the result is -1. Without QUIC the result is 0 (success).    *)
(*                                                                           *)
(* The relation with RFC 9001 (8.2): an endpoint that receives a ClientHello *)
(* or an EncryptedExtensions message without the extension must close the    *)
(* connection with an error equivalent to a missing_extension alert, which   *)
(* is what the error means when QUIC is enabled; TLS over TCP does not use   *)
(* the extension.                                                            *)
(*                                                                           *)
(* The function uses 16 bytes of stack for its frame, which the connection   *)
(* and the configuration must not overlap (they are read after the frame is  *)
(* stored), and writes the thread-local variables only on its errors.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_quic_transport_params_if_missing"; "s2n_connection__config";
   "s2n_connection_size"; "s2n_config_size"; "S2N_ERR_NULL";
   "S2N_ERR_MISSING_EXTENSION"];;

let S2N_QUIC_TRANSPORT_PARAMS_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn cflags config fflags pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
           (word_sub stackpointer (word 16),16) /\
          (~(config = word 0)
           ==> nonoverlapping (config,s2n_config_size)
                (word_sub stackpointer (word 16),16)))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_quic_transport_params_if_missing) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes8 conn) s = cflags /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    (~(config = word 0)
                     ==> read (memory :> bytes8 config) s = fflags)) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ config = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if bit 2 cflags \/ bit 1 fflags then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_MISSING_EXTENSION
                else
                  read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if conn = word 0 \/ config = word 0 \/
               bit 2 cflags \/ bit 1 fflags
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),
                                            16)]))`;;

let S2N_QUIC_TRANSPORT_PARAMS_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_QUIC_TRANSPORT_PARAMS_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
