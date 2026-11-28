(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_set_hello_retry_required(conn) in the image: the server's decision to *)
(* answer the ClientHello of the struct s2n_connection at conn with a        *)
(* HelloRetryRequest (RFC 8446, 4.1.4). For a NULL conn the error            *)
(* S2N_ERR_NULL is reported. If the actual protocol version (the byte at     *)
(* s2n_connection__actual_protocol_version) is at most TLS 1.2 (33), the     *)
(* error S2N_ERR_INVALID_HELLO_RETRY is reported. Otherwise the flag         *)
(* HELLO_RETRY_REQUEST (16) is added to the handshake type with              *)
(* s2n_handshake_type_set_tls13_flag(conn, 16) (whose version test then      *)
(* passes, the actual version being set): the 32-bit handshake type htype    *)
(* becomes htype OR 16, and if the state machine sm is the TLS 1.2 one (1)   *)
(* the error S2N_ERR_SAFETY is reported; otherwise sm becomes the TLS 1.3    *)
(* machine (2). Then, if the state of early data (the 32-bit field at        *)
(* s2n_connection__early_data_state) is S2N_EARLY_DATA_REQUESTED (1), it     *)
(* becomes S2N_EARLY_DATA_REJECTED (4) through                               *)
(* s2n_connection_set_early_data_state(conn, 4), which allows that change;   *)
(* the result is 0. On errors the result is -1. It uses 32 bytes of stack    *)
(* for its frame and 48 more for its callees; on the NULL and version errors *)
(* it writes no other memory than the stack and s2n-tls's thread-local       *)
(* variables.                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_set_tls13_flag_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_early_data_state_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_set_hello_retry_required"; "s2n_connection__early_data_state";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__state_machine";
   "S2N_ERR_INVALID_HELLO_RETRY"];;

let S2N_SET_HELLO_RETRY_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn actual mode cv sv htype sm eds pc returnaddress stackpointer
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_set_hello_retry_required) /\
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
                         s = htype /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__state_machine)))
                         s = sm /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s =
                    eds) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val actual <= 33 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_HELLO_RETRY
                else
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__handshake_type))) s =
                  word_or htype (word 16) /\
                  (if sm = word 1 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s = word S2N_ERR_SAFETY
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__handshake__state_machine)))
                          s = word 2 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__early_data_state))) s =
                     (if eds = word 1 then word 4 else eds))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),80)] ,,
           (if conn = word 0 \/ val actual <= 33
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__handshake__handshake_type),
                              4);
                            memory :> bytes(word_add conn
                              (word s2n_connection__handshake__state_machine),
                              4);
                            memory :> bytes(word_add conn
                              (word s2n_connection__early_data_state),4);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SET_HELLO_RETRY_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SET_HELLO_RETRY_REQUIRED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
