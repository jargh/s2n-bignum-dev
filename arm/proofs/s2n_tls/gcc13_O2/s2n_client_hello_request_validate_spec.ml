(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_hello_request_validate(conn) in the image: whether a           *)
(* HelloRequest message (handshake message type 0, which only a server       *)
(* sends, to a client of TLS 1.2 or below) may be received on the struct     *)
(* s2n_connection at conn. The function reports an error (s2n_errno and the  *)
(* debug information are set and s2n_calculate_stacktrace is called) and the *)
(* result is -1 in three cases, and the result is 0 otherwise:               *)
(*                                                                           *)
(*  - conn is NULL: S2N_ERR_NULL (no field is read);                         *)
(*  - the handshake type htype (the 32-bit field at                          *)
(*    s2n_connection__handshake__handshake_type) has the flag NEGOTIATED     *)
(*    (1, bit 0; the code asks s2n_handshake_type_check_flag(conn, 1)) and   *)
(*    the actual protocol version v (the byte at                             *)
(*    s2n_connection__actual_protocol_version) is above TLS 1.2 (S2N_TLS12,  *)
(*    33): S2N_ERR_BAD_MESSAGE (0x14000002);                                 *)
(*  - otherwise, the 32-bit mode at s2n_connection__mode is not S2N_CLIENT   *)
(*    (1), that is the connection is a server (S2N_SERVER, 0) or has no      *)
(*    valid mode: S2N_ERR_BAD_MESSAGE again, with other debug information.   *)
(*                                                                           *)
(* The two reports of S2N_ERR_BAD_MESSAGE differ only in the debug           *)
(* information (which the statement does not fix). The version is read only  *)
(* if the flag is set, and the mode only if no error was reported before.    *)
(* The function uses 32 bytes of stack for its frame                         *)
(* (s2n_handshake_type_check_flag and s2n_calculate_stacktrace use none),    *)
(* which the structure must not overlap, and writes no other memory than its *)
(* frame and, on the error paths only, s2n-tls's thread-local variables.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_check_flag_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_hello_request_validate"; "s2n_handshake_type_check_flag";
   "s2n_connection__mode"; "s2n_connection__actual_protocol_version";
   "s2n_connection__handshake__handshake_type"; "s2n_connection_size";
   "NEGOTIATED"; "S2N_CLIENT"; "S2N_TLS12"; "S2N_ERR_NULL";
   "S2N_ERR_BAD_MESSAGE"];;

let () = assert (layout "NEGOTIATED" = 1 && layout "S2N_CLIENT" = 1 &&
                 layout "S2N_TLS12" = 33 &&
                 layout "S2N_ERR_BAD_MESSAGE" = 0x14000002);;

let S2N_CLIENT_HELLO_REQUEST_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn mode htype v pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 32),32))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_hello_request_validate) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    v /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype) /\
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
                else if bit 0 htype /\ S2N_TLS12 < val v \/
                        ~(mode = word S2N_CLIENT) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else
                  read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ bit 0 htype /\ S2N_TLS12 < val v \/
               ~(mode = word S2N_CLIENT)
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),
                                            32)]))`;;

let S2N_CLIENT_HELLO_REQUEST_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_HELLO_REQUEST_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
