(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_early_data_validate_recv(conn) in the image: whether the struct       *)
(* s2n_connection at conn may receive the record it is reading now, as far   *)
(* as early data (0-RTT, RFC 8446, 4.2.10) are concerned. If conn is NULL,   *)
(* the error S2N_ERR_NULL is reported. If the records are not early data     *)
(* (s2n_is_early_data_io, see its statement and s2n_early_data_io_gcc13_O2,  *)
(* for the message type mt of the handshake), the result is 0. Otherwise the *)
(* connection must be a server (the 32-bit mode at s2n_connection__mode is   *)
(* S2N_SERVER, 0) that expects early data (the flag early_data_expected, bit *)
(* 9 of the 32-bit word fl at conn), has accepted them (the 32-bit state at  *)
(* s2n_connection__early_data_state is S2N_EARLY_DATA_ACCEPTED, 3) and waits *)
(* for the EndOfEarlyData message (the message type, computed again by       *)
(* s2n_conn_get_current_message_type, is END_OF_EARLY_DATA, 19): then the    *)
(* result is 0, and otherwise the error S2N_ERR_EARLY_DATA_NOT_ALLOWED is    *)
(* reported (from four places, for the four conditions). For an error the    *)
(* result is -1, after s2n_errno and the debug information are set and       *)
(* s2n_calculate_stacktrace is called; s2n-tls's thread-local variables are  *)
(* written only then. The statement assumes the bounds of the indices of the *)
(* table of handshakes (as the statement of                                  *)
(* s2n_conn_get_current_message_type). The function uses 32 bytes of stack   *)
(* for its frame and 32 more for s2n_is_early_data_io.                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_get_current_message_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_early_data_io_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_early_data_validate_recv"; "s2n_is_early_data_io";
   "s2n_conn_get_current_message_type"; "S2N_SERVER"; "END_OF_EARLY_DATA";
   "S2N_ERR_NULL"; "S2N_ERR_EARLY_DATA_NOT_ALLOWED"];;

let S2N_EARLY_DATA_VALIDATE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn fl mode eds sm htype mn hs12 pc returnaddress stackpointer tga tlsb
   ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ val htype < 256 /\ val mn < 32 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 64),64))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_early_data_validate_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes32 conn) s = fl /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s = eds /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__state_machine)))
                         s = sm /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__message_number)))
                         s = mn) /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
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
                else if s2n_early_data_io_gcc13_O2
                          (s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                            (val mn)) fl mode eds /\
                        ~(bit 9 fl /\ mode = word S2N_SERVER /\
                          eds = word 3 /\
                          s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                            (val mn) = END_OF_EARLY_DATA) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_EARLY_DATA_NOT_ALLOWED
                else read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           (if conn = word 0 \/
               s2n_early_data_io_gcc13_O2
                 (s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                   (val mn)) fl mode eds /\
               ~(bit 9 fl /\ mode = word S2N_SERVER /\ eds = word 3 /\
                 s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                   (val mn) = END_OF_EARLY_DATA)
            then MAYCHANGE [X18] ,,
                 MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 64),
                                            64)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),
                                            64)]))`;;

let S2N_EARLY_DATA_VALIDATE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EARLY_DATA_VALIDATE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
