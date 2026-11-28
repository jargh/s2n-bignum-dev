(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_is_hello_retry_message(conn) in the image: whether the current        *)
(* message of the handshake of the struct s2n_connection at conn is a        *)
(* HelloRetryRequest. The result is 0 if conn is NULL; otherwise the code    *)
(* checks the handshake (at s2n_connection__handshake) with                  *)
(* s2n_handshake_validate, which only tests it for NULL, and computes the    *)
(* message type of the current message as s2n_conn_get_current_message_type *)
(* does (inlined, see its spec): the entry at the 32-bit message number mn   *)
(* in the row of the 32-bit handshake type htype of the table of handshakes  *)
(* of the state machine sm (tls13_handshakes for the TLS 1.3 machine, sm =   *)
(* 2, and the TLS 1.2 table handshakes, with the contents hs12, otherwise),  *)
(* s2n_conn_message_type_gcc13_O2 sm hs12 (val htype) (val mn). The result   *)
(* is 1 if that is HELLO_RETRY_MSG (18) and 0 otherwise.                     *)
(*                                                                           *)
(* The statement assumes, for a connection that is not NULL, that the        *)
(* indices are in the table (htype < 256 and mn < 32, mn being read as a     *)
(* signed number) and that the connection does not wrap around the end of   *)
(* the address space, so that the handshake is not NULL and the error report *)
(* of s2n_handshake_validate does not happen (the function writes neither    *)
(* s2n_errno nor X18). It uses 32 bytes of stack for its frame and 16 more   *)
(* for its callee.                                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_get_current_message_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_validate_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake"; "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__state_machine"; "HELLO_RETRY_MSG";
   "data_tls13_handshakes"; "data_handshakes"; "s2n_connection_size"];;

let S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sm htype mn hs12 pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          val htype < 256 /\ val mn < 32 /\
          nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 48),48))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_is_hello_retry_message) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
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
               read X0 s =
               (if ~(conn = word 0) /\
                   s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                    (val mn) = HELLO_RETRY_MSG
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),48)])`;;

let S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
