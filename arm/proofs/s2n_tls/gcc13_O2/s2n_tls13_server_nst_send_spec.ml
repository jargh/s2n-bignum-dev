(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_server_nst_send(conn, blocked) in the image sends the           *)
(* NewSessionTicket messages (RFC 8446, 4.6.1) that the struct               *)
(* s2n_connection at conn, a TLS 1.3 server connection, still has to send    *)
(* after the handshake. The statement covers the paths on which no ticket is *)
(* sent, the paths of the configuration of version 1, in which tickets are   *)
(* off:                                                                      *)
(*                                                                           *)
(*  - if conn is NULL, the error S2N_ERR_NULL is reported and the result is  *)
(*    -1;                                                                    *)
(*  - if the protocol version of the connection (the byte                    *)
(*    s2n_connection__actual_protocol_version) is at most 33 (TLS 1.2, as    *)
(*    unsigned), the error S2N_ERR_SAFETY is reported and the result is -1;  *)
(*  - if the 32-bit mode of the connection is not 0 (it is not a server)     *)
(*    the result is 0 and nothing else is done;                              *)
(*  - otherwise the first word of the configuration (the pointer at          *)
(*    s2n_connection__config, which the code does not test for NULL) is      *)
(*    read, and if its bit 0, the flag use_tickets (s2n_config__use_tickets, *)
(*    at offset 0 of the configuration), is clear, the result is 0 and       *)
(*    nothing else is done: no message is written or sent, the record layer, *)
(*    the output stuffer and the stuffer handshake.io are not touched.       *)
(*                                                                           *)
(* The statement has the hypothesis that tickets are off: ~bit 0 tk for the  *)
(* byte tk at s2n_config__use_tickets of the configuration (as the flag of   *)
(* the scope s2n_cfg_ok of the invariant states it), for a server connection *)
(* of a protocol version above 33; with that hypothesis the function         *)
(* returns before anything else is called. For a server with tickets on the  *)
(* function goes on (s2n_connection_is_client_auth_enabled, the checks of    *)
(* the keying material and of the number of tickets, the session state size, *)
(* and a loop of s2n_tls13_server_nst_write and s2n_post_handshake_write_    *)
(* records); that is not stated here. The loop reaches code with             *)
(* floating-point instructions (s2n_get_ticket_encrypt_decrypt_key, by       *)
(* s2n_compute_weight_of_encrypt_decrypt_keys), which are not executed on    *)
(* the paths of this statement: all instructions of the function itself are  *)
(* decoded by the model, and the paths stated execute only the first 13      *)
(* ones (and the error reports).                                             *)
(*                                                                           *)
(* The frame is conditional: the error reports write the thread-local block  *)
(* and the stack frame of 64 bytes of the function, the other paths only     *)
(* that frame. The configuration and the connection are apart from the       *)
(* frame (the code reads them after it has stored its registers).            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_server_nst_send"; "s2n_connection_size";
   "s2n_connection__mode"; "s2n_connection__actual_protocol_version";
   "s2n_connection__config"; "s2n_config__use_tickets"; "libs2n_data";
   "libs2n_data_size"; "S2N_ERR_NULL"; "S2N_ERR_SAFETY"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_SERVER_NST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn blocked ver mode cfg tk pc returnaddress stackpointer tga tlsb ea
   el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 64),64)) /\
     (~(conn = word 0) /\ 33 < val ver /\ mode = word 0
      ==> nonoverlapping (cfg,4) (word_sub stackpointer (word 64),64) /\
          ~bit 0 tk)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_server_nst_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = blocked /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    ver /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = cfg /\
                    read (memory :> bytes8(word_add cfg
                           (word s2n_config__use_tickets))) s = tk) /\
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
                else if val ver <= 33 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ val ver <= 33
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),
                                            64);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),
                                            64)]))`;;

let S2N_TLS13_SERVER_NST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_SERVER_NST_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
