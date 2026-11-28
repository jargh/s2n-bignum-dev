(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_basic_ccs_recv(conn) in the image: the receipt of the payload of a    *)
(* change_cipher_spec record by the struct s2n_connection at conn (the TLS   *)
(* 1.3 state machine of tls13_tables.ml has it as the handler of the client  *)
(* for SERVER_CHANGE_CIPHER_SPEC and of the server for                       *)
(* CLIENT_CHANGE_CIPHER_SPEC; s2n_handshake_read_io, which calls it, has     *)
(* copied the record, which must have exactly one byte, into the stuffer     *)
(* handshake.io). It reads a byte b with                                     *)
(* s2n_stuffer_read_uint8(&conn->handshake.io, u), for a byte u of its       *)
(* frame, and accepts the payload if b is 1: so, with the fields of          *)
(* handshake.io (at s2n_connection__handshake__io) as in                     *)
(* s2n_stuffer_read_uint8_spec.ml and b the byte at the read cursor rc: if   *)
(* no byte is left (rc is the write cursor), the error                       *)
(* S2N_ERR_STUFFER_OUT_OF_DATA is reported and the result is -1; otherwise   *)
(* the read cursor advances by 1, and the result is 0 if [b] is the payload  *)
(* s2n_ccs_tls_change_cipher_spec of s2n_ccs_send_spec.ml (b = 1, RFC 8446,  *)
(* 5), and otherwise the error S2N_ERR_BAD_MESSAGE is reported and the       *)
(* result is -1 (RFC 8446, 5 asks for an unexpected_message alert for any    *)
(* other change_cipher_spec value).                                          *)
(*                                                                           *)
(* The function does not test conn for NULL; the statement assumes that the  *)
(* connection does not wrap around the end of the address space (so that the *)
(* stuffer is not NULL) and the invariants of a valid stuffer that           *)
(* s2n_stuffer_read_uint8 needs, with data that are not NULL unless the blob *)
(* is empty. It uses 32 bytes of stack for its frame and 80 more for its     *)
(* callees.                                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ccs_send_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_basic_ccs_recv"; "s2n_connection_size";
   "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor";
   "S2N_ERR_STUFFER_OUT_OF_DATA"; "S2N_ERR_BAD_MESSAGE"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_BASIC_CCS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn bdata bsize rc wc b pc returnaddress stackpointer tga mmf tlsb
   ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 112),112))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val rc <= val wc /\ val wc <= val bsize /\
     (bdata = word 0 ==> val bsize = 0) /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 112),112; tlsb,libs2n_tls_size;
       ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word_sub stackpointer (word 112),112; tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_basic_ccs_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               rc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               wc /\
               read (memory :> bytes8(word_add bdata (word(val rc)))) s = b /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val wc < val rc + 1 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__io__read_cursor)))
                       s = word_add rc (word 1) /\
                  (if [b] = s2n_ccs_tls_change_cipher_spec then
                     read X0 s = word 0
                   else
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_BAD_MESSAGE)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 112),112);
                      memory :> bytes(word_add conn
                        (word s2n_connection__handshake__io__read_cursor),4);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_BASIC_CCS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_BASIC_CCS_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
