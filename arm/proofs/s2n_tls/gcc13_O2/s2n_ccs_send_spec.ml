(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_ccs_send(conn) in the image: the payload of a change_cipher_spec      *)
(* record of the struct s2n_connection at conn (the TLS 1.3 state machine of *)
(* tls13_tables.ml has it as the handler of the server for                   *)
(* SERVER_CHANGE_CIPHER_SPEC and of the client for                           *)
(* CLIENT_CHANGE_CIPHER_SPEC, records of type TLS_CHANGE_CIPHER_SPEC). It    *)
(* calls s2n_stuffer_write_uint8(&conn->handshake.io, 1) and returns 0 if    *)
(* that returns 0 and -1 otherwise (the sign of its result). So, with the    *)
(* fields of the stuffer handshake.io (at s2n_connection__handshake__io) as  *)
(* in s2n_stuffer_write_uint8_spec.ml: if a byte fits after the write cursor *)
(* wc, the bytes at wc are the payload s2n_ccs_tls_change_cipher_spec below, *)
(* the single byte 1 of RFC 8446, 5 and D.4 (to move to                      *)
(* common/tls13_server.ml), the write cursor advances by 1, the high water   *)
(* mark becomes the larger of itself and the new write cursor, and the       *)
(* result is 0. Otherwise the error S2N_ERR_STUFFER_IS_FULL is reported and  *)
(* the result is -1.                                                         *)
(*                                                                           *)
(* The function does not test conn for NULL; the statement assumes that the  *)
(* connection does not wrap around the end of the address space (so that the *)
(* stuffer is not NULL), the invariants of a valid stuffer that              *)
(* s2n_stuffer_write_uint8 needs, with data that are not NULL unless the     *)
(* blob is empty, and that the stuffer is not growable if the byte does not  *)
(* fit (s2n_stuffer_resize is not described). It uses 16 bytes of stack for  *)
(* its frame and 160 more for its callees.                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_ccs_send"; "s2n_connection_size"; "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__io__high_water_mark";
   "s2n_connection__handshake__io__growable"; "S2N_ERR_STUFFER_IS_FULL"];;

(* ------------------------------------------------------------------------- *)
(* The payload of a change_cipher_spec record (RFC 8446, 5: "consisting of   *)
(* the single byte value 0x01"; D.4), to move to common/tls13_server.ml,     *)
(* whose record events SendChangeCipherSpec and RecvChangeCipherSpec stand   *)
(* for such records.                                                         *)
(* ------------------------------------------------------------------------- *)

let s2n_ccs_tls_change_cipher_spec = new_definition
 `s2n_ccs_tls_change_cipher_spec:byte list = [word 1]`;;

let S2N_CCS_TLS_CHANGE_CIPHER_SPEC_BYTE = prove
 (`!b:byte. [b] = s2n_ccs_tls_change_cipher_spec <=> b = word 1`,
  REWRITE_TAC[s2n_ccs_tls_change_cipher_spec; CONS_11]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CCS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn bdata bsize wc hwm fl pc returnaddress stackpointer tga mmf tlsb
   ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 176),176))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     val wc <= val bsize /\ (bdata = word 0 ==> val bsize = 0) /\
     (val bsize < val wc + 1 ==> ~bit 1 fl) /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size;
       ea,el; bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word_sub stackpointer (word 176),176; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_ccs_send) /\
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
                      (word s2n_connection__handshake__io__write_cursor))) s =
               wc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__high_water_mark)))
                    s = hwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__growable))) s =
               fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val bsize < val wc + 1 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__io__write_cursor)))
                       s = word_add wc (word 1) /\
                  read (memory :> bytes32(word_add conn (word
                         s2n_connection__handshake__io__high_water_mark)))
                       s = word(MAX (val hwm) (val wc + 1)) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                         LENGTH s2n_ccs_tls_change_cipher_spec)) s =
                  s2n_ccs_tls_change_cipher_spec))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 176),176)] ,,
           (if val bsize < val wc + 1
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),1);
                            memory :> bytes(word_add conn (word
                              s2n_connection__handshake__io__write_cursor),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CCS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CCS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
