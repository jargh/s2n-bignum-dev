(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_post_handshake_write_records(conn, blocked) in the image, on the path *)
(* where the stuffer handshake.io of the struct s2n_connection at conn       *)
(* (conn is not NULL, and neither is the stuffer, the address of which is    *)
(* conn + s2n_connection__handshake__io) has no unread byte (its write       *)
(* cursor is its read cursor, both irc) and its high water mark is 0 (there  *)
(* is nothing in the buffer to wipe: this is the state of the stuffer after  *)
(* s2n_stuffer_wipe, and that of the end of a handshake). The function       *)
(* compares the cursors and, as they are equal, does not call s2n_flush;     *)
(* s2n_handshake_message_send, which it calls next, finds an empty message   *)
(* and returns 0 having written only its stack frame (96 bytes); then        *)
(* s2n_stuffer_wipe(&handshake.io), after s2n_blob_validate of the stuffer   *)
(* (not NULL: it returns 0 without any effect), has no bytes to overwrite    *)
(* (the high water mark is 0, so that it does not call memset or look at the *)
(* data pointer) and makes the cursors and the mark 0 and clears the         *)
(* tainted flag (bit 2 of the flags byte fl); the result is 0. The code of   *)
(* the three callees is stepped through, so that nothing is assumed of       *)
(* them: no contract of the record writer, of the send callback or of the    *)
(* allocator, which the statement of the whole function                      *)
(* (s2n_post_handshake_write_records_spec.ml) needs for the paths that send  *)
(* the message, is a hypothesis here, and nothing of the memory but the 13   *)
(* bytes of the stuffer from its read cursor to its flags is changed (the    *)
(* thread-local block, the output stuffer, the record layer and AWS-LC's     *)
(* region are not touched). The function uses 48 bytes of stack for its      *)
(* frame, and below it 96 for that of s2n_handshake_message_send (the        *)
(* 32 bytes of s2n_stuffer_wipe are inside them): the window of the          *)
(* statement has 144 bytes. The statement assumes that the connection is     *)
(* apart from the stack window, the image and the address 0, and that the    *)
(* stack pointer is aligned.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_post_handshake_write_records"; "s2n_handshake_message_send";
   "s2n_stuffer_wipe"; "s2n_blob_validate"; "s2n_connection_size";
   "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__io__high_water_mark";
   "s2n_connection__handshake__io__alloced"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_POST_HANDSHAKE_WRITE_RECORDS_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn irc fl pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word 144),144))
         [word pc,libs2n_size; conn,s2n_connection_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word 0,1; word pc,libs2n_size] /\
     ~(conn = word 0)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_post_handshake_write_records) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               irc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               irc /\
               read (memory :> bytes32(word_add conn
                 (word s2n_connection__handshake__io__high_water_mark))) s =
               word 0 /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__alloced))) s = fl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn
                 (word s2n_connection__handshake__io__high_water_mark))) s =
               word 0 /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__alloced))) s =
               word_and fl (word 0xfb))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),144);
                      memory :> bytes(word_add conn
                        (word s2n_connection__handshake__io__read_cursor),
                        13)])`;;

let S2N_POST_HANDSHAKE_WRITE_RECORDS_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_POST_HANDSHAKE_WRITE_RECORDS_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
