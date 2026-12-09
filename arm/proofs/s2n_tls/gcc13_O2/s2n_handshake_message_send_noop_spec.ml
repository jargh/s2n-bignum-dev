(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_message_send(conn, ct, blocked) in the image for a          *)
(* connection whose stuffer handshake.io has nothing left to send: its read  *)
(* cursor rc (the 32-bit word at the offset 1896 of the connection) is its   *)
(* write cursor (the word at 1900). Read the header of                       *)
(* s2n_handshake_message_send_spec.ml for what the function does with a      *)
(* message to send. Here the function tests the connection for NULL, takes   *)
(* the difference of the cursors, finds it 0, restores the registers that it *)
(* saved (x19 to x22, x29 and x30) and returns 0 at once: the only memory it *)
(* writes is the 96 bytes below the stack pointer (the frame, of which the   *)
(* stores of the saved registers are a part).                                *)
(*                                                                           *)
(* The statement is the committed one of the path that the general          *)
(* statements (the three variants for out empty, out with a buffer and the   *)
(* change_cipher_spec record) report with the result 0 and the output        *)
(* unchanged, with the frame of that path only: the bytes of the connection  *)
(* and of the allocator are kept, which the drivers need after a send that   *)
(* has nothing to send (the general statements allow the conn pieces of the  *)
(* send path to change).                                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_handshake_message_send"; "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor"];;

let S2N_HANDSHAKE_MESSAGE_SEND_NOOP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn rc pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ ~(conn = word 0) /\
     nonoverlapping (word_sub stackpointer (word 96),96)
                    (word pc,libs2n_size) /\
     nonoverlapping (word_sub stackpointer (word 96),96)
                    (word_add conn
                      (word s2n_connection__handshake__io__read_cursor),8)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_message_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__io__read_cursor))) s =
               rc /\
               read (memory :> bytes32 (word_add conn
                 (word s2n_connection__handshake__io__write_cursor))) s =
               rc)
          (\s. read PC s = returnaddress /\ read X0 s = word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 96),96)])`;;

let () =
  if frees
   S2N_HANDSHAKE_MESSAGE_SEND_NOOP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
     <> []
  then failwith "S2N_HANDSHAKE_MESSAGE_SEND_NOOP_..._STMT: free variables";;

let S2N_HANDSHAKE_MESSAGE_SEND_NOOP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_MESSAGE_SEND_NOOP_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
