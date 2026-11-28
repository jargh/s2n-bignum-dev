(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_conn_get_current_message_type(conn) in the image: the message type    *)
(* (CLIENT_HELLO 0, ..., APPLICATION_DATA 20) of the current message of the  *)
(* handshake of the struct s2n_connection at conn (which is not tested for   *)
(* NULL): the entry at the 32-bit message number mn at                       *)
(* s2n_connection__handshake__message_number in the row of the 32-bit        *)
(* handshake type htype at s2n_connection__handshake__handshake_type of the  *)
(* table of handshakes of its state machine, the 32-bit value sm at          *)
(* s2n_connection__handshake__state_machine: tls13_handshakes for the TLS    *)
(* 1.3 machine (sm = 2), whose rows are tls13_handshake_row_gcc13_O2 of      *)
(* tls13_tables.ml, and handshakes, the table of TLS 1.2, otherwise. Both    *)
(* tables, in the writable data of the library, have 256 rows of 32 entries  *)
(* of 4 bytes; the contents of the TLS 1.2 one are a ghost hs12 (a number,   *)
(* the 32768 bytes little-endian), whose entries are                         *)
(* s2n_conn_tls12_handshake_entry_gcc13_O2 below. The statement assumes the  *)
(* indices are in the table, htype < 256 and mn < 32. The result is the      *)
(* entry, zero-extended; the function uses no stack and writes no memory.    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__state_machine";
   "data_tls13_handshakes"; "data_handshakes"];;

let () =
  if layout "data_handshakes_size" <> 0x8000
  then failwith "s2n_conn_get_current_message_type: the size of handshakes";;

(* ------------------------------------------------------------------------- *)
(* The entry k of the row t of the TLS 1.2 table whose 32768 bytes are hs    *)
(* (as a number, little-endian), and the message type at the index k in the  *)
(* row t of the table of the state machine sm (2 for TLS 1.3).               *)
(* ------------------------------------------------------------------------- *)

let s2n_conn_tls12_handshake_entry_gcc13_O2 = new_definition
 `s2n_conn_tls12_handshake_entry_gcc13_O2 hs t k =
    (hs DIV 2 EXP (8 * (128 * t + 4 * k))) MOD 2 EXP 32`;;

let s2n_conn_message_type_gcc13_O2 = new_definition
 `s2n_conn_message_type_gcc13_O2 (sm:int32) hs t k =
    if sm = word 2 then EL k (tls13_handshake_row_gcc13_O2 t)
    else s2n_conn_tls12_handshake_entry_gcc13_O2 hs t k`;;

let S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sm htype mn hs12 pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     val htype < 256 /\ val mn < 32
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_conn_get_current_message_type) /\
               read X30 s = returnaddress /\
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
               hs12)
          (\s. read PC s = returnaddress /\
               read X0 s =
               word(s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                     (val mn)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONN_GET_CURRENT_MESSAGE_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
