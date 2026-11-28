(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_is_complete(conn) in the image: whether the handshake of    *)
(* the struct s2n_connection at conn is complete. The result is 0 if conn is *)
(* NULL. Otherwise the code computes the message type of the current         *)
(* message as s2n_conn_get_current_message_type does (inlined, see its       *)
(* spec): the entry at the 32-bit message number mn in the row of the 32-bit *)
(* handshake type htype of the table of handshakes of the state machine sm   *)
(* (tls13_handshakes for the TLS 1.3 machine, sm = 2, and the TLS 1.2 table  *)
(* handshakes, with the contents hs12, otherwise). It then reads the writer  *)
(* of that message type (the byte 2 of its entry of 24 bytes) in the table   *)
(* of message types of the same machine: tls13_state_machine                 *)
(* (tls13_tables.ml) for sm = 2, and otherwise state_machine, the TLS 1.2    *)
(* one, whose 504 bytes are a ghost sm12. The result is 1 if the writer is   *)
(* 'B' (66), and otherwise the flag deserialized_conn of the connection      *)
(* (bit 4 of its byte 2, i.e. bit 20 of the 32-bit word fl at conn).         *)
(*                                                                           *)
(* In tls13_state_machine the writer is 'B' exactly for APPLICATION_DATA, so *)
(* the first condition, s2n_handshake_is_complete_gcc13_O2 below, is that    *)
(* the current message is APPLICATION_DATA for TLS 1.3, and that the writer  *)
(* of its type in sm12 is 66 for TLS 1.2. The statement assumes, for a       *)
(* connection that is not NULL, that the indices are in the table            *)
(* (htype < 256 and mn < 32, mn being read as a signed number) and, for the  *)
(* TLS 1.2 machine, that the entry is a message type (at most                *)
(* APPLICATION_DATA, 20), so that the byte read is in state_machine. The     *)
(* function uses no stack and writes no memory.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_get_current_message_type_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__state_machine"; "APPLICATION_DATA";
   "data_tls13_handshakes"; "data_tls13_state_machine"; "data_handshakes";
   "data_state_machine"];;

let () =
  if layout "data_state_machine_size" <> 0x1f8 ||
     8 * layout "s2n_connection__deserialized_conn" +
     layout "s2n_connection__deserialized_conn_bit" <> 20
  then failwith "s2n_handshake_is_complete: state_machine or the flag";;

(* ------------------------------------------------------------------------- *)
(* The writer of the message type i in the TLS 1.2 table of message types    *)
(* whose 504 bytes are sm12 (as a number, little-endian), and the condition  *)
(* for the current message at the index k in the row t of the table of the   *)
(* state machine sm (2 for TLS 1.3) without the flag: APPLICATION_DATA for   *)
(* TLS 1.3, the writer 'B' (66) for TLS 1.2.                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_handshake_is_complete_tls12_writer_gcc13_O2 = new_definition
 `s2n_handshake_is_complete_tls12_writer_gcc13_O2 sm12 i =
    (sm12 DIV 2 EXP (8 * (24 * i + 2))) MOD 2 EXP 8`;;

let s2n_handshake_is_complete_gcc13_O2 = new_definition
 `s2n_handshake_is_complete_gcc13_O2 (sm:int32) hs12 sm12 t k <=>
    if sm = word 2
    then EL k (tls13_handshake_row_gcc13_O2 t) = APPLICATION_DATA
    else s2n_handshake_is_complete_tls12_writer_gcc13_O2 sm12
           (s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 t k) = 66`;;

let S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn fl sm htype mn hs12 sm12 pc returnaddress.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     (~(conn = word 0)
      ==> val htype < 256 /\ val mn < 32 /\
          (~(sm = word 2)
           ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
                 (val mn) <= APPLICATION_DATA))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_is_complete) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\
               read (memory :> bytes32 conn) s = fl /\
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
               read (memory :> bytes(word(pc + data_tls13_state_machine),504))
                    s =
               num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes(word(pc + data_state_machine),504)) s =
               sm12)
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(conn = word 0) /\
                   (s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12
                     (val htype) (val mn) \/
                    bit 20 fl)
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI)`;;

let S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_IS_COMPLETE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
