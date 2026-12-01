(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_is_early_data_io(conn) in the image, a C bool: whether the records    *)
(* that the struct s2n_connection at conn reads or writes now are early data *)
(* (0-RTT, RFC 8446, 4.2.10). It is false if the current message of the      *)
(* handshake, the result of s2n_conn_get_current_message_type(conn) (see its *)
(* statement for the fields and the tables it reads), is APPLICATION_DATA    *)
(* (20), i.e. the handshake is over. Otherwise it is true if the flag        *)
(* early_data_expected of the connection (bit 9 of the 32-bit word fl at     *)
(* conn) is set, if the connection is a client (the 32-bit mode at           *)
(* s2n_connection__mode is S2N_CLIENT, 1) whose state of early data (the     *)
(* 32-bit eds at s2n_connection__early_data_state; the states are those of   *)
(* s2n_connection_set_early_data_state_spec.ml) is S2N_EARLY_DATA_REQUESTED  *)
(* (1), or if that state is S2N_EARLY_DATA_ACCEPTED (3) or                   *)
(* S2N_END_OF_EARLY_DATA (5) (the last two by a subtraction of 3 and a test  *)
(* of all bits but bit 1); s2n_early_data_io_gcc13_O2 below. The result is 1 *)
(* or 0 in x0. The function does not test conn for NULL; the statement       *)
(* assumes the bounds of the indices of the table of handshakes (as the      *)
(* statement of s2n_conn_get_current_message_type). It uses 32 bytes of      *)
(* stack for its frame and writes no other memory.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_get_current_message_type_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_is_early_data_io"; "s2n_connection__mode";
   "s2n_connection__early_data_state";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number"; "s2n_connection_size";
   "data_tls13_handshakes"; "data_handshakes"; "libs2n_data";
   "libs2n_data_size"; "S2N_CLIENT"; "APPLICATION_DATA"];;

let () =
  if 8 * layout "s2n_connection__early_data_expected" +
     layout "s2n_connection__early_data_expected_bit" <> 9
  then failwith "s2n_is_early_data_io: the bit of the flag";;

(* ------------------------------------------------------------------------- *)
(* The condition, for the message type mt, the flags fl, the mode and the    *)
(* state of early data eds.                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_early_data_io_gcc13_O2 = new_definition
 `s2n_early_data_io_gcc13_O2 (mt:num) (fl:int32) (mode:int32) (eds:int32) <=>
    ~(mt = APPLICATION_DATA) /\
    (bit 9 fl \/ mode = word S2N_CLIENT /\ eds = word 1 \/
     eds = word 3 \/ eds = word 5)`;;

let S2N_IS_EARLY_DATA_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn fl mode eds sm htype mn hs12 pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ val htype < 256 /\ val mn < 32 /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_is_early_data_io) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes32 conn) s = fl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__early_data_state))) s = eds /\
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
               (if s2n_early_data_io_gcc13_O2
                    (s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                      (val mn)) fl mode eds
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)])`;;

let S2N_IS_EARLY_DATA_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_IS_EARLY_DATA_IO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
