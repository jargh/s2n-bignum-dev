(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_early_data_is_trial_decryption_allowed(conn, u) in the image, a C     *)
(* bool: whether a record of the content type u (a byte) that cannot be      *)
(* decrypted may be skipped as early data that the server rejected (RFC      *)
(* 8446, 4.2.10: a server that rejects early data skips the records that     *)
(* fail to decrypt with the handshake traffic keys). It is true exactly if   *)
(* conn is not NULL, the 32-bit state of early data eds at                   *)
(* s2n_connection__early_data_state is S2N_EARLY_DATA_REJECTED (4), u is     *)
(* TLS_APPLICATION_DATA (23), the 32-bit mode at s2n_connection__mode is     *)
(* S2N_SERVER (0), and the current message of the handshake, the result of   *)
(* s2n_conn_get_current_message_type(conn) (see its statement for the        *)
(* fields and the tables it reads), is not APPLICATION_DATA (20), i.e. the   *)
(* handshake is not over. The fields are read only as far as the tests need  *)
(* them, and the statement assumes the bounds of the indices of the table    *)
(* only when the message type is looked up. The function uses 16 bytes of    *)
(* stack, for the frame of the call, and writes no other memory.             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_get_current_message_type_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_early_data_is_trial_decryption_allowed";
   "s2n_connection__early_data_state"; "s2n_connection__mode";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number"; "s2n_connection_size";
   "data_tls13_handshakes"; "data_handshakes"; "libs2n_data";
   "libs2n_data_size"; "TLS_APPLICATION_DATA"; "S2N_SERVER";
   "APPLICATION_DATA"];;

let S2N_EARLY_DATA_IS_TRIAL_DECRYPTION_ALLOWED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn u eds mode sm htype mn hs12 pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 16),16) /\
          (eds = word 4 /\ u = word TLS_APPLICATION_DATA /\
           mode = word S2N_SERVER
           ==> val htype < 256 /\ val mn < 32))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_early_data_is_trial_decryption_allowed) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s = u /\
               (~(conn = word 0)
                ==> read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s =
                    eds /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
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
               hs12)
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ~(conn = word 0) /\ eds = word 4 /\
                   u = word TLS_APPLICATION_DATA /\ mode = word S2N_SERVER /\
                   ~(s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                      (val mn) = APPLICATION_DATA)
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let S2N_EARLY_DATA_IS_TRIAL_DECRYPTION_ALLOWED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EARLY_DATA_IS_TRIAL_DECRYPTION_ALLOWED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
