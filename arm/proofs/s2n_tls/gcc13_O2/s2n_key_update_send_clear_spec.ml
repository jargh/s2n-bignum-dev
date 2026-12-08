(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_key_update_send(conn, blocked) in the image, on the path where no key *)
(* update is due: the struct s2n_connection at conn is a server connection   *)
(* (the 32-bit mode is 0) of protocol version 34 (TLS 1.3), the pointer      *)
(* secure (cpar) of its crypto parameters is not NULL and the flag           *)
(* key_update_pending (a struct s2n_atomic_flag, 32 bits, at                 *)
(* s2n_connection__key_update_pending) is clear, and the sequence number of  *)
(* the server's writing side (the 8 bytes l at s2n_crypto_parameters__       *)
(* server_sequence_number of cpar, in network byte order, whose value is     *)
(* tls_num l) is below the encryption limit lim of the record algorithm ra   *)
(* (the pointer at s2n_cipher_suite__record_alg) of the cipher suite cs (the *)
(* pointer at offset 0 of cpar), a field of 64 bits at                       *)
(* s2n_record_algorithm__encryption_limit. In that case the function         *)
(* builds the blob over the sequence number with                             *)
(* s2n_connection_get_sequence_number, calls s2n_check_record_limit (which   *)
(* leaves the flag as it is, the limit not being reached), tests the flag    *)
(* with s2n_atomic_flag_test and returns 0 (the result of the first call)    *)
(* without anything else: no record is written or sent, the keys and the     *)
(* sequence number are not touched. The other paths of the function (the     *)
(* error reports, the limit reached or the flag set, which send a KeyUpdate  *)
(* message, see s2n_key_update_send_spec.ml) are not covered, and with them  *)
(* the contracts that the committed statement takes for the callees of those *)
(* paths (the update of the traffic keys, the record writer, the send        *)
(* callback). The function changes the registers that the ABI allows and     *)
(* X18, its stack window of 192 bytes (its frame of 128 bytes with the blob  *)
(* over the sequence number, and below it the windows of the callees, at     *)
(* most 64 bytes), the thread-local block (which the callee statements put   *)
(* in their frames), and the 32-bit word of the flag, which                  *)
(* s2n_check_record_limit may write (it keeps its value here: the            *)
(* postcondition says so).                                                   *)
(*                                                                           *)
(* The statement assumes that the regions that the function reads (the       *)
(* connection and its crypto parameters, whose bytes it reads after it has   *)
(* written its frame, the cipher suite and the record algorithm, which are   *)
(* static objects in the data of the image) are apart from the stack window  *)
(* and from the thread-local block, that the window and the block are apart  *)
(* from the image, its data and the environment (ea,el), that the stack      *)
(* window and the crypto parameters do not contain the address 0 (so that    *)
(* the blob over the sequence number, in the frame, and its data pointer are *)
(* not NULL), and that the stack pointer is aligned.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_sequence_number_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_check_record_limit_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_test_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_key_update_send"; "s2n_connection_get_sequence_number";
   "s2n_check_record_limit"; "s2n_atomic_flag_test"; "s2n_connection_size";
   "s2n_connection__secure"; "s2n_connection__mode";
   "s2n_connection__key_update_pending";
   "s2n_connection__actual_protocol_version";
   "s2n_cipher_suite__record_alg"; "s2n_cipher_suite_size";
   "s2n_record_algorithm__encryption_limit"; "s2n_record_algorithm_size";
   "s2n_crypto_parameters__server_sequence_number";
   "s2n_crypto_parameters_size"; "libs2n_data"; "libs2n_data_size"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_KEY_UPDATE_SEND_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn cpar cs ra lim l pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 192),192))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; conn,s2n_connection_size;
          cpar,s2n_crypto_parameters_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; conn,s2n_connection_size; cpar,s2n_crypto_parameters_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size] /\
     nonoverlapping (cpar,s2n_crypto_parameters_size) (word 0,1) /\
     contained (cs,s2n_cipher_suite_size)
               (word(pc + libs2n_data),libs2n_data_size) /\
     contained (ra,s2n_record_algorithm_size)
               (word(pc + libs2n_data),libs2n_data_size) /\
     ~(conn = word 0) /\ ~(cpar = word 0) /\ ~(cs = word 0) /\
     ~(ra = word 0) /\ tls_num l < val lim
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_key_update_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               word 34 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = cpar /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__key_update_pending))) s =
               word 0 /\
               read (memory :> bytes64 cpar) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64(word_add ra
                      (word s2n_record_algorithm__encryption_limit))) s =
               lim /\
               read (memory :> bytelist(word_add cpar
                      (word s2n_crypto_parameters__server_sequence_number),
                      8)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__key_update_pending))) s =
               word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 192),192);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__key_update_pending),4)])`;;

let S2N_KEY_UPDATE_SEND_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_KEY_UPDATE_SEND_CLEAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
