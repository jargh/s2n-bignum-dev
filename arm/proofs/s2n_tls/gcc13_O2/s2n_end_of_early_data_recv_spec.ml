(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_end_of_early_data_recv(conn) in the image: the receipt of an          *)
(* EndOfEarlyData message (RFC 8446, 4.5) for the struct s2n_connection at   *)
(* conn. If QUIC is enabled for the connection (as                           *)
(* s2n_connection_is_quic_enabled_spec.ml says, from the flags cflags of the *)
(* connection and fflags of its configuration config), the message is        *)
(* refused with the error S2N_ERR_BAD_MESSAGE (QUIC does not use it).        *)
(* Otherwise the state of early data becomes 5, the end of early data, by    *)
(* s2n_connection_set_early_data_state (see its spec: S2N_ERR_NULL for a     *)
(* NULL conn, and the change must be allowed, which for 5 means that the     *)
(* current state cur is 5 or 3, otherwise S2N_ERR_INVALID_EARLY_DATA_STATE). *)
(* The result is 0, or -1 on errors.                                         *)
(*                                                                           *)
(* The relation with RFC 8446: the body of an EndOfEarlyData message is      *)
(* empty (tls_end_of_early_data of common/tls13.ml is the empty list), and   *)
(* the function reads no data of the message: it only makes the change of    *)
(* state. That the message is expected (the server accepted early data, the  *)
(* state 3) is what the transition from the state 3 checks. RFC 9001 (8.3)   *)
(* removes the message from TLS over QUIC, hence the error for QUIC.         *)
(*                                                                           *)
(* The function uses 32 bytes of stack for its frame and 16 more for         *)
(* s2n_connection_set_early_data_state.                                      *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_early_data_state_spec.ml";;

let () = ignore(layout "s2n_connection__early_data_state");;
let () = ignore(layout "s2n_connection__config");;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_END_OF_EARLY_DATA_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn cflags config fflags cur pc returnaddress stackpointer tga tlsb
   ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word_sub stackpointer (word 48),48;
            tlsb,libs2n_tls_size] /\
          (~(config = word 0)
           ==> ALL (nonoverlapping (config,s2n_config_size))
                [word_sub stackpointer (word 48),48; tlsb,libs2n_tls_size]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_end_of_early_data_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes8 conn) s = cflags /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    (~(config = word 0)
                     ==> read (memory :> bytes8 config) s = fflags) /\
                    read (memory :> bytes32
                           (word_add conn
                             (word s2n_connection__early_data_state))) s =
                    cur) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if ~(conn = word 0) /\
                   (bit 2 cflags \/ ~(config = word 0) /\ bit 1 fflags) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_early_data_transition_gcc13_O2 cur (word 5) then
                  read X0 s = word 0 /\
                  read (memory :> bytes32
                         (word_add conn
                           (word s2n_connection__early_data_state))) s =
                  word 5
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_EARLY_DATA_STATE))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),48)] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_add conn
                     (word s2n_connection__early_data_state),4);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_END_OF_EARLY_DATA_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_END_OF_EARLY_DATA_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
