(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_early_data_indiction_recv(conn, extension) in the image: the   *)
(* recv callback of the extension type for the early_data extension (RFC     *)
(* 8446, 4.2.10) of a ClientHello received by a server, for the struct       *)
(* s2n_connection at conn. It does not read the data of the extension (the   *)
(* struct s2n_stuffer at extension, which it ignores). The extension is only *)
(* allowed in the first message: if the number of the current message of the *)
(* handshake (the 32-bit mn at s2n_connection__handshake__message_number) is *)
(* not 0, the error S2N_ERR_UNSUPPORTED_EXTENSION is reported (s2n_errno and *)
(* the debug information are set and s2n_calculate_stacktrace is called) and *)
(* the result is -1. Otherwise the function calls                            *)
(* s2n_setup_middlebox_compat_for_early_data(conn) (see its statement: if    *)
(* the middlebox compatibility mode is enabled, en below, the 32-bit         *)
(* handshake type htype becomes htype OR 32 OR 128, or, if the state machine *)
(* sm is the TLS 1.2 one (1), it becomes htype OR 32 with the error          *)
(* S2N_ERR_SAFETY and the result -1, and otherwise sm becomes 2; if the mode *)
(* is not enabled nothing changes), and, if that succeeds, sets the state of *)
(* early data (the 32-bit field cur at s2n_connection__early_data_state) to  *)
(* S2N_EARLY_DATA_REQUESTED (1) with s2n_connection_set_early_data_state     *)
(* (see its statement: the change is allowed from the states 0 and 1 only;   *)
(* from the others the error S2N_ERR_INVALID_EARLY_DATA_STATE is reported,   *)
(* and the callee's statement leaves the value of the state to its frame).   *)
(* The result is 0 on success and -1 if either call fails (s2n_errno as the  *)
(* callee sets it), the changes of the first call being kept.                *)
(*                                                                           *)
(* The function writes the handshake type, the state machine and the early   *)
(* data state of the connection (and reads the fields that the callees read, *)
(* among them the flags of the configuration), so it is stated in the        *)
(* general form: the whole connection is apart from the frame and the        *)
(* thread-local variables, the final contents of the three fields are given  *)
(* in each case, and the frame has them on every path. The statement is for  *)
(* a conn that is not NULL (the function reads mn without testing it). It    *)
(* uses 32 bytes of stack for its frame, 80 more for the first callee and    *)
(* 16 for the second, and assumes that the stack does not contain the        *)
(* address 0 (the range word 0,1 among those disjoint from it).              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_setup_middlebox_compat_for_early_data_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_early_data_state_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_early_data_indiction_recv"; "s2n_connection_size";
   "s2n_config_size"; "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__early_data_state"; "s2n_connection__config";
   "s2n_connection__actual_protocol_version"; "s2n_connection__mode";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version"; "MIDDLEBOX_COMPAT";
   "EARLY_CLIENT_CCS"; "S2N_ERR_UNSUPPORTED_EXTENSION"; "S2N_ERR_SAFETY";
   "S2N_ERR_INVALID_EARLY_DATA_STATE"];;

let S2N_CLIENT_EARLY_DATA_INDICTION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn extension mn actual mode cv sv cflags config fflags htype sm cur pc
   returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 112),112))
         [word 0,1; word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
          conn,s2n_connection_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(config = word 0)
      ==> nonoverlapping (config,s2n_config_size)
                         (word_sub stackpointer (word 112),112))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_client_early_data_indiction_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = extension /\
               read (memory :> bytes32(word_add conn
                 (word s2n_connection__handshake__message_number))) s = mn /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__actual_protocol_version))) s =
               actual /\
               read (memory :> bytes32(word_add conn
                 (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__client_protocol_version))) s = cv /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__server_protocol_version))) s = sv /\
               read (memory :> bytes8 conn) s = cflags /\
               read (memory :> bytes64(word_add conn
                 (word s2n_connection__config))) s = config /\
               (~(config = word 0)
                ==> read (memory :> bytes8 config) s = fflags) /\
               read (memory :> bytes32(word_add conn
                 (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                 (word s2n_connection__handshake__state_machine))) s = sm /\
               read (memory :> bytes32(word_add conn
                 (word s2n_connection__early_data_state))) s = cur /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if ~(mn = word 0) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNSUPPORTED_EXTENSION /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__handshake__handshake_type))) s =
                  htype /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__handshake__state_machine))) s =
                  sm /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__early_data_state))) s = cur
                else if s2n_setup_middlebox_compat_enabled_gcc13_O2
                         actual mode cv sv cflags config fflags /\
                        sm = word 1 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__handshake__handshake_type))) s =
                  word_or htype (word MIDDLEBOX_COMPAT) /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__handshake__state_machine))) s =
                  sm /\
                  read (memory :> bytes32(word_add conn
                    (word s2n_connection__early_data_state))) s = cur
                else
                  (if s2n_early_data_transition_gcc13_O2 cur (word 1) then
                     read X0 s = word 0 /\
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__early_data_state))) s = word 1
                   else
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                       (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_INVALID_EARLY_DATA_STATE) /\
                  (if s2n_setup_middlebox_compat_enabled_gcc13_O2
                        actual mode cv sv cflags config fflags then
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__handshake__handshake_type))) s =
                     word_or (word_or htype (word MIDDLEBOX_COMPAT))
                             (word EARLY_CLIENT_CCS) /\
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__handshake__state_machine))) s =
                     word 2
                   else
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__handshake__handshake_type))) s =
                     htype /\
                     read (memory :> bytes32(word_add conn
                       (word s2n_connection__handshake__state_machine))) s =
                     sm)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add conn
                        (word s2n_connection__handshake__handshake_type),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__handshake__state_machine),4);
                      memory :> bytes(word_add conn
                        (word s2n_connection__early_data_state),4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 112),
                                      112)])`;;

let S2N_CLIENT_EARLY_DATA_INDICTION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_EARLY_DATA_INDICTION_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
