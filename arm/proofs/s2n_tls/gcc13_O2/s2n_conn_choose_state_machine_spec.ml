(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_conn_choose_state_machine(conn, v) in the image: chooses the state    *)
(* machine of the handshake of the struct s2n_connection at conn for the     *)
(* protocol version v (a byte, s2n-tls's numbering: 34 for TLS 1.3,          *)
(* S2N_TLS13): the 32-bit value sm at                                        *)
(* s2n_connection__handshake__state_machine becomes 2 (the TLS 1.3 machine)  *)
(* for v = 34 and 1 (the TLS 1.2 machine) for any other nonzero v, and the   *)
(* result is 0, unless the other one of the two has already been chosen      *)
(* (sm is 1 for v = 34, or 2 for another v). The errors (s2n_errno and the   *)
(* debug information are set, s2n_calculate_stacktrace is called and the     *)
(* result is -1) are S2N_ERR_NULL for a NULL conn and S2N_ERR_SAFETY for v = *)
(* 0 or that change of the state machine; only they write s2n-tls's          *)
(* thread-local variables, and only success writes the connection, so the    *)
(* frame of the statement is conditional. The function uses 16 bytes of      *)
(* stack for its frame.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake__state_machine"; "S2N_TLS13"];;

let S2N_CONN_CHOOSE_STATE_MACHINE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn v sm pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_conn_choose_state_machine) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read (W1 :> bottom_16 :> bottom_8) s = v /\
               (~(conn = word 0)
                ==> read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__state_machine)))
                         s = sm) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if v = word 0 \/
                        sm = (if v = word S2N_TLS13 then word 1 else word 2)
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__state_machine))) s =
                  (if v = word S2N_TLS13 then word 2 else word 1)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if conn = word 0 \/ v = word 0 \/
               sm = (if v = word S2N_TLS13 then word 1 else word 2)
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add conn
                             (word s2n_connection__handshake__state_machine),
                             4)]))`;;

let S2N_CONN_CHOOSE_STATE_MACHINE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONN_CHOOSE_STATE_MACHINE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
