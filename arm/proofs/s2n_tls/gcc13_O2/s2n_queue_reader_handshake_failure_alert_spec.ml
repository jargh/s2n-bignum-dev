(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_queue_reader_handshake_failure_alert(conn) in the image: queues the   *)
(* alert handshake_failure (S2N_TLS_ALERT_HANDSHAKE_FAILURE, 40, RFC 8446,   *)
(* 6.2) for the struct s2n_connection at conn if no other alert is queued:   *)
(* if conn is not NULL, the byte at s2n_connection__reader_alert_out becomes *)
(* 40 if it is 0 and is left alone otherwise, and the result is 0; for a     *)
(* NULL conn the error is reported (s2n_errno becomes S2N_ERR_NULL, the      *)
(* debug information is set and s2n_calculate_stacktrace is called) and the  *)
(* result is -1. It uses 16 bytes of stack for its frame, on the path for a  *)
(* NULL conn only, and changes no other memory than the alert on the path    *)
(* for a connection. The code is that of                                     *)
(* s2n_queue_reader_unsupported_protocol_version_alert with another alert.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_queue_reader_handshake_failure_alert";
   "s2n_connection__reader_alert_out"; "S2N_TLS_ALERT_HANDSHAKE_FAILURE";
   "S2N_ERR_NULL"];;

let S2N_QUEUE_READER_HANDSHAKE_FAILURE_ALERT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn alert pc returnaddress stackpointer tga tlsb ea el ev.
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
      ==> nonoverlapping
           (word_add conn (word s2n_connection__reader_alert_out),1)
           (word pc,libs2n_size))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_queue_reader_handshake_failure_alert) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__reader_alert_out))) s = alert /\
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
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__reader_alert_out))) s =
                  (if alert = word 0
                   then word S2N_TLS_ALERT_HANDSHAKE_FAILURE else alert)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 16),
                                            16)]
            else MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__reader_alert_out),1)]))`;;

let S2N_QUEUE_READER_HANDSHAKE_FAILURE_ALERT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_QUEUE_READER_HANDSHAKE_FAILURE_ALERT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
