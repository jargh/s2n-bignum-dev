(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_get_actual_protocol_version(conn) in the image: the actual *)
(* protocol version of the struct s2n_connection at conn, the byte av at     *)
(* s2n_connection__actual_protocol_version (s2n-tls's numbering: 30 + m for  *)
(* the version 3.m, e.g. 33 for TLS 1.2 and 34 for TLS 1.3), zero-extended,  *)
(* if conn is not NULL. For a NULL conn the error S2N_ERR_NULL is reported   *)
(* (s2n_errno is set, the debug information is set and                       *)
(* s2n_calculate_stacktrace is called) and the result is -1. Only that path  *)
(* uses stack (16 bytes for its frame) and writes memory, so the frame of    *)
(* the statement is conditional.                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = ignore(layout "s2n_connection__actual_protocol_version");;

let S2N_CONNECTION_GET_ACTUAL_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn av pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_connection_get_actual_protocol_version) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    av) /\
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
                else read X0 s = word_zx av))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),
                                            16)]))`;;

let S2N_CONNECTION_GET_ACTUAL_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_GET_ACTUAL_PROTOCOL_VERSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
