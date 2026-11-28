(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_set_closed(conn) in the image closes the struct            *)
(* s2n_connection at conn in both directions: if conn is not NULL, its       *)
(* atomic flags read_closed and write_closed (the 32-bit words at            *)
(* s2n_connection__read_closed and s2n_connection__write_closed) are set to  *)
(* 1 with s2n_atomic_flag_set and the result is 0; for a NULL conn the error *)
(* S2N_ERR_NULL is reported and the result is -1. It uses 32 bytes of stack  *)
(* for its frame; it writes no other memory than the two flags on the path  *)
(* for a connection, and no other memory than s2n-tls's thread-local        *)
(* variables for a NULL conn.                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_set_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_set_closed"; "s2n_connection__read_closed";
   "s2n_connection__write_closed"; "S2N_ERR_NULL"];;

let S2N_CONNECTION_SET_CLOSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping
                (word_add conn (word s2n_connection__read_closed),8))
           [word pc,libs2n_size; word_sub stackpointer (word 32),32])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_set_closed) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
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
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__read_closed))) s = word 1 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__write_closed))) s = word 1))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 32),32)] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__read_closed),8)]))`;;

let S2N_CONNECTION_SET_CLOSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_SET_CLOSED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
