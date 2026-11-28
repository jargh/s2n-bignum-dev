(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_is_managed_corked(conn) in the image: whether the struct   *)
(* s2n_connection at conn both corks its output (corked_io) and manages its  *)
(* own sending IO (managed_send_io): with fl the 32-bit word at the start of *)
(* the structure, whose bit 0 is corked_io and bit 7 is managed_send_io      *)
(* (s2n_connection__corked_io_bit and s2n_connection__managed_send_io_bit,   *)
(* both in the byte 0), the result is 1 if both bits are set and 0           *)
(* otherwise (the code loads 64 bits and tests those two). For a NULL conn   *)
(* the error S2N_ERR_NULL is reported (s2n_errno and the debug information   *)
(* are set and s2n_calculate_stacktrace is called) and the result is -1.     *)
(* Only that path uses stack (16 bytes for its frame) and writes memory, so  *)
(* the frame of the statement is conditional.                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () =
  if layout "s2n_connection__corked_io" <> 0 ||
     layout "s2n_connection__corked_io_bit" <> 0 ||
     layout "s2n_connection__managed_send_io" <> 0 ||
     layout "s2n_connection__managed_send_io_bit" <> 7
  then failwith "s2n_connection_is_managed_corked: the bits of the flags";;

let S2N_CONNECTION_IS_MANAGED_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn fl pc returnaddress stackpointer tga tlsb ea el ev.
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
               read PC s = word(pc + s2n_connection_is_managed_corked) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0) ==> read (memory :> bytes32 conn) s = fl) /\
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
                  read X0 s = (if bit 0 fl /\ bit 7 fl then word 1
                               else word 0)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),
                                            16)]))`;;

let S2N_CONNECTION_IS_MANAGED_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_IS_MANAGED_CORKED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
