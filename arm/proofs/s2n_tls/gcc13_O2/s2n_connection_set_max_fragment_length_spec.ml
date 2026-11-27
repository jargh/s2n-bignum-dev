(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_set_max_fragment_length(conn, len) in the image, for the   *)
(* struct s2n_connection at conn and a 16-bit length len: if conn is NULL,   *)
(* the error S2N_ERR_NULL is reported. Otherwise, with code the byte at      *)
(* s2n_connection__negotiated_mfl_code (the max_fragment_length code of RFC  *)
(* 6066, 4, that the server accepted, or 0 for none), the error              *)
(* S2N_ERR_SAFETY is reported for a code above 4; otherwise the 16-bit field *)
(* s2n_connection__max_outgoing_fragment_length becomes len for the code 0,  *)
(* and the smaller of len and the length of the code otherwise, from the     *)
(* table mfl_code_to_length of the writable data of the library (the lengths *)
(* 8087, 2^9, 2^10, 2^11 and 2^12 for the codes 0 to 4, which the            *)
(* precondition states, with the GOT slot got_mfl_code_to_length that the    *)
(* loader sets to the table's address). The result is 0, or -1 on errors.    *)
(*                                                                           *)
(* The statement covers only connections whose output buffer is not          *)
(* allocated (the data pointer of the blob of the stuffer at                 *)
(* s2n_connection__out is NULL), for which nothing else is done; otherwise   *)
(* the code computes the size of a record with s2n_record_max_write_size and *)
(* may grow the buffer with s2n_realloc, which this statement does not       *)
(* describe. The function uses 48 bytes of stack for its frame on these      *)
(* paths.                                                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = ignore(layout "s2n_connection__negotiated_mfl_code");;
let () = ignore(layout "s2n_connection__max_outgoing_fragment_length");;
let () = ignore(layout "s2n_connection__out__blob__data");;
let () = ignore(layout "got_mfl_code_to_length");;
let () = ignore(layout "data_mfl_code_to_length");;

(* ------------------------------------------------------------------------- *)
(* The lengths of the table mfl_code_to_length, for the codes 0 to 4 (the    *)
(* values that the library's data give them).                                *)
(* ------------------------------------------------------------------------- *)

let s2n_mfl_code_to_length_gcc13_O2 = new_definition
 `s2n_mfl_code_to_length_gcc13_O2 = [8087; 512; 1024; 2048; 4096]`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_SET_MAX_FRAGMENT_LENGTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn len code pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + got_mfl_code_to_length),8;
          word(pc + data_mfl_code_to_length),10;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (word_add conn
                (word s2n_connection__max_outgoing_fragment_length),2))
           [word pc,libs2n_size; word_sub stackpointer (word 48),48] /\
          ALL (nonoverlapping (word_add conn
                (word s2n_connection__negotiated_mfl_code),1))
           [word_sub stackpointer (word 48),48] /\
          ALL (nonoverlapping (word_add conn
                (word s2n_connection__out__blob__data),8))
           [word_sub stackpointer (word 48),48])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_set_max_fragment_length) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read (W1 :> bottom_16) s = len /\
               (~(conn = word 0)
                ==> read (memory :> bytes8(word_add conn
                      (word s2n_connection__negotiated_mfl_code))) s = code /\
                    read (memory :> bytes64(word_add conn
                      (word s2n_connection__out__blob__data))) s = word 0) /\
               read (memory :> bytes64(word(pc + got_mfl_code_to_length))) s =
               word(pc + data_mfl_code_to_length) /\
               (!i. i < 5
                    ==> read (memory :> bytes16
                              (word(pc + data_mfl_code_to_length + 2 * i))) s =
                        word(EL i s2n_mfl_code_to_length_gcc13_O2)) /\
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
                else if 4 < val code then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes16(word_add conn
                         (word s2n_connection__max_outgoing_fragment_length)))
                       s =
                  (if code = word 0 then len
                   else word(MIN (EL (val code)
                                     s2n_mfl_code_to_length_gcc13_O2)
                                 (val len)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),48)] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_add conn
                     (word s2n_connection__max_outgoing_fragment_length),2);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CONNECTION_SET_MAX_FRAGMENT_LENGTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONNECTION_SET_MAX_FRAGMENT_LENGTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
