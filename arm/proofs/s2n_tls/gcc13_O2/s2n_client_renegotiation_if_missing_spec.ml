(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_renegotiation_if_missing(conn) in the image: the if_missing    *)
(* callback of the renegotiation_info extension (RFC 5746) of a ClientHello, *)
(* called when the ClientHello has no such extension. If conn is NULL, the   *)
(* error S2N_ERR_NULL is reported (s2n_errno and the debug information are   *)
(* set and s2n_calculate_stacktrace is called) and the result is -1.         *)
(* Otherwise, if the handshake is not a renegotiation (s2n_handshake_is_     *)
(* renegotiation: the bit 3 of the byte rnb at                               *)
(* s2n_connection__handshake__renegotiation is clear), the flag              *)
(* secure_renegotiation of the connection (bit 3 of the 32-bit word w at     *)
(* its start) is cleared, and the result is 0. For a renegotiation the       *)
(* result is -1 with an error, outside the unit tests of s2n-tls             *)
(* (s2n_in_unit_test, the byte ut at data_s2n_in_unit_test_value, which is   *)
(* 0 in a library loaded by a program: its bit 0 is clear)                   *)
(* S2N_ERR_NOT_IN_UNIT_TEST, and in them S2N_ERR_MISSING_EXTENSION if the    *)
(* flag secure_renegotiation is set and S2N_ERR_NO_RENEGOTIATION if it is    *)
(* not. The function uses 32 bytes of stack for its frame, and writes no     *)
(* other memory than that, the first 4 bytes of the connection on success,   *)
(* and s2n-tls's thread-local variables on an error.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_renegotiation_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_in_unit_test_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_renegotiation_if_missing";
   "s2n_connection__secure_renegotiation";
   "s2n_connection__handshake__renegotiation"; "data_s2n_in_unit_test_value";
   "S2N_ERR_NULL"; "S2N_ERR_NOT_IN_UNIT_TEST"; "S2N_ERR_MISSING_EXTENSION";
   "S2N_ERR_NO_RENEGOTIATION"];;

let () = assert (layout "s2n_connection__secure_renegotiation" = 0 &&
                 layout "s2n_connection__secure_renegotiation_bit" = 3 &&
                 layout "s2n_connection__handshake__renegotiation_bit" = 3);;

let S2N_CLIENT_RENEGOTIATION_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
 = `!conn w rnb ut pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 32),32))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_in_unit_test_value),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,4))
           [word pc,libs2n_size; word_sub stackpointer (word 32),32] /\
          nonoverlapping
           (word_add conn (word s2n_connection__handshake__renegotiation),1)
           (word_sub stackpointer (word 32),32))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_renegotiation_if_missing) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes32 conn) s = w /\
                    read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__renegotiation))) s =
                    rnb) /\
               read (memory :> bytes8
                      (word(pc + data_s2n_in_unit_test_value))) s = ut /\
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
                else if ~bit s2n_connection__handshake__renegotiation_bit rnb
                then
                  read X0 s = word 0 /\
                  read (memory :> bytes32 conn) s =
                  word_and w (word 0xfffffff7)
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word (if ~bit 0 ut then S2N_ERR_NOT_IN_UNIT_TEST
                                 else if bit 3 w then S2N_ERR_MISSING_EXTENSION
                                 else S2N_ERR_NO_RENEGOTIATION)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/
               bit s2n_connection__handshake__renegotiation_bit rnb
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE [memory :> bytes(conn,4);
                            memory :> bytes(word_sub stackpointer (word 32),
                                            32)]))`;;

let S2N_CLIENT_RENEGOTIATION_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_RENEGOTIATION_IF_MISSING_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
