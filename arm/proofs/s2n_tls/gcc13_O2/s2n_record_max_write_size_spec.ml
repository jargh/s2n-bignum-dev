(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_record_max_write_size(conn, mfl, out) in the image: the largest size  *)
(* of a record that the struct s2n_connection at conn writes for a fragment  *)
(* of at most mfl bytes (a 16-bit length): mfl plus the 5 bytes of the       *)
(* record header and the most that the protection of a record adds, 256      *)
(* bytes for TLS 1.3 (RFC 8446, 5.2) and 1024 otherwise, in 16-bit           *)
(* arithmetic (s2n_record_max_write_extra_gcc13_O2 below for the bytes       *)
(* added). It is TLS 1.3 if the handshake type has NEGOTIATED (bit 0 of      *)
(* htype, as s2n_handshake_type_check_flag(conn, 1) says; see its spec) and  *)
(* the actual protocol version (the byte at                                  *)
(* s2n_connection__actual_protocol_version) is above TLS 1.2 (33). The size  *)
(* is stored in the 16 bits at out and the result is 0. If conn or out is    *)
(* NULL the error S2N_ERR_NULL is reported (s2n_errno and the debug          *)
(* information are set and s2n_calculate_stacktrace is called) and the       *)
(* result is -1. The function uses 48 bytes of stack for its frame and       *)
(* writes the thread-local variables only on its error paths.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_type_check_flag_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_record_max_write_size"; "s2n_connection_size";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__actual_protocol_version"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The bytes added to a fragment for the handshake type htype and the actual *)
(* protocol version: the header and the expansion of TLS 1.3 or otherwise.   *)
(* ------------------------------------------------------------------------- *)

let s2n_record_max_write_extra_gcc13_O2 = new_definition
 `s2n_record_max_write_extra_gcc13_O2 (htype:int32) (version:byte) =
    if bit 0 htype /\ 33 < val version then 5 + 256 else 5 + 1024`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_MAX_WRITE_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn mfl out htype version pc returnaddress stackpointer tga tlsb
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
     (~(conn = word 0) /\ ~(out = word 0)
      ==> ALL (nonoverlapping (word_sub stackpointer (word 48),48))
           [conn,s2n_connection_size; out,2] /\
          nonoverlapping (out,2) (word pc,libs2n_size))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_record_max_write_size) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read (W1 :> bottom_16) s = mfl /\
               read X2 s = out /\
               (~(conn = word 0)
                ==> read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
                    htype /\
                    read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
                    version) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes16 out) s =
                  word_add mfl
                   (word(s2n_record_max_write_extra_gcc13_O2 htype version))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),48)] ,,
           (if conn = word 0 \/ out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,2)]))`;;

let S2N_RECORD_MAX_WRITE_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_RECORD_MAX_WRITE_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
