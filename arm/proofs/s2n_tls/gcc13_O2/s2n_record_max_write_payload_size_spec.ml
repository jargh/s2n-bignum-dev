(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_record_max_write_payload_size(conn, out) in the image: the largest    *)
(* number of bytes of data that the struct s2n_connection at conn puts in a  *)
(* record that it writes. It is the maximum fragment length mfl of the       *)
(* connection (the 16 bits at s2n_connection__max_outgoing_fragment_length)  *)
(* but at most 2^14 (16384, RFC 8446, 5.1), and if the configuration (the    *)
(* struct s2n_config whose address config is at s2n_connection__config) has  *)
(* a nonzero 32-bit send buffer size override (at                            *)
(* s2n_config__send_buffer_size_override) that a record of that payload      *)
(* would not fit in, the override minus the bytes e that a record adds to    *)
(* its fragment (s2n_record_max_write_extra_gcc13_O2 of                      *)
(* s2n_record_max_write_size_spec.ml, which the function gets from           *)
(* s2n_record_max_write_size(conn, p, buf) for the payload p and a buffer    *)
(* buf in its frame), the value s2n_record_max_write_payload_gcc13_O2 below. *)
(* It is stored in the 16 bits at out and the result is 0.                   *)
(*                                                                           *)
(* The errors (s2n_errno and the debug information are set,                  *)
(* s2n_calculate_stacktrace is called and the result is -1): S2N_ERR_NULL if *)
(* conn, config or out is NULL, S2N_ERR_FRAGMENT_LENGTH_TOO_SMALL for an mfl *)
(* of 0, and S2N_ERR_SAFETY if the override is nonzero and at most e (after  *)
(* the payload p has been stored at out). The function uses 48 bytes of      *)
(* stack for its frame and 48 more for s2n_record_max_write_size, and writes *)
(* the thread-local variables only on its error paths.                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_max_write_size_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_record_max_write_payload_size"; "s2n_connection_size";
   "s2n_connection__config"; "s2n_config_size";
   "s2n_config__send_buffer_size_override";
   "s2n_connection__max_outgoing_fragment_length";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__actual_protocol_version"; "S2N_ERR_NULL";
   "S2N_ERR_FRAGMENT_LENGTH_TOO_SMALL"; "S2N_ERR_SAFETY"];;

(* ------------------------------------------------------------------------- *)
(* The payload for the maximum fragment length mfl, the override and the     *)
(* bytes e that a record adds.                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_record_max_write_payload_gcc13_O2 = new_definition
 `s2n_record_max_write_payload_gcc13_O2 (mfl:int16) (override:int32) e =
    if override = word 0 \/ MIN (val mfl) 16384 + e <= val override
    then MIN (val mfl) 16384 else val override - e`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_MAX_WRITE_PAYLOAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out config mfl override htype version pc returnaddress stackpointer
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 96),96))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 96),96) /\
          (~(config = word 0)
           ==> nonoverlapping (config,s2n_config_size)
                              (word_sub stackpointer (word 96),96)) /\
          (~(out = word 0)
           ==> ALL (nonoverlapping (out,2))
                [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
                 word(pc + data_s_s2n_stack_traces_enabled),1; ea,el;
                 word_sub stackpointer (word 96),96;
                 conn,s2n_connection_size]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_record_max_write_payload_size) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
                    (~(config = word 0)
                     ==> read (memory :> bytes32(word_add config
                           (word s2n_config__send_buffer_size_override))) s =
                         override) /\
                    read (memory :> bytes16(word_add conn
                      (word s2n_connection__max_outgoing_fragment_length))) s =
                    mfl /\
                    read (memory :> bytes32(word_add conn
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
               (if conn = word 0 \/ config = word 0 \/ out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if mfl = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_FRAGMENT_LENGTH_TOO_SMALL
                else if ~(override = word 0) /\
                        val override <=
                        s2n_record_max_write_extra_gcc13_O2 htype version then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes16 out) s =
                  word(s2n_record_max_write_payload_gcc13_O2 mfl override
                        (s2n_record_max_write_extra_gcc13_O2 htype version))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 96),96)] ,,
           (if conn = word 0 \/ config = word 0 \/ out = word 0 \/
               mfl = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if ~(override = word 0) /\
                    val override <=
                    s2n_record_max_write_extra_gcc13_O2 htype version
            then MAYCHANGE [memory :> bytes(out,2);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,2)]))`;;

let S2N_RECORD_MAX_WRITE_PAYLOAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_RECORD_MAX_WRITE_PAYLOAD_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
