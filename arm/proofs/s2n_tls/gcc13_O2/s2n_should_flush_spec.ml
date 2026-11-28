(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_should_flush(conn, len) in the image: whether the records written so  *)
(* far by the struct s2n_connection at conn should be sent before another    *)
(* one is written, while it sends the 64-bit length len of application data  *)
(* of which the 64-bit current_user_data_consumed (at                        *)
(* s2n_connection__current_user_data_consumed) have been consumed. The       *)
(* result is 1 (true) if the connection does not send several records at     *)
(* once (its flag multirecord_send, bit 14 of the 32-bit word cflags at      *)
(* conn, is clear), if no data are left (the 64-bit len - consumed is not    *)
(* positive), if s2n_record_max_write_payload_size(conn, buf) fails (see its *)
(* spec: for a NULL config, an mfl of 0, or an override at most the bytes e  *)
(* that a record adds), or if a record of the rest of the data (the smaller  *)
(* of the payload p that that function stores in buf and the data left, plus *)
(* e, from s2n_record_max_write_size) would not fit in the space after the   *)
(* write cursor owc of the output stuffer of the connection (the 32-bit      *)
(* difference of its blob size osize and owc) while its buffer is allocated  *)
(* (the data pointer odata of its blob is not NULL). Otherwise the result is *)
(* 0: s2n_should_flush_gcc13_O2 below.                                       *)
(*                                                                           *)
(* The function does not test conn for NULL; the statement assumes that conn *)
(* is not NULL. It uses 48 bytes of stack for its frame and 96 more for its  *)
(* callees, and writes s2n-tls's thread-local variables only when            *)
(* s2n_record_max_write_payload_size fails.                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_max_write_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_max_write_payload_size_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_should_flush"; "s2n_connection_size"; "s2n_config_size";
   "s2n_connection__multirecord_send"; "s2n_connection__multirecord_send_bit";
   "s2n_connection__current_user_data_consumed"; "s2n_connection__config";
   "s2n_config__send_buffer_size_override";
   "s2n_connection__max_outgoing_fragment_length";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__out__blob__data"; "s2n_connection__out__blob__size";
   "s2n_connection__out__write_cursor"];;

let () = assert (8 * layout "s2n_connection__multirecord_send" +
                 layout "s2n_connection__multirecord_send_bit" = 14);;

(* ------------------------------------------------------------------------- *)
(* The result, for the bytes e that a record adds.                           *)
(* ------------------------------------------------------------------------- *)

let s2n_should_flush_gcc13_O2 = new_definition
 `s2n_should_flush_gcc13_O2 (cflags:int32) (len:int64) (consumed:int64)
                            (config:int64) (mfl:int16) (override:int32) e
                            (osize:int32) (owc:int32) (odata:int64) <=>
    ~bit 14 cflags \/ ival(word_sub len consumed) <= &0 \/
    config = word 0 \/ mfl = word 0 \/
    (~(override = word 0) /\ val override <= e) \/
    (val(word_sub osize owc) <
     MIN (s2n_record_max_write_payload_gcc13_O2 mfl override e)
         (val(word_sub len consumed)) + e /\
     ~(odata = word 0))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SHOULD_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn len cflags consumed config mfl override htype version osize owc odata
   pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 144),144))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(conn = word 0) /\
     (~(config = word 0)
      ==> nonoverlapping (config,s2n_config_size)
                         (word_sub stackpointer (word 144),144))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_should_flush) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = len /\
               read (memory :> bytes32 conn) s = cflags /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__current_user_data_consumed))) s =
               consumed /\
               read (memory :> bytes64(word_add conn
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
               version /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out__blob__data))) s = odata /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if s2n_should_flush_gcc13_O2 cflags len consumed config mfl
                    override
                    (s2n_record_max_write_extra_gcc13_O2 htype version)
                    osize owc odata
                then word 1 else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if bit 14 cflags /\ &0 < ival(word_sub len consumed) /\
               (config = word 0 \/ mfl = word 0 \/
                (~(override = word 0) /\
                 val override <=
                 s2n_record_max_write_extra_gcc13_O2 htype version))
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),
                                            144);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),
                                            144)]))`;;

let S2N_SHOULD_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SHOULD_FLUSH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
