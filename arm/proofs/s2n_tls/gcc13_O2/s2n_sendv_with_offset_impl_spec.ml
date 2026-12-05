(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_sendv_with_offset_impl(conn, bufs, count, offs, blocked) in the image *)
(* sends application data over the struct s2n_connection at conn: the bytes  *)
(* of the array of count struct iovec (base, 64-bit length) at bufs, after   *)
(* the first offs of them, as records of the content type application data   *)
(* (23), and returns the number of bytes consumed, which is the total of the *)
(* lengths less offs (s2n_sendv_total_gcc13_O2 below), or -1.                *)
(*                                                                           *)
(*  - If conn is NULL or not open for writing (the result of                 *)
(*    s2n_connection_check_io_status(conn, S2N_IO_WRITABLE) is not 1, see    *)
(*    its spec) the error S2N_ERR_CLOSED is reported and the result is -1;   *)
(*    if QUIC is enabled (s2n_connection_is_quic_enabled) the error          *)
(*    S2N_ERR_UNSUPPORTED_WITH_QUIC is reported and the result is -1.        *)
(*  - s2n_flush(conn, blocked) sends what is pending in the output stuffer   *)
(*    (a NULL blocked gives the error S2N_ERR_NULL; see its spec); if it     *)
(*    fails the result is -1.                                                *)
(*  - If kernel TLS is enabled for sending (bit 17 of the 32-bit word of     *)
(*    flags, ktls_send_enabled) the call is handed over, with the same       *)
(*    arguments and the registers restored, to s2n_ktls_sendv_with_offset (a *)
(*    tail call): its result is the result.                                  *)
(*  - Otherwise *blocked becomes 2 (S2N_BLOCKED_ON_WRITE) and the largest    *)
(*    payload of a record is computed by s2n_record_max_write_payload_size   *)
(*    (-1 if that fails, e.g. for a NULL configuration). The total tot of    *)
(*    the bytes to send is computed by s2n_sendv_with_offset_total_size (-1  *)
(*    if the array or offs are invalid); it is an error (S2N_ERR_SEND_SIZE,  *)
(*    result -1) if the 64-bit counter current_user_data_consumed (the bytes *)
(*    consumed by earlier calls whose records are not sent yet) is more than *)
(*    tot, and s2n_early_data_validate_send(conn, tot) must succeed (-1 if   *)
(*    not).                                                                  *)
(*  - If the 16-bit dynamic_record_timeout_threshold is not 0, the time      *)
(*    elapsed since the write timer of the connection was started is read by *)
(*    s2n_timer_elapsed (-1 if the clock fails). If it exceeds the 64-bit    *)
(*    last_write_elapsed by more than the threshold, in seconds, the counter *)
(*    active_application_bytes_consumed becomes 0; last_write_elapsed        *)
(*    becomes the time elapsed.                                              *)
(*  - The loop sends the data until the counter current_user_data_consumed   *)
(*    is tot. In each round the number of bytes to write is the smaller of   *)
(*    the largest payload and the bytes left; while the counter active_      *)
(*    application_bytes_consumed is below the 32-bit dynamic_record_resize_  *)
(*    threshold, also at most the smallest payload                           *)
(*    (s2n_record_min_write_payload_size, -1 if it fails). Then              *)
(*    s2n_post_handshake_send(conn, blocked) sends what is pending after the *)
(*    handshake (nothing up to TLS 1.2; -1 if it fails), and                 *)
(*    s2n_record_writev writes a record of k > 0 bytes of the data from the  *)
(*    offset offs plus the counter (-1 if that fails): both counters grow    *)
(*    by k. Then s2n_should_flush(conn, tot) says whether to send the        *)
(*    records written; if so s2n_flush(conn, blocked) does, and if that      *)
(*    fails the function returns, when the error is S2N_ERR_IO_BLOCKED and   *)
(*    the counter held a positive number r of bytes when the last records    *)
(*    were flushed, the number r (the counter loses r, which the caller has  *)
(*    now been told about), and -1 otherwise.                                *)
(*  - When all the data are consumed the counter becomes 0, *blocked becomes *)
(*    0 and the result is tot.                                               *)
(*                                                                           *)
(* The postcondition says which of these happens, except that it does not    *)
(* describe the records sent (see s2n_flush_spec.ml for that) and gives no   *)
(* errno for the failures of the callees (-1). The statement assumes the     *)
(* protocol version of the connection (the byte at                           *)
(* s2n_connection__actual_protocol_version) is above 31, i.e. TLS 1.1 or     *)
(* later: the code splits the first record of a client with a CBC cipher in  *)
(* TLS 1.0 and SSLv3 (1/n-1 splitting), which it does not cover.             *)
(*                                                                           *)
(* The callees that the proof uses through contracts of a fixed form,        *)
(* defined below, are hypotheses of the statement:                           *)
(* s2n_sendv_with_offset_total_size (a precise statement),                   *)
(* s2n_early_data_validate_send (0 or -1), s2n_record_min_write_payload_size *)
(* (0 and a 16-bit value from 1 to 1500, or -1), s2n_post_handshake_send     *)
(* (nothing up to TLS 1.2; for TLS 1.3 it may change the regions ws and      *)
(* leaves the record view of the connection one for which the abstract       *)
(* predicate vw holds), s2n_record_writev for an array of iovecs (0 < k <=   *)
(* the length; the record fits in the output buffer) and                     *)
(* s2n_ktls_sendv_with_offset (the result is unspecified; it may change the  *)
(* regions ws). The record view of the connection (see                       *)
(* s2n_record_write_spec.ml) is given by the pieces cv1a, cv1b, cv2a, cv2b   *)
(* and cv3, and the two counters of it that this function changes,           *)
(* last_write_elapsed (lwe) and active_application_bytes_consumed (act),     *)
(* which the contracts of s2n_record_writev do not depend on (they are       *)
(* quantified there).                                                        *)
(*                                                                           *)
(* The contracts of s2n_sendv_with_offset_total_size,                        *)
(* s2n_early_data_validate_send and s2n_post_handshake_send are the          *)
(* corrected ones (their names end in contract2). The first version of this  *)
(* statement had contracts that were too strong for these functions, which   *)
(* were proved afterwards (their spec files);                                *)
(* s2n_contracts_discharged_sendv.ml has the lemmas that prove each of the   *)
(* three contracts from the theorem of the callee. The corrections, and what *)
(* the statement assumes for them:                                           *)
(* - s2n_sendv_with_offset_total_size: the contract needs ~(out = word 0)    *)
(*   (with a NULL out the function reports S2N_ERR_NULL and returns -1 for   *)
(*   any array). The function passes an address of its frame, which is not   *)
(*   0, since the stack pointer is at least 144 + nn (nn >= 4272): the proof *)
(*   shows it, the statement has nothing new.                                *)
(* - s2n_early_data_validate_send: the contract needs val htype < 256 and    *)
(*   val mn < 32 (the indices of the table of handshakes: htype is the       *)
(*   handshake type, mn the message number, at                               *)
(*   s2n_connection__handshake__message_number, which the statement now      *)
(*   reads), the tables of handshakes of the image (the TLS 1.3 table        *)
(*   exactly, the TLS 1.2 one as the ghost hs12, both in the writable data,  *)
(*   which is apart from the regions of the statement), and the connection   *)
(*   apart from the stack window (the statement has it). The statement       *)
(*   assumes the two bounds for a connection that is not NULL, the message   *)
(*   number and the two tables. The contract of                              *)
(*   s2n_connection_get_remaining_early_data_size is a hypothesis of the     *)
(*   discharge lemma (the callee needs it), not of this statement.           *)
(* - s2n_post_handshake_send: the contract needs ~(conn = word 0), the       *)
(*   thread-local block apart from the image, its data and (ea,el), and the  *)
(*   regions ws apart from the stack window, the image, its data and         *)
(*   (ea,el): the statement has them, for a connection and a pointer blocked *)
(*   that are not NULL (the function calls it only then). The discharge      *)
(*   lemma takes the window of the contract to be the window of the four     *)
(*   callees of s2n_post_handshake_send plus the 32 bytes of its frame.      *)
(*                                                                           *)
(* The statement assumes that the buffer of out is allocated and that the    *)
(* records fit in it (s2n_record_writev does not reallocate it), that the    *)
(* number of iovecs is below 2^31, that the counter current_user_data_       *)
(* consumed is below 2^63 (the code compares it with the total as a signed   *)
(* number), that the regions (the stack, the thread-local block, the         *)
(* connection, the buffer of out, the record layer, the regions of the send  *)
(* callback and of the clock, errno, *blocked and the array of iovecs) are   *)
(* separate, and that the stack does not wrap around the end of the address  *)
(* space. It uses 144 bytes of stack for its frame, 4272 for its callees     *)
(* whose stack use is known (s2n_flush), and nn for the others, below a      *)
(* stack pointer of at least 144 + nn. The numerals 1800 and 2080 in the     *)
(* postcondition and the frame are the offsets of current_user_data_consumed *)
(* and active_application_bytes_consumed.                                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_check_io_status_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_flush_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_max_write_payload_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_should_flush_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_timer_elapsed_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_sendv_with_offset_impl"; "s2n_sendv_with_offset_total_size";
   "s2n_early_data_validate_send"; "s2n_record_min_write_payload_size";
   "s2n_post_handshake_send"; "s2n_record_writev";
   "s2n_ktls_sendv_with_offset";
   "s2n_connection_size"; "s2n_config_size";
   "s2n_connection__read_closed"; "s2n_connection__write_closed";
   "s2n_connection__actual_protocol_version"; "s2n_connection__mode";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version"; "s2n_connection__config";
   "s2n_config__send_buffer_size_override"; "s2n_config__monotonic_clock";
   "s2n_config__monotonic_clock_ctx";
   "s2n_connection__max_outgoing_fragment_length";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__early_data_state"; "data_tls13_handshakes";
   "data_handshakes";
   "s2n_connection__current_user_data_consumed";
   "s2n_connection__dynamic_record_resize_threshold";
   "s2n_connection__dynamic_record_timeout_threshold";
   "s2n_connection__active_application_bytes_consumed";
   "s2n_connection__last_write_elapsed"; "s2n_connection__write_timer";
   "s2n_connection__send"; "s2n_connection__send_io_context";
   "s2n_connection__client"; "s2n_connection__server";
   "s2n_connection__out"; "s2n_connection__out__blob__size";
   "s2n_connection__out__read_cursor"; "s2n_connection__out__write_cursor";
   "s2n_connection__reader_warning_out"; "s2n_connection__wire_bytes_out";
   "libs2n_data"; "libs2n_data_size"; "got_errno_location"; "got_memmove";
   "got_memset"; "S2N_ERR_NULL"; "S2N_ERR_CLOSED";
   "S2N_ERR_UNSUPPORTED_WITH_QUIC"; "S2N_ERR_SEND_SIZE";
   "S2N_ERR_IO_BLOCKED"; "TLS_APPLICATION_DATA"];;

(* ------------------------------------------------------------------------- *)
(* The total of the lengths of the iovecs (base, length) and the data that   *)
(* s2n_sendv_with_offset_total_size computes from them and the offset offs:  *)
(* the total less offs, if offs is at most the total, below 2^63 as a signed *)
(* 64-bit number, and the total less offs is below 2^63, for a valid array  *)
(* (not NULL if there are iovecs); otherwise it fails. The words of the      *)
(* array in memory.                                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_total_gcc13_O2 = define
 `s2n_sendv_total_gcc13_O2 ([]:(int64#int64)list) = 0 /\
  s2n_sendv_total_gcc13_O2 (CONS (b,l) t) =
    val l + s2n_sendv_total_gcc13_O2 t`;;

let s2n_sendv_total_valid_gcc13_O2 = new_definition
 `s2n_sendv_total_valid_gcc13_O2 (bufs:int64) (iovs:(int64#int64)list)
                                 (offs:int64) <=>
    ~(bufs = word 0 /\ ~(iovs = [])) /\
    val offs <= s2n_sendv_total_gcc13_O2 iovs /\ val offs < 2 EXP 63 /\
    s2n_sendv_total_gcc13_O2 iovs - val offs < 2 EXP 63`;;

let s2n_sendv_words_gcc13_O2 = define
 `s2n_sendv_words_gcc13_O2 ([]:(int64#int64)list) = 0 /\
  s2n_sendv_words_gcc13_O2 (CONS (b,l) t) =
    val b + 2 EXP 64 * val l + 2 EXP 128 * s2n_sendv_words_gcc13_O2 t`;;

(* ------------------------------------------------------------------------- *)
(* The record view of the connection in the pieces of the statement: from 4  *)
(* to 1752 (cv1a up to last_write_elapsed, at 112, and cv1b from 120), from  *)
(* 1912 to 2104 (cv2a up to the counter active_application_bytes_consumed,   *)
(* at 2080, and cv2b from 2088).                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_view1_gcc13_O2 = new_definition
 `s2n_sendv_view1_gcc13_O2 (cv1a:num) (lwe:int64) (cv1b:num) =
    cv1a + 2 EXP 864 * (val lwe + 2 EXP 64 * cv1b)`;;

let s2n_sendv_view2_gcc13_O2 = new_definition
 `s2n_sendv_view2_gcc13_O2 (cv2a:num) (act:int64) (cv2b:num) =
    cv2a + 2 EXP 1344 * (val act + 2 EXP 64 * cv2b)`;;

(* ------------------------------------------------------------------------- *)
(* The connection is open for writing: not NULL, and the result of           *)
(* s2n_connection_check_io_status for S2N_IO_WRITABLE (0) is 1.              *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_open_gcc13_O2 = new_definition
 `s2n_sendv_open_gcc13_O2 (conn:int64) (rc:int32) (wc:int32) (actual:byte)
                          (mode:int32) (cpv:byte) (spv:byte) <=>
    ~(conn = word 0) /\
    s2n_io_status_gcc13_O2 (word 0) (~(rc = word 0)) (~(wc = word 0))
     (s2n_connection_protocol_version_gcc13_O2 actual mode cpv spv)`;;

(* ------------------------------------------------------------------------- *)
(* The regions of the connection that s2n_post_handshake_send keeps, and the *)
(* array of iovecs: the configuration, the send and receive callbacks and    *)
(* the context, the mode, the version, the pointers to the crypto            *)
(* parameters, the data pointer and the size of out, the counters, and the   *)
(* thresholds.                                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_kept_gcc13_O2 = new_definition
 `s2n_sendv_kept_gcc13_O2 (conn:int64) (bufs:int64) (n:num) =
    [word_add conn (word s2n_connection__config),8;
     word_add conn (word s2n_connection__send),24;
     word_add conn (word s2n_connection__mode),4;
     word_add conn (word s2n_connection__actual_protocol_version),1;
     word_add conn (word s2n_connection__client),16;
     word_add conn (word s2n_connection__out),12;
     word_add conn (word s2n_connection__current_user_data_consumed),8;
     word_add conn (word s2n_connection__dynamic_record_resize_threshold),8;
     word_add conn (word s2n_connection__active_application_bytes_consumed),8;
     bufs,16 * n]`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_sendv_with_offset_total_size at f for the array of    *)
(* iovecs iovs at bufs, using at most n bytes of stack: called with bufs,    *)
(* the count (LENGTH iovs), an offset offs and an address out of 8 bytes     *)
(* that is not NULL, in x0 to x3, it returns 0 and stores the total less     *)
(* offs at out if the array is valid, and returns -1 (with s2n_errno set) if *)
(* not. (With a NULL out the function reports S2N_ERR_NULL and returns -1    *)
(* whatever the array is: the first version of this contract, without ~(out  *)
(* = word 0), was too strong.)                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_total_size_contract2_gcc13_O2 = new_definition
 `s2n_sendv_total_size_contract2_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (bufs:int64) (iovs:(int64#int64)list) <=>
  !offs out returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ ~(out = word 0) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; bufs,16 * LENGTH iovs; out,8] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; bufs,16 * LENGTH iovs; out,8] /\
     ALL (nonoverlapping (out,8))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; bufs,16 * LENGTH iovs]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = bufs /\ read X1 s = word(LENGTH iovs) /\
               read X2 s = offs /\ read X3 s = out /\
               read (memory :> bytes(bufs,16 * LENGTH iovs)) s =
               s2n_sendv_words_gcc13_O2 iovs /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (s2n_sendv_total_valid_gcc13_O2 bufs iovs offs /\
                read X0 s = word 0 /\
                read (memory :> bytes64 out) s =
                word(s2n_sendv_total_gcc13_O2 iovs - val offs) \/
                ~s2n_sendv_total_valid_gcc13_O2 bufs iovs offs /\
                read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(out,8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word n),n)])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_early_data_validate_send at f, using at most n bytes  *)
(* of stack: called with conn in x0 and the 32-bit size in w1, it returns 0  *)
(* or -1 in w0, and may change only the thread-local variables and the stack *)
(* (it reads the connection). The first version of this contract, for any    *)
(* connection, was too strong: the function is proved for a connection that  *)
(* is NULL (the result is -1) or is not NULL and apart from the stack        *)
(* window, whose fields have the contents fl, mode, eds, sm, htype and mn,   *)
(* with the indices of the table of handshakes in range (val htype < 256 and *)
(* val mn < 32), and for the tables of handshakes of the image (the 32768    *)
(* bytes of the TLS 1.3 table exactly, the TLS 1.2 table as hs12).           *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_early_data_contract2_gcc13_O2 = new_definition
 `s2n_sendv_early_data_contract2_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) <=>
  !conn size fl mode eds sm htype mn hs12 returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ val htype < 256 /\ val mn < 32 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word n),n))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = size /\
               (~(conn = word 0)
                ==> read (memory :> bytes32 conn) s = fl /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s = eds /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__state_machine)))
                         s = sm /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__message_number)))
                         s = mn) /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0 \/ read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word n),n)])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_record_min_write_payload_size at f, using at most n   *)
(* bytes of stack: called with conn in x0 and the address out of 2 bytes in  *)
(* x1, it returns 0 and stores in out a 16-bit payload of at least 1 and at  *)
(* most 1500 bytes, or returns -1; it may change only out, the thread-local  *)
(* variables and the stack.                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_min_payload_contract_gcc13_O2 = new_definition
 `s2n_sendv_min_payload_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) <=>
  !conn out returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; out,2] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; out,2] /\
     ALL (nonoverlapping (out,2))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0 /\
                (?v. 0 < v /\ v <= 1500 /\
                     read (memory :> bytes16 out) s = word v) \/
                read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(out,2);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word n),n)])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_post_handshake_send at f for the connection conn and  *)
(* the pointer blocked, using at most n bytes of stack, with the regions ws  *)
(* that it may change and the predicate vw on the record view of the         *)
(* connection (its pieces; see s2n_sendv_view1_gcc13_O2): called with conn   *)
(* (not NULL) in x0 and blocked in x1 for a view with vw and a valid out     *)
(* stuffer, it returns an int in w0. If the version byte of the connection   *)
(* is at most 33 (TLS 1.2) it returns 0 and changes only the stack.          *)
(* Otherwise it may change the regions ws and the thread-local variables,    *)
(* and either fails (a negative result) or leaves the connection with a      *)
(* record view for which vw holds and a valid stuffer out (its data pointer  *)
(* and size are kept). The thread-local block is apart from the image, its   *)
(* data and the environment, and so are the regions ws and the stack window  *)
(* (the callees write their frames and ws: with ws overlapping the stack no  *)
(* frame is kept). (The first version of this contract, for any connection,  *)
(* was too strong.)                                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_psend_contract2_gcc13_O2 = new_definition
 `s2n_sendv_psend_contract2_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (conn:int64) (blocked:int64)
    (vw:num->num->num->num->num->bool) (ws:(int64#num)list) <=>
  !ver cv1a lwe cv1b cv2a act cv2b cv3 osize orc owc returnaddress
   stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ ~(conn = word 0) /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     vw cv1a cv1b cv2a cv2b cv3 /\
     val orc <= val owc /\ val owc <= val osize /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; conn,s2n_connection_size; blocked,4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (\r. ALL (nonoverlapping r) ws)
         [word_sub stackpointer (word n),n; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = blocked /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               ver /\
               read (memory :> bytes(word_add conn (word 4),108)) s = cv1a /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__last_write_elapsed))) s = lwe /\
               read (memory :> bytes(word_add conn (word 120),1632)) s =
               cv1b /\
               read (memory :> bytes(word_add conn (word 1912),168)) s =
               cv2a /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__active_application_bytes_consumed))
                    ) s = act /\
               read (memory :> bytes(word_add conn (word 2088),16)) s =
               cv2b /\
               read (memory :> bytes(word_add conn (word 2112),2168)) s =
               cv3 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (val ver <= 33 /\ read X0 s = word 0 \/
                33 < val ver /\
                (bit 31 (read X0 s) \/
                     (?cv1a' cv1b' cv2a' cv2b' cv3' orc' owc'.
                        vw cv1a' cv1b' cv2a' cv2b' cv3' /\
                        val orc' <= val owc' /\ val owc' <= val osize /\
                        read (memory :> bytes(word_add conn (word 4),108))
                             s = cv1a' /\
                        read (memory :> bytes(word_add conn (word 120),1632))
                             s = cv1b' /\
                        read (memory :> bytes(word_add conn (word 1912),168))
                             s = cv2a' /\
                        read (memory :> bytes(word_add conn (word 2088),16))
                             s = cv2b' /\
                        read (memory :> bytes(word_add conn (word 2112),2168))
                             s = cv3' /\
                        read (memory :> bytes32(word_add conn
                               (word s2n_connection__out__read_cursor))) s =
                        orc' /\
                        read (memory :> bytes32(word_add conn
                               (word s2n_connection__out__write_cursor))) s =
                        owc'))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           (if val ver <= 33
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                            memory :> bytes(tlsb,libs2n_tls_size)] ,,
                 MAYCHANGE (MAP (\r. memory :> bytes r) ws)))`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_record_writev at f for an array of iovecs iovs at     *)
(* bufs and the record view of the connection conn (cv1, cv2 and cv3 as in   *)
(* s2n_record_write_spec.ml, with the largest payload of a record mx there)  *)
(* and the record layer (sa,sl): the data are in x0 to x5 as the code of     *)
(* s2n_sendv_with_offset_impl passes them: conn, the content type 23 in w1,  *)
(* bufs, the number of iovecs in w3, an offset offs and a number len > 0 of  *)
(* bytes to write, with offs + len at most the total of the lengths. It      *)
(* either fails (-1) or returns a number k of bytes with 0 < k <= len        *)
(* (k = MIN len mx in s2n_record_write_spec.ml), having appended a record to *)
(* the output stuffer out of the connection, which has room for it, and kept *)
(* the record view. Besides the free bytes of the buffer of out and its      *)
(* write cursor and high water mark, it may change only the pointers client  *)
(* and server of the connection (which it swaps for a TLS 1.3                *)
(* ChangeCipherSpec and restores), (sa,sl), the TLS block and 4096 bytes of  *)
(* stack. The data are read, not written.                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_writev_contract_gcc13_O2 = new_definition
 `s2n_sendv_writev_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (conn:int64) (bufs:int64)
    (iovs:(int64#int64)list) (cv1:num) (cv2:num) (cv3:num) (sa:int64)
    (sl:num) <=>
  !offs len odata osize orc owc sv returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\ ~(odata = word 0) /\
     0 < len /\ offs + len <= s2n_sendv_total_gcc13_O2 iovs /\
     LENGTH iovs < 2 EXP 31 /\
     val orc <= val owc /\ val owc <= val osize /\
     val odata + val osize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; conn,s2n_connection_size;
          odata,val osize; sa,sl; bufs,16 * LENGTH iovs] /\
     ALLPAIRS nonoverlapping
         [tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
          sa,sl]
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     PAIRWISE nonoverlapping
         [tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
          sa,sl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s =
               word TLS_APPLICATION_DATA /\
               read X2 s = bufs /\ read W3 s = word(LENGTH iovs) /\
               read X4 s = word offs /\ read X5 s = word len /\
               read (memory :> bytes(bufs,16 * LENGTH iovs)) s =
               s2n_sendv_words_gcc13_O2 iovs /\
               read (memory :> bytes(word_add conn (word 4),1748)) s =
               cv1 /\
               read (memory :> bytes(word_add conn (word 1912),192)) s =
               cv2 /\
               read (memory :> bytes(word_add conn (word 2112),2168)) s =
               cv3 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0xffffffff \/
                (?k l. read X0 s = word k /\ 0 < k /\ k <= len /\
                       val owc + l <= val osize /\
                       read (memory :> bytes(word_add conn (word 4),1748))
                            s = cv1 /\
                       read (memory :> bytes32(word_add conn
                              (word s2n_connection__out__write_cursor))) s =
                       word(val owc + l))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                                 (word s2n_connection__out__write_cursor),8);
                      memory :> bytes(word_add odata (word(val owc)),
                                      val osize - val owc);
                      memory :> bytes(sa,sl)])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_ktls_sendv_with_offset at f, called (by a tail call)  *)
(* with the five arguments of s2n_sendv_with_offset_impl, using at most n    *)
(* bytes of stack below the stack pointer: it returns to the return address, *)
(* with an unspecified result, having changed only the regions ws, the       *)
(* thread-local variables and the stack.                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_ktls_contract_gcc13_O2 = new_definition
 `s2n_sendv_ktls_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tlsb:int64) (ws:(int64#num)list) <=>
  !conn bufs count offs blocked returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = bufs /\ read X2 s = count /\
               read X3 s = offs /\ read X4 s = blocked)
          (\s. read PC s = returnaddress)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) ws))`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SENDV_WITH_OFFSET_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn bufs n offs blocked (iovs:(int64#int64)list) rc wc actual mode cpv
   spv cfl cfg fflags mfl override htype mn hs12 c0 tth rth lwe time0 act
   cv1a cv1b
   cv2a cv2b cv3 odata osize orc owc sendf ctx sa sl io iol eloc
   (outp:num->byte list) (intr:num->num) clk cctx fr frl
   (vw:num->num->num->num->num->bool) (ws:(int64#num)list) nn pc
   returnaddress stackpointer tga errf mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 144 + nn <= val stackpointer /\ 4272 <= nn /\
     31 < val actual /\ LENGTH iovs = n /\ n < 2 EXP 31 /\
     val c0 < 2 EXP 63 /\
     val bufs + 16 * n <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(sendf = word 0)
      ==> s2n_connection_send_stuffer_send_contract_gcc13_O2 sendf 256 pc
           tga tlsb ea el ev eloc ctx io iol outp intr) /\
     vw cv1a cv1b cv2a cv2b cv3 /\
     (!a1 b1 a2 b2 c3. vw a1 b1 a2 b2 c3
        ==> ?mx rcd nxt. !lw ac.
              s2n_record_write_writev_contract_gcc13_O2
               (word(pc + s2n_record_writev)) 4096 pc tga mmf msf tlsb ea el
               ev conn (s2n_sendv_view1_gcc13_O2 a1 lw b1)
               (s2n_sendv_view2_gcc13_O2 a2 ac b2) c3 mx rcd nxt sa sl) /\
     (!a1 b1 a2 b2 c3. vw a1 b1 a2 b2 c3
        ==> !lw ac.
              s2n_sendv_writev_contract_gcc13_O2
               (word(pc + s2n_record_writev)) 4096 pc tga mmf msf tlsb ea el
               ev conn bufs iovs (s2n_sendv_view1_gcc13_O2 a1 lw b1)
               (s2n_sendv_view2_gcc13_O2 a2 ac b2) c3 sa sl) /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev fr frl cctx /\
     s2n_sendv_total_size_contract2_gcc13_O2
      (word(pc + s2n_sendv_with_offset_total_size)) nn pc tga tlsb ea el ev
      bufs iovs /\
     s2n_sendv_early_data_contract2_gcc13_O2
      (word(pc + s2n_early_data_validate_send)) nn pc tga tlsb ea el ev /\
     s2n_sendv_min_payload_contract_gcc13_O2
      (word(pc + s2n_record_min_write_payload_size)) nn pc tga tlsb ea el ev /\
     s2n_sendv_psend_contract2_gcc13_O2
      (word(pc + s2n_post_handshake_send)) nn pc tga tlsb ea el ev conn
      blocked vw ws /\
     s2n_sendv_ktls_contract_gcc13_O2
      (word(pc + s2n_ktls_sendv_with_offset)) (144 + nn) pc tlsb ws /\
     ALL (nonoverlapping (word_sub stackpointer (word(144 + nn)),144 + nn))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          val htype < 256 /\ val mn < 32 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
              [word_sub stackpointer (word(144 + nn)),144 + nn;
               tlsb,libs2n_tls_size] /\
          (~(cfg = word 0)
           ==> val cfg + s2n_config_size <= 2 EXP 64 /\
               ALL (nonoverlapping (cfg,s2n_config_size))
                [word_sub stackpointer (word(144 + nn)),144 + nn;
                 tlsb,libs2n_tls_size; conn,s2n_connection_size])) /\
     (~(conn = word 0) /\ ~(blocked = word 0)
      ==> ~(odata = word 0) /\
          val orc <= val owc /\ val owc <= val osize /\
          val odata + val osize <= 2 EXP 64 /\
          PAIRWISE nonoverlapping
           [word_sub stackpointer (word(144 + nn)),144 + nn;
            tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
            sa,sl; io,iol; eloc,4; blocked,4; fr,frl; bufs,16 * n] /\
          ALLPAIRS nonoverlapping
           [word_sub stackpointer (word(144 + nn)),144 + nn;
            tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
            sa,sl; io,iol; eloc,4; blocked,4; fr,frl; bufs,16 * n]
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el] /\
          (~(cfg = word 0)
           ==> ALL (nonoverlapping (cfg,s2n_config_size))
                [odata,val osize; sa,sl; io,iol; eloc,4; blocked,4; fr,frl;
                 bufs,16 * n]) /\
          ALL (\r. ALL (nonoverlapping r) ws)
              (CONS (word_sub stackpointer (word(144 + nn)),144 + nn)
               (CONS (word pc,libs2n_size)
                (CONS (word(pc + libs2n_data),libs2n_data_size)
                 (CONS (ea,el) (s2n_sendv_kept_gcc13_O2 conn bufs n)))))) /\
     (~(tth = word 0) ==> ~(cfg = word 0))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_sendv_with_offset_impl) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = bufs /\ read X2 s = word n /\
               read X3 s = offs /\ read X4 s = blocked /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__read_closed))) s = rc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__write_closed))) s = wc /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               actual /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__client_protocol_version))) s =
               cpv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               spv /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0)
                ==> read (memory :> bytes8 cfg) s = fflags /\
                    read (memory :> bytes32(word_add cfg
                           (word s2n_config__send_buffer_size_override))) s =
                    override /\
                    read (memory :> bytes64(word_add cfg
                           (word s2n_config__monotonic_clock))) s = clk /\
                    read (memory :> bytes64(word_add cfg
                           (word s2n_config__monotonic_clock_ctx))) s =
                    cctx) /\
               read (memory :> bytes16(word_add conn
                      (word s2n_connection__max_outgoing_fragment_length)))
                    s = mfl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__current_user_data_consumed))) s =
               c0 /\
               read (memory :> bytes16(word_add conn
                      (word s2n_connection__dynamic_record_timeout_threshold)))
                    s = tth /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__dynamic_record_resize_threshold)))
                    s = rth /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__write_timer))) s = time0 /\
               read (memory :> bytes(word_add conn (word 4),108)) s = cv1a /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__last_write_elapsed))) s = lwe /\
               read (memory :> bytes(word_add conn (word 120),1632)) s =
               cv1b /\
               read (memory :> bytes(word_add conn (word 1912),168)) s =
               cv2a /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__active_application_bytes_consumed)
                    )) s = act /\
               read (memory :> bytes(word_add conn (word 2088),16)) s =
               cv2b /\
               read (memory :> bytes(word_add conn (word 2112),2168)) s =
               cv3 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send))) s = sendf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send_io_context))) s = ctx /\
               read (memory :> bytes(bufs,16 * n)) s =
               s2n_sendv_words_gcc13_O2 iovs /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s = num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if ~(s2n_sendv_open_gcc13_O2 conn rc wc actual mode cpv spv)
                then read X0 s = word 0xffffffffffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s = word S2N_ERR_CLOSED
                else if bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags
                then read X0 s = word 0xffffffffffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s =
                     word S2N_ERR_UNSUPPORTED_WITH_QUIC
                else if blocked = word 0
                then read X0 s = word 0xffffffffffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s = word S2N_ERR_NULL
                else bit 17 cfl \/
                     read X0 s = word 0xffffffffffffffff \/
                     s2n_sendv_total_valid_gcc13_O2 bufs iovs offs /\
                     (read X0 s =
                      word(s2n_sendv_total_gcc13_O2 iovs - val offs) /\
                      read (memory :> bytes64(word_add conn
                             (word s2n_connection__current_user_data_consumed)
                           )) s = word 0 /\
                      read (memory :> bytes32 blocked) s = word 0 \/
                      (?r d. &0 < ival r /\ ival r <= ival d /\
                             ival d <= &(s2n_sendv_total_gcc13_O2 iovs -
                                         val offs) /\
                             read X0 s = r /\
                             read (memory :> bytes64(word_add conn
                                    (word 1800))) s = word_sub d r /\
                             read (memory :> bytes32 blocked) s = word 2 /\
                             read (memory :> bytes32(word_add tlsb
                                    (word tls_s2n_errno))) s =
                             word S2N_ERR_IO_BLOCKED))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           (if ~(s2n_sendv_open_gcc13_O2 conn rc wc actual mode cpv spv) \/
               (bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags) \/
               blocked = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),
                                            144);
                            memory :> bytes(word_sub (word_sub stackpointer
                                              (word 144)) (word 4272),4272);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),
                                            144);
                            memory :> bytes(word_sub (word_sub stackpointer
                                              (word 144)) (word 4272),4272);
                            memory :> bytes(word_sub (word_sub stackpointer
                                              (word 144)) (word nn),nn);
                            memory :> bytes(word_sub stackpointer
                                              (word(144 + nn)),144 + nn);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(blocked,4);
                            memory :> bytes(conn,4);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__last_write_elapsed),8);
                            memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__out__read_cursor),12);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__reader_warning_out),1);
                            memory :> bytes(word_add conn
                                  (word
                                   s2n_connection__current_user_data_consumed),
                                  8);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__wire_bytes_out),8);
                            memory :> bytes(word_add conn (word 2080),8);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4);
                            memory :> bytes(odata,val osize);
                            memory :> bytes(sa,sl);
                            memory :> bytes(fr,frl)] ,,
                 MAYCHANGE (MAP (\r. memory :> bytes r) ws)))`;;

let S2N_SENDV_WITH_OFFSET_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SENDV_WITH_OFFSET_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
