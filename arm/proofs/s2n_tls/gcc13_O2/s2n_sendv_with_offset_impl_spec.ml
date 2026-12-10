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
(*    flags, ktls_send_enabled) the code hands the call over to              *)
(*    s2n_ktls_sendv_with_offset (a tail call). The statement does not cover *)
(*    that path (see below): it assumes bit 17 is clear.                     *)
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
(* errno for the failures of the callees (-1).                               *)
(*                                                                           *)
(* What the statement covers. The record layer is that of s2n_record_write_  *)
(* spec.ml and s2n_flush_spec.ml: TLS 1.3 (the byte at s2n_connection__      *)
(* actual_protocol_version is 34) with kernel TLS off (bit 17 of the flags   *)
(* is clear, because the first s2n_flush, which precedes the test of that    *)
(* bit, is stated for it), a null or an AEAD cipher whose crypto             *)
(* parameters, cipher suite, record algorithm and cipher are the ghosts      *)
(* cpar, cs, ra and cip, AWS-LC's region (ka,kl) and the contract of         *)
(* s2n_record_writev for the content type of an alert                        *)
(* (s2n_record_write_writev_contract2_gcc13_O2, for any view of the record   *)
(* layer of the connection) and for application data                         *)
(* (s2n_sendv_writev_contract2_gcc13_O2 below). It no longer covers TLS 1.2  *)
(* and older (the loop of the old statement allowed any version above 31:    *)
(* the code splits the first record of a client with a CBC cipher in TLS 1.0 *)
(* and SSLv3, 1/n-1 splitting), and no longer covers kernel TLS.             *)
(*                                                                           *)
(* The callees that the proof uses through contracts of a fixed form,        *)
(* defined below, are hypotheses of the statement:                           *)
(* s2n_sendv_with_offset_total_size (a precise statement),                   *)
(* s2n_early_data_validate_send (0 or -1), s2n_record_min_write_payload_size *)
(* (0 and a 16-bit value from 1 to 1500, or -1), s2n_post_handshake_send     *)
(* (nothing up to TLS 1.2; for TLS 1.3 it may change the regions ws and      *)
(* leaves the record view of the connection one for which the abstract       *)
(* predicate vw holds) and s2n_record_writev for an array of iovecs (0 < k   *)
(* <= the length; the record fits in the output buffer). The record view of  *)
(* the connection (see s2n_record_write_spec.ml) is given by the pieces      *)
(* cv1a, cv1b, cv2a, cv2b and cv3, and the two counters of it that this      *)
(* function changes, last_write_elapsed (lwe) and active_application_bytes_  *)
(* consumed (act), which the contracts of s2n_record_writev do not depend on *)
(* (the view cv1 of the contract is quantified there).                       *)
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
(*   The statement also takes the regions ws to be apart from the record     *)
(*   layer (the crypto parameters cpar, cs, ra, cip and AWS-LC's region),    *)
(*   the cursors of out and the fields of the connection that the writes of  *)
(*   records read (s2n_sendv_kept_gcc13_O2): the statement covers a call in  *)
(*   which the post-handshake step does not touch them, i.e. sends nothing   *)
(*   through s2n_record_writev (no message is pending after the handshake).  *)
(*                                                                           *)
(* s2n_sendv_writev_contract2_gcc13_O2 is the contract of s2n_record_writev  *)
(* for an array of iovecs (the shape of contract2 for the single iovec of    *)
(* s2n_record_writev_spec.ml, with the data not described): the lemma of     *)
(* s2n_contracts_discharged_sendv.ml proves it from contract2 (hence from    *)
(* the theorem of s2n_record_writev) for an array of one iovec; for more     *)
(* iovecs the function is not covered by a theorem and the contract stays an *)
(* assumption.                                                               *)
(*                                                                           *)
(* The cipher suite, the record algorithm and the cipher (cs, ra, cip) are   *)
(* objects that may lie in the data segment of the image (the library's own  *)
(* cipher suites do): the statement does not pair them with that segment,    *)
(* only with NULL, the code of the image, the environment and the other      *)
(* regions (as s2n_flush_spec.ml).                                           *)
(*                                                                           *)
(* The statement assumes that the buffer of out is allocated, that it can    *)
(* hold a record of the largest payload mx (22 + mx <= val osize, the room   *)
(* for the first record after the flush; s2n_should_flush gives the room for *)
(* the following ones) and 24 bytes for an alert, that the iovecs have       *)
(* lengths below 2^32, do not wrap around the end of the address space and   *)
(* have a base that is not NULL if the length is not 0 (the theorem of       *)
(* s2n_record_writev needs it) and their data apart from the stack, the      *)
(* connection, the output buffer, the crypto parameters, the thread-local    *)
(* block and AWS-LC's region, that the number of iovecs is below 2^31, that  *)
(* the counter current_user_data_consumed is below 2^63 (the code compares   *)
(* it with the total as a signed number), that the regions (the stack, the   *)
(* thread-local block, the connection, the buffer of out, the record layer,  *)
(* the regions of the send callback and of the clock, errno, *blocked and    *)
(* the array of iovecs) are separate, and that the stack does not wrap       *)
(* around the end of the address space. It uses 144 bytes of stack for its   *)
(* frame, 4272 for its callees whose stack use is known (s2n_flush), and nn  *)
(* for the others, below a stack pointer of at least 144 + nn. The numerals  *)
(* 1800 and 2080 in the postcondition and the frame are the offsets of       *)
(* current_user_data_consumed and active_application_bytes_consumed.         *)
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
   "s2n_post_handshake_send"; "s2n_record_writev"; "s2n_flush";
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
   "s2n_connection__initial"; "s2n_connection__client";
   "s2n_connection__server";
   "s2n_connection__out"; "s2n_connection__out__blob__size";
   "s2n_connection__out__read_cursor"; "s2n_connection__out__write_cursor";
   "s2n_connection__reader_warning_out"; "s2n_connection__wire_bytes_out";
   "s2n_crypto_parameters_size"; "s2n_cipher_suite_size";
   "s2n_record_algorithm_size"; "s2n_cipher_size";
   "s2n_session_key__evp_aead_ctx"; "s2n_cipher_suite__record_alg";
   "s2n_record_algorithm__hmac_alg"; "s2n_record_algorithm__flags";
   "s2n_cipher__io__aead__fixed_iv_size";
   "s2n_cipher__io__aead__record_iv_size"; "s2n_cipher__io__aead__tag_size";
   "s2n_cipher__io__aead__encrypt"; "s2n_cipher__io__stream__encrypt";
   "data_s2n_null_cipher"; "got_s2n_null_cipher";
   "data_s2n_unknown_protocol_version"; "got_s2n_unknown_protocol_version";
   "got_EVP_AEAD_CTX_seal"; "s2n_stream_cipher_null_endecrypt";
   "libs2n_data"; "libs2n_data_size"; "got_errno_location"; "got_memmove";
   "got_clock_gettime"; "S2N_ERR_NULL"; "S2N_ERR_CLOSED";
   "S2N_ERR_UNSUPPORTED_WITH_QUIC";
   "S2N_ERR_SEND_SIZE"; "S2N_ERR_IO_BLOCKED"; "TLS_APPLICATION_DATA";
   "TLS_ALERT"];;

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
(* The regions of the data of the iovecs (base, length) of an array, and     *)
(* what the statement assumes about each iovec: the length is below 2^32     *)
(* (the theorem of s2n_record_writev has the data in a list of that length), *)
(* the data end below the top of memory, and the base is not NULL if the     *)
(* length is not 0.                                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_data_gcc13_O2 = define
 `s2n_sendv_data_gcc13_O2 ([]:(int64#int64)list) = ([]:(int64#num)list) /\
  s2n_sendv_data_gcc13_O2 (CONS (b,l) t) =
    CONS (b,val l) (s2n_sendv_data_gcc13_O2 t)`;;

let s2n_sendv_iovs_ok_gcc13_O2 = define
 `(s2n_sendv_iovs_ok_gcc13_O2 ([]:(int64#int64)list) <=> T) /\
  (s2n_sendv_iovs_ok_gcc13_O2 (CONS (b,l) t) <=>
    val l < 2 EXP 32 /\ val b + val l <= 2 EXP 64 /\
    (~(l = word 0) ==> ~(b = word 0)) /\ s2n_sendv_iovs_ok_gcc13_O2 t)`;;

(* ------------------------------------------------------------------------- *)
(* The regions of the connection that s2n_post_handshake_send keeps, and the *)
(* array of iovecs: the flags, the configuration, the initial crypto         *)
(* parameters, the server protocol version, the send and receive callbacks   *)
(* and the context, the mode, the version, the pointers to the crypto        *)
(* parameters, the data pointer, the size and the cursors of out, the        *)
(* counters, the thresholds, the handshake type and the maximum fragment     *)
(* length; and the                                                           *)
(* record layer: the crypto parameters cpar of the writing side, the cipher  *)
(* suite cs, the record algorithm ra, the cipher cip and AWS-LC's region     *)
(* (ka,kl).                                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_kept_gcc13_O2 = new_definition
 `s2n_sendv_kept_gcc13_O2 (conn:int64) (bufs:int64) (n:num) (cpar:int64)
                          (cs:int64) (ra:int64) (cip:int64) (ka:int64)
                          (kl:num) =
    [conn,4;
     word_add conn (word s2n_connection__config),8;
     word_add conn (word s2n_connection__initial),8;
     word_add conn (word s2n_connection__server_protocol_version),1;
     word_add conn (word s2n_connection__send),24;
     word_add conn (word s2n_connection__mode),4;
     word_add conn (word s2n_connection__actual_protocol_version),1;
     word_add conn (word s2n_connection__client),16;
     word_add conn (word s2n_connection__out),12;
     word_add conn (word s2n_connection__out__read_cursor),12;
     word_add conn (word s2n_connection__current_user_data_consumed),8;
     word_add conn (word s2n_connection__dynamic_record_resize_threshold),8;
     word_add conn (word s2n_connection__active_application_bytes_consumed),8;
     word_add conn (word s2n_connection__handshake__handshake_type),4;
     word_add conn (word s2n_connection__max_outgoing_fragment_length),2;
     cpar,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
     ra,s2n_record_algorithm_size; cip,s2n_cipher_size; ka,kl;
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
(* bufs: s2n_record_write_writev_contract2_gcc13_O2 of s2n_record_write_     *)
(* spec.ml (the context of the record layer, the fields of the crypto        *)
(* parameters and the call, for the content type ct, the record view cv1 of  *)
(* the connection conn and the record layer sa, sl, ka, kl) with the array   *)
(* in place of the single iovec of that contract, as the code of             *)
(* s2n_sendv_with_offset_impl calls it: conn, the content type in w1, bufs,  *)
(* the number LENGTH iovs of iovecs in w3, an offset offs and a number len > *)
(* 0 of bytes to write in x4 and x5, with offs + len at most the total of    *)
(* the lengths. The statement does not describe the bytes of the data (the   *)
(* record rcd sv ct d of contract2 is not mentioned): the function either    *)
(* fails (-1) or returns a number k of bytes with 0 < k <= len, having       *)
(* appended a record of l bytes to the output stuffer out of the connection  *)
(* (which has room for it: val owc + MIN len mx plus 5 bytes of header for   *)
(* the null cipher, 22 for an AEAD cipher, is at most val osize), restored   *)
(* the record view and changed AWS-LC's region by the context actx only,     *)
(* which keeps its algorithm and key. As in contract2, it may change the     *)
(* stack window of 4096 bytes, the thread-local block, the pointers client   *)
(* and server, the write cursor and high water mark of out, the free bytes   *)
(* of its buffer, the sequence number (sa,sl) and AWS-LC's region (ka,kl).   *)
(* The data are read, not written: their regions are apart from the regions  *)
(* that the call changes or reads (the last conjunct of the antecedent).     *)
(*                                                                           *)
(* The theorem of s2n_record_writev proves the contract for an array of one  *)
(* iovec (s2n_contracts_discharged_sendv.ml, from the lemma of               *)
(* s2n_contracts_discharged_writev.ml for contract2); for an array of more   *)
(* iovecs the function is not covered by a theorem, and the contract stays   *)
(* an assumption.                                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_sendv_writev_contract2_gcc13_O2 = new_definition
 `s2n_sendv_writev_contract2_gcc13_O2
    (f:int64) (pc:num) (tga:int64) (mmf:int64) (slf:int64) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (SEAL:num->byte list->byte list->byte list->byte list->byte list)
    (conn:int64) (ct:byte) (cfg:int64) (ovr:int32) (mfl:int16)
    (htype:int32) (mode:int32) (spv:byte) (ip:int64) (cp:int64) (spp:int64)
    (p:int64) (cs:int64) (ra:int64) (c:int64) (flg:int32) (cty:int32)
    (fiv:byte) (riv:byte) (tag:byte) (ivp:int64) (ivb:byte list)
    (keyp:int64) (actx:int64) (encf:int64) (a:num) (kk:byte list)
    (cv1:num) (mx:num)
    (rcd:num->byte->byte list->byte list) (nxt:num->byte->byte list->num)
    (sa:int64) (sl:num) (bufs:int64) (iovs:(int64#int64)list) <=>
  s2n_record_write_writev_ctx2_gcc13_O2 pc tga slf tlsb ea el ev ka kl
    aeadv blkv cipv ko SEAL ct ovr mfl htype mode spv ip cp spp p cs ra c
    flg cty fiv riv tag ivp ivb keyp encf a kk mx rcd nxt sa sl /\
  s2n_record_write_writev_fields2_gcc13_O2 p sa ivp keyp /\
  !offs len cfl odata osize orc owc sv m returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~bit 17 cfl /\
     (~(c = word(pc + data_s2n_null_cipher)) ==> aeadv m actx = SOME(a,kk)) /\
     ~(conn = word 0) /\ ~(bufs = word 0) /\ ~(odata = word 0) /\
     0 < len /\ offs + len <= s2n_sendv_total_gcc13_O2 iovs /\
     LENGTH iovs < 2 EXP 31 /\ s2n_sendv_iovs_ok_gcc13_O2 iovs /\
     val owc + MIN len mx +
     (if c = word(pc + data_s2n_null_cipher) then 5 else 22) <= val osize /\
     val orc <= val owc /\ val owc <= val osize /\
     val odata + val osize <= 2 EXP 64 /\
     val odata + val owc + 5 < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 4096),4096))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size;
          bufs,16 * LENGTH iovs; odata,val osize] /\
     (~(cfg = word 0)
      ==> ALL (nonoverlapping (cfg,s2n_config_size))
           [word_sub stackpointer (word 4096),4096; tlsb,libs2n_tls_size;
            conn,s2n_connection_size]) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size;
          bufs,16 * LENGTH iovs; odata,val osize] /\
     ALL (nonoverlapping (odata,val osize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size;
          bufs,16 * LENGTH iovs] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; ea,el; ka,kl;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size;
          bufs,16 * LENGTH iovs] /\
     ALL (nonoverlapping (p,s2n_crypto_parameters_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; ea,el; ka,kl;
          cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size; bufs,16 * LENGTH iovs] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size; bufs,16 * LENGTH iovs] /\
     ALL (\r. ALL (nonoverlapping r) (s2n_sendv_data_gcc13_O2 iovs))
         [word_sub stackpointer (word 4096),4096; tlsb,libs2n_tls_size;
          odata,val osize; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; ka,kl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s = ct /\
               read X2 s = bufs /\ read W3 s = word(LENGTH iovs) /\
               read X4 s = word offs /\ read X5 s = word len /\
               read (memory :> bytes(bufs,16 * LENGTH iovs)) s =
               s2n_sendv_words_gcc13_O2 iovs /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0)
                ==> read (memory :> bytes32(word_add cfg
                      (word s2n_config__send_buffer_size_override))) s =
                    ovr) /\
               read (memory :> bytes16(word_add conn
                 (word s2n_connection__max_outgoing_fragment_length))) s =
               mfl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               spv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               word 34 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
               read (memory :> bytes(word_add conn (word 4),1748)) s =
               cv1 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytes64 p) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__hmac_alg))) s = word 0 /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher))) s =
               word(pc + data_s2n_null_cipher) /\
               read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s =
               word 0 /\
               read (memory :> bytes64(word_add
                      (word(pc + data_s2n_null_cipher))
                      (word s2n_cipher__io__stream__encrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
               read (memory :> bytes64
                      (word(pc + got_s2n_unknown_protocol_version))) s =
               word(pc + data_s2n_unknown_protocol_version) /\
               read (memory :> bytes8
                      (word(pc + data_s2n_unknown_protocol_version))) s =
               word 0 /\
               read (memory :> bytes32 c) s = cty /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__fixed_iv_size))) s = fiv /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__record_iv_size))) s = riv /\
               read (memory :> bytes8(word_add c
                      (word s2n_cipher__io__aead__tag_size))) s = tag /\
               read (memory :> bytes64(word_add c
                      (word s2n_cipher__io__aead__encrypt))) s = encf /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytes64(word_add keyp
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal))) s =
               slf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0xffffffff \/
                (?k l. read X0 s = word k /\ 0 < k /\ k <= len /\
                        val owc + l <= val osize /\
                        read (memory :> bytes(word_add conn (word 4),1748))
                             s = cv1 /\
                        read (memory :> bytes32(word_add conn
                               (word s2n_connection__out__write_cursor))) s =
                        word(val owc + l) /\
                        (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                              aead_frame aeadv blkv cipv ko m {actx} {} {}
                                         m' /\
                              (~(c = word(pc + data_s2n_null_cipher))
                               ==> aeadv m' actx = SOME(a,kk))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4096),4096);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                      memory :> bytes(word_add conn
                                 (word s2n_connection__out__write_cursor),8);
                      memory :> bytes(word_add odata (word(val owc)),
                                      val osize - val owc);
                      memory :> bytes(sa,sl);
                      memory :> bytes(ka,kl)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SENDV_WITH_OFFSET_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn bufs n offs blocked (iovs:(int64#int64)list) rc wc actual mode cpv
   spv cfl cfg fflags mfl override htype mn hs12 c0 tth rth lwe time0 act
   cv1a cv1b cv2a cv2b cv3 odata osize orc owc sendf ctx sa sl io iol eloc
   (outp:num->byte list) (intr:num->num) clk cctx fr frl
   ip cp spp cpar cs ra cip flg cty fiv riv tag ivp ivb keyp actx encf aal
   akey mst ka kl mx
   (rcd:num->byte->byte list->byte list) (nxt:num->byte->byte list->num)
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   (vw:num->num->num->num->num->bool) (ws:(int64#num)list) nn pc
   returnaddress stackpointer tga errf mmf slf tlsb ea el ev cgf.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 144 + nn <= val stackpointer /\ 4272 <= nn /\
     LENGTH iovs = n /\ n < 2 EXP 31 /\
     val c0 < 2 EXP 63 /\
     val bufs + 16 * n <= 2 EXP 64 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\
     (~(sendf = word 0)
      ==> s2n_connection_send_stuffer_send_contract_gcc13_O2 sendf 256 pc
           tga tlsb ea el ev eloc ctx io iol outp intr) /\
     vw cv1a cv1b cv2a cv2b cv3 /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev fr frl cctx cgf /\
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
     ALL (nonoverlapping (word_sub stackpointer (word(144 + nn)),144 + nn))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\ actual = word 34 /\
          val htype < 256 /\ val mn < 32 /\
          (!cv1. s2n_record_write_writev_contract2_gcc13_O2
                  (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev
                  ka kl aeadv blkv cipv ko SEAL conn (word TLS_ALERT) cfg
                  override mfl htype mode spv ip cp spp cpar cs ra cip flg cty
                  fiv riv tag ivp ivb keyp actx encf aal akey cv1 mx rcd nxt
                  sa sl) /\
          ALL (nonoverlapping (conn,s2n_connection_size))
              [word_sub stackpointer (word(144 + nn)),144 + nn;
               tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (word_sub stackpointer (word(144 + nn)),
                               144 + nn))
              [cpar,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
               ra,s2n_record_algorithm_size; cip,s2n_cipher_size; ka,kl] /\
          ALL (nonoverlapping (tlsb,libs2n_tls_size))
              [cpar,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
               ra,s2n_record_algorithm_size; cip,s2n_cipher_size; ka,kl] /\
          (~(cfg = word 0)
           ==> val cfg + s2n_config_size <= 2 EXP 64 /\
               ALL (nonoverlapping (cfg,s2n_config_size))
                [word_sub stackpointer (word(144 + nn)),144 + nn;
                 tlsb,libs2n_tls_size; conn,s2n_connection_size])) /\
     (~(conn = word 0) /\ ~(blocked = word 0)
      ==> ~(odata = word 0) /\
          val orc <= val owc /\ val owc <= val osize /\
          val odata + val osize <= 2 EXP 64 /\
          24 <= val osize /\ 22 + mx <= val osize /\
          ~bit 17 cfl /\
          (~(cip = word(pc + data_s2n_null_cipher))
           ==> aeadv mst actx = SOME(aal,akey)) /\
          s2n_sendv_iovs_ok_gcc13_O2 iovs /\
          (!cv1. s2n_sendv_writev_contract2_gcc13_O2
                  (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev
                  ka kl aeadv blkv cipv ko SEAL conn
                  (word TLS_APPLICATION_DATA) cfg override mfl htype mode spv
                  ip cp spp cpar cs ra cip flg cty fiv riv tag ivp ivb keyp
                  actx encf aal akey cv1 mx rcd nxt sa sl bufs iovs) /\
          PAIRWISE nonoverlapping
           [word_sub stackpointer (word(144 + nn)),144 + nn;
            tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
            cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4;
            ka,kl; cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
            cip,s2n_cipher_size; fr,frl; bufs,16 * n] /\
          ALLPAIRS nonoverlapping
           [word_sub stackpointer (word(144 + nn)),144 + nn;
            tlsb,libs2n_tls_size; conn,s2n_connection_size; odata,val osize;
            cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4;
            ka,kl; fr,frl; bufs,16 * n]
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el] /\
          ALLPAIRS nonoverlapping
           [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
            cip,s2n_cipher_size]
           [word 0,1; word pc,libs2n_size; ea,el] /\
          (~(cfg = word 0)
           ==> ALL (nonoverlapping (cfg,s2n_config_size))
                [odata,val osize; cpar,s2n_crypto_parameters_size; io,iol;
                 eloc,4; blocked,4; ka,kl; cs,s2n_cipher_suite_size;
                 ra,s2n_record_algorithm_size; cip,s2n_cipher_size; fr,frl;
                 bufs,16 * n] /\
               ALL (nonoverlapping (cfg,s2n_config_size)) ws) /\
          ALL (\r. ALL (nonoverlapping r) (s2n_sendv_data_gcc13_O2 iovs))
              [word_sub stackpointer (word(144 + nn)),144 + nn;
               tlsb,libs2n_tls_size; odata,val osize; conn,s2n_connection_size;
               cpar,s2n_crypto_parameters_size; ka,kl] /\
          ALL (\r. ALL (nonoverlapping r) ws)
              (CONS (word_sub stackpointer (word(144 + nn)),144 + nn)
               (CONS (word pc,libs2n_size)
                (CONS (word(pc + libs2n_data),libs2n_data_size)
                 (CONS (ea,el)
                  (s2n_sendv_kept_gcc13_O2 conn bufs n cpar cs ra cip ka
                     kl)))))) /\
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
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
               read (memory :> bytes64 cpar) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = cip /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__hmac_alg))) s = word 0 /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher))) s =
               word(pc + data_s2n_null_cipher) /\
               read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s =
               word 0 /\
               read (memory :> bytes64(word_add
                      (word(pc + data_s2n_null_cipher))
                      (word s2n_cipher__io__stream__encrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
               read (memory :> bytes64
                      (word(pc + got_s2n_unknown_protocol_version))) s =
               word(pc + data_s2n_unknown_protocol_version) /\
               read (memory :> bytes8
                      (word(pc + data_s2n_unknown_protocol_version))) s =
               word 0 /\
               read (memory :> bytes32 cip) s = cty /\
               read (memory :> bytes8(word_add cip
                      (word s2n_cipher__io__aead__fixed_iv_size))) s = fiv /\
               read (memory :> bytes8(word_add cip
                      (word s2n_cipher__io__aead__record_iv_size))) s = riv /\
               read (memory :> bytes8(word_add cip
                      (word s2n_cipher__io__aead__tag_size))) s = tag /\
               read (memory :> bytes64(word_add cip
                      (word s2n_cipher__io__aead__encrypt))) s = encf /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytes64(word_add keyp
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal))) s =
               slf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = mst)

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
                else read X0 s = word 0xffffffffffffffff \/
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
                            memory :> bytes(ka,kl);
                            memory :> bytes(fr,frl)] ,,
                 MAYCHANGE (MAP (\r. memory :> bytes r) ws)))`;;

let S2N_SENDV_WITH_OFFSET_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SENDV_WITH_OFFSET_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
