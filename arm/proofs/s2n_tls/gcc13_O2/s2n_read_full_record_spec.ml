(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_read_full_record(conn, record_type, isSSLv2) in the image reads one   *)
(* record (RFC 8446, 5.1) from the peer of the struct s2n_connection at conn *)
(* into its stuffers: the 5-byte header into header_in (whose blob is the    *)
(* connection's 5-byte array header_in_data), the fragment into in (a view   *)
(* of the bytes received into buffer_in), and then has it parsed. It first   *)
(* clears the 32-bit word at isSSLv2; with the kTLS receive flag set (bit 18 *)
(* of the 32-bit word cfl at conn) it tail-calls s2n_ktls_read_full_record,  *)
(* which the statement excludes. If the 32-bit in_status of the connection   *)
(* is 1, the byte at record_type becomes 23 (application_data) and the       *)
(* result is 0. Otherwise, with hwc the write cursor of header_in (hhwm its  *)
(* high water mark), hb its hwc bytes (a partial header from an earlier      *)
(* call), ub the bytes left to read in buffer_in (bdata, bsize, brc, bwc,    *)
(* bhwm and bfl are the data pointer and the size of its blob, its read and  *)
(* write cursors, its high water mark and the byte of its flags) and inp st  *)
(* the input of the receive callback (as in                                  *)
(* s2n_connection_recv_stuffer_spec.ml), the stream S of the record is       *)
(* APPEND hb (APPEND ub (inp st)):                                           *)
(*                                                                           *)
(*  - s2n_stuffer_reread(header_in); if fewer than 5 header bytes are there, *)
(*    s2n_recv_buffer_in(conn, 5 - hwc) makes buffer_in hold them (receiving *)
(*    bytes if needed) and s2n_stuffer_copy moves them (or as many as there  *)
(*    are) to header_in; if they are not all there, the result is -1, with   *)
(*    the bytes received kept in header_in;                                  *)
(*  - a header whose first byte has bit 7 set is the header of an SSL 2.0    *)
(*    CLIENT-HELLO (s2n_sslv2_record_header_parse, isSSLv2 set to 1): the    *)
(*    statement excludes it (its content type t has bit 7 clear);            *)
(*  - otherwise s2n_record_header_parse(conn, h) parses the header           *)
(*    CONS t (APPEND (tls_u16 v) (tls_u16 len)) into a local h; if it fails  *)
(*    (once the version is established, for a content type other than 20 to  *)
(*    23 or a version that is not the negotiated one), the error blinding    *)
(*    s2n_connection_apply_error_blinding is applied to the connection and   *)
(*    the result is -1; if it succeeds, t is stored at record_type;          *)
(*  - the fragment: unless len is not 0 and len bytes are already in in (not *)
(*    covered here: the statement assumes that in has no bytes left to       *)
(*    read), s2n_stuffer_rewind_read(buffer_in, 0),                          *)
(*    s2n_recv_buffer_in(conn, len) and                                      *)
(*    s2n_recv_in_init(conn, min(bytes in buffer_in, len), len) make in the  *)
(*    view of the len bytes of the fragment; if they are not all there, the  *)
(*    result is -1 (with in holding those received);                         *)
(*  - with isSSLv2 still 0, s2n_early_data_is_trial_decryption_allowed tells *)
(*    whether a record that fails to decrypt may be skipped as early data;   *)
(*    then s2n_record_parse(conn) (s2n_record_parse_spec.ml) removes the     *)
(*    protection of the record, for the null cipher of the records before    *)
(*    the keys are established or an AEAD cipher of TLS 1.3, with the crypto *)
(*    parameters p that it chooses (s2n_record_parse_params_gcc13_O2: the    *)
(*    initial ones ip for a TLS 1.3 change_cipher_spec or alert before the   *)
(*    handshake is complete, otherwise the server's spp for a client and the *)
(*    client's cp for a server) and the fields of the peer in p (the IV ivb  *)
(*    at ivp, the MAC state at mac, the sequence number seq at seqp and the  *)
(*    session key at key, whose AEAD context actx has an algorithm a (not 0) *)
(*    and the key k). If it fails, the result is -1:                         *)
(*    S2N_ERR_EARLY_DATA_TRIAL_DECRYPT if trial decryption is allowed, and   *)
(*    otherwise after the error blinding. If it succeeds, the fragment ct    *)
(*    gives the plaintext pt (s2n_read_full_record_open_gcc13_O2 below: ct   *)
(*    itself for the null cipher, and the plaintext that the AEAD primitive  *)
(*    OPEN gives for the nonce tls_record_nonce ivb (tls_num seq) and the    *)
(*    header as additional data otherwise; RFC 8446, 5.2 and 5.3), the       *)
(*    sequence number is incremented, in_status becomes 1 and in holds pt    *)
(*    from its start. If the protocol version is TLS 1.3 (34) and t is       *)
(*    application_data, s2n_tls13_parse_record_type takes the inner content  *)
(*    type off pt (see s2n_tls13_parse_record_type_spec.ml) and gives the    *)
(*    result; otherwise the result is 0.                                     *)
(*                                                                           *)
(* The outcome is stated with the number m of bytes received from the input, *)
(* and n = hwc + (bwc - brc) + m, the bytes of the stream that are there:    *)
(* n < 5 (the header is incomplete), a failed parse of the header,           *)
(* n < 5 + len (the fragment is incomplete), or the whole record (exactly    *)
(* the record's bytes are received when some are, unless recv_buffering, bit *)
(* 21 of cfl, is set) followed by s2n_record_parse. When the header or the   *)
(* fragment is incomplete, the receive failed: read_closed is then 1 (the    *)
(* end of the input) or unchanged, and s2n_read_in_bytes has set the error   *)
(* code (S2N_ERR_CLOSED, S2N_ERR_IO_BLOCKED or S2N_ERR_IO), which the        *)
(* statement does not give: the specs of the calls after the receive         *)
(* (s2n_stuffer_copy, s2n_recv_in_init) allow them to change the TLS block.  *)
(* After a successful s2n_record_parse the statement gives the state of the  *)
(* connection: header_in holds the header (read cursor 0, write cursor and   *)
(* high water mark 5); buffer_in has its read cursor after the record, its   *)
(* write cursor after the bytes received and its tainted flag set, and the  *)
(* bytes of the stream after the record (if any were received) are left to   *)
(* read in it; in is the view of the len bytes of the record in buffer_in    *)
(* (high water mark len, tainted, holding the content from its start);       *)
(* wire_bytes_in has grown by m, read_closed is unchanged, in_status is 1;   *)
(* and the other bytes of the connection (the regions cr0 to cr9, between   *)
(* those fields and the bytes of the version of the first record, which      *)
(* s2n_record_header_parse may record) are unchanged.                        *)
(*                                                                           *)
(* The length of the record: s2n_record_header_parse accepts any len up to   *)
(* 2^16 - 1, and s2n_read_full_record does not check it either: a record     *)
(* longer than 2^14 + 256 is read in full (if buffer_in has room for it) and *)
(* handed to s2n_record_parse. With the null cipher, a plaintext record of   *)
(* up to 17535 bytes is accepted (s2n_record_parse_stream_spec.ml); with an  *)
(* AEAD cipher, s2n_tls13_aead_aad_init rejects a len above 2^14 + 256 (RFC  *)
(* 8446, 5.2), and for TLS 1.3 application data                              *)
(* s2n_tls13_parse_record_type rejects, with                                 *)
(* S2N_ERR_MAX_INNER_PLAINTEXT_SIZE, a plaintext of more than 2^14 + 17      *)
(* bytes and a content of more than 2^14 bytes. So no check of this function *)
(* or of its callees gives the record_overflow that RFC 8446 (5.1) asks for  *)
(* on a TLSPlaintext longer than 2^14.                                       *)
(*                                                                           *)
(* Out of scope and given by a contract: the error blinding                  *)
(* (s2n_connection_apply_error_blinding), which the function applies to the  *)
(* connection after a failed parse of the header or of the record (not after *)
(* the error of trial decryption of early data) and which may sleep. The     *)
(* contract is s2n_blinding_contract_gcc13_O2 of                             *)
(* s2n_connection_apply_error_blinding_spec.ml, which the code of that       *)
(* function meets for every connection, configuration and clock              *)
(* (S2N_BLINDING_CONTRACT_DISCHARGE in                                       *)
(* s2n_contracts_discharged_blinding.ml). Like the theorem of that file, it  *)
(* takes the contracts of the library functions that the code calls: the     *)
(* monotonic clock callback clk of the configuration (called with the        *)
(* context cctx; its own region is the errno location (eloc,4), as for the   *)
(* default clock, and the slot of the GOT of clock_gettime, which holds cgf  *)
(* and which the default clock reads, is a fact of the precondition),        *)
(* nanosleep and RAND_public_bytes (with their GOT slots nsf and rpf and the *)
(* decoder rko of AWS-LC's region), and the contract                         *)
(* s2n_public_random_contract_gcc13_O2 of s2n_public_random, which has no    *)
(* proof: the rejection loop of that function ends only if the random        *)
(* generator does not return rejected numbers for ever, so that a final      *)
(* claim that rests on this statement needs that hypothesis (an environment  *)
(* hypothesis of the final theorem, CONTRACT_AUDIT.md).                      *)
(*                                                                           *)
(* The statement fixes what the contract reads: the configuration at cfg     *)
(* (the pointer at s2n_connection__config, not NULL, with its monotonic      *)
(* clock callback clk and the context cctx of the callback), the high water  *)
(* mark ihwm of the stuffer in (at most its size isize), and the GOT slots   *)
(* of nanosleep and of RAND_public_bytes. The regions that the contract      *)
(* needs apart are stated apart: the configuration (cfg,s2n_config_size)     *)
(* from the stack, the TLS block, the connection, the data of buffer_in, the *)
(* crypto parameters, AWS-LC's region, the callbacks' region, errno, the     *)
(* record type, isSSLv2 and the data of in (it is not required apart from    *)
(* the image, in which a configuration may lie), and the data of in from the *)
(* TLS block, the connection, AWS-LC's region and errno. The frame of the    *)
(* contract is precise (the TLS block and the stack, the delay, the timer,   *)
(* the two close flags and the 13 bytes of in from its read cursor in the    *)
(* connection, the data of in up to its high water mark, the clock's region  *)
(* and AWS-LC's region): it adds nothing to the frame of the statement. The  *)
(* contract that the earlier version of this statement took,                 *)
(* s2n_read_full_record_blinding_contract_gcc13_O2 below, fixes nothing of   *)
(* the connection or of the environment and is not met by the code           *)
(* (CONTRACT_AUDIT.md): it stays defined, and s2n_shutdown still takes it.   *)
(*                                                                           *)
(* The statement takes the assumptions of the theorem of s2n_record_parse    *)
(* (the contracts of the AEAD decryption and of AWS-LC's digest functions,   *)
(* the tables of the handshake state, the relocated slots of                 *)
(* s2n_null_cipher, s2n_evp_hash and the GOT, the HMAC state for the null    *)
(* cipher; CBC, composite and other stream ciphers and TLS 1.2 AEAD are      *)
(* excluded as there), and assumes: no kTLS, no SSL 2.0 header, record_type  *)
(* not NULL, header_in on the 5 bytes header_in_data with at most 5 bytes,   *)
(* in with no bytes left to read and not alloced, buffer_in valid with its   *)
(* data and room after its read cursor for the rest of the record (brc + (5  *)
(* - hwc) + len <= bsize, so that s2n_stuffer_shift is not called), the      *)
(* conditions of s2n_early_data_is_trial_decryption_allowed, and that the    *)
(* regions written are disjoint. It uses 96 bytes of stack for its frame and *)
(* 4528 more for its callees (s2n_record_parse), below a stack pointer of at *)
(* least 4624.                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reread_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_copy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_header_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_in_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_is_trial_decryption_allowed_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_parse_record_type_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_read_full_record"; "s2n_record_parse";
   "s2n_connection_apply_error_blinding"; "s2n_stuffer_rewind_read";
   "s2n_connection_size"; "s2n_connection__in_status";
   "s2n_connection__header_in_data"; "s2n_connection__header_in";
   "s2n_connection__header_in__blob__size";
   "s2n_connection__header_in__read_cursor";
   "s2n_connection__header_in__write_cursor";
   "s2n_connection__header_in__high_water_mark";
   "s2n_connection__buffer_in"; "s2n_connection__buffer_in__blob__size";
   "s2n_connection__buffer_in__read_cursor";
   "s2n_connection__buffer_in__write_cursor";
   "s2n_connection__buffer_in__high_water_mark";
   "s2n_connection__buffer_in__alloced";
   "s2n_connection__in"; "s2n_connection__in__blob__size";
   "s2n_connection__in__blob__allocated";
   "s2n_connection__in__blob__growable";
   "s2n_connection__in__read_cursor"; "s2n_connection__in__write_cursor";
   "s2n_connection__in__high_water_mark";
   "s2n_connection__in__alloced"; "s2n_connection__in__tainted";
   "s2n_connection__recv";
   "s2n_connection__recv_io_context"; "s2n_connection__wire_bytes_in";
   "s2n_connection__read_closed"; "s2n_connection__actual_protocol_version";
   "s2n_connection__actual_protocol_version_established";
   "s2n_connection__early_data_state"; "s2n_connection__mode";
   "s2n_connection__initial"; "s2n_connection__client";
   "s2n_connection__server";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_crypto_parameters_size";
   "s2n_crypto_parameters__client_implicit_iv";
   "s2n_crypto_parameters__server_implicit_iv";
   "s2n_crypto_parameters__client_record_mac";
   "s2n_crypto_parameters__server_record_mac";
   "s2n_crypto_parameters__client_sequence_number";
   "s2n_crypto_parameters__server_sequence_number";
   "s2n_crypto_parameters__client_key"; "s2n_crypto_parameters__server_key";
   "s2n_cipher_suite_size"; "s2n_cipher_suite__record_alg";
   "s2n_record_algorithm_size"; "s2n_record_algorithm__flags";
   "s2n_cipher_size"; "s2n_cipher__io__stream__decrypt";
   "s2n_cipher__io__aead__fixed_iv_size";
   "s2n_cipher__io__aead__record_iv_size";
   "s2n_cipher__io__aead__tag_size"; "s2n_cipher__io__aead__decrypt";
   "s2n_session_key__evp_aead_ctx"; "s2n_stream_cipher_null_endecrypt";
   "data_s2n_null_cipher"; "got_s2n_null_cipher"; "data_s2n_evp_hash";
   "s2n_hash__copy"; "s2n_hash__update"; "s2n_hash__digest";
   "s2n_evp_hash_copy"; "s2n_evp_hash_update"; "s2n_evp_hash_digest";
   "data_tls13_handshakes"; "data_tls13_state_machine"; "data_handshakes";
   "data_state_machine"; "libs2n_data"; "libs2n_data_size";
   "got_errno_location"; "got_memmove"; "got_memset";
   "got_EVP_MD_CTX_md"; "got_EVP_MD_CTX_size"; "got_EVP_DigestFinal_ex";
   "got_EVP_DigestFinalXOF"; "got_EVP_MD_CTX_copy_ex";
   "got_EVP_DigestUpdate"; "got_EVP_AEAD_CTX_open";
   "S2N_TLS13"; "TLS_APPLICATION_DATA"; "S2N_SERVER"; "APPLICATION_DATA";
   "S2N_ERR_CLOSED"; "S2N_ERR_IO_BLOCKED"; "S2N_ERR_IO";
   "S2N_ERR_EARLY_DATA_TRIAL_DECRYPT"; "S2N_ERR_MAX_INNER_PLAINTEXT_SIZE";
   "S2N_ERR_STUFFER_OUT_OF_DATA"; "s2n_public_random"; "got_nanosleep";
   "got_RAND_public_bytes"; "got_clock_gettime"; "s2n_config_size";
   "s2n_config__monotonic_clock"; "s2n_config__monotonic_clock_ctx";
   "s2n_connection__config"];;

let () = assert (layout "s2n_connection__client" = 576 &&
                 layout "s2n_connection__server" = 584 &&
                 layout "s2n_connection__header_in_data" = 1624 &&
                 layout "s2n_connection__header_in__read_cursor" = 1656 &&
                 layout "s2n_connection__header_in__high_water_mark" = 1664 &&
                 layout "s2n_connection__header_in__alloced" = 1668 &&
                 layout "s2n_connection__buffer_in" = 1672 &&
                 layout "s2n_connection__buffer_in__read_cursor" = 1696 &&
                 layout "s2n_connection__buffer_in__alloced" = 1708 &&
                 layout "s2n_connection__in" = 1712 &&
                 layout "s2n_connection__out" = 1752 &&
                 layout "s2n_connection__in_status" = 1792 &&
                 layout "s2n_connection__wire_bytes_in" = 2096 &&
                 layout "s2n_connection__read_closed" = 2120 &&
                 layout
                  "s2n_connection__client_hello__legacy_record_version" =
                 3585 &&
                 layout
                  "s2n_connection__client_hello__record_version_recorded" =
                 3586 &&
                 layout "s2n_connection_size" = 4280);;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_connection_apply_error_blinding at f when the guard   *)
(* at its argument holds conn (the error blinding of the connection after an *)
(* error: it may kill the connection and sleep): it returns, using at most n *)
(* bytes of stack and changing at most the connection, the blob of in, the   *)
(* TLS block and the region (sa,sl). The statement below no longer takes it: *)
(* the code does not meet it (its precondition fixes nothing of the          *)
(* connection or of the environment of the callee, which follows the         *)
(* configuration to the clock callback and calls RAND_public_bytes and       *)
(* nanosleep through GOT slots, and its frame lacks AWS-LC's region and      *)
(* errno), and the statement takes s2n_blinding_contract_gcc13_O2 of         *)
(* s2n_connection_apply_error_blinding_spec.ml instead. It stays defined for *)
(* the statement of s2n_shutdown (s2n_shutdown_spec.ml), which still takes   *)
(* it.                                                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_read_full_record_blinding_contract_gcc13_O2 = new_definition
 `s2n_read_full_record_blinding_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (conn:int64)
    (sa:int64) (sl:num) <=>
  !guard idata isize returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; conn,s2n_connection_size;
          idata,val isize; sa,sl; guard,8] /\
     ALLPAIRS nonoverlapping
         [tlsb,libs2n_tls_size; conn,s2n_connection_size; idata,val isize;
          sa,sl]
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; guard,8]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = guard /\
               read (memory :> bytes64 guard) s = conn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__in))) s = idata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s = isize /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(idata,val isize);
                      memory :> bytes(sa,sl)])`;;

(* ------------------------------------------------------------------------- *)
(* The plaintext pt of the fragment ct of a record with the header           *)
(* CONS t (APPEND (tls_u16 v) (tls_u16 len)) after a successful              *)
(* s2n_record_parse with the cipher c (and the crypto state of AWS-LC from m *)
(* to m'): for s2n_null_cipher, a record of type other than 23 and of at     *)
(* most 17535 bytes, ct itself (the MAC contexts ictx and octx having been   *)
(* used); for an AEAD cipher, a record of type 23 with the version 0x0303 of *)
(* 16 to 2^14 + 256 bytes, the plaintext that OPEN gives for the algorithm a *)
(* and the key k of the context actx (still with them), the nonce of RFC     *)
(* 8446, 5.3 for the IV ivb and the sequence number seq, the header as       *)
(* additional data and ct (s2n_record_parse_aead_spec.ml).                   *)
(* ------------------------------------------------------------------------- *)

let s2n_read_full_record_open_gcc13_O2 = new_definition
 `s2n_read_full_record_open_gcc13_O2
    (pc:num) (c:int64) (t:byte) (v:int16) (len:int16) (ct:byte list)
    (ivb:byte list) (seq:byte list) (a:num) (k:byte list) (actx:int64)
    (ictx:int64) (octx:int64)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
    (OPEN:num->byte list->byte list->byte list->byte list->
          (byte list)option)
    (mdr:num->int64->num->byte list->bool) (m:num) (m':num)
    (pt:byte list) <=>
    if c = word(pc + data_s2n_null_cipher) then
      ~(t = word 23) /\ val len <= 17535 /\ pt = ct /\
      s2n_hmac_frame mdr ko m [ictx; octx] m'
    else
      16 <= val len /\ t = word 23 /\ v = word 0x303 /\ val len <= 0x4100 /\
      aeadv m' actx = SOME(a,k) /\
      aead_frame aeadv blkv cipv ko m {actx} {} {} m' /\
      LENGTH pt = val len - 16 /\
      OPEN a k (tls_record_nonce ivb (tls_num seq))
           (CONS t (APPEND (tls_u16 v) (tls_u16 len))) ct = SOME pt`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn rt ssl2 cfl isv hwc hhwm hb bdata bsize brc bwc bhwm bfl ub idata
   isize ic ifl recvf ctx wb rcl est apv eds mode sm htype mn hs12 sm12 hc
   ip cp spp p cs ra c flg ivp mac seqp key ivb seq actx decf ictx ikctx
   octx okctx mkey mds (H:num->byte list->byte list) HL a k t v len
   st cr0 cr1 cr2 cr3 cr4 cr5 cr6 cr7 cr8 cr9 pc returnaddress stackpointer
   tga errf eloc mmf msf mdf szf fnf xff cpf duf opf sk ka kl nsf rpf cfg
   clk cctx ihwm
   (mdr:num->int64->num->byte list->bool)
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (rko:num->R)
   (OPEN:num->byte list->byte list->byte list->byte list->
         (byte list)option)
   am tlsb ea el ev io iol inp intr cgf.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(recvf = word 0)
      ==> s2n_connection_recv_stuffer_recv_contract_gcc13_O2 recvf 256 pc
           tga tlsb ea el ev eloc ctx io iol inp intr) /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev eloc 4 cctx cgf /\
     nanosleep_contract nsf ea el ev 4016 /\
     rand_public_bytes_contract rpf ea el ev 3904 ka kl rko /\
     s2n_public_random_contract_gcc13_O2 (word(pc + s2n_public_random)) pc
      tga rpf 3904 ka kl rko tlsb ea el ev /\
     s2n_blinding_contract_gcc13_O2
      (word(pc + s2n_connection_apply_error_blinding)) pc tga msf nsf rpf
      tlsb ea el ev conn cfg clk cctx eloc 4 ka kl rko cgf /\
     (c = word(pc + data_s2n_null_cipher)
      ==> evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
          evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
          evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
          evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
          evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
          evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
          sk <= 4032 /\ ~(val apv = 30)) /\
     (~(c = word(pc + data_s2n_null_cipher))
      ==> s2n_record_parse_aead_decrypt_contract_gcc13_O2 decf 4096 pc tga
            opf tlsb ea el ev ka kl aeadv blkv cipv ko OPEN /\
          bit 2 flg /\ ~bit 0 flg /\ aeadv am actx = SOME(a,k) /\ ~(a = 0)) /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(cfg = word 0) /\ val cfg + s2n_config_size <= 2 EXP 64 /\
     val ihwm <= val isize /\
     ~(rt = word 0) /\ ~bit 18 cfl /\
     val hwc <= val hhwm /\ val hhwm <= 5 /\
     ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsize /\
     (val brc + 5) - val hwc + val(len:int16) <= val bsize /\
     ~bit 0 ifl /\ ~bit 7 t /\
     (5 <= LENGTH(APPEND hb (APPEND ub (inp st)))
      ==> SUB_LIST(0,5) (APPEND hb (APPEND ub (inp st))) =
          CONS t (APPEND (tls_u16 v) (tls_u16 len))) /\
     val htype < 256 /\ val mn < 32 /\
     (~(sm = word 2)
      ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
            (val mn) <= APPLICATION_DATA) /\
     (s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12 (val htype) (val mn) \/
      bit 20 cfl <=> hc) /\
     s2n_record_parse_params_gcc13_O2 apv t hc mode ip cp spp = p /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_implicit_iv
       s2n_crypto_parameters__server_implicit_iv = ivp /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_record_mac
       s2n_crypto_parameters__server_record_mac = mac /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_sequence_number
       s2n_crypto_parameters__server_sequence_number = seqp /\
     s2n_record_parse_peer_gcc13_O2 mode p
       s2n_crypto_parameters__client_key
       s2n_crypto_parameters__server_key = key /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1;
       ssl2,4] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize;
       p,s2n_crypto_parameters_size; ka,kl; idata,val isize;
       io,iol; eloc,4; rt,1; ssl2,4]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize;
       p,s2n_crypto_parameters_size; ka,kl; io,iol; eloc,4; rt,1; ssl2,4]
      [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
       c,s2n_cipher_size] /\
     nonoverlapping (word_sub stackpointer (word 4624),4624) (word 0,1) /\
     nonoverlapping (conn,s2n_connection_size) (word 0,1) /\
     nonoverlapping (p,s2n_crypto_parameters_size) (word 0,1) /\
     ALL (nonoverlapping (idata,val isize))
      [word_sub stackpointer (word 4624),4624; io,iol; rt,1; ssl2,4;
       tlsb,libs2n_tls_size; conn,s2n_connection_size; ka,kl; eloc,4] /\
     ALL (nonoverlapping (cfg,s2n_config_size))
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize;
       p,s2n_crypto_parameters_size; ka,kl; idata,val isize; io,iol; eloc,4;
       rt,1; ssl2,4]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_read_full_record) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = rt /\ read X2 s = ssl2 /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in_status))) s = isv /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__header_in))) s =
               word_add conn (word s2n_connection__header_in_data) /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__blob__size))) s =
               word 5 /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__write_cursor))) s =
               hwc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__high_water_mark))) s =
               hhwm /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__header_in_data),val hwc)) s =
               hb /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__buffer_in))) s = bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__read_cursor))) s =
               brc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__write_cursor))) s =
               bwc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__buffer_in__high_water_mark))) s =
               bhwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__buffer_in__alloced))) s = bfl /\
               read (memory :> bytelist(word_add bdata (word(val brc)),
                                        val bwc - val brc)) s = ub /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__in))) s = idata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s = isize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__read_cursor))) s = ic /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__write_cursor))) s = ic /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__in__alloced))) s = ifl /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__high_water_mark))) s =
               ihwm /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               read (memory :> bytes64(word_add cfg
                      (word s2n_config__monotonic_clock))) s = clk /\
               read (memory :> bytes64(word_add cfg
                      (word s2n_config__monotonic_clock_ctx))) s = cctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv))) s = recvf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = ctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_in))) s = wb /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__read_closed))) s = rcl /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__actual_protocol_version_established)))
                    s = est /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               apv /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__early_data_state))) s = eds /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__initial))) s = ip /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__client))) s = cp /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__server))) s = spp /\
               read (memory :> bytes(conn,576)) s = cr0 /\
               read (memory :> bytes(word_add conn (word 592),1032)) s =
               cr1 /\
               read (memory :> bytes(word_add conn (word 1629),27)) s =
               cr2 /\
               read (memory :> bytes(word_add conn (word 1668),28)) s =
               cr3 /\
               read (memory :> bytes(word_add conn (word 1709),3)) s =
               cr4 /\
               read (memory :> bytes(word_add conn (word 1752),40)) s =
               cr5 /\
               read (memory :> bytes(word_add conn (word 1796),300)) s =
               cr6 /\
               read (memory :> bytes(word_add conn (word 2104),16)) s =
               cr7 /\
               read (memory :> bytes(word_add conn (word 2124),1461)) s =
               cr8 /\
               read (memory :> bytes(word_add conn (word 3587),693)) s =
               cr9 /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_tls13_state_machine),504))
                    s =
               num_of_wordlist(tls13_state_machine_gcc13_O2 pc) /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes(word(pc + data_state_machine),504)) s =
               sm12 /\
               read (memory :> bytes64 p) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
               read (memory :> bytes32(word_add ra
                      (word s2n_record_algorithm__flags))) s = flg /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher))) s =
               word(pc + data_s2n_null_cipher) /\
               read (memory :> bytes32(word(pc + data_s2n_null_cipher))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_null_cipher +
                      s2n_cipher__io__stream__decrypt))) s =
               word(pc + s2n_stream_cipher_null_endecrypt) /\
               (~(c = word(pc + data_s2n_null_cipher))
                ==> read (memory :> bytes32 c) s = word 2 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__fixed_iv_size))) s =
                    word 12 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__record_iv_size))) s =
                    word 0 /\
                    read (memory :> bytes8(word_add c
                           (word s2n_cipher__io__aead__tag_size))) s =
                    word 16 /\
                    read (memory :> bytes64(word_add c
                           (word s2n_cipher__io__aead__decrypt))) s = decf) /\
               (c = word(pc + data_s2n_null_cipher)
                ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H am mac ictx ikctx octx
                      okctx 0 mkey s) /\
               read (memory :> bytelist(ivp,12)) s = ivb /\
               read (memory :> bytelist(seqp,8)) s = seq /\
               read (memory :> bytes64(word_add key
                      (word s2n_session_key__evp_aead_ctx))) s = actx /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_errno_location))) s =
               errf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_nanosleep))) s = nsf /\
               read (memory :> bytes64(word(pc + got_RAND_public_bytes))) s =
               rpf /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_open))) s =
               opf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = am)
          (\s. read PC s = returnaddress /\
               read (memory :> bytes32 ssl2) s = word 0 /\
               (if isv = word 1 then
                  read X0 s = word 0 /\
                  read (memory :> bytes8 rt) s = word TLS_APPLICATION_DATA
                else
                  ?m. m <= LENGTH(inp st) /\
                      inp(read (memory :> bytes(io,iol)) s) =
                      SUB_LIST(m,LENGTH(inp st) - m) (inp st) /\
                      (if val hwc + (val bwc - val brc) + m < 5 then
                         read X0 s = word 0xffffffff /\
                         read (memory :> bytes32(word_add conn
                           (word s2n_connection__header_in__write_cursor))) s =
                         word(val hwc + (val bwc - val brc) + m) /\
                         read (memory :> bytelist(word_add conn
                                (word s2n_connection__header_in_data),
                                val hwc + (val bwc - val brc) + m)) s =
                         APPEND hb (APPEND ub (SUB_LIST(0,m) (inp st))) /\
                         read (memory :> bytes32(word_add conn
                           (word s2n_connection__buffer_in__read_cursor))) s =
                         word(val bwc + m) /\
                         read (memory :> bytes32(word_add conn
                           (word s2n_connection__buffer_in__write_cursor))) s =
                         word(val bwc + m) /\
                         (read (memory :> bytes32(word_add conn
                            (word s2n_connection__read_closed))) s = word 1 \/
                          read (memory :> bytes32(word_add conn
                            (word s2n_connection__read_closed))) s = rcl)
                       else if ~(est = word 0) /\
                               ~(20 <= val t /\ val t <= 23) \/
                               ~(est = word 0) /\
                               ~(s2n_record_version_gcc13_O2 v =
                                 (if val apv <= 33 then apv else word 33))
                       then read X0 s = word 0xffffffff
                       else if val hwc + (val bwc - val brc) + m <
                               5 + val len then
                         read X0 s = word 0xffffffff /\
                         read (memory :> bytes8 rt) s = t /\
                         read (memory :> bytes64(word_add conn
                                (word s2n_connection__in))) s =
                         word_add bdata (word((val brc + 5) - val hwc)) /\
                         read (memory :> bytes32(word_add conn
                                (word s2n_connection__in__blob__size))) s =
                         word_zx len /\
                         read (memory :> bytes32(word_add conn
                                (word s2n_connection__in__read_cursor))) s =
                         word 0 /\
                         read (memory :> bytes32(word_add conn
                                (word s2n_connection__in__write_cursor))) s =
                         word((val hwc + (val bwc - val brc) + m) - 5) /\
                         read (memory :> bytelist(word_add bdata
                                (word((val brc + 5) - val hwc)),
                                (val hwc + (val bwc - val brc) + m) - 5)) s =
                         SUB_LIST(5,(val hwc + (val bwc - val brc) + m) - 5)
                          (APPEND hb (APPEND ub (inp st))) /\
                         read (memory :> bytes32(word_add conn
                           (word s2n_connection__buffer_in__read_cursor))) s =
                         word(val bwc + m) /\
                         read (memory :> bytes32(word_add conn
                           (word s2n_connection__buffer_in__write_cursor))) s =
                         word(val bwc + m) /\
                         (read (memory :> bytes32(word_add conn
                            (word s2n_connection__read_closed))) s = word 1 \/
                          read (memory :> bytes32(word_add conn
                            (word s2n_connection__read_closed))) s = rcl)
                       else
                         (~bit 21 cfl /\ ~(m = 0)
                          ==> val hwc + (val bwc - val brc) + m =
                              5 + val len) /\
                         (read X0 s = word 0xffffffff /\
                          (eds = word 4 /\ t = word TLS_APPLICATION_DATA /\
                           mode = word S2N_SERVER /\
                           ~(s2n_conn_message_type_gcc13_O2 sm hs12
                              (val htype) (val mn) = APPLICATION_DATA)
                           ==> read (memory :> bytes32
                                  (word_add tlsb (word tls_s2n_errno))) s =
                               word S2N_ERR_EARLY_DATA_TRIAL_DECRYPT) \/
                          ?pt am'.
                           s2n_read_full_record_open_gcc13_O2 pc c t v len
                            (SUB_LIST(5,val len)
                              (APPEND hb (APPEND ub (inp st))))
                            ivb seq a k actx ictx octx aeadv blkv cipv ko
                            OPEN mdr am am' pt /\
                           read (memory :> bytes(ka,kl)) s = am' /\
                           (c = word(pc + data_s2n_null_cipher)
                            ==> s2n_hmac_keyed_gcc13_O2 pc mds mdr H am' mac
                                  ictx ikctx octx okctx 0 mkey s) /\
                           tls_num seq + 1 < 2 EXP 64 /\
                           read (memory :> bytelist(seqp,8)) s =
                           tls_uint 8 (tls_num seq + 1) /\
                           read (memory :> bytes32(word_add conn
                                  (word s2n_connection__in_status))) s =
                           word 1 /\
                           read (memory :> bytes32(word_add conn
                             (word s2n_connection__header_in__read_cursor)))
                                s = word 0 /\
                           read (memory :> bytes32(word_add conn
                             (word s2n_connection__header_in__write_cursor)))
                                s = word 5 /\
                           read (memory :> bytes32(word_add conn
                            (word s2n_connection__header_in__high_water_mark)))
                                s = word 5 /\
                           read (memory :> bytelist(word_add conn
                                  (word s2n_connection__header_in_data),5)) s =
                           CONS t (APPEND (tls_u16 v) (tls_u16 len)) /\
                           read (memory :> bytes32(word_add conn
                             (word s2n_connection__buffer_in__read_cursor)))
                                s =
                           word((val brc + 5) - val hwc + val len) /\
                           read (memory :> bytes32(word_add conn
                             (word s2n_connection__buffer_in__write_cursor)))
                                s = word(val bwc + m) /\
                           read (memory :> bytes32(word_add conn
                            (word s2n_connection__buffer_in__high_water_mark)))
                                s = word(MAX (val bhwm) (val bwc + m)) /\
                           read (memory :> bytes8(word_add conn
                                  (word s2n_connection__buffer_in__alloced)))
                                s = word_or bfl (word 4) /\
                           read (memory :> bytelist(word_add bdata
                                  (word((val brc + 5) - val hwc + val len)),
                                  (val hwc + (val bwc - val brc) + m) -
                                  (5 + val len))) s =
                           SUB_LIST(5 + val len,
                                    (val hwc + (val bwc - val brc) + m) -
                                    (5 + val len))
                            (APPEND hb (APPEND ub (inp st))) /\
                           read (memory :> bytes64(word_add conn
                                  (word s2n_connection__wire_bytes_in))) s =
                           word_add wb (word m) /\
                           read (memory :> bytes32(word_add conn
                                  (word s2n_connection__read_closed))) s =
                           rcl /\
                           read (memory :> bytes64(word_add conn
                                  (word s2n_connection__in))) s =
                           word_add bdata (word((val brc + 5) - val hwc)) /\
                           read (memory :> bytes32(word_add conn
                                  (word s2n_connection__in__blob__size))) s =
                           word_zx len /\
                           read (memory :> bytes32(word_add conn
                             (word s2n_connection__in__blob__allocated))) s =
                           word 0 /\
                           ~bit 0 (read (memory :> bytes8(word_add conn
                             (word s2n_connection__in__blob__growable))) s) /\
                           read (memory :> bytes32(word_add conn
                             (word s2n_connection__in__high_water_mark))) s =
                           word_zx len /\
                           read (memory :> bytes8(word_add conn
                                  (word s2n_connection__in__tainted))) s =
                           word 4 /\
                           read (memory :> bytes64(word_add conn
                                  (word s2n_connection__client))) s = cp /\
                           read (memory :> bytes64(word_add conn
                                  (word s2n_connection__server))) s = spp /\
                           read (memory :> bytes(conn,576)) s = cr0 /\
                           read (memory :> bytes(word_add conn (word 592),
                                                 1032)) s = cr1 /\
                           read (memory :> bytes(word_add conn (word 1629),
                                                 27)) s = cr2 /\
                           read (memory :> bytes(word_add conn (word 1668),
                                                 28)) s = cr3 /\
                           read (memory :> bytes(word_add conn (word 1709),
                                                 3)) s = cr4 /\
                           read (memory :> bytes(word_add conn (word 1752),
                                                 40)) s = cr5 /\
                           read (memory :> bytes(word_add conn (word 1796),
                                                 300)) s = cr6 /\
                           read (memory :> bytes(word_add conn (word 2104),
                                                 16)) s = cr7 /\
                           read (memory :> bytes(word_add conn (word 2124),
                                                 1461)) s = cr8 /\
                           read (memory :> bytes(word_add conn (word 3587),
                                                 693)) s = cr9 /\
                           (if apv = word S2N_TLS13 /\
                               t = word TLS_APPLICATION_DATA then
                              (if 16401 < LENGTH pt then
                                 read X0 s = word 0xffffffff /\
                                 read (memory :> bytes32
                                   (word_add tlsb (word tls_s2n_errno))) s =
                                 word S2N_ERR_MAX_INNER_PLAINTEXT_SIZE
                               else if tls_unpad 0 (REVERSE pt) = NONE then
                                 read X0 s = word 0xffffffff /\
                                 read (memory :> bytes32
                                   (word_add tlsb (word tls_s2n_errno))) s =
                                 word S2N_ERR_STUFFER_OUT_OF_DATA
                               else
                                 ?cn ty np.
                                   tls_unpad 0 (REVERSE pt) = SOME(cn,ty,np) /\
                                   (if 2 EXP 14 < LENGTH cn then
                                      read X0 s = word 0xffffffff /\
                                      read (memory :> bytes32
                                        (word_add tlsb (word tls_s2n_errno)))
                                           s =
                                      word S2N_ERR_MAX_INNER_PLAINTEXT_SIZE
                                    else
                                      read X0 s = word 0 /\
                                      read (memory :> bytes8 rt) s = ty /\
                                      read (memory :> bytes32(word_add conn
                                       (word s2n_connection__in__read_cursor)))
                                           s = word 0 /\
                                      read (memory :> bytes32(word_add conn
                                      (word s2n_connection__in__write_cursor)))
                                           s = word(LENGTH cn) /\
                                      read (memory :> bytelist(word_add bdata
                                             (word((val brc + 5) - val hwc)),
                                             LENGTH cn)) s = cn))
                            else
                              read X0 s = word 0 /\
                              read (memory :> bytes8 rt) s = t /\
                              read (memory :> bytes32(word_add conn
                                (word s2n_connection__in__read_cursor))) s =
                              word 0 /\
                              read (memory :> bytes32(word_add conn
                                (word s2n_connection__in__write_cursor))) s =
                              word(LENGTH pt) /\
                              read (memory :> bytelist(word_add bdata
                                     (word((val brc + 5) - val hwc)),
                                     LENGTH pt)) s = pt)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if isv = word 1
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 96),
                                            96);
                            memory :> bytes(rt,1);
                            memory :> bytes(ssl2,4)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word 4624),4624);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(conn,s2n_connection_size);
                            memory :> bytes(bdata,val bsize);
                            memory :> bytes(idata,val isize);
                            memory :> bytes(seqp,8);
                            memory :> bytes(mac,432);
                            memory :> bytes(ka,kl);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4);
                            memory :> bytes(rt,1);
                            memory :> bytes(ssl2,4)]))`;;

let S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
