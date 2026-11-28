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
(* result is 0. Otherwise, with hwc the write cursor of header_in, hb its    *)
(* hwc bytes (a partial header from an earlier call), ub the bytes left to   *)
(* read in buffer_in (bdata, bsize, brc, bwc and bhwm are the data pointer   *)
(* and the size of its blob, its read and write cursors and its high water   *)
(* mark) and inp st the input of the receive callback (as in                 *)
(* s2n_connection_recv_stuffer_spec.ml), the stream of the record is         *)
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
(*    then s2n_record_parse(conn) decrypts and checks the record. It is out  *)
(*    of scope: its contract below leaves either an error or the plaintext   *)
(*    pt (a ghost of the statement) in in. If it fails, the result is -1:    *)
(*    S2N_ERR_EARLY_DATA_TRIAL_DECRYPT if trial decryption is allowed, and   *)
(*    otherwise after the error blinding. If the protocol version is TLS 1.3 *)
(*    (34) and t is application_data, s2n_tls13_parse_record_type takes the  *)
(*    inner content type off pt (see s2n_tls13_parse_record_type_spec.ml)    *)
(*    and gives the result; otherwise the result is 0.                       *)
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
(*                                                                           *)
(* The length of the record: s2n_record_header_parse accepts any len up to   *)
(* 2^16 - 1, and s2n_read_full_record does not check it either: a record     *)
(* longer than 2^14 (or 2^14 + 256 for a protected one) is read in full (if  *)
(* buffer_in has room for it) and handed to s2n_record_parse, which is out   *)
(* of scope here (its contract allows it to accept or reject the record).    *)
(* For TLS 1.3 application data, s2n_tls13_parse_record_type rejects, with   *)
(* S2N_ERR_MAX_INNER_PLAINTEXT_SIZE, a plaintext of more than 2^14 + 17      *)
(* bytes and a content of more than 2^14 bytes. So no check of this function *)
(* or of its callees in scope gives the record_overflow that RFC 8446 (5.1   *)
(* and 5.2) asks for on a TLSPlaintext or TLSCiphertext that is too long.    *)
(*                                                                           *)
(* Out of scope and given by contracts (below): s2n_record_parse, and the    *)
(* error blinding when it is applied to the connection (it may sleep). Both  *)
(* may change the connection, the blob of in, the TLS block and a region     *)
(* (sa,sl) of other memory (the crypto state). The statement assumes: no     *)
(* kTLS, no SSL 2.0 header, record_type not NULL, header_in on the 5 bytes   *)
(* header_in_data with at most 5 bytes, in with no bytes left to read and    *)
(* not alloced, buffer_in valid with its data and room after its read cursor *)
(* for the rest of the record (brc + (5 - hwc) + len <= bsize, so that       *)
(* s2n_stuffer_shift is not called), the conditions of                       *)
(* s2n_early_data_is_trial_decryption_allowed, and that the regions written  *)
(* are disjoint. It uses 96 bytes of stack for its frame and 4096 more for   *)
(* its callees (the contracts may use 4096), below a stack pointer of at     *)
(* least 4192.                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reread_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_copy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_header_parse_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_in_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_early_data_is_trial_decryption_allowed_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_parse_record_type_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_read_full_record"; "s2n_record_parse";
   "s2n_connection_apply_error_blinding"; "s2n_stuffer_rewind_read";
   "s2n_connection_size"; "s2n_connection__in_status";
   "s2n_connection__header_in_data"; "s2n_connection__header_in";
   "s2n_connection__header_in__blob__size";
   "s2n_connection__header_in__write_cursor";
   "s2n_connection__buffer_in"; "s2n_connection__buffer_in__blob__size";
   "s2n_connection__buffer_in__read_cursor";
   "s2n_connection__buffer_in__write_cursor";
   "s2n_connection__buffer_in__high_water_mark";
   "s2n_connection__in"; "s2n_connection__in__blob__size";
   "s2n_connection__in__read_cursor"; "s2n_connection__in__write_cursor";
   "s2n_connection__in__alloced"; "s2n_connection__recv";
   "s2n_connection__recv_io_context"; "s2n_connection__wire_bytes_in";
   "s2n_connection__read_closed"; "s2n_connection__actual_protocol_version";
   "s2n_connection__actual_protocol_version_established";
   "s2n_connection__early_data_state"; "s2n_connection__mode";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "data_tls13_handshakes"; "data_handshakes"; "libs2n_data";
   "libs2n_data_size"; "got_errno_location"; "got_memmove"; "got_memset";
   "S2N_TLS13"; "TLS_APPLICATION_DATA"; "S2N_SERVER"; "APPLICATION_DATA";
   "S2N_ERR_CLOSED"; "S2N_ERR_IO_BLOCKED"; "S2N_ERR_IO";
   "S2N_ERR_EARLY_DATA_TRIAL_DECRYPT"; "S2N_ERR_MAX_INNER_PLAINTEXT_SIZE";
   "S2N_ERR_STUFFER_OUT_OF_DATA"];;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_record_parse at f for the struct s2n_connection at    *)
(* conn (with idata and isize the data pointer and the size of the blob of   *)
(* its stuffer in, and apv its actual protocol version): called with conn in *)
(* x0, it returns -1 (an error), or 0, and then for TLS 1.3 (apv = 34) the   *)
(* plaintext pt is in in: read cursor 0, write cursor LENGTH pt and pt the   *)
(* first bytes of the blob. The blob of in and apv do not change. It uses at *)
(* most n bytes of stack and may change the connection, the blob of in, the  *)
(* TLS block and the region (sa,sl) (e.g. the crypto parameters).            *)
(* ------------------------------------------------------------------------- *)

let s2n_read_full_record_record_parse_contract_gcc13_O2 = new_definition
 `s2n_read_full_record_record_parse_contract_gcc13_O2
    (f:int64) (n:num) (pc:num) (tga:int64) (mmf:int64) (msf:int64)
    (tlsb:int64) (ea:int64) (el:num) (ev:num) (conn:int64)
    (sa:int64) (sl:num) (pt:byte list) <=>
  !idata isize apv returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; conn,s2n_connection_size;
          idata,val isize; sa,sl] /\
     ALLPAIRS nonoverlapping
         [tlsb,libs2n_tls_size; conn,s2n_connection_size; idata,val isize;
          sa,sl]
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__in))) s = idata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s = isize /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               apv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__in))) s = idata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__in__blob__size))) s = isize /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               apv /\
               (read X0 s = word 0xffffffff \/
                read X0 s = word 0 /\
                (apv = word S2N_TLS13
                 ==> read (memory :> bytes32(word_add conn
                            (word s2n_connection__in__read_cursor))) s =
                     word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__in__write_cursor))) s =
                     word(LENGTH pt) /\
                     LENGTH pt <= val isize /\
                     read (memory :> bytelist(idata,LENGTH pt)) s = pt)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(idata,val isize);
                      memory :> bytes(sa,sl)])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_connection_apply_error_blinding at f when the guard   *)
(* at its argument holds conn (the error blinding of the connection after an *)
(* error: it may kill the connection and sleep): it returns, using at most n *)
(* bytes of stack and changing at most the connection, the blob of in, the   *)
(* TLS block and the region (sa,sl).                                         *)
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
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn rt ssl2 cfl isv hwc hb bdata bsize brc bwc bhwm ub idata isize ic
   ifl recvf ctx wb rcl est apv eds mode sm htype mn hs12 t v len pt sa sl
   st pc returnaddress stackpointer tga errf eloc mmf msf tlsb ea el ev
   io iol inp intr.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(recvf = word 0)
      ==> s2n_connection_recv_stuffer_recv_contract_gcc13_O2 recvf 256 pc
           tga tlsb ea el ev eloc ctx io iol inp intr) /\
     s2n_read_full_record_record_parse_contract_gcc13_O2
      (word(pc + s2n_record_parse)) 4096 pc tga mmf msf tlsb ea el ev conn
      sa sl pt /\
     s2n_read_full_record_blinding_contract_gcc13_O2
      (word(pc + s2n_connection_apply_error_blinding)) 4096 pc tga mmf msf
      tlsb ea el ev conn sa sl /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(rt = word 0) /\ 4192 <= val stackpointer /\ ~bit 18 cfl /\
     val hwc <= 5 /\
     ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsize /\
     (val brc + 5) - val hwc + val(len:int16) <= val bsize /\
     ~bit 0 ifl /\ ~bit 7 t /\
     (5 <= LENGTH(APPEND hb (APPEND ub (inp st)))
      ==> SUB_LIST(0,5) (APPEND hb (APPEND ub (inp st))) =
          CONS t (APPEND (tls_u16 v) (tls_u16 len))) /\
     (eds = word 4 /\ t = word TLS_APPLICATION_DATA /\
      mode = word S2N_SERVER
      ==> val htype < 256 /\ val mn < 32) /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word 4192),4192; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize; sa,sl; io,iol; eloc,4;
       rt,1; ssl2,4] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4192),4192; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize; idata,val isize; sa,sl;
       io,iol; eloc,4; rt,1; ssl2,4]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALL (nonoverlapping (idata,val isize))
      [word_sub stackpointer (word 4192),4192; io,iol; rt,1; ssl2,4]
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
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes(io,iol)) s = st /\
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
                                ?c ty np.
                                  tls_unpad 0 (REVERSE pt) = SOME(c,ty,np) /\
                                  (if 2 EXP 14 < LENGTH c then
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
                                          s = word(LENGTH c) /\
                                     read (memory :> bytelist(word_add bdata
                                            (word((val brc + 5) - val hwc)),
                                            LENGTH c)) s = c))
                           else
                             read X0 s = word 0 /\
                             read (memory :> bytes8 rt) s = t)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if isv = word 1
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 96),
                                            96);
                            memory :> bytes(rt,1);
                            memory :> bytes(ssl2,4)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word 4192),4192);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(conn,s2n_connection_size);
                            memory :> bytes(bdata,val bsize);
                            memory :> bytes(idata,val isize);
                            memory :> bytes(sa,sl);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4);
                            memory :> bytes(rt,1);
                            memory :> bytes(ssl2,4)]))`;;

let S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_READ_FULL_RECORD_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
