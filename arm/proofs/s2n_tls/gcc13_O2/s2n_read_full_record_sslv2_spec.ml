(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_read_full_record(conn, record_type, isSSLv2) in the image for a       *)
(* stream whose first byte has bit 7 set (the framing of an SSL 2.0          *)
(* compatible CLIENT-HELLO, RFC 5246 E.2): a WEAK statement, the companion   *)
(* of the one of s2n_read_full_record_spec.ml, which excludes such a stream  *)
(* (read its header for the function and for the stream S = APPEND hb        *)
(* (APPEND ub (inp st)): the partial header hb in header_in, the bytes ub    *)
(* left in buffer_in and the input of the receive callback), and of the one  *)
(* of s2n_read_full_record_codes_spec.ml (the error codes of the failures).  *)
(*                                                                           *)
(* The function does the same as there up to the test of the first byte of   *)
(* the header: it clears the 32-bit word at isSSLv2; with the kTLS receive   *)
(* flag set it tail-calls s2n_ktls_read_full_record (excluded here as        *)
(* there); if the 32-bit in_status is 1 it stores 23 at record_type and      *)
(* returns 0; it rereads header_in and, if fewer than 5 header bytes are     *)
(* there, receives the missing ones through s2n_recv_buffer_in and copies    *)
(* them with s2n_stuffer_copy (the result is -1 when they are not all        *)
(* there). With the 5 bytes of the header there, a first byte with bit 7 set *)
(* makes the function set the word at isSSLv2 to 1 and call                  *)
(* s2n_sslv2_record_header_parse(conn, record_type, &cpv, &len), where cpv   *)
(* is the byte at the offset 3584 of the connection (the client protocol     *)
(* version, which the parse records: the callee statement                    *)
(* s2n_sslv2_record_header_parse_inconn_spec.ml is that of                   *)
(* s2n_sslv2_record_header_parse_spec.ml for a byte that lies in the         *)
(* connection) and len is a local 16-bit variable that receives the length   *)
(* of the rest of the message after the 5 bytes (v - 32771 for the 16-bit    *)
(* length field v of the header, whose bit 15 is the bit 7 of the first      *)
(* byte). If the parse fails (a length of less than 3) the error blinding    *)
(* s2n_connection_apply_error_blinding is applied to the connection (the     *)
(* guard on the stack holds it) and the result is -1. Otherwise the guard is *)
(* cleared (the blinding at the exit of the scope then does nothing) and the *)
(* fragment of len bytes is read as for a TLS record:                        *)
(* s2n_stuffer_rewind_read(buffer_in, 0), s2n_recv_buffer_in(conn, len) and  *)
(* s2n_recv_in_init(conn, min(bytes in buffer_in, len), len), the result     *)
(* being -1 if one of them fails. Because isSSLv2 is set the function then   *)
(* returns 0, without the test of trial decryption and without               *)
(* s2n_record_parse: the fragment is left in the stuffer in, undecrypted and *)
(* unparsed, for s2n_handshake_read_io (which, for such a record, goes on    *)
(* with a TLS 1.2 handshake: the exit class X0 of the design).               *)
(*                                                                           *)
(* The statement is WEAK because that class is an exit: the top-level        *)
(* statements claim nothing after the first state at which the bytes read    *)
(* include the first byte of such a record (s2n_drv_escape of                *)
(* toplevel_drivers.ml). So, besides the frame, it gives what the caller     *)
(* needs to apply the escape. With m the number of bytes received from the   *)
(* input (the ghost of the postcondition) and n = hwc + (bwc - brc) + m the  *)
(* number of bytes of the stream that are in the connection or have been     *)
(* received:                                                                 *)
(*  - in_status 1: the result is 0, 23 is stored at record_type, isSSLv2 is  *)
(*    0 and nothing is consumed (m = 0), as in the TLS case;                 *)
(*  - n < 5 (the header is incomplete: the receive failed): the outcome of   *)
(*    the statement of s2n_read_full_record_codes_spec.ml: the result is -1, *)
(*    the n bytes of the stream (hb, then those of buffer_in, then the m     *)
(*    received) are in header_in, whose write cursor is n, buffer_in is read *)
(*    up to its write cursor, and the error code is S2N_ERR_CLOSED with      *)
(*    read_closed set to 1, or S2N_ERR_IO_BLOCKED or S2N_ERR_IO with         *)
(*    read_closed unchanged (and, for a fair callback, a blocked failure     *)
(*    only when its input is empty);                                         *)
(*  - n >= 5: the header was complete, so the bytes consumed include the     *)
(*    first byte of the stream (n >= 5 >= 1), whose bit 7 is set (the first  *)
(*    5 bytes of the stream are the header, with bit 15 of v set); isSSLv2   *)
(*    is 1 and the result is 0 or -1; nothing is said of the error code, of  *)
(*    the stuffers or of the parse (a record that is rejected or not,        *)
(*    complete or not).                                                      *)
(* In the last two cases the input of the callback is that of the state      *)
(* after consuming m bytes: inp(region) = SUB_LIST(m, LENGTH(inp st) - m)    *)
(* (inp st) with m <= LENGTH(inp st), as in the TLS case and in              *)
(* s2n_connection_recv_stuffer_spec.ml, and the output of the callbacks      *)
(* (outp of the region) is unchanged on every path (the receive callback     *)
(* does not send: s2n_recv_contract_of1 of s2n_io_fair.ml).                  *)
(*                                                                           *)
(* The environment and the preconditions are those of the statement of the   *)
(* TLS case, without what only s2n_record_parse and the test of trial        *)
(* decryption use (the contracts of the AEAD decryption and of AWS-LC's      *)
(* digests, the tables of the handshake state, the crypto parameters and the *)
(* cipher structures, the null cipher and its MAC state, the fields of the   *)
(* connection that they read): the stream has at least 5 bytes only if its   *)
(* first 5 bytes are the SSL 2.0 header APPEND (tls_u16 v) [t; ma; mi] with  *)
(* bit 15 of v set (the first byte of the stream has bit 7 set), and the     *)
(* whole fragment fits in buffer_in when v has a length of at least 3: (brc  *)
(* + 5) - hwc + (v - 32771) <= bsize. As there: no kTLS, record_type not     *)
(* NULL, header_in on the 5 bytes header_in_data with at most 5 bytes, in    *)
(* with no bytes left to read and not alloced, buffer_in valid with its      *)
(* data, the configuration cfg of the connection not NULL with its clock     *)
(* callback clk and context cctx and the high water mark ihwm of in at most  *)
(* its size (what the contract of the error blinding reads), the slot of     *)
(* clock_gettime in the GOT (it holds cgf: the default clock reads it, so    *)
(* the contract of the clock callback and that of the error blinding have    *)
(* cgf as their last parameter and a fact of their preconditions about the   *)
(* slot), and the regions that are written apart. The receive callback has   *)
(* the contract                                                              *)
(* s2n_recv_contract_of1 fair (s2n_io_fair.ml; fair = F is the committed     *)
(* contract) and the error blinding the contract                             *)
(* s2n_blinding_contract_gcc13_O2 with the contracts of the library          *)
(* functions that it takes (see s2n_read_full_record_spec.ml, and the audit  *)
(* of the contract s2n_public_random_contract_gcc13_O2 that it has as a      *)
(* hypothesis). The callee statements of the proof are those of              *)
(* s2n_stuffer_reread, s2n_sslv2_record_header_parse (the variant for a byte *)
(* in the connection), s2n_recv_in_init and the variants                     *)
(* s2n_recv_buffer_in_fair and s2n_stuffer_copy_ek of s2n_recv_buffer_in and *)
(* s2n_stuffer_copy (which keep the code of a success and, for a fair        *)
(* callback, say that a blocked failure leaves no input);                    *)
(* s2n_stuffer_rewind_read is proved from its code. The frame has the        *)
(* regions of the TLS case that these paths write: the stack window of 4624  *)
(* bytes (96 for the frame of the function and 4528 below it, as in the TLS  *)
(* case), the TLS block, the connection, the data of buffer_in and of in,    *)
(* AWS-LC's region, the callbacks' region, errno, record_type and isSSLv2    *)
(* (but not the crypto parameters: neither the sequence number nor the MAC   *)
(* state are touched).                                                       *)
(*                                                                           *)
(* What the caller needs for the escape:                                     *)
(* S2N_READ_FULL_RECORD_SSLV2_FIRST_BYTE at the end of the file (from the    *)
(* hypothesis on the first 5 bytes of the stream: it is not empty and its    *)
(* first byte is at least 128), with the postcondition (n >= 5 consumed      *)
(* bytes, which include that first byte; the input after m bytes; the output *)
(* unchanged).                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_apply_error_blinding_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reread_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_sslv2_record_header_parse_inconn_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_recv_stuffer_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_io_fair.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_buffer_in_fair_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_copy_ek_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_in_init_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_read_full_record"; "s2n_stuffer_rewind_read";
   "s2n_sslv2_record_header_parse";
   "s2n_connection_apply_error_blinding"; "s2n_connection_size";
   "s2n_connection__in_status"; "s2n_connection__header_in_data";
   "s2n_connection__header_in";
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
   "s2n_connection__in__read_cursor"; "s2n_connection__in__write_cursor";
   "s2n_connection__in__high_water_mark"; "s2n_connection__in__alloced";
   "s2n_connection__recv"; "s2n_connection__recv_io_context";
   "s2n_connection__wire_bytes_in"; "s2n_connection__read_closed";
   "s2n_connection__config"; "s2n_config_size";
   "s2n_config__monotonic_clock"; "s2n_config__monotonic_clock_ctx";
   "libs2n_data"; "libs2n_data_size"; "got_errno_location"; "got_memmove";
   "got_memset"; "got_nanosleep"; "got_RAND_public_bytes";
   "got_clock_gettime"; "s2n_public_random"; "TLS_APPLICATION_DATA";
   "S2N_ERR_CLOSED";
   "S2N_ERR_IO_BLOCKED"; "S2N_ERR_IO"; "tls_s2n_errno"];;

let () = assert (layout "s2n_connection__header_in_data" = 1624 &&
                 layout "s2n_connection__header_in" = 1632 &&
                 layout "s2n_connection__buffer_in" = 1672 &&
                 layout "s2n_connection__in" = 1712 &&
                 layout "s2n_connection__in_status" = 1792 &&
                 layout "s2n_connection_size" = 4280);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_READ_FULL_RECORD_SSLV2_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn rt ssl2 cfl isv hwc hhwm hb bdata bsize brc bwc bhwm bfl ub idata
   isize ic ifl recvf ctx wb rcl ihwm v t ma mi st pc returnaddress
   stackpointer tga errf eloc mmf msf ka kl nsf rpf cfg clk cctx
   (rko:num->R) am tlsb ea el ev io iol inp intr (outp:num->byte list)
   (fair:bool) cgf.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (~(recvf = word 0)
      ==> s2n_recv_contract_of1 fair recvf 256 pc tga tlsb ea el ev eloc ctx
           io iol inp outp intr) /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev eloc 4 cctx cgf /\
     nanosleep_contract nsf ea el ev 4016 /\
     rand_public_bytes_contract rpf ea el ev 3904 ka kl rko /\
     s2n_public_random_contract_gcc13_O2 (word(pc + s2n_public_random)) pc
      tga rpf 3904 ka kl rko tlsb ea el ev /\
     s2n_blinding_contract_gcc13_O2
      (word(pc + s2n_connection_apply_error_blinding)) pc tga msf nsf rpf
      tlsb ea el ev conn cfg clk cctx eloc 4 ka kl rko cgf /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(cfg = word 0) /\ val cfg + s2n_config_size <= 2 EXP 64 /\
     val ihwm <= val isize /\
     ~(rt = word 0) /\ ~bit 18 cfl /\
     val hwc <= val hhwm /\ val hhwm <= 5 /\
     ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\
     val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsize /\
     (val brc + 5) - val hwc + (val v - 32771) <= val bsize /\
     ~bit 0 ifl /\
     (5 <= LENGTH(APPEND hb (APPEND ub (inp st)))
      ==> bit 15 v /\
          SUB_LIST(0,5) (APPEND hb (APPEND ub (inp st))) =
          APPEND (tls_u16 v) [t; ma; mi]) /\
     PAIRWISE nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize; ka,kl; io,iol; eloc,4;
       rt,1; ssl2,4] /\
     ALLPAIRS nonoverlapping
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize; ka,kl; idata,val isize;
       io,iol; eloc,4; rt,1; ssl2,4]
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     nonoverlapping (word_sub stackpointer (word 4624),4624) (word 0,1) /\
     nonoverlapping (conn,s2n_connection_size) (word 0,1) /\
     ALL (nonoverlapping (idata,val isize))
      [word_sub stackpointer (word 4624),4624; io,iol; rt,1; ssl2,4;
       tlsb,libs2n_tls_size; conn,s2n_connection_size; ka,kl; eloc,4] /\
     ALL (nonoverlapping (cfg,s2n_config_size))
      [word_sub stackpointer (word 4624),4624; tlsb,libs2n_tls_size;
       conn,s2n_connection_size; bdata,val bsize; ka,kl; idata,val isize;
       io,iol; eloc,4; rt,1; ssl2,4]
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
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = am)
          (\s. (read PC s = returnaddress /\
                (if isv = word 1 then
                   read X0 s = word 0 /\
                   read (memory :> bytes8 rt) s = word TLS_APPLICATION_DATA /\
                   read (memory :> bytes32 ssl2) s = word 0
                 else
                   ?m. m <= LENGTH(inp st) /\
                       inp(read (memory :> bytes(io,iol)) s) =
                       SUB_LIST(m,LENGTH(inp st) - m) (inp st) /\
                       (if val hwc + (val bwc - val brc) + m < 5 then
                          read (memory :> bytes32 ssl2) s = word 0 /\
                          read X0 s = word 0xffffffff /\
                          read (memory :> bytes32(word_add conn
                            (word s2n_connection__header_in__write_cursor)))
                               s =
                          word(val hwc + (val bwc - val brc) + m) /\
                          read (memory :> bytelist(word_add conn
                                 (word s2n_connection__header_in_data),
                                 val hwc + (val bwc - val brc) + m)) s =
                          APPEND hb (APPEND ub (SUB_LIST(0,m) (inp st))) /\
                          read (memory :> bytes32(word_add conn
                            (word s2n_connection__buffer_in__read_cursor)))
                               s =
                          word(val bwc + m) /\
                          read (memory :> bytes32(word_add conn
                            (word s2n_connection__buffer_in__write_cursor)))
                               s =
                          word(val bwc + m) /\
                          (read (memory :> bytes32(word_add conn
                             (word s2n_connection__read_closed))) s =
                           word 1 /\
                           read (memory :> bytes32(word_add tlsb
                             (word tls_s2n_errno))) s =
                           word S2N_ERR_CLOSED \/
                           read (memory :> bytes32(word_add conn
                             (word s2n_connection__read_closed))) s = rcl /\
                           (read (memory :> bytes32(word_add tlsb
                              (word tls_s2n_errno))) s =
                            word S2N_ERR_IO_BLOCKED \/
                            read (memory :> bytes32(word_add tlsb
                              (word tls_s2n_errno))) s =
                            word S2N_ERR_IO)) /\
                          (fair /\
                           read (memory :> bytes32(word_add tlsb
                             (word tls_s2n_errno))) s =
                           word S2N_ERR_IO_BLOCKED
                           ==> inp(read (memory :> bytes(io,iol)) s) =
                               ([]:byte list))
                        else
                          (read X0 s = word 0 \/
                           read X0 s = word 0xffffffff) /\
                          read (memory :> bytes32 ssl2) s = word 1))) /\
               outp(read (memory :> bytes(io,iol)) s) = outp st)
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
                            memory :> bytes(ka,kl);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4);
                            memory :> bytes(rt,1);
                            memory :> bytes(ssl2,4)]))`;;

let () =
  List.iter (fun (n,t) ->
      if frees t <> [] then failwith ("s2n_read_full_record_sslv2: " ^ n ^
        " has frees");
      let tvs = map dest_vartype (type_vars_in_term t) in
      if subtract tvs ["K"; "L"; "M"; "N"; "C"; "H"; "X"; "D"; "R"; "Q"]
         <> [] then
        failwith ("s2n_read_full_record_sslv2: " ^ n ^ " has invented type
          variables"))
   ["S2N_READ_FULL_RECORD_SSLV2_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT",
     S2N_READ_FULL_RECORD_SSLV2_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT];;

let S2N_READ_FULL_RECORD_SSLV2_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_READ_FULL_RECORD_SSLV2_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* For the callers: the first byte of the stream. If a list S of at least 5  *)
(* bytes (the stream of the statement) starts with the SSL 2.0 header APPEND *)
(* (tls_u16 v) [t; ma; mi] with bit 15 of v set, then S is not empty and its *)
(* first byte is at least 128 (the condition of the exit class X0 of the     *)
(* design: s2n_drv_escape of toplevel_drivers.ml).                           *)
(* ------------------------------------------------------------------------- *)

let S2N_RFS_SSL2_TLS_U16 = prove
 (`!v:int16. tls_u16 v = [word(val v DIV 256); word(val v MOD 256)]`,
  GEN_TAC THEN REWRITE_TAC[tls_u16; tls_uint] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; bytelist_of_num; REVERSE;
              APPEND] THEN
  REWRITE_TAC[CONS_11] THEN AP_TERM_TAC THEN
  MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  DISCH_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_RFS_SSL2_BIT15 = prove
 (`!v:int16. bit 15 v <=> 32768 <= val v`,
  GEN_TAC THEN REWRITE_TAC[BIT_VAL] THEN
  MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  ASM_CASES_TAC `32768 <= val(v:int16)` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `val(v:int16) DIV 32768 = 1` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `val(v:int16) - 32768` THEN
      ASM_ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV];
    SUBGOAL_THEN `val(v:int16) DIV 32768 = 0` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_LT THEN ASM_ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV]]);;

let S2N_READ_FULL_RECORD_SSLV2_FIRST_BYTE = prove
 (`!(s:byte list) (v:int16) t ma mi.
     5 <= LENGTH s /\ bit 15 v /\
     SUB_LIST(0,5) s = APPEND (tls_u16 v) [t; ma; mi]
     ==> ~(s = []) /\ 128 <= val(HD s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?(h:byte) tl. s = CONS h tl` STRIP_ASSUME_TAC THENL
   [STRIP_ASSUME_TAC(ISPEC `s:byte list` list_CASES) THENL
     [UNDISCH_TAC `5 <= LENGTH(s:byte list)` THEN ASM_REWRITE_TAC[LENGTH] THEN
      ARITH_TAC;
      ASM_MESON_TAC[]]; ALL_TAC] THEN
  UNDISCH_TAC `SUB_LIST(0,5) s = APPEND (tls_u16 v) [t:byte; ma; mi]` THEN
  ASM_REWRITE_TAC[S2N_RFS_SSL2_TLS_U16; APPEND; num_CONV `5`;
                  SUB_LIST_CLAUSES; CONS_11] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[NOT_CONS_NIL; HD] THEN
  MP_TAC(ISPEC `v:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  UNDISCH_TAC `bit 15 (v:int16)` THEN REWRITE_TAC[S2N_RFS_SSL2_BIT15] THEN
  DISCH_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `val(v:int16) DIV 256 < 256` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN ASM_ARITH_TAC);;
