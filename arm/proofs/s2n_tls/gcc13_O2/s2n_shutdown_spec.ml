(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_shutdown(conn, blocked) in the image closes the struct s2n_connection *)
(* at conn (RFC 8446, 6.1): it closes the write side and then waits for the  *)
(* peer's close_notify. If conn or blocked is NULL, the error S2N_ERR_NULL   *)
(* is reported and the result is -1. Otherwise the 32-bit s2n_blocked_status *)
(* at blocked becomes 0 and:                                                 *)
(*                                                                           *)
(*  - s2n_shutdown_send(conn, blocked) sends what is pending and the closing *)
(*    alert (see s2n_shutdown_send_spec.ml); if that fails, the result is    *)
(*    -1;                                                                    *)
(*  - if an error alert has been received (error_alert_received ear not 0),  *)
(*    an alert is pending (writer_alert_out w or reader_alert_out r not 0,   *)
(*    one 16-bit load), the handshake is not complete                        *)
(*    (s2n_handshake_is_complete), QUIC is enabled (bit 2 of the 32-bit      *)
(*    flags cfl) or the blinding delay is not 0, the connection is closed    *)
(*    without waiting: s2n_connection_set_closed sets read_closed and        *)
(*    write_closed, *blocked becomes 0 and the result is 0;                  *)
(*  - otherwise *blocked becomes 1 (S2N_BLOCKED_ON_READ) and the loop reads  *)
(*    records until the flag close_notify_received (cnr) is set: when it is  *)
(*    set, *blocked becomes 0 and the result is 0; otherwise                 *)
(*    s2n_read_full_record reads a record (-1 if that fails), an SSL 2.0     *)
(*    record gives S2N_ERR_BAD_MESSAGE, an alert record is processed by      *)
(*    s2n_process_alert_fragment (-1 if that fails: a fatal alert), and      *)
(*    s2n_record_wipe discards the record (-1 if that fails).                *)
(*                                                                           *)
(* The statement does not cover the processing of a record that the loop    *)
(* reads: the statement of s2n_read_full_record_spec.ml, whose contract of   *)
(* s2n_record_parse may change all of the connection, gives after a          *)
(* successful read only the record type (and for TLS 1.3 application data   *)
(* the cursors and the bytes of the content), not the fields of the          *)
(* connection that s2n_process_alert_fragment, s2n_record_wipe and the next  *)
(* read need. So the statement assumes that when the loop starts, either     *)
(* close_notify_received is already set or the bytes of the stream of the   *)
(* next record (hb, ub and the input inp rst of the receive callback, as in  *)
(* s2n_read_full_record_spec.ml) do not hold a whole record (fewer than      *)
(* 5 + len bytes: the peer's close_notify has not arrived), and that         *)
(* in_status is not 1 (with a decrypted record pending, the loop would       *)
(* discard it and read again). The loop then makes at most one call of       *)
(* s2n_read_full_record, which fails: the result is -1 with *blocked 1, the  *)
(* receive callback having consumed some bytes of its input.                 *)
(*                                                                           *)
(* On all the paths after s2n_shutdown_send succeeds, the output of the     *)
(* send callback has the pending bytes p and the records of the fragments of *)
(* s2n_shutdown_send_spec.ml appended (the closing alert, close_notify if no *)
(* error alert is pending, unless an error alert was received or an alert    *)
(* was sent before); when it fails, a prefix of those bytes. The statement   *)
(* takes the assumptions of the specs of its callees, with the regions of    *)
(* the send and the receive callbacks separate, and assumes that the         *)
(* connection has a send callback. It uses 80 bytes of stack for its frame   *)
(* and 4320 more for its callees (s2n_shutdown_send).                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_shutdown_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_test_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_closed_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_is_complete_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_read_full_record_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_shutdown"; "s2n_connection_size"; "s2n_config_size";
   "s2n_connection__config"; "s2n_connection__send";
   "s2n_connection__recv"; "s2n_connection__send_io_context";
   "s2n_connection__recv_io_context"; "s2n_connection__write_timer";
   "s2n_connection__delay"; "s2n_connection__out";
   "s2n_connection__out__blob__size"; "s2n_connection__out__read_cursor";
   "s2n_connection__out__write_cursor";
   "s2n_connection__writer_alert_out"; "s2n_connection__reader_alert_out";
   "s2n_connection__reader_warning_out"; "s2n_connection__alert_sent";
   "s2n_connection__error_alert_received";
   "s2n_connection__close_notify_received";
   "s2n_connection__wire_bytes_out"; "s2n_connection__wire_bytes_in";
   "s2n_connection__read_closed"; "s2n_connection__write_closed";
   "s2n_connection__in_status"; "s2n_connection__header_in_data";
   "s2n_connection__header_in"; "s2n_connection__header_in__blob__size";
   "s2n_connection__header_in__write_cursor"; "s2n_connection__buffer_in";
   "s2n_connection__buffer_in__blob__size";
   "s2n_connection__buffer_in__read_cursor";
   "s2n_connection__buffer_in__write_cursor";
   "s2n_connection__buffer_in__high_water_mark"; "s2n_connection__in";
   "s2n_connection__in__blob__size"; "s2n_connection__in__read_cursor";
   "s2n_connection__in__write_cursor"; "s2n_connection__in__alloced";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__actual_protocol_version_established";
   "s2n_connection__early_data_state"; "s2n_connection__mode";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_config__monotonic_clock"; "s2n_config__monotonic_clock_ctx";
   "s2n_record_parse"; "s2n_connection_apply_error_blinding";
   "data_tls13_handshakes"; "data_tls13_state_machine"; "data_handshakes";
   "data_state_machine"; "libs2n_data"; "libs2n_data_size";
   "got_errno_location"; "got_memmove"; "got_memset"; "TLS_ALERT";
   "TLS_APPLICATION_DATA"; "S2N_SERVER"; "APPLICATION_DATA"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SHUTDOWN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn blocked cfl cfg fflags clk cctx sendf recvf ctx rctx wrn w r asent
   ear cnr time0 delay odata osize orc owc p wbo cv1 cv2 cv3a cv3b mx rcd
   nxt sa sl sv st fr frl sm htype mn hs12 sm12 isv hwc hb bdata bsize brc
   bwc bhwm ub idata isize ic ifl wb rcl est apv eds mode t v len pt rst
   pc returnaddress stackpointer tga errf eloc mmf msf tlsb ea el ev io iol
   outp intr rio riol inp rintr.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 4400 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_connection_send_stuffer_send_contract_gcc13_O2 sendf 256 pc
      tga tlsb ea el ev eloc ctx io iol outp intr /\
     (~(recvf = word 0)
      ==> s2n_connection_recv_stuffer_recv_contract_gcc13_O2 recvf 256 pc
           tga tlsb ea el ev eloc rctx rio riol inp rintr) /\
     s2n_record_write_writev_contract_gcc13_O2
      (word(pc + s2n_record_writev)) 4096 pc tga mmf msf tlsb ea el ev
      conn cv1 cv2 (s2n_shutdown_send_view3_gcc13_O2 cv3a cv3b) mx rcd nxt
      sa sl /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev fr frl cctx /\
     s2n_read_full_record_record_parse_contract_gcc13_O2
      (word(pc + s2n_record_parse)) 4096 pc tga mmf msf tlsb ea el ev conn
      sa sl pt /\
     s2n_read_full_record_blinding_contract_gcc13_O2
      (word(pc + s2n_connection_apply_error_blinding)) 4096 pc tga mmf msf
      tlsb ea el ev conn sa sl /\
     ALL (nonoverlapping (word_sub stackpointer (word 4400),4400))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0) /\ ~(blocked = word 0)
      ==> ~(cfg = word 0) /\ ~(odata = word 0) /\ ~(sendf = word 0) /\
          val conn + s2n_connection_size <= 2 EXP 64 /\
          val orc <= val owc /\ val owc <= val osize /\
          val odata + val osize <= 2 EXP 64 /\
          val htype < 256 /\ val mn < 32 /\
          (~(sm = word 2)
           ==> s2n_conn_tls12_handshake_entry_gcc13_O2 hs12 (val htype)
                 (val mn) <= APPLICATION_DATA) /\
          ~(isv = word 1) /\ ~bit 18 cfl /\ val hwc <= 5 /\
          ~(bdata = word 0) /\ val bdata + val bsize < 2 EXP 64 /\
          val brc <= val bwc /\ val bwc <= val bhwm /\ val bhwm <= val bsize /\
          (val brc + 5) - val hwc + val(len:int16) <= val bsize /\
          ~bit 0 ifl /\ ~bit 7 t /\
          (5 <= LENGTH(APPEND hb (APPEND ub (inp rst)))
           ==> SUB_LIST(0,5) (APPEND hb (APPEND ub (inp rst))) =
               CONS t (APPEND (tls_u16 v) (tls_u16 len))) /\
          (cnr = word 0
           ==> LENGTH(APPEND hb (APPEND ub (inp rst))) < 5 + val len) /\
          PAIRWISE nonoverlapping
           [word_sub stackpointer (word 4400),4400; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; odata,val osize; sa,sl; io,iol;
            eloc,4; blocked,4; cfg,s2n_config_size; fr,frl;
            bdata,val bsize; rio,riol] /\
          ALLPAIRS nonoverlapping
           [word_sub stackpointer (word 4400),4400; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; odata,val osize; sa,sl; io,iol;
            eloc,4; blocked,4; cfg,s2n_config_size; fr,frl;
            bdata,val bsize; rio,riol; idata,val isize]
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el] /\
          ALL (nonoverlapping (idata,val isize))
           [word_sub stackpointer (word 4400),4400; io,iol; blocked,4;
            rio,riol])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_shutdown) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = blocked /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0)
                ==> read (memory :> bytes8 cfg) s = fflags /\
                    read (memory :> bytes64(word_add cfg
                           (word s2n_config__monotonic_clock))) s = clk /\
                    read (memory :> bytes64(word_add cfg
                           (word s2n_config__monotonic_clock_ctx))) s =
                    cctx) /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send))) s = sendf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv))) s = recvf /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__send_io_context))) s = ctx /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__recv_io_context))) s = rctx /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__reader_warning_out))) s = wrn /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__writer_alert_out))) s = w /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__reader_alert_out))) s = r /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__alert_sent))) s = asent /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__error_alert_received))) s = ear /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__close_notify_received))) s =
               cnr /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__write_timer))) s = time0 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__delay))) s = delay /\
               read (memory :> bytes(word_add conn (word 4),1748)) s = cv1 /\
               read (memory :> bytes(word_add conn (word 1912),192)) s =
               cv2 /\
               read (memory :> bytes(word_add conn (word 2112),12)) s =
               cv3a /\
               read (memory :> bytes(word_add conn (word 2128),2152)) s =
               cv3b /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__out))) s = odata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__blob__size))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__read_cursor))) s = orc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__out__write_cursor))) s = owc /\
               read (memory :> bytelist(word_add odata (word(val orc)),
                                        val owc - val orc)) s = p /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__wire_bytes_out))) s = wbo /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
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
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes(io,iol)) s = st /\
               read (memory :> bytes(rio,riol)) s = rst /\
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
               (if conn = word 0 \/ blocked = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0xffffffff /\
                  (?m. m <= LENGTH p +
                            LENGTH(s2n_records_gcc13_O2 rcd nxt sv
                                    (s2n_shutdown_send_fragments_gcc13_O2
                                      (bit 2 cfl \/ bit 1 fflags) ear asent
                                      wrn w r)) /\
                       outp(read (memory :> bytes(io,iol)) s) =
                       APPEND (outp st)
                        (SUB_LIST(0,m)
                          (APPEND p
                            (s2n_records_gcc13_O2 rcd nxt sv
                              (s2n_shutdown_send_fragments_gcc13_O2
                                (bit 2 cfl \/ bit 1 fflags) ear asent
                                wrn w r))))) \/
                  outp(read (memory :> bytes(io,iol)) s) =
                  APPEND (outp st)
                   (APPEND p
                     (s2n_records_gcc13_O2 rcd nxt sv
                       (s2n_shutdown_send_fragments_gcc13_O2
                         (bit 2 cfl \/ bit 1 fflags) ear asent wrn w r))) /\
                  (if ~(ear = word 0) \/ ~(w = word 0) \/ ~(r = word 0) \/
                      ~(s2n_handshake_is_complete_gcc13_O2 sm hs12 sm12
                         (val htype) (val mn) \/ bit 20 cfl) \/
                      bit 2 cfl \/ ~(delay = word 0)
                   then
                     read X0 s = word 0 /\
                     read (memory :> bytes32 blocked) s = word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__read_closed))) s = word 1 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__write_closed))) s = word 1
                   else if ~(cnr = word 0) then
                     read X0 s = word 0 /\
                     read (memory :> bytes32 blocked) s = word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__write_closed))) s = word 1
                   else
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32 blocked) s = word 1 /\
                     (?m. m <= LENGTH(inp rst) /\
                          inp(read (memory :> bytes(rio,riol)) s) =
                          SUB_LIST(m,LENGTH(inp rst) - m) (inp rst)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ blocked = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4400),
                                            4400);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4400),
                                            4400);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(blocked,4);
                            memory :> bytes(conn,s2n_connection_size);
                            memory :> bytes(odata,val osize);
                            memory :> bytes(sa,sl);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4);
                            memory :> bytes(fr,frl);
                            memory :> bytes(bdata,val bsize);
                            memory :> bytes(idata,val isize);
                            memory :> bytes(rio,riol)]))`;;

let S2N_SHUTDOWN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SHUTDOWN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
