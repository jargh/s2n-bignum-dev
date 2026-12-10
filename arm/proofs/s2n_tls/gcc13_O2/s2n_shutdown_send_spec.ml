(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_shutdown_send(conn, blocked) in the image closes the write side of    *)
(* the struct s2n_connection at conn (RFC 8446, 6.1). If conn or blocked is  *)
(* NULL, the error S2N_ERR_NULL is reported and the result is -1. Otherwise  *)
(* the 32-bit s2n_blocked_status at blocked becomes 0 (S2N_NOT_BLOCKED) and: *)
(*                                                                           *)
(*  - if neither the send nor the receive callback of the connection is set *)
(*    (sendf and recvf NULL), the result is 0;                               *)
(*  - otherwise the flag write_closed of the connection is set (with         *)
(*    s2n_atomic_flag_set) and s2n_flush(conn, blocked) sends what is        *)
(*    pending in the output stuffer out (the bytes p) and the pending        *)
(*    warning alert wrn (the byte reader_warning_out), as in                 *)
(*    s2n_flush_spec.ml; if that fails, the result is -1;                    *)
(*  - if an error alert has been received (the 32-bit flag                   *)
(*    error_alert_received ear is not 0, s2n_atomic_flag_test) or an alert   *)
(*    has already been sent (bit 0 of the byte alert_sent asent), the result *)
(*    is 0;                                                                  *)
(*  - otherwise s2n_timer_elapsed gives the time elapsed since the write     *)
(*    timer of the connection was started (time0, by the monotonic clock of  *)
(*    its configuration cfg; -1 if the clock fails, S2N_ERR_CANCELLED). If   *)
(*    it is less than the 64-bit blinding delay of the connection, the error *)
(*    S2N_ERR_SHUTDOWN_PAUSED is reported and the result is -1 (the caller   *)
(*    retries later);                                                        *)
(*  - otherwise s2n_alerts_write_error_or_close_notify(conn) writes the      *)
(*    closing alert (see s2n_alerts_write_error_or_close_notify_spec.ml: the *)
(*    pending error alert w or r, or close_notify, nothing with QUIC) into   *)
(*    out (-1 if that fails), and s2n_flush(conn, blocked) sends it; the     *)
(*    result is 0 if that succeeds and -1 otherwise.                         *)
(*                                                                           *)
(* The records sent are those of s2n_flush_spec.ml for the fragments        *)
(* s2n_shutdown_send_fragments_gcc13_O2 q ear asent wrn w r below (q: QUIC,  *)
(* bit 2 of the 32-bit flags cfl or bit 1 of the byte fflags of cfg): the    *)
(* warning alert, then the closing alert unless ear is not 0, bit 0 of asent *)
(* is set, or q. On success the output of the send callback has p and those *)
(* records appended, *blocked is 0, out is empty, alert_sent is 1 if the     *)
(* closing alert was sent, and the time elapsed (some t - time0) was at      *)
(* least the delay if the closing alert was due. On failure *blocked is 2    *)
(* (S2N_BLOCKED_ON_WRITE, a send failed) and a prefix of those bytes has     *)
(* been sent, or *blocked is 0, the closing alert was due and not sent, and  *)
(* the error is S2N_ERR_CANCELLED, S2N_ERR_SHUTDOWN_PAUSED (with an elapsed  *)
(* time less than the delay) or that of the writing of the alert.            *)
(*                                                                           *)
(* Relation with RFC 8446, 6.1: the closing alert is close_notify unless an *)
(* error alert is pending (S2N_SHUTDOWN_SEND_FRAGMENTS_TLS13 below states it *)
(* with the names of common/tls13.ml), and it is not sent after an error     *)
(* alert has been received or an alert has been sent.                        *)
(*                                                                           *)
(* The record layer is that of s2n_record_write_spec.ml: the sequence number *)
(* at sa (8 bytes inside the crypto parameters cpar of the writing side)     *)
(* with the abstract functions rcd and nxt, and AWS-LC's region (ka,kl),     *)
(* under the contract s2n_record_write_writev_contract2_gcc13_O2 of          *)
(* s2n_record_writev for the content type TLS_ALERT. The statement assumes   *)
(* TLS 1.3 with kernel TLS off (bit 17 of cfl clear), an AEAD context in     *)
(* AWS-LC's state mst for an AEAD cipher, room in out for an alert (24       *)
(* bytes; out is empty after s2n_flush), that the configuration is not NULL  *)
(* (its clock is read without a test), that out is a valid stuffer with an   *)
(* allocated buffer, that the regions (the stack, the thread-local block,    *)
(* the connection, the buffer of out, the crypto parameters and AWS-LC's     *)
(* region, the regions of the send callback and of the clock, errno,         *)
(* *blocked and the configuration) are separate and that the stack does not  *)
(* wrap around the end of the address space. It uses 48 bytes of stack for   *)
(* its frame and 4272 more for its callees (s2n_flush).                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_set_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_test_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_flush_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_timer_elapsed_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alerts_write_error_or_close_notify_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_shutdown_send"; "s2n_connection_size"; "s2n_config_size";
   "s2n_connection__config"; "s2n_connection__send";
   "s2n_connection__recv"; "s2n_connection__send_io_context";
   "s2n_connection__write_timer"; "s2n_connection__delay";
   "s2n_connection__client"; "s2n_connection__out";
   "s2n_connection__out__blob__size"; "s2n_connection__out__read_cursor";
   "s2n_connection__out__write_cursor";
   "s2n_connection__writer_alert_out"; "s2n_connection__reader_alert_out";
   "s2n_connection__reader_warning_out"; "s2n_connection__alert_sent";
   "s2n_connection__error_alert_received";
   "s2n_connection__wire_bytes_out"; "s2n_connection__write_closed";
   "s2n_config__monotonic_clock"; "s2n_config__monotonic_clock_ctx";
   "libs2n_data"; "libs2n_data_size"; "got_errno_location"; "got_memmove";
   "got_memset"; "got_clock_gettime"; "TLS_ALERT"; "S2N_ERR_NULL";
   "S2N_ERR_CANCELLED";
   "S2N_ERR_SHUTDOWN_PAUSED"];;

(* ------------------------------------------------------------------------- *)
(* The fragments sent, for QUIC q, the flags ear (error_alert_received) and  *)
(* asent (alert_sent), the pending warning alert wrn and the pending alerts  *)
(* w and r; the record view of the connection from byte 2112 with            *)
(* write_closed (at 2124) set to 1.                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_shutdown_send_fragments_gcc13_O2 = new_definition
 `s2n_shutdown_send_fragments_gcc13_O2 q (ear:int32) (asent:byte) wrn w r =
    APPEND (s2n_flush_alerts_gcc13_O2 q wrn)
     (if ~(ear = word 0) \/ bit 0 asent \/ q then []
      else [word TLS_ALERT:byte,
            tls_alert(s2n_alerts_write_alert_gcc13_O2 w r)])`;;

let s2n_shutdown_send_view3_gcc13_O2 = new_definition
 `s2n_shutdown_send_view3_gcc13_O2 (cv3a:num) (cv3b:num) =
    cv3a + 2 EXP 96 * (1 + 2 EXP 32 * cv3b)`;;

let S2N_SHUTDOWN_SEND_FRAGMENTS_TLS13 = prove
 (`!q ear asent wrn w r.
     ~q /\ ear = word 0 /\ ~bit 0 asent /\ wrn = word 0
     ==> s2n_shutdown_send_fragments_gcc13_O2 q ear asent wrn w r =
         [word TLS_ALERT,
          tls_alert(if ~(w = word 0) then (tls_alert_fatal,w)
                    else if ~(r = word 0) then (tls_alert_fatal,r)
                    else (tls_alert_warning,tls_alert_close_notify))]`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_shutdown_send_fragments_gcc13_O2;
                  s2n_flush_alerts_gcc13_O2; S2N_ALERTS_WRITE_ALERT_TLS13;
                  APPEND]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SHUTDOWN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn blocked cfl cfg fflags clk cctx sendf recvf ctx wrn w r asent ear
   time0 delay odata osize orc owc p wbo cv1 mx rcd nxt sa sl sv st fr frl
   ovr mfl htype mode spv ip cp spp cpar cs ra c flg cty fiv riv tag ivp ivb
   keyp actx encf a k mst ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   pc returnaddress stackpointer tga errf eloc mmf slf tlsb ea el ev io iol
   outp intr cgf.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 4320 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_connection_recv_stuffer_errno_location_contract errf eloc ea el ev /\
     memmove_contract mmf ea el ev /\
     (~(sendf = word 0)
      ==> s2n_connection_send_stuffer_send_contract_gcc13_O2 sendf 256 pc
           tga tlsb ea el ev eloc ctx io iol outp intr) /\
     s2n_record_write_writev_contract2_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL conn (word TLS_ALERT) cfg ovr mfl htype mode
      spv ip cp spp cpar cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k
      cv1 mx rcd nxt sa sl /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev fr frl cctx cgf /\
     ALL (nonoverlapping (word_sub stackpointer (word 4320),4320))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0) /\ ~(blocked = word 0)
      ==> ~(cfg = word 0) /\ ~(odata = word 0) /\
          val conn + s2n_connection_size <= 2 EXP 64 /\
          val orc <= val owc /\ val owc <= val osize /\
          val odata + val osize <= 2 EXP 64 /\
          24 <= val osize /\ val odata + 5 < 2 EXP 64 /\
          ~bit 17 cfl /\
          (~(c = word(pc + data_s2n_null_cipher))
           ==> aeadv mst actx = SOME(a,k)) /\
          PAIRWISE nonoverlapping
           [word_sub stackpointer (word 4320),4320; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; odata,val osize;
            cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4;
            cfg,s2n_config_size; fr,frl; ka,kl; cs,s2n_cipher_suite_size;
            ra,s2n_record_algorithm_size; c,s2n_cipher_size] /\
          ALLPAIRS nonoverlapping
           [word_sub stackpointer (word 4320),4320; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; odata,val osize;
            cpar,s2n_crypto_parameters_size; io,iol; eloc,4; blocked,4;
            cfg,s2n_config_size; fr,frl; ka,kl]
           [word 0,1; word pc,libs2n_size;
            word(pc + libs2n_data),libs2n_data_size; ea,el] /\
          ALLPAIRS nonoverlapping
           [cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
            c,s2n_cipher_size]
           [word 0,1; word pc,libs2n_size; ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_shutdown_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = blocked /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0)
                ==> read (memory :> bytes8 cfg) s = fflags /\
                    read (memory :> bytes32(word_add cfg
                           (word s2n_config__send_buffer_size_override))) s =
                    ovr /\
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
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__write_timer))) s = time0 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__delay))) s = delay /\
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
               read (memory :> bytes(word_add conn (word 4),1748)) s = cv1 /\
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
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes64 cpar) s = cs /\
               read (memory :> bytes64(word_add cs
                      (word s2n_cipher_suite__record_alg))) s = ra /\
               read (memory :> bytes64 ra) s = c /\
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
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_seal))) s =
               slf /\
               read (memory :> bytes(io,iol)) s = st /\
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
               (if conn = word 0 \/ blocked = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if sendf = word 0 /\ recvf = word 0 then
                  read X0 s = word 0 /\
                  read (memory :> bytes32 blocked) s = word 0
                else
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__write_closed))) s = word 1 /\
                  (read X0 s = word 0 /\
                   read (memory :> bytes32 blocked) s = word 0 /\
                   outp(read (memory :> bytes(io,iol)) s) =
                   APPEND (outp st)
                    (APPEND p
                      (s2n_records_gcc13_O2 rcd nxt sv
                        (s2n_shutdown_send_fragments_gcc13_O2
                          (bit 2 cfl \/ bit 1 fflags) ear asent wrn w r))) /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__read_cursor))) s =
                   word 0 /\
                   read (memory :> bytes32(word_add conn
                          (word s2n_connection__out__write_cursor))) s =
                   word 0 /\
                   read (memory :> bytes64(word_add conn
                          (word s2n_connection__wire_bytes_out))) s =
                   word_add wbo
                    (word(LENGTH p +
                          LENGTH(s2n_records_gcc13_O2 rcd nxt sv
                                  (s2n_shutdown_send_fragments_gcc13_O2
                                    (bit 2 cfl \/ bit 1 fflags) ear asent
                                    wrn w r)))) /\
                   read (memory :> bytes8(word_add conn
                          (word s2n_connection__reader_warning_out))) s =
                   word 0 /\
                   read (memory :> bytes8(word_add conn
                          (word s2n_connection__alert_sent))) s =
                   (if ~(ear = word 0) \/ bit 0 asent \/
                       bit 2 cfl \/ bit 1 fflags
                    then asent else word 1) /\
                   read (memory :> bytes32 conn) s = cfl /\
                   read (memory :> bytes(word_add conn (word 4),1748)) s =
                   cv1 /\
                   read (memory :> bytes(sa,sl)) s =
                   s2n_record_state_gcc13_O2 nxt sv
                    (s2n_shutdown_send_fragments_gcc13_O2
                      (bit 2 cfl \/ bit 1 fflags) ear asent wrn w r) /\
                   (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                         aead_frame aeadv blkv cipv ko mst {actx} {} {} m' /\
                         (~(c = word(pc + data_s2n_null_cipher))
                          ==> aeadv m' actx = SOME(a,k))) /\
                   (ear = word 0 /\ ~bit 0 asent
                    ==> ?t. val delay <= val(word_sub t time0)) \/
                   read X0 s = word 0xffffffff /\
                   (read (memory :> bytes32 blocked) s = word 2 /\
                    (?m. m <= LENGTH p +
                              LENGTH(s2n_records_gcc13_O2 rcd nxt sv
                                      (s2n_shutdown_send_fragments_gcc13_O2
                                        (bit 2 cfl \/ bit 1 fflags) ear
                                        asent wrn w r)) /\
                         outp(read (memory :> bytes(io,iol)) s) =
                         APPEND (outp st)
                          (SUB_LIST(0,m)
                            (APPEND p
                              (s2n_records_gcc13_O2 rcd nxt sv
                                (s2n_shutdown_send_fragments_gcc13_O2
                                  (bit 2 cfl \/ bit 1 fflags) ear asent
                                  wrn w r))))) \/
                    read (memory :> bytes32 blocked) s = word 0 /\
                    ear = word 0 /\ ~bit 0 asent /\
                    outp(read (memory :> bytes(io,iol)) s) =
                    APPEND (outp st)
                     (APPEND p
                       (s2n_records_gcc13_O2 rcd nxt sv
                         (s2n_flush_alerts_gcc13_O2
                           (bit 2 cfl \/ bit 1 fflags) wrn))) /\
                    (read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s =
                     word S2N_ERR_CANCELLED \/
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s =
                     word S2N_ERR_SHUTDOWN_PAUSED /\
                     (?t. val(word_sub t time0) < val delay) \/
                     ~(bit 2 cfl \/ bit 1 fflags))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ blocked = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4320),
                                            4320);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4320),
                                            4320);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(blocked,4);
                            memory :> bytes(conn,4);
                            memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__out__read_cursor),12);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__reader_warning_out),2);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__wire_bytes_out),8);
                            memory :> bytes(word_add conn
                                  (word s2n_connection__write_closed),4);
                            memory :> bytes(io,iol);
                            memory :> bytes(eloc,4);
                            memory :> bytes(odata,val osize);
                            memory :> bytes(sa,sl);
                            memory :> bytes(fr,frl);
                            memory :> bytes(ka,kl)]))`;;

let S2N_SHUTDOWN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SHUTDOWN_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
