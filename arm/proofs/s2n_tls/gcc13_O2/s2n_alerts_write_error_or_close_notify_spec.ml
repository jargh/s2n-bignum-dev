(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_alerts_write_error_or_close_notify(conn) in the image sends the alert *)
(* (RFC 8446, 6) that ends the output of the struct s2n_connection at conn.  *)
(* If QUIC is enabled for it (s2n_connection_is_quic_enabled: bit 2 of the   *)
(* 32-bit word of flags cfl of the connection, or bit 1 of the byte fflags   *)
(* of its configuration cfg if that is not NULL), nothing is sent and the    *)
(* result is 0. Otherwise the alert is the 2 bytes tls_alert (lv,d) of       *)
(* common/tls13.ml for (lv,d) = s2n_alerts_write_alert_gcc13_O2 w r below:   *)
(* the fatal (2) alert w (the byte writer_alert_out of the connection) if it *)
(* is not 0, otherwise the fatal alert r (the byte reader_alert_out) if it   *)
(* is not 0, otherwise a warning (1) close_notify (0). The 2 bytes are put   *)
(* in the frame, a struct s2n_blob for them (data pointer, size 2) is set up *)
(* in the frame with s2n_blob_init, and s2n_record_write(conn, TLS_ALERT,    *)
(* &blob) writes the record into the output stuffer out of the connection    *)
(* (see s2n_record_write_spec.ml for the contract of s2n_record_writev that  *)
(* gives the record: the bytes rcd sv 21 a for the alert a and the sequence  *)
(* number sv, the 8 bytes at sa). If that returns 0 (which needs a largest   *)
(* payload mx of at least 2), the flag alert_sent (the byte at               *)
(* s2n_connection__alert_sent) becomes 1 and the result is 0; otherwise the  *)
(* result is -1. The function neither tests nor clears the pending alerts.   *)
(*                                                                           *)
(* Relation with RFC 8446, 6: S2N_ALERTS_WRITE_ALERT_TLS13 below states the  *)
(* alert with the names of common/tls13.ml. It is close_notify when no error *)
(* alert is pending (6.1: a party MUST send close_notify before closing its  *)
(* write side, unless it has sent an error alert), and otherwise the pending *)
(* error alert with the level fatal (6.2: error alerts MUST be sent as       *)
(* fatal); the close_notify is sent with the level warning (TLS 1.3          *)
(* receivers ignore the level of closure alerts).                            *)
(*                                                                           *)
(* The statement assumes that conn is not NULL (the code reads the alerts    *)
(* without testing it), that the stack does not wrap around the end of the   *)
(* address space, and what s2n_record_write_spec.ml does: TLS 1.3 with       *)
(* kernel TLS off (bit 17 of cfl clear), the contract                        *)
(* s2n_record_write_writev_contract2_gcc13_O2 of s2n_record_writev for the   *)
(* content type TLS_ALERT, and room for the record of the two bytes in the   *)
(* output stuffer (24 bytes after the write cursor). It uses 64 bytes of     *)
(* stack for its frame and 4144 more for s2n_record_write; with QUIC         *)
(* enabled, it changes only its frame.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_record_write_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_alerts_write_error_or_close_notify"; "s2n_connection__config";
   "s2n_connection__writer_alert_out"; "s2n_connection__reader_alert_out";
   "s2n_connection__alert_sent"; "TLS_ALERT"; "S2N_TLS_ALERT_LEVEL_WARNING";
   "S2N_TLS_ALERT_LEVEL_FATAL"; "S2N_TLS_ALERT_CLOSE_NOTIFY"];;

(* ------------------------------------------------------------------------- *)
(* The alert sent, as (level, description), from the pending alerts w and r *)
(* (0 for none), and the same with the names of common/tls13.ml.             *)
(* ------------------------------------------------------------------------- *)

let s2n_alerts_write_alert_gcc13_O2 = new_definition
 `s2n_alerts_write_alert_gcc13_O2 (w:byte) (r:byte) =
    if ~(w = word 0) then (word S2N_TLS_ALERT_LEVEL_FATAL:byte,w)
    else if ~(r = word 0) then (word S2N_TLS_ALERT_LEVEL_FATAL,r)
    else (word S2N_TLS_ALERT_LEVEL_WARNING,
          word S2N_TLS_ALERT_CLOSE_NOTIFY)`;;

let S2N_ALERTS_WRITE_ALERT_TLS13 = prove
 (`!w r. s2n_alerts_write_alert_gcc13_O2 w r =
         if ~(w = word 0) then (tls_alert_fatal,w)
         else if ~(r = word 0) then (tls_alert_fatal,r)
         else (tls_alert_warning,tls_alert_close_notify)`,
  REWRITE_TAC[s2n_alerts_write_alert_gcc13_O2; tls_alert_fatal;
              tls_alert_warning; tls_alert_close_notify]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_ALERTS_WRITE_ERROR_OR_CLOSE_NOTIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn cfl cfg fflags w r odata osize orc owc sv cv1 mx rcd nxt sa sl ovr
   mfl htype mode spv ip cp spp p cs ra c flg cty fiv riv tag ivp ivb keyp
   actx encf a k m ka kl
   (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ko:num->K)
   (SEAL:num->byte list->byte list->byte list->byte list->byte list)
   pc returnaddress stackpointer tga mmf slf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 4208 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     s2n_record_write_writev_contract2_gcc13_O2
      (word(pc + s2n_record_writev)) pc tga mmf slf tlsb ea el ev ka kl
      aeadv blkv cipv ko SEAL conn (word TLS_ALERT) cfg ovr mfl htype mode
      spv ip cp spp p cs ra c flg cty fiv riv tag ivp ivb keyp actx encf a k
      cv1 mx rcd nxt sa sl /\
     ~bit 17 cfl /\
     (~(c = word(pc + data_s2n_null_cipher)) ==> aeadv m actx = SOME(a,k)) /\
     ~(conn = word 0) /\ ~(odata = word 0) /\
     val owc + 24 <= val osize /\
     val orc <= val owc /\ val owc <= val osize /\
     val odata + val osize <= 2 EXP 64 /\
     val odata + val owc + 5 < 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 4208),4208))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size;
          odata,val osize] /\
     (~(cfg = word 0)
      ==> ALL (nonoverlapping (cfg,s2n_config_size))
           [word_sub stackpointer (word 4208),4208; tlsb,libs2n_tls_size;
            conn,s2n_connection_size]) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size; odata,val osize] /\
     ALL (nonoverlapping (odata,val osize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl; conn,s2n_connection_size;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; ea,el; ka,kl;
          p,s2n_crypto_parameters_size; cs,s2n_cipher_suite_size;
          ra,s2n_record_algorithm_size; c,s2n_cipher_size] /\
     ALL (nonoverlapping (p,s2n_crypto_parameters_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; ea,el; ka,kl;
          cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size;
          c,s2n_cipher_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_alerts_write_error_or_close_notify) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes32 conn) s = cfl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0)
                ==> read (memory :> bytes8 cfg) s = fflags /\
                    read (memory :> bytes32(word_add cfg
                           (word s2n_config__send_buffer_size_override))) s =
                    ovr) /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__writer_alert_out))) s = w /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__reader_alert_out))) s = r /\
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
               read (memory :> bytes(sa,sl)) s = sv /\
               read (memory :> bytes64 p) s = cs /\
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
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags then
                  read X0 s = word 0
                else
                  read X0 s = word 0xffffffff \/
                  read X0 s = word 0 /\ 2 <= mx /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__alert_sent))) s = word 1 /\
                  read (memory :> bytes(word_add conn (word 4),1748)) s =
                  cv1 /\
                  val owc +
                  LENGTH(rcd sv (word TLS_ALERT)
                          (tls_alert
                            (s2n_alerts_write_alert_gcc13_O2 w r))) <=
                  val osize /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__out__write_cursor))) s =
                  word(val owc +
                       LENGTH(rcd sv (word TLS_ALERT)
                               (tls_alert
                                 (s2n_alerts_write_alert_gcc13_O2 w r)))) /\
                  read (memory :> bytelist(word_add odata (word(val owc)),
                         LENGTH(rcd sv (word TLS_ALERT)
                                 (tls_alert
                                   (s2n_alerts_write_alert_gcc13_O2 w r)))))
                       s =
                  rcd sv (word TLS_ALERT)
                   (tls_alert(s2n_alerts_write_alert_gcc13_O2 w r)) /\
                  read (memory :> bytes(sa,sl)) s =
                  nxt sv (word TLS_ALERT)
                   (tls_alert(s2n_alerts_write_alert_gcc13_O2 w r)) /\
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        aead_frame aeadv blkv cipv ko m {actx} {} {} m' /\
                        (~(c = word(pc + data_s2n_null_cipher))
                         ==> aeadv m' actx = SOME(a,k)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if bit 2 cfl \/ ~(cfg = word 0) /\ bit 1 fflags
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),
                                            64)]
            else MAYCHANGE [memory :> bytes(word_sub stackpointer
                                             (word 4208),4208);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_add conn
                                       (word s2n_connection__client),16);
                            memory :> bytes(word_add conn
                                 (word s2n_connection__out__write_cursor),8);
                            memory :> bytes(word_add conn
                                 (word s2n_connection__alert_sent),1);
                            memory :> bytes(word_add odata (word(val owc)),
                                            val osize - val owc);
                            memory :> bytes(sa,sl);
                            memory :> bytes(ka,kl)]))`;;

let S2N_ALERTS_WRITE_ERROR_OR_CLOSE_NOTIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ALERTS_WRITE_ERROR_OR_CLOSE_NOTIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
