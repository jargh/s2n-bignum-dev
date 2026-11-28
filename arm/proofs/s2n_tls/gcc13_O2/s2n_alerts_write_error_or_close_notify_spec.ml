(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_alerts_write_error_or_close_notify(conn) in the image sends the alert *)
(* (RFC 8446, 6) that ends the output of the struct s2n_connection at conn.  *)
(* If QUIC is enabled for it (s2n_connection_is_quic_enabled: bit 2 of the   *)
(* byte cflags of the connection, or bit 1 of the byte fflags of its         *)
(* configuration cfg if that is not NULL), nothing is sent and the result is *)
(* 0. Otherwise the alert is the 2 bytes tls_alert (lv,d) of                 *)
(* common/tls13.ml for (lv,d) = s2n_alerts_write_alert_gcc13_O2 w r below:   *)
(* the fatal (2) alert w (the byte writer_alert_out of the connection) if it *)
(* is not 0, otherwise the fatal alert r (the byte reader_alert_out) if it   *)
(* is not 0, otherwise a warning (1) close_notify (0). The 2 bytes are put   *)
(* in the frame, a struct s2n_blob for them (data pointer, size 2) is set up *)
(* in the frame with s2n_blob_init, and s2n_record_write(conn, TLS_ALERT,    *)
(* &blob) sends the record; if that returns 0, the flag alert_sent (the byte *)
(* at s2n_connection__alert_sent) becomes 1 and the result is 0, otherwise   *)
(* the result is -1.                                                         *)
(*                                                                           *)
(* Relation with RFC 8446, 6: the alert is close_notify when no error alert  *)
(* is pending (a party MUST send close_notify before closing its write side, *)
(* unless it has sent an error alert), and otherwise the pending error alert *)
(* with the level fatal (6.2: error alerts MUST be sent as fatal); the       *)
(* close_notify is sent with the level warning (TLS 1.3 receivers ignore     *)
(* the level of closure alerts).                                             *)
(*                                                                           *)
(* s2n_record_write, which protects and frames the record (RFC 8446, 5), is  *)
(* not proved: its behaviour is the contract                                 *)
(* s2n_alerts_write_record_write_contract_gcc13_O2 below, a hypothesis of    *)
(* the statement, for regions given as parameters: called with a            *)
(* connection, a content type ct and a blob with the bytes data, it may      *)
(* change a region (rw,rwl) (the record layer: the output stuffer of the     *)
(* connection and its buffer, the sequence numbers and the other state it    *)
(* updates), s2n-tls's thread-local variables and 4096 bytes of stack, using *)
(* a region (rr,rrl) with the contents rrv that it only reads, and returns 0 *)
(* or -1 as the predicate ok of the contents rv of (rw,rwl), ct and data     *)
(* says. The statement assumes that conn is not NULL (the code reads the     *)
(* alerts without testing it), that the stack does not wrap around the end   *)
(* of the address space, and the separation of the connection, the regions   *)
(* of the contract and the stack. It uses 64 bytes of stack for its frame    *)
(* and 4096 more for its callees.                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_alerts_write_error_or_close_notify"; "s2n_record_write";
   "s2n_connection_size"; "s2n_connection__config";
   "s2n_connection__writer_alert_out"; "s2n_connection__reader_alert_out";
   "s2n_connection__alert_sent"; "TLS_ALERT"; "got_memmove"; "got_memset";
   "S2N_TLS_ALERT_LEVEL_WARNING"; "S2N_TLS_ALERT_LEVEL_FATAL";
   "S2N_TLS_ALERT_CLOSE_NOTIFY"];;

(* ------------------------------------------------------------------------- *)
(* The alert sent, as (level, description), from the pending alerts w and r *)
(* (0 for none).                                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_alerts_write_alert_gcc13_O2 = new_definition
 `s2n_alerts_write_alert_gcc13_O2 (w:byte) (r:byte) =
    if ~(w = word 0) then (word S2N_TLS_ALERT_LEVEL_FATAL:byte,w)
    else if ~(r = word 0) then (word S2N_TLS_ALERT_LEVEL_FATAL,r)
    else (word S2N_TLS_ALERT_LEVEL_WARNING,
          word S2N_TLS_ALERT_CLOSE_NOTIFY)`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_record_write in the image, for the regions (rr,rrl)  *)
(* (read, contents rrv) and (rw,rwl) (written) and the predicate ok of       *)
(* success.                                                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_alerts_write_record_write_contract_gcc13_O2 = new_definition
 `s2n_alerts_write_record_write_contract_gcc13_O2
    (pc:num) (tga:int64) (mmf:int64) (msf:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (rr:int64) (rrl:num) (rrv:num) (rw:int64) (rwl:num)
    (ok:num->byte->byte list->bool) <=>
  !conn ct b bd data rv returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     LENGTH data < 2 EXP 32 /\
     ALL (nonoverlapping (word_sub stackpointer (word 4096),4096))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; rr,rrl; rw,rwl; b,24;
          bd,LENGTH data] /\
     ALL (nonoverlapping (rw,rwl))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; rr,rrl; b,24; bd,LENGTH data] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; rr,rrl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_record_write) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (W1 :> bottom_16 :> bottom_8) s = ct /\
               read X2 s = b /\
               read (memory :> bytes64 b) s = bd /\
               read (memory :> bytes32(word_add b (word 8))) s =
               word(LENGTH data) /\
               read (memory :> bytelist(bd,LENGTH data)) s = data /\
               read (memory :> bytes(rr,rrl)) s = rrv /\
               read (memory :> bytes(rw,rwl)) s = rv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s =
               (if ok rv ct data then word 0 else word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4096),4096);
                      memory :> bytes(rw,rwl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_ALERTS_WRITE_ERROR_OR_CLOSE_NOTIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn cflags cfg fflags w r rr rrl rrv rw rwl rv ok pc returnaddress
   stackpointer tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 4160 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_alerts_write_record_write_contract_gcc13_O2 pc tga mmf msf tlsb
      ea el ev rr rrl rrv rw rwl ok /\
     ~(conn = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word 4160),4160))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; rr,rrl; rw,rwl;
          conn,s2n_connection_size] /\
     ALL (nonoverlapping (rw,rwl))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; rr,rrl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el; rr,rrl] /\
     nonoverlapping (conn,s2n_connection_size) (word pc,libs2n_size) /\
     (~(cfg = word 0)
      ==> nonoverlapping (cfg,1) (word_sub stackpointer (word 4160),4160))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_alerts_write_error_or_close_notify) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes8 conn) s = cflags /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = cfg /\
               (~(cfg = word 0) ==> read (memory :> bytes8 cfg) s = fflags) /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__writer_alert_out))) s = w /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__reader_alert_out))) s = r /\
               read (memory :> bytes(rr,rrl)) s = rrv /\
               read (memory :> bytes(rw,rwl)) s = rv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if bit 2 cflags \/ ~(cfg = word 0) /\ bit 1 fflags then
                  read X0 s = word 0
                else if ok rv (word TLS_ALERT)
                         (tls_alert(s2n_alerts_write_alert_gcc13_O2 w r))
                then
                  read X0 s = word 0 /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__alert_sent))) s = word 1
                else read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 4160),4160);
                      memory :> bytes(rw,rwl);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add conn
                        (word s2n_connection__alert_sent),1)])`;;

let S2N_ALERTS_WRITE_ERROR_OR_CLOSE_NOTIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ALERTS_WRITE_ERROR_OR_CLOSE_NOTIFY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
