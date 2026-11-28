(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_process_alert_fragment(conn) in the image processes the fragment of a *)
(* received record of type alert (RFC 8446, 6), the bytes of the struct      *)
(* s2n_stuffer in of the struct s2n_connection at conn between its read and  *)
(* write cursors irc and iwc (ibdata is the data pointer of its blob, and    *)
(* [lv; d] the two bytes at its read cursor). The alert is copied into the   *)
(* stuffer alert_in of the connection, whose blob is the 2 bytes             *)
(* alert_in_data of the connection (arc, awc and ahwm are its cursors and    *)
(* high water mark, afl its flags), and then acted on:                       *)
(*                                                                           *)
(*  - a NULL conn: the error S2N_ERR_NULL is reported (result -1);           *)
(*  - a fragment of other than 2 bytes: S2N_ERR_BAD_MESSAGE (an alert must   *)
(*    be exactly one record of 2 bytes, RFC 8446, 5.1);                      *)
(*  - 2 bytes already in alert_in: S2N_ERR_ALERT_PRESENT;                    *)
(*  - a QUIC connection (s2n_connection_is_quic_enabled: bit 2 of the byte  *)
(*    cflags of the connection or bit 1 of the byte fflags of its            *)
(*    configuration cfg): S2N_ERR_BAD_MESSAGE;                               *)
(*  - otherwise s2n_stuffer_copy moves the 2 bytes into alert_in, which      *)
(*    fails with S2N_ERR_STUFFER_IS_FULL if alert_in is not empty (its write *)
(*    cursor is not 0) and with S2N_ERR_NULL for a NULL ibdata; on success   *)
(*    the read cursor of in advances by 2, the write cursor of alert_in is 2 *)
(*    and alert_in_data is [lv; d]. Then (with tls13 the condition           *)
(*    s2n_process_alert_fragment_tls13_gcc13_O2 below: the protocol version  *)
(*    of the connection, as s2n_connection_get_protocol_version gives it, is *)
(*    above TLS 1.2 and actual_protocol_version_established est is set):     *)
(*    - description d 0 (close_notify): the flags read_closed and            *)
(*      close_notify_received are set and the result is 0;                   *)
(*    - otherwise, if the alert is ignored                                   *)
(*      (s2n_process_alert_fragment_ignored_gcc13_O2: for tls13, d is 90,    *)
(*      user_canceled; otherwise lv is 1, warning, and the alert_behavior of *)
(*      the configuration, the 32-bit beh, is 1, S2N_ALERT_IGNORE_WARNINGS), *)
(*      alert_in is wiped with s2n_stuffer_wipe (its cursors and high water  *)
(*      mark become 0, its tainted flag is cleared and alert_in_data is      *)
(*      overwritten with the pattern 0x77) and the result is 0;              *)
(*    - otherwise the alert is fatal: if s2n_allowed_to_cache_connection     *)
(*      says so (no client authentication and the session cache in use, bit *)
(*      3 of fflags) and the session id is not empty (its length sidlen, the *)
(*      byte at s2n_connection__session_id_len), the cache_delete callback   *)
(*      of the configuration (the pointer cdel, with its data cdata) is      *)
(*      called with the connection, cdata, the address of the session id and *)
(*      sidlen; then s2n_connection_set_closed sets read_closed and          *)
(*      write_closed, the flag error_alert_received is set, the error        *)
(*      S2N_ERR_ALERT is reported and the result is -1.                      *)
(*                                                                           *)
(* Relation with RFC 8446, 6: S2N_PROCESS_ALERT_FRAGMENT_TLS_GET_ALERT below *)
(* shows that the decoder tls_get_alert of common/tls13.ml accepts a         *)
(* fragment exactly when it has 2 bytes, the level and the description; the *)
(* code rejects the other fragments, as 5.1 requires (no fragmentation or    *)
(* coalescing of alerts). The levels are not checked: close_notify closes    *)
(* reading whatever its level, a TLS 1.3 user_canceled is ignored whatever   *)
(* its level (6.1: closure alerts), and all other alerts are fatal under     *)
(* TLS 1.3 regardless of the level, as 6.2 requires; before TLS 1.3 is       *)
(* established, warnings are ignored only if the configuration says so. The  *)
(* close_notify leaves the alert in alert_in, so that a further alert record *)
(* is rejected with S2N_ERR_ALERT_PRESENT.                                   *)
(*                                                                           *)
(* The callback is called through a pointer of the configuration, so the     *)
(* statement is generic in it: its behaviour is the contract                 *)
(* s2n_process_alert_fragment_cache_delete_contract_gcc13_O2 below (it may   *)
(* change a region (cw,cwl) of memory, such as the cache, and n bytes of     *)
(* stack, relying on its code and data (cb,cbl) with contents cbv), assumed  *)
(* when the session cache is in use and the session id is not empty. The     *)
(* statement assumes that the connection is not NULL for the facts about its *)
(* fields, that it does not wrap around the end of the address space, that   *)
(* it and its configuration are separate from the stack, the thread-local    *)
(* block and each other, that cfg is not NULL (the code reads alert_behavior *)
(* and the callback without testing it), the invariants of valid stuffers    *)
(* (with alert_in on alert_in_data, 2 bytes, not growable), and the          *)
(* contracts of memmove and memset that the callees use. It uses 48 bytes of *)
(* stack for its frame and 256 more for its callees (the callback may use    *)
(* 256 bytes).                                                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_is_quic_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_copy_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_protocol_version_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_allowed_to_cache_connection_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_set_closed_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_atomic_flag_set_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_process_alert_fragment"; "s2n_connection_size"; "s2n_config_size";
   "s2n_connection__config"; "s2n_connection__mode";
   "s2n_connection__client_protocol_version";
   "s2n_connection__server_protocol_version";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__actual_protocol_version_established";
   "s2n_connection__session_id"; "s2n_connection__session_id_len";
   "s2n_connection__client_cert_auth_type_overridden";
   "s2n_connection__client_cert_auth_type"; "s2n_connection__in";
   "s2n_connection__in__blob__size"; "s2n_connection__in__read_cursor";
   "s2n_connection__in__write_cursor"; "s2n_connection__alert_in_data";
   "s2n_connection__alert_in"; "s2n_connection__alert_in__blob__size";
   "s2n_connection__alert_in__read_cursor";
   "s2n_connection__alert_in__write_cursor";
   "s2n_connection__alert_in__high_water_mark";
   "s2n_connection__alert_in__alloced";
   "s2n_connection__error_alert_received";
   "s2n_connection__close_notify_received";
   "s2n_connection__read_closed"; "s2n_connection__write_closed";
   "s2n_config__cache_delete"; "s2n_config__cache_delete_data";
   "s2n_config__client_cert_auth_type_overridden";
   "s2n_config__client_cert_auth_type"; "s2n_config__alert_behavior";
   "got_memmove"; "got_memset"; "S2N_ERR_NULL"; "S2N_ERR_BAD_MESSAGE";
   "S2N_ERR_ALERT_PRESENT"; "S2N_ERR_STUFFER_IS_FULL"; "S2N_ERR_ALERT"];;

(* ------------------------------------------------------------------------- *)
(* The alerts of common/tls13.ml: a fragment is one alert exactly when it    *)
(* has 2 bytes.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_PROCESS_ALERT_FRAGMENT_TLS_GET_ALERT = prove
 (`(!l lv d. tls_decode tls_get_alert l = SOME(lv,d) <=> l = [lv; d]) /\
   (!l. tls_decode tls_get_alert l = NONE <=> ~(LENGTH l = 2))`,
  let th = MATCH_MP TLS_DECODE_DECODES TLS_DECODES_GET_ALERT in
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[th; tls_alert]; DISCH_TAC] THEN
  GEN_TAC THEN
  REWRITE_TAC[MESON[option_DISTINCT; cases "option"]
   `x = NONE <=> ~(?a:A. x = SOME a)`] THEN
  ASM_REWRITE_TAC[EXISTS_PAIR_THM] THEN
  REWRITE_TAC[num_CONV `2`; num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The contract of a cache_delete callback at f: called with any four        *)
(* arguments, it returns, using at most n bytes of stack and changing no     *)
(* other memory than (cw,cwl), in any state where its code and data (cb,cbl) *)
(* have the contents cbv.                                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_process_alert_fragment_cache_delete_contract_gcc13_O2 =
  new_definition
 `s2n_process_alert_fragment_cache_delete_contract_gcc13_O2
    (f:int64) (n:num) (cb:int64) (cbl:num) (cbv:num) (cw:int64)
    (cwl:num) <=>
  !conn data key keylen returnaddress stackpointer.
     aligned 16 stackpointer /\
     nonoverlapping (word_sub stackpointer (word n),n) (cb,cbl) /\
     nonoverlapping (cw,cwl) (cb,cbl)
     ==> ensures arm
          (\s. read PC s = f /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [conn; data; key; keylen] s /\
               read (memory :> bytes(cb,cbl)) s = cbv)
          (\s. read PC s = returnaddress)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(cw,cwl)])`;;

(* ------------------------------------------------------------------------- *)
(* The connection is a TLS 1.3 one for the alerts (the protocol version from *)
(* the actual one, the mode and the client and server ones is above TLS 1.2, *)
(* and actual_protocol_version_established is set), and the alert (lv, d)   *)
(* is ignored (user_canceled under TLS 1.3; a warning otherwise, if the      *)
(* alert_behavior beh of the configuration is S2N_ALERT_IGNORE_WARNINGS, 1). *)
(* ------------------------------------------------------------------------- *)

let s2n_process_alert_fragment_tls13_gcc13_O2 = new_definition
 `s2n_process_alert_fragment_tls13_gcc13_O2
    (actual:byte) (mode:int32) (cv:byte) (sv:byte) (est:byte) <=>
    33 < val(s2n_connection_protocol_version_gcc13_O2 actual mode cv sv) /\
    ~(est = word 0)`;;

let s2n_process_alert_fragment_ignored_gcc13_O2 = new_definition
 `s2n_process_alert_fragment_ignored_gcc13_O2
    tls13 (lv:byte) (d:byte) (beh:int32) <=>
    if tls13 then d = word 90 else lv = word 1 /\ beh = word 1`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_PROCESS_ALERT_FRAGMENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn cflags cfg mode cv sv actual est sidlen cov ctype ibdata ibsize irc
   iwc lv d arc awc ahwm afl fflags cdel cdata fov ftype beh cb cbl cbv cw
   cwl pc returnaddress stackpointer tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (bit 3 fflags /\ ~(sidlen = word 0)
      ==> s2n_process_alert_fragment_cache_delete_contract_gcc13_O2
           cdel 256 cb cbl cbv cw cwl) /\
     ALL (nonoverlapping (word_sub stackpointer (word 304),304))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> ~(cfg = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
          val irc <= val iwc /\ val iwc <= val ibsize /\
          val ibdata + val ibsize <= 2 EXP 64 /\
          val arc <= val awc /\ val awc <= val ahwm /\ val ahwm <= 2 /\
          ~bit 1 afl /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 304),304; tlsb,libs2n_tls_size;
            ea,el] /\
          ALL (nonoverlapping (cfg,s2n_config_size))
           [word_sub stackpointer (word 304),304; tlsb,libs2n_tls_size;
            conn,s2n_connection_size] /\
          ALL (nonoverlapping (ibdata,val ibsize))
           [word_sub stackpointer (word 304),304; tlsb,libs2n_tls_size;
            conn,s2n_connection_size] /\
          ALL (nonoverlapping (cb,cbl))
           [word_sub stackpointer (word 304),304; tlsb,libs2n_tls_size;
            conn,s2n_connection_size] /\
          ALL (nonoverlapping (cw,cwl))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8; word(pc + got_memset),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 304),304; tlsb,libs2n_tls_size;
            ea,el; conn,s2n_connection_size; cb,cbl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_process_alert_fragment) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes8 conn) s = cflags /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = cfg /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__client_protocol_version))) s =
                    cv /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__server_protocol_version))) s =
                    sv /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    actual /\
                    read (memory :> bytes8(word_add conn
                 (word s2n_connection__actual_protocol_version_established)))
                         s = est /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__session_id_len))) s =
                    sidlen /\
                    read (memory :> bytes8(word_add conn
                     (word s2n_connection__client_cert_auth_type_overridden)))
                         s = cov /\
                    read (memory :> bytes32(word_add conn
                     (word s2n_connection__client_cert_auth_type))) s =
                    ctype /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__in))) s = ibdata /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__in__blob__size))) s =
                    ibsize /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__in__read_cursor))) s = irc /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__in__write_cursor))) s = iwc /\
                    read (memory :> bytelist(word_add ibdata (word(val irc)),
                                             2)) s = [lv; d] /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__alert_in))) s =
                    word_add conn (word s2n_connection__alert_in_data) /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__alert_in__blob__size))) s =
                    word 2 /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__alert_in__read_cursor))) s =
                    arc /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__alert_in__write_cursor))) s =
                    awc /\
                    read (memory :> bytes32(word_add conn
                     (word s2n_connection__alert_in__high_water_mark))) s =
                    ahwm /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__alert_in__alloced))) s =
                    afl /\
                    read (memory :> bytes8 cfg) s = fflags /\
                    read (memory :> bytes64(word_add cfg
                           (word s2n_config__cache_delete))) s = cdel /\
                    read (memory :> bytes64(word_add cfg
                           (word s2n_config__cache_delete_data))) s = cdata /\
                    read (memory :> bytes8(word_add cfg
                     (word s2n_config__client_cert_auth_type_overridden))) s =
                    fov /\
                    read (memory :> bytes32(word_add cfg
                     (word s2n_config__client_cert_auth_type))) s = ftype /\
                    read (memory :> bytes32(word_add cfg
                           (word s2n_config__alert_behavior))) s = beh /\
                    read (memory :> bytes(cb,cbl)) s = cbv) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~(val iwc - val irc = 2) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else if val awc - val arc = 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ALERT_PRESENT
                else if bit 2 cflags \/ bit 1 fflags then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else if ~(awc = word 0) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if ibdata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__in__read_cursor))) s =
                  word_add irc (word 2) /\
                  (if d = word 0 then
                     read X0 s = word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__alert_in__write_cursor))) s =
                     word 2 /\
                     read (memory :> bytelist(word_add conn
                            (word s2n_connection__alert_in_data),2)) s =
                     [lv; d] /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__read_closed))) s = word 1 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__close_notify_received))) s =
                     word 1
                   else if s2n_process_alert_fragment_ignored_gcc13_O2
                            (s2n_process_alert_fragment_tls13_gcc13_O2
                              actual mode cv sv est) lv d beh then
                     read X0 s = word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__alert_in__read_cursor))) s =
                     word 0 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__alert_in__write_cursor))) s =
                     word 0 /\
                     read (memory :> bytes32(word_add conn
                      (word s2n_connection__alert_in__high_water_mark))) s =
                     word 0 /\
                     read (memory :> bytes8(word_add conn
                            (word s2n_connection__alert_in__alloced))) s =
                     word_and afl (word 0xfb) /\
                     read (memory :> bytelist(word_add conn
                            (word s2n_connection__alert_in_data),2)) s =
                     [word 0x77; word 0x77]
                   else
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32(word_add tlsb
                            (word tls_s2n_errno))) s = word S2N_ERR_ALERT /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__alert_in__write_cursor))) s =
                     word 2 /\
                     read (memory :> bytelist(word_add conn
                            (word s2n_connection__alert_in_data),2)) s =
                     [lv; d] /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__read_closed))) s = word 1 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__write_closed))) s = word 1 /\
                     read (memory :> bytes32(word_add conn
                            (word s2n_connection__error_alert_received))) s =
                     word 1)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 304),304);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 304),
                                            304)]
            else MAYCHANGE [memory :> bytes(word_add conn
                              (word s2n_connection__in__read_cursor),4);
                            memory :> bytes(word_add conn
                              (word s2n_connection__alert_in_data),2);
                            memory :> bytes(word_add conn
                              (word s2n_connection__alert_in__read_cursor),
                                            13);
                            memory :> bytes(word_add conn
                              (word s2n_connection__error_alert_received),8);
                            memory :> bytes(word_add conn
                              (word s2n_connection__read_closed),8);
                            memory :> bytes(cw,cwl)]))`;;

let S2N_PROCESS_ALERT_FRAGMENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_PROCESS_ALERT_FRAGMENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
