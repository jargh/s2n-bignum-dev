(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_encrypted_extensions_send(conn) in the image writes the body of the   *)
(* EncryptedExtensions message (RFC 8446, 4.3.1) of the struct               *)
(* s2n_connection at conn to its stuffer handshake.io (at                    *)
(* s2n_connection__handshake__io). For a NULL conn the error S2N_ERR_NULL is *)
(* reported and the result is -1. If the actual protocol version av of the   *)
(* connection (the byte at s2n_connection__actual_protocol_version) is at    *)
(* most TLS 1.2 (33), the message does not exist and the error               *)
(* S2N_ERR_BAD_MESSAGE is reported (result -1). Otherwise it calls           *)
(* s2n_extension_list_send(S2N_EXTENSION_LIST_ENCRYPTED_EXTENSIONS, conn,    *)
(* &conn->handshake.io) and returns 0 if that succeeds and -1 otherwise.     *)
(*                                                                           *)
(* The theorem of s2n_extension_list_send (s2n_extension_list_send_spec.ml)  *)
(* does not apply to this call, for two reasons: it is for lists of          *)
(* responses only, while this list has a request, the type of the            *)
(* quic_transport_parameters extension (is_response 0, minimum version TLS   *)
(* 1.3), whose sending sets a bit of the bitmap of the requests sent of the  *)
(* connection; and it is for a stuffer outside the connection, as are the    *)
(* theorem of s2n_extension_send and the contracts of the callbacks, which   *)
(* fix the bytes of the whole connection, while handshake.io is in the       *)
(* connection. So the statement takes the behaviour of the call as the       *)
(* contract s2n_ees_list_contract_gcc13_O2 below, as                         *)
(* s2n_server_hello_send_spec.ml does for its extensions, for the extensions *)
(* es that the list writes (a ghost): for the fields of handshake.io of a    *)
(* valid stuffer, if the block of the extensions fits after the write cursor *)
(* wc, it writes tls_encrypted_extensions es there (the extensions with      *)
(* their length in 2 bytes) and returns 0, with the cursors and the flags as *)
(* in s2n_extension_list_send_spec.ml; if it does not fit (and the stuffer   *)
(* is not growable), it returns -1 with s2n_errno set to err.                *)
(*                                                                           *)
(* So, with the fields of handshake.io as in s2n_stuffer_write_bytes_spec.ml *)
(* (bdata, bsize, rc, wc, hwm, fl): if the extensions do not fit the error   *)
(* is err; otherwise the bytes at the write cursor are those of              *)
(* tls_encrypted_extensions es of common/tls13.ml, the write cursor advances *)
(* over them, the high water mark becomes the larger of itself and the end   *)
(* of the bytes written, the tainted flag is cleared if an extension was     *)
(* written, and the result is 0. The statement assumes the invariants of a   *)
(* valid stuffer (and that the bytes fit or the stuffer is not growable) and *)
(* that the memory read is separate from the memory written. It uses 16      *)
(* bytes of stack for its frame and 416 more for its callee.                 *)
(*                                                                           *)
(* The data that the five types of the list write, and when they are sent,   *)
(* are given by the theorems of their callbacks (the specs of                *)
(* s2n_server_name_send and the others, in the shape of the contracts of     *)
(* s2n_extension_send_spec.ml); the lemma S2N_EES_CALLBACKS_GCC13_O2 at the  *)
(* end collects them for the indices of the list, in the form of the         *)
(* hypothesis about the callbacks of s2n_extension_list_send_spec.ml.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_name_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_name_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_max_fragment_length_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_max_fragment_length_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_alpn_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alpn_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_transport_params_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_transport_params_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_early_data_indication_should_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_early_data_indication_send_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_encrypted_extensions_send"; "s2n_extension_list_send";
   "S2N_EXTENSION_LIST_ENCRYPTED_EXTENSIONS";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__extension_requests_sent";
   "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_connection__handshake__io__high_water_mark";
   "s2n_connection__handshake__io__growable";
   "S2N_ERR_NULL"; "S2N_ERR_BAD_MESSAGE"];;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_extension_list_send(S2N_EXTENSION_LIST_ENCRYPTED_     *)
(* EXTENSIONS, conn, &conn->handshake.io) for the extensions es and the      *)
(* error err (ghosts): see above. It may change 416 bytes of stack, the      *)
(* blob after wc, the write cursor, the high water mark and the flags of the *)
(* stuffer, the bitmap of the requests sent of the connection and s2n-tls's  *)
(* thread-local variables.                                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_ees_list_contract_gcc13_O2 = new_definition
 `s2n_ees_list_contract_gcc13_O2
    (pc:num) (tga:int64) (mmf:int64) (msf:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (conn:int64) (es:tls_exts) (err:num) <=>
  !bdata bsize rc wc hwm fl returnaddress stackpointer.
     aligned 16 stackpointer /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     (bdata = word 0 ==> val bsize = 0) /\
     val bdata + val bsize <= 2 EXP 64 /\
     (val bsize < val wc + LENGTH(tls_encrypted_extensions es)
      ==> ~bit 1 fl) /\
     ALL (nonoverlapping (word_sub stackpointer (word 416),416))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size;
          bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_list_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = word S2N_EXTENSION_LIST_ENCRYPTED_EXTENSIONS /\
               read X1 s = conn /\
               read X2 s =
               word_add conn (word s2n_connection__handshake__io) /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               rc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               wc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__high_water_mark)))
                    s = hwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__growable))) s =
               fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val bsize < val wc + LENGTH(tls_encrypted_extensions es)
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word err
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__io__write_cursor)))
                       s =
                  word_add wc
                   (word(LENGTH(tls_encrypted_extensions es))) /\
                  read (memory :> bytes32(word_add conn (word
                         s2n_connection__handshake__io__high_water_mark)))
                       s =
                  word(MAX (val hwm)
                    (val wc + LENGTH(tls_encrypted_extensions es))) /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__handshake__io__growable))) s =
                  (if es = [] then fl else word_and fl (word 251)) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                    LENGTH(tls_encrypted_extensions es))) s =
                  tls_encrypted_extensions es))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 416),416);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add conn (word
                        s2n_connection__handshake__io__write_cursor),9);
                      memory :> bytes(word_add conn
                        (word s2n_connection__extension_requests_sent),3);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn av bdata bsize rc wc hwm fl es err pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     s2n_ees_list_contract_gcc13_O2 pc tga mmf msf tlsb ea el ev conn es err /\
     ALL (nonoverlapping (word_sub stackpointer (word 432),432))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 432),432; tlsb,libs2n_tls_size;
            ea,el] /\
          (33 < val av
           ==> val rc <= val wc /\ val wc <= val hwm /\
               val hwm <= val bsize /\ (bdata = word 0 ==> val bsize = 0) /\
               val bdata + val bsize <= 2 EXP 64 /\
               (val bsize < val wc + LENGTH(tls_encrypted_extensions es)
                ==> ~bit 1 fl) /\
               ALL (nonoverlapping (bdata,val bsize))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 word_sub stackpointer (word 432),432; tlsb,libs2n_tls_size;
                 ea,el; conn,s2n_connection_size]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_encrypted_extensions_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__read_cursor))) s =
               rc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               wc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__high_water_mark)))
                    s = hwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__growable))) s =
               fl /\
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
                else if val av <= 33 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else if val bsize <
                        val wc + LENGTH(tls_encrypted_extensions es) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word err
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__io__write_cursor)))
                       s =
                  word_add wc
                   (word(LENGTH(tls_encrypted_extensions es))) /\
                  read (memory :> bytes32(word_add conn (word
                         s2n_connection__handshake__io__high_water_mark)))
                       s =
                  word(MAX (val hwm)
                    (val wc + LENGTH(tls_encrypted_extensions es))) /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__handshake__io__growable))) s =
                  (if es = [] then fl else word_and fl (word 251)) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                    LENGTH(tls_encrypted_extensions es))) s =
                  tls_encrypted_extensions es))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 432),432)] ,,
           (if conn = word 0 \/ val av <= 33
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            val bsize - val wc);
                            memory :> bytes(word_add conn (word
                              s2n_connection__handshake__io__write_cursor),9);
                            memory :> bytes(word_add conn
                              (word s2n_connection__extension_requests_sent),
                              3);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_ENCRYPTED_EXTENSIONS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The callbacks of the five extension types of the list (the array          *)
(* data_encrypted_extensions: server_name, max_fragment_length, ALPN,        *)
(* quic_transport_parameters and early_data, the objects                     *)
(* data_s2n_server_server_name_extension and the others, whose send and      *)
(* should_send slots the loader sets to these functions), the results of     *)
(* their should_send callbacks and the data of their send callbacks for the  *)
(* bytes cc of the connection (the flags fflags of the configuration and     *)
(* the transport parameters qv as in the specs of the QUIC callbacks).       *)
(* ------------------------------------------------------------------------- *)

let s2n_ees_should_send_gcc13_O2 = new_definition
 `s2n_ees_should_send_gcc13_O2 (pc:num) (j:num):int64 =
    word(pc + EL j [s2n_server_name_should_send;
                    s2n_max_fragment_length_should_send;
                    s2n_server_alpn_should_send;
                    s2n_quic_transport_params_should_send;
                    s2n_server_early_data_indication_should_send])`;;

let s2n_ees_send_gcc13_O2 = new_definition
 `s2n_ees_send_gcc13_O2 (pc:num) (j:num):int64 =
    word(pc + EL j [s2n_server_name_send; s2n_max_fragment_length_send;
                    s2n_alpn_send; s2n_quic_transport_params_send;
                    s2n_server_early_data_indication_send])`;;

let s2n_ees_b_gcc13_O2 = new_definition
 `s2n_ees_b_gcc13_O2 (cc:num) (fflags:byte) (j:num) <=>
    EL j
     [bit 5 (word(cc DIV 2 EXP (8 * s2n_connection__server_name_used)):
             byte) /\
      (bit 1 (word(cc DIV 2 EXP
               (8 * s2n_connection__handshake__handshake_type)):int32) \/
       ~bit 0 (word(cc DIV 2 EXP
                (8 * s2n_connection__handshake__handshake_type)):int32));
      ~(word(cc DIV 2 EXP (8 * s2n_connection__negotiated_mfl_code)):byte =
        word 0);
      ~(word(cc DIV 2 EXP (8 * s2n_connection__application_protocol)):byte =
        word 0);
      bit 2 (word(cc DIV 2 EXP (8 * s2n_connection__quic_enabled)):byte) \/
      ~(word(cc DIV 2 EXP (8 * s2n_connection__config)):int64 = word 0) /\
      bit 1 fflags;
      word(cc DIV 2 EXP (8 * s2n_connection__early_data_state)):int32 =
      word 3]`;;

let s2n_ees_d_gcc13_O2 = new_definition
 `s2n_ees_d_gcc13_O2 (cc:num) (qv:byte list) (j:num) =
    EL j
     [[];
      s2n_mfls_tls_max_fragment_length
       (word(cc DIV 2 EXP (8 * s2n_connection__negotiated_mfl_code)));
      s2n_alpns_tls_protocol_name_list [s2n_alpns_protocol_gcc13_O2 cc];
      qv;
      []]`;;

(* ------------------------------------------------------------------------- *)
(* A lemma: the contracts of s2n_extension_send_spec.ml for the callbacks of *)
(* the five types, as the hypothesis of s2n_extension_list_send_spec.ml has  *)
(* them for a list (with the error S2N_ERR_STUFFER_IS_FULL of a send that    *)
(* does not fit), from the theorems of the callbacks and the assumptions     *)
(* that those of ALPN and QUIC make (strlen, the slot of the GOT, the        *)
(* configuration and the transport parameters in the environment, a NUL in   *)
(* the buffer of the protocol).                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_EES_CALLBACKS_GCC13_O2_STMT =
 `!pc tga mmf msf tlsb ea el ev conn cc slf fflags qv.
     s2n_alpns_strlen_contract slf ea el ev /\
     (!s. read (memory :> bytes(ea,el)) s = ev
          ==> read (memory :> bytes64(word(pc + got_strlen))) s = slf) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     (?i. i < s2n_connection__application_protocol_size /\
          (cc DIV 2 EXP (8 * (s2n_connection__application_protocol + i)))
          MOD 256 = 0) /\
     (~bit 2 (word(cc DIV 2 EXP (8 * s2n_connection__quic_enabled)):byte) /\
      ~(word(cc DIV 2 EXP (8 * s2n_connection__config)):int64 = word 0)
      ==> !s. read (memory :> bytes(ea,el)) s = ev
              ==> read (memory :> bytes8
                     (word(cc DIV 2 EXP (8 * s2n_connection__config)))) s =
                  fflags) /\
     LENGTH qv = val(s2n_qtps_size_gcc13_O2 cc) /\
     (~(val(s2n_qtps_size_gcc13_O2 cc) = 0)
      ==> ~(s2n_qtps_data_gcc13_O2 cc = word 0) /\
          contained
           (s2n_qtps_data_gcc13_O2 cc,val(s2n_qtps_size_gcc13_O2 cc))
           (ea,el) /\
          (!s. read (memory :> bytes(ea,el)) s = ev
               ==> read (memory :> bytelist(s2n_qtps_data_gcc13_O2 cc,
                                            val(s2n_qtps_size_gcc13_O2 cc)))
                        s = qv))
     ==> !j. j < 5
             ==> s2n_extension_send_should_send_contract_gcc13_O2
                  (s2n_ees_should_send_gcc13_O2 pc j) 256 pc
                  tga mmf msf tlsb ea el ev conn cc
                  (s2n_ees_b_gcc13_O2 cc fflags j) /\
                 s2n_extension_send_send_contract_gcc13_O2
                  (s2n_ees_send_gcc13_O2 pc j) 256 pc
                  tga mmf msf tlsb ea el ev conn cc
                  (s2n_ees_d_gcc13_O2 cc qv j) /\
                 s2n_extension_send_send_error_contract_gcc13_O2
                  (s2n_ees_send_gcc13_O2 pc j) 256 pc
                  tga mmf msf tlsb ea el ev conn cc
                  (s2n_ees_d_gcc13_O2 cc qv j) S2N_ERR_STUFFER_IS_FULL`;;

let S2N_EES_CALLBACKS_GCC13_O2 =
  assume_spec S2N_EES_CALLBACKS_GCC13_O2_STMT;;
