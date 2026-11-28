(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_hello_retry_send(conn) in the image writes a HelloRetryRequest *)
(* (RFC 8446, 4.1.4: a ServerHello whose random is the constant              *)
(* tls_hello_retry_request_random of common/tls13.ml) for the struct         *)
(* s2n_connection at conn to its stuffer handshake.io, and prepares the      *)
(* connection for the second ClientHello. For a NULL conn the error          *)
(* S2N_ERR_NULL is reported and the result is -1. Otherwise:                 *)
(*                                                                           *)
(*  - the 32 bytes of the random of the connection                          *)
(*    (s2n_connection__handshake_params__server_random) become those of the  *)
(*    object hello_retry_req_random of the library (32 bytes of its          *)
(*    writable data, the constant of the RFC), copied with                   *)
(*    s2n_ensure_memmove_trace (whose error, for NULL pointers, cannot       *)
(*    happen);                                                               *)
(*  - the fields before the extensions are written with                      *)
(*    s2n_server_hello_write_message (see its spec), and the extensions with *)
(*    s2n_server_extensions_send(conn, &conn->handshake.io), whose behaviour *)
(*    the statement takes as the contract                                    *)
(*    s2n_server_hello_send_extensions_contract_gcc13_O2 of                  *)
(*    s2n_server_hello_send_spec.ml for the extensions es (ghosts; for a     *)
(*    HelloRetryRequest, those of the list hello_retry_request_extensions);  *)
(*  - the transcript is rebuilt with                                         *)
(*    s2n_server_hello_retry_recreate_transcript(conn), whose behaviour is   *)
(*    the contract below (it succeeds, or reports the error e, according to  *)
(*    the ghost ok, changing the region (hr,hl) of the transcript);          *)
(*  - then the 3 bytes of the bitmap of the extension requests received      *)
(*    (s2n_connection__extension_requests_received) become 0, and the flags  *)
(*    client_hello_received of the handshake (bit 0 of the byte at           *)
(*    s2n_connection__handshake__client_hello_received) and parsed of the    *)
(*    ClientHello (bit 4 of the byte at s2n_connection__client_hello__parsed)*)
(*    are cleared, so that the second ClientHello is received and parsed     *)
(*    afresh; the result is 0.                                               *)
(*                                                                           *)
(* So, with the fields of handshake.io as in s2n_server_hello_send_spec.ml:  *)
(* if secure is NULL the error is S2N_ERR_NULL; if the 38 + sidlen bytes of  *)
(* the fields do not fit, S2N_ERR_STUFFER_IS_FULL; if the extensions do not  *)
(* fit, err; if the transcript fails, e; otherwise the bytes at the write    *)
(* cursor are tls_server_hello (ServerHello v tls_hello_retry_request_random *)
(* sid c (word 0) (s2n_server_extensions_gcc13_O2 es)), with v the code of   *)
(* the smaller of the actual protocol version and 33, the cursors and flags  *)
(* of handshake.io are as for s2n_server_hello_send, and the result is 0.    *)
(*                                                                           *)
(* The statement assumes, as for s2n_server_hello_send, the invariants of a  *)
(* valid stuffer, that the connection, the cipher suite and the stack do not *)
(* wrap around the end of the address space, and that the memory read is    *)
(* separate from the memory written. It uses 32 bytes of stack for its frame *)
(* and 2048 more for its callees (the transcript may use 2048 bytes).        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_write_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_send_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_server_hello_retry_recreate_transcript"; "data_hello_retry_req_random";
   "s2n_connection__extension_requests_received";
   "s2n_connection__handshake__client_hello_received";
   "s2n_connection__client_hello__parsed"];;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_server_hello_retry_recreate_transcript (in the        *)
(* image), which hashes the first ClientHello into the message_hash message  *)
(* of RFC 8446, 4.4.1 and resets the transcript with it: called with conn,   *)
(* it returns 0 (in w0) if ok, and otherwise a negative value with           *)
(* s2n_errno set to e. It may use n bytes of stack and change the region     *)
(* (hr,hl), which stands for the state of the transcript and the memory      *)
(* that its callees use, and s2n-tls's thread-local variables.               *)
(* ------------------------------------------------------------------------- *)

let s2n_server_hello_retry_send_transcript_contract_gcc13_O2 = new_definition
 `s2n_server_hello_retry_send_transcript_contract_gcc13_O2
    (pc:num) (n:num) (tga:int64) (mmf:int64) (msf:int64) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) (conn:int64) (hr:int64) (hl:num) (ok:bool)
    (e:num) <=>
  !returnaddress stackpointer.
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size; hr,hl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_server_hello_retry_recreate_transcript) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if ok then read W0 s = word 0
                else bit 31 (read W0 s) /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word e))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(hr,hl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_HELLO_RETRY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn secure cs av sidlen sid c bdata bsize rc wc hwm fl es err ok e
   chr chp pc returnaddress stackpointer tga mmf msf tlsb ea el ev hr hl.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     s2n_server_hello_send_extensions_contract_gcc13_O2 pc tga mmf msf tlsb
      ea el ev conn es err /\
     s2n_server_hello_retry_send_transcript_contract_gcc13_O2 pc 2048
      tga mmf msf tlsb ea el ev conn hr hl ok e /\
     ALL (nonoverlapping (word_sub stackpointer (word 2080),2080))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; hr,hl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; hr,hl] /\
     ALL (nonoverlapping (hr,hl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 2080),2080; tlsb,libs2n_tls_size;
            ea,el; hr,hl] /\
          (~(secure = word 0)
           ==> val cs + s2n_cipher_suite_size <= 2 EXP 64 /\
               ALL (nonoverlapping (secure,8))
                [word_sub stackpointer (word 2080),2080; tlsb,libs2n_tls_size;
                 conn,s2n_connection_size; bdata,val bsize; hr,hl] /\
               ALL (nonoverlapping
                     (word_add cs (word s2n_cipher_suite__iana_value),2))
                [word_sub stackpointer (word 2080),2080; tlsb,libs2n_tls_size;
                 conn,s2n_connection_size; bdata,val bsize; hr,hl] /\
               val rc <= val wc /\ val wc <= val hwm /\
               val hwm <= val bsize /\ (bdata = word 0 ==> val bsize = 0) /\
               (val bsize <
                val wc + 38 + val sidlen + LENGTH(tls_extensions es)
                ==> ~bit 1 fl) /\
               val bdata + val bsize <= 2 EXP 64 /\
               ALL (nonoverlapping (bdata,val bsize))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 word_sub stackpointer (word 2080),2080; tlsb,libs2n_tls_size;
                 ea,el; conn,s2n_connection_size; hr,hl]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_hello_retry_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(word(pc + data_hello_retry_req_random),
                                     32)) s =
               num_of_bytelist tls_hello_retry_request_random /\
               read (memory :> bytes64
                      (word_add conn (word s2n_connection__secure))) s =
               secure /\
               read (memory :> bytes64 secure) s = cs /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes8
                      (word_add conn (word s2n_connection__session_id_len)))
                    s = sidlen /\
               read (memory :> bytelist
                      (word_add conn (word s2n_connection__session_id),
                       val sidlen)) s = sid /\
               read (memory :> bytelist
                      (word_add cs (word s2n_cipher_suite__iana_value),2)) s =
               tls_u16 c /\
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
               read (memory :> bytes8(word_add conn (word
                      s2n_connection__handshake__client_hello_received))) s =
               chr /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__client_hello__parsed))) s = chp /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ secure = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val bsize < val wc + 38 + val sidlen then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if val bsize <
                        val wc + 38 + val sidlen + LENGTH(tls_extensions es)
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word err
                else if ~ok then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word e
                else
                  read X0 s = word 0 /\
                  read (memory :> bytelist(word_add conn (word
                         s2n_connection__handshake_params__server_random),
                         32)) s =
                  tls_hello_retry_request_random /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__io__read_cursor)))
                       s = rc /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__io__write_cursor)))
                       s =
                  word(val wc +
                       LENGTH(tls_server_hello
                        (ServerHello
                          (word(256 * (MIN (val av) 33 DIV 10) +
                                MIN (val av) 33 MOD 10))
                          tls_hello_retry_request_random sid c
                          (word 0) (s2n_server_extensions_gcc13_O2 es)))) /\
                  read (memory :> bytes32(word_add conn (word
                         s2n_connection__handshake__io__high_water_mark)))
                       s =
                  word(MAX (val hwm)
                        (val wc + 38 + val sidlen +
                         LENGTH(tls_extensions es))) /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__handshake__io__growable))) s =
                  (if es = [] then fl else word_and fl (word 251)) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                    LENGTH(tls_server_hello
                     (ServerHello
                       (word(256 * (MIN (val av) 33 DIV 10) +
                             MIN (val av) 33 MOD 10))
                       tls_hello_retry_request_random sid c
                       (word 0) (s2n_server_extensions_gcc13_O2 es))))) s =
                  tls_server_hello
                   (ServerHello
                     (word(256 * (MIN (val av) 33 DIV 10) +
                           MIN (val av) 33 MOD 10))
                     tls_hello_retry_request_random sid c
                     (word 0) (s2n_server_extensions_gcc13_O2 es)) /\
                  read (memory :> bytes(word_add conn (word
                         s2n_connection__extension_requests_received),3)) s =
                  0 /\
                  read (memory :> bytes8(word_add conn (word
                         s2n_connection__handshake__client_hello_received)))
                       s = word_and chr (word 254) /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__client_hello__parsed))) s =
                  word_and chp (word 239)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 2080),2080)]
           ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_add conn (word
                     s2n_connection__handshake_params__server_random),32);
                   memory :> bytes(word_add bdata (word(val wc)),
                                   val bsize - val wc);
                   memory :> bytes(word_add conn (word
                     s2n_connection__handshake__io__read_cursor),13);
                   memory :> bytes(word_add conn
                     (word s2n_connection__extension_requests_sent),6);
                   memory :> bytes(word_add conn (word
                     s2n_connection__handshake__client_hello_received),1);
                   memory :> bytes(word_add conn
                     (word s2n_connection__client_hello__parsed),1);
                   memory :> bytes(hr,hl);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SERVER_HELLO_RETRY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_HELLO_RETRY_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
