(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_hello_send(conn) in the image writes the ServerHello (RFC      *)
(* 8446, 4.1.3) of the struct s2n_connection at conn to its stuffer          *)
(* handshake.io (at s2n_connection__handshake__io). For a NULL conn the      *)
(* error S2N_ERR_NULL is reported and the result is -1. Otherwise:           *)
(*                                                                           *)
(*  - the random: it makes a blob of the 32 bytes of the server random of    *)
(*    the connection (s2n_connection__handshake_params__server_random), a    *)
(*    stuffer on it, takes the 32 bytes from it with s2n_stuffer_raw_write   *)
(*    and fills them with s2n_get_public_random_data, whose behaviour is the *)
(*    contract below: it fills the blob it is given with the bytes rnd, a    *)
(*    ghost of the statement. Then, if the server protocol version sv of the *)
(*    connection is above TLS 1.2 (33), i.e. the server supports TLS 1.3,    *)
(*    the last 8 bytes of the random are overwritten (with                   *)
(*    s2n_ensure_memmove_trace, from tables of the image) as RFC 8446, 4.1.3 *)
(*    asks when a lower version is negotiated: for the actual protocol       *)
(*    version av = 33 (TLS 1.2) with 44 4F 57 4E 47 52 44 01, and for av at  *)
(*    most 32 (TLS 1.1 or below) with 44 4F 57 4E 47 52 44 00; for av above  *)
(*    33 (TLS 1.3), and whenever sv is at most 33, the random is rnd         *)
(*    (s2n_server_hello_random_gcc13_O2 below). (The RFC's SHOULD for TLS    *)
(*    1.2 servers negotiating TLS 1.1 or below is not followed: the bytes    *)
(*    are set only by a server whose protocol version is above TLS 1.2.)     *)
(*  - the fields before the extensions, with s2n_server_hello_write_message  *)
(*    (see its spec): the version code v of the smaller of av and 33, the    *)
(*    random r, the session id sid (of sidlen bytes) and the cipher suite c  *)
(*    of the pointer secure (s2n_connection__secure) of the connection;      *)
(*  - the extensions, with s2n_server_extensions_send(conn,                  *)
(*    &conn->handshake.io), whose theorem (s2n_server_extensions_send_       *)
(*    spec.ml, for its stuffer inside the connection) gives the block of the *)
(*    extensions es of the list of extension types that it chooses           *)
(*    (s2n_els_exts_gcc13_O2 of s2n_extension_list_send_spec.ml) as          *)
(*    tls_option tls_extensions (s2n_server_extensions_gcc13_O2 es) (no      *)
(*    block at all for no extensions), or its errors. The list is chosen by  *)
(*    the state of the handshake (the state machine sm, the TLS 1.2 table    *)
(*    hs12, the handshake type htype and the message number mn) and av; its *)
(*    entry gives the array arr of the n types, the type j at tys j with its *)
(*    fields and callbacks, whose behaviour is given by the extended         *)
(*    contracts of s2n_extension_send_spec.ml as hypotheses, for the bytes   *)
(*    of the connection at their calls: the bytes cc of the connection at    *)
(*    the start with the server random r (s2n_server_hello_send_conn_gcc13_  *)
(*    O2 below), the cursors of handshake.io after the fields, the           *)
(*    extensions written so far and the bitmap of the requests sent          *)
(*    (s2n_els_conn_gcc13_O2), and a second region (xa,xl) of fixed contents *)
(*    xv that they may read;                                                 *)
(*  - then the byte s2n_connection__actual_protocol_version_established      *)
(*    becomes 1 and the result is 0.                                         *)
(*                                                                           *)
(* So, with the fields of handshake.io as in s2n_stuffer_write_bytes_spec.ml *)
(* (bdata, bsize, rc, wc, hwm, fl): if secure is NULL the error is           *)
(* S2N_ERR_NULL; if the 2 bytes of the version, the 38 + sidlen bytes of the *)
(* fields or the 2 bytes of the length of the extensions do not fit,         *)
(* S2N_ERR_STUFFER_IS_FULL; then the error of the first call of the list     *)
(* that fails (s2n_els_error_gcc13_O2), and S2N_ERR_SIZE_MISMATCH if the     *)
(* extensions have 2 EXP 16 bytes or more; otherwise the bytes at the write  *)
(* cursor are those of tls_server_hello (ServerHello v r sid c (word 0)      *)
(* (s2n_server_extensions_gcc13_O2 es)) of common/tls13.ml, the write cursor *)
(* advances over them, the high water mark becomes the larger of itself and  *)
(* the end of the bytes written (2 more for no extensions), the tainted flag *)
(* is cleared if an extension was written, the bitmap of the requests sent   *)
(* has the bits of the requests sent (s2n_els_snt_gcc13_O2), the server      *)
(* random of the connection is r, and the result is 0. The random is written *)
(* in all the cases where conn is not NULL.                                  *)
(*                                                                           *)
(* The statement assumes the invariants of a valid stuffer (and that the     *)
(* fields and all the extensions of the list fit, s2n_els_room_gcc13_O2, or  *)
(* the stuffer is not growable), that the connection, the cipher suite and   *)
(* the stack do not wrap around the end of the address space (so that the    *)
(* blobs in the frame are not NULL), the indices of the handshake in its     *)
(* table, the table of the ids as s2n_extension_type_init makes it, and that *)
(* the memory read is separate from the memory written; the state of the     *)
(* random generator is a region (ra,rl) that it may change. It uses 144      *)
(* bytes of stack for its frame and 1024 more for its callees (the random    *)
(* generator may use 1024 bytes).                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_write_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_extensions_send_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__secure"; "s2n_connection__server_protocol_version";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__actual_protocol_version_established";
   "s2n_connection__session_id_len"; "s2n_connection__session_id";
   "s2n_connection__handshake_params__server_random";
   "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__write_cursor";
   "s2n_cipher_suite__iana_value"; "s2n_cipher_suite_size";
   "s2n_get_public_random_data"; "s2n_server_extensions_send";
   "rodata_tls12_downgrade_protection_bytes";
   "rodata_tls11_downgrade_protection_bytes"];;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_get_public_random_data (in the image, at              *)
(* pc + s2n_get_public_random_data; it calls RAND_public_bytes of the        *)
(* cryptographic library through the PLT): called with a struct s2n_blob at  *)
(* b (not NULL) whose data pointer is not NULL and whose size is             *)
(* LENGTH rnd, it fills the data with the bytes rnd and returns 0 (in w0).   *)
(* It may use n bytes of stack, rely on the region (ea,el) of fixed contents *)
(* ev, and change the state of the random generator, the region (ra,rl), and *)
(* s2n-tls's thread-local variables.                                         *)
(* ------------------------------------------------------------------------- *)

let s2n_server_hello_send_random_contract_gcc13_O2 = new_definition
 `s2n_server_hello_send_random_contract_gcc13_O2
    (pc:num) (n:num) (tlsb:int64) (ea:int64) (el:num) (ev:num) (ra:int64)
    (rl:num) (rnd:byte list) <=>
  !b data returnaddress stackpointer.
     aligned 16 stackpointer /\ ~(b = word 0) /\ ~(data = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; tlsb,libs2n_tls_size; ea,el; ra,rl; b,24;
          data,LENGTH rnd] /\
     ALL (nonoverlapping (data,LENGTH rnd))
         [word pc,libs2n_size; tlsb,libs2n_tls_size; ea,el; ra,rl; b,24] /\
     ALL (nonoverlapping (ra,rl))
         [word pc,libs2n_size; tlsb,libs2n_tls_size; ea,el; b,24]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_get_public_random_data) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\
               read (memory :> bytes64 b) s = data /\
               read (memory :> bytes32(word_add b (word 8))) s =
               word(LENGTH rnd) /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ read W0 s = word 0 /\
               read (memory :> bytelist(data,LENGTH rnd)) s = rnd)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(data,LENGTH rnd);
                      memory :> bytes(ra,rl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_server_extensions_send(conn, &conn->handshake.io) for *)
(* the extensions es (the bytes written by the lists, ghosts here): for the  *)
(* fields of handshake.io of a valid stuffer, if the block of the extensions *)
(* (2 + the bytes of es) fits after the write cursor wc, it writes           *)
(* tls_option tls_extensions (s2n_server_extensions_gcc13_O2 es) there and   *)
(* returns 0, with the cursors and flags as in                               *)
(* s2n_server_extensions_send_spec.ml; if it does not fit (and the stuffer   *)
(* is not growable), it returns -1 with s2n_errno set to err. It may change  *)
(* 464 bytes of stack, the blob after wc, the cursors and flags of the      *)
(* stuffer, the bitmap of the requests sent and s2n-tls's thread-local       *)
(* variables. (The statement below does not use this contract: it has the    *)
(* theorem of s2n_server_extensions_send instead. The statement of           *)
(* s2n_server_hello_retry_send_spec.ml uses it.)                             *)
(* ------------------------------------------------------------------------- *)

let s2n_server_hello_send_extensions_contract_gcc13_O2 = new_definition
 `s2n_server_hello_send_extensions_contract_gcc13_O2
    (pc:num) (tga:int64) (mmf:int64) (msf:int64) (tlsb:int64) (ea:int64)
    (el:num) (ev:num) (conn:int64) (es:tls_exts) (err:num) <=>
  !bdata bsize rc wc hwm fl returnaddress stackpointer.
     aligned 16 stackpointer /\
     val rc <= val wc /\ val wc <= val hwm /\ val hwm <= val bsize /\
     (bdata = word 0 ==> val bsize = 0) /\
     val bdata + val bsize <= 2 EXP 64 /\
     (val bsize < val wc + LENGTH(tls_extensions es) ==> ~bit 1 fl) /\
     ALL (nonoverlapping (word_sub stackpointer (word 464),464))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size;
          bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_extensions_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read X1 s =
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
               (if val bsize < val wc + LENGTH(tls_extensions es) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word err
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__io__read_cursor)))
                       s = rc /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__io__write_cursor)))
                       s =
                  word_add wc
                   (word(LENGTH(tls_option tls_extensions
                          (s2n_server_extensions_gcc13_O2 es)))) /\
                  read (memory :> bytes32(word_add conn (word
                         s2n_connection__handshake__io__high_water_mark)))
                       s =
                  word(MAX (val hwm) (val wc + LENGTH(tls_extensions es))) /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__handshake__io__growable))) s =
                  (if es = [] then fl else word_and fl (word 251)) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                    LENGTH(tls_option tls_extensions
                     (s2n_server_extensions_gcc13_O2 es)))) s =
                  tls_option tls_extensions
                   (s2n_server_extensions_gcc13_O2 es)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X30] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 464),464);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc);
                      memory :> bytes(word_add conn (word
                        s2n_connection__handshake__io__read_cursor),13);
                      memory :> bytes(word_add conn
                        (word s2n_connection__extension_requests_sent),3);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The last 8 bytes of the random when a TLS 1.3 server negotiates TLS 1.2,  *)
(* or TLS 1.1 or below (RFC 8446, 4.1.3: "DOWNGRD" and 01 or 00), and the    *)
(* random of the ServerHello for the server protocol version sv, the actual  *)
(* protocol version av and the bytes rnd of the random generator.            *)
(* ------------------------------------------------------------------------- *)

let s2n_server_hello_downgrade_tls12_gcc13_O2 = new_definition
 `s2n_server_hello_downgrade_tls12_gcc13_O2:byte list =
   [word 0x44; word 0x4F; word 0x57; word 0x4E; word 0x47; word 0x52;
    word 0x44; word 0x01]`;;

let s2n_server_hello_downgrade_tls11_gcc13_O2 = new_definition
 `s2n_server_hello_downgrade_tls11_gcc13_O2:byte list =
   [word 0x44; word 0x4F; word 0x57; word 0x4E; word 0x47; word 0x52;
    word 0x44; word 0x00]`;;

let s2n_server_hello_random_gcc13_O2 = new_definition
 `s2n_server_hello_random_gcc13_O2 (sv:byte) (av:byte) (rnd:byte list) =
    if 33 < val sv /\ val av = 33
    then APPEND (SUB_LIST(0,24) rnd) s2n_server_hello_downgrade_tls12_gcc13_O2
    else if 33 < val sv /\ val av < 33
    then APPEND (SUB_LIST(0,24) rnd) s2n_server_hello_downgrade_tls11_gcc13_O2
    else rnd`;;

(* ------------------------------------------------------------------------- *)
(* The bytes cc of the connection with the server random r.                  *)
(* ------------------------------------------------------------------------- *)

let s2n_server_hello_send_conn_gcc13_O2 = new_definition
 `s2n_server_hello_send_conn_gcc13_O2 (cc:num) (r:byte list) =
    s2n_extension_send_put_gcc13_O2 cc
     s2n_connection__handshake_params__server_random 32 (num_of_bytelist r)`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n))
  ["data_extension_lists"; "s2n_extension_type_list__extension_types";
   "s2n_extension_type_list__count"; "s2n_extension_type__should_send";
   "s2n_connection__extension_requests_sent";
   "s2n_connection__extension_requests_received";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number"];;

let S2N_SERVER_HELLO_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn secure cs sv av sidlen sid c bdata bsize rc wc hwm fl cc rnd
   sm htype mn hs12 n arr tys iana resp minv sendf shouldf b d err rcv snt
   pc returnaddress stackpointer tga mmf msf tlsb ea el ev ra rl xa xl xv.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 1168 <= val stackpointer /\ n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     LENGTH rnd = 32 /\
     s2n_server_hello_send_random_contract_gcc13_O2 pc 1024 tlsb ea el ev
      ra rl rnd /\
     (!j. j < n
          ==> s2n_extension_send_should_send_xcontract_gcc13_O2 (shouldf j)
               256 pc tga mmf msf tlsb ea el ev xa xl xv conn
               (s2n_els_conn_gcc13_O2 T
                 (s2n_server_hello_send_conn_gcc13_O2 cc
                   (s2n_server_hello_random_gcc13_O2 sv av rnd))
                 (word(val wc + 38 + val sidlen))
                 (word(MAX (val hwm) (val wc + 38 + val sidlen))) fl
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 2)
               (b j) /\
              s2n_extension_send_send_xcontract_gcc13_O2 (sendf j)
               256 pc tga mmf msf tlsb ea el ev xa xl xv T conn
               (s2n_els_conn_gcc13_O2 T
                 (s2n_server_hello_send_conn_gcc13_O2 cc
                   (s2n_server_hello_random_gcc13_O2 sv av rnd))
                 (word(val wc + 38 + val sidlen))
                 (word(MAX (val hwm) (val wc + 38 + val sidlen))) fl
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 6)
               (d j) /\
              s2n_extension_send_send_error_xcontract_gcc13_O2 (sendf j)
               256 pc tga mmf msf tlsb ea el ev xa xl xv T conn
               (s2n_els_conn_gcc13_O2 T
                 (s2n_server_hello_send_conn_gcc13_O2 cc
                   (s2n_server_hello_random_gcc13_O2 sv av rnd))
                 (word(val wc + 38 + val sidlen))
                 (word(MAX (val hwm) (val wc + 38 + val sidlen))) fl
                 (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv j)
                 (s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt j) 6)
               (d j) (err j) /\
              ~(tys j = word 0) /\ ~(shouldf j = word 0) /\
              ~(sendf j = word 0)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 1168),1168))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ra,rl; xa,xl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ra,rl; xa,xl] /\
     ALL (nonoverlapping (ra,rl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; xa,xl] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          val htype < 256 /\ val mn < 32 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 1168),1168; tlsb,libs2n_tls_size;
            ea,el; ra,rl; xa,xl] /\
          ALL (nonoverlapping (arr,8 * n))
           [word_sub stackpointer (word 1168),1168; tlsb,libs2n_tls_size;
            conn,s2n_connection_size; ra,rl] /\
          (!j. j < n
               ==> ALL (nonoverlapping (tys j,40))
                    [word_sub stackpointer (word 1168),1168;
                     tlsb,libs2n_tls_size; conn,s2n_connection_size;
                     ra,rl]) /\
          (~(secure = word 0)
           ==> val cs + s2n_cipher_suite_size <= 2 EXP 64 /\
               ALL (nonoverlapping (secure,8))
                [word_sub stackpointer (word 1168),1168; tlsb,libs2n_tls_size;
                 conn,s2n_connection_size; bdata,val bsize; ra,rl] /\
               ALL (nonoverlapping
                     (word_add cs (word s2n_cipher_suite__iana_value),2))
                [word_sub stackpointer (word 1168),1168; tlsb,libs2n_tls_size;
                 conn,s2n_connection_size; bdata,val bsize; ra,rl] /\
               val rc <= val wc /\ val wc <= val hwm /\
               val hwm <= val bsize /\ (bdata = word 0 ==> val bsize = 0) /\
               (val bsize <
                val wc + 38 + val sidlen + 2 + s2n_els_room_gcc13_O2 d n
                ==> ~bit 1 fl) /\
               val bdata + val bsize <= 2 EXP 64 /\
               ALL (nonoverlapping (bdata,val bsize))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 word_sub stackpointer (word 1168),1168; tlsb,libs2n_tls_size;
                 ea,el; conn,s2n_connection_size; ra,rl; arr,8 * n;
                 xa,xl] /\
               (!j. j < n
                    ==> nonoverlapping (tys j,40) (bdata,val bsize))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_hello_send) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes(conn,s2n_connection_size)) s = cc /\
               read (memory :> bytes64
                      (word_add conn (word s2n_connection__secure))) s =
               secure /\
               read (memory :> bytes64 secure) s = cs /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__server_protocol_version))) s =
               sv /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               av /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_received),3))
                    s = rcv /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__extension_requests_sent),3))
                    s = snt /\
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
               read (memory :> bytes64
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            s2n_server_extensions_list_gcc13_O2
                             sm hs12 htype mn av +
                            s2n_extension_type_list__extension_types))) s =
               arr /\
               read (memory :> bytes8
                      (word(pc + data_extension_lists +
                            s2n_extension_type_list_size *
                            s2n_server_extensions_list_gcc13_O2
                             sm hs12 htype mn av +
                            s2n_extension_type_list__count))) s =
               word n /\
               (!j. j < n
                    ==> read (memory :> bytes64(word_add arr (word(8 * j))))
                             s = tys j /\
                        read (memory :> bytes16(tys j)) s = iana j /\
                        read (memory :> bytes8(word_add (tys j)
                               (word s2n_extension_type__is_response))) s =
                        resp j /\
                        read (memory :> bytes16(word_add (tys j)
                               (word s2n_extension_type__minimum_version)))
                             s = minv j /\
                        read (memory :> bytes64(word_add (tys j)
                               (word s2n_extension_type__send))) s =
                        sendf j /\
                        read (memory :> bytes64(word_add (tys j)
                               (word s2n_extension_type__should_send))) s =
                        shouldf j) /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(xa,xl)) s = xv)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ secure = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val bsize < val wc + 38 + val sidlen + 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if ~(s2n_els_error_gcc13_O2 iana resp minv b d err av rcv
                           (val bsize) (val wc + 38 + val sidlen + 2) n =
                          NONE) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(s2n_els_code_gcc13_O2
                        (s2n_els_error_gcc13_O2 iana resp minv b d err av rcv
                          (val bsize) (val wc + 38 + val sidlen + 2) n))
                else if 2 EXP 16 <=
                        LENGTH(tls_list tls_extension
                                (s2n_els_exts_gcc13_O2 iana resp minv b d av
                                  rcv n)) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SIZE_MISMATCH
                else
                  read X0 s = word 0 /\
                  read (memory :> bytelist(word_add conn (word
                         s2n_connection__handshake_params__server_random),
                         32)) s =
                  s2n_server_hello_random_gcc13_O2 sv av rnd /\
                  read (memory :> bytes8(word_add conn (word
                         s2n_connection__actual_protocol_version_established)))
                       s = word 1 /\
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
                          (s2n_server_hello_random_gcc13_O2 sv av rnd) sid c
                          (word 0)
                          (s2n_server_extensions_gcc13_O2
                            (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                              n))))) /\
                  read (memory :> bytes32(word_add conn (word
                         s2n_connection__handshake__io__high_water_mark)))
                       s =
                  word(MAX (val hwm)
                        (val wc + 38 + val sidlen +
                         LENGTH(tls_extensions
                          (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                            n)))) /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__handshake__io__growable))) s =
                  (if s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n = []
                   then fl else word_and fl (word 251)) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),
                    LENGTH(tls_server_hello
                     (ServerHello
                       (word(256 * (MIN (val av) 33 DIV 10) +
                             MIN (val av) 33 MOD 10))
                       (s2n_server_hello_random_gcc13_O2 sv av rnd) sid c
                       (word 0)
                       (s2n_server_extensions_gcc13_O2
                         (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv
                           n)))))) s =
                  tls_server_hello
                   (ServerHello
                     (word(256 * (MIN (val av) 33 DIV 10) +
                           MIN (val av) 33 MOD 10))
                     (s2n_server_hello_random_gcc13_O2 sv av rnd) sid c
                     (word 0)
                     (s2n_server_extensions_gcc13_O2
                       (s2n_els_exts_gcc13_O2 iana resp minv b d av rcv n))) /\
                  read (memory :> bytes(word_add conn
                         (word s2n_connection__extension_requests_sent),3))
                       s =
                  s2n_els_snt_gcc13_O2 iana resp minv b av rcv snt n))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 1168),1168)]
           ,,
           (if conn = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_add conn (word
                     s2n_connection__handshake_params__server_random),32);
                   memory :> bytes(word_add conn (word
                     s2n_connection__actual_protocol_version_established),1);
                   memory :> bytes(word_add bdata (word(val wc)),
                                   val bsize - val wc);
                   memory :> bytes(word_add conn (word
                     s2n_connection__handshake__io__read_cursor),13);
                   memory :> bytes(word_add conn
                     (word s2n_connection__extension_requests_sent),3);
                   memory :> bytes(ra,rl);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SERVER_HELLO_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_SERVER_HELLO_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
