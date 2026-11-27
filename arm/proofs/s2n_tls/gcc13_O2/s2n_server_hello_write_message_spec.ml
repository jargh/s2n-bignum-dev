(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_hello_write_message(conn) in the image writes the fields of a  *)
(* ServerHello (RFC 8446, 4.1.3) before its extensions to the stuffer io of  *)
(* the struct s2n_connection at conn (its field handshake.io, at             *)
(* s2n_connection__handshake__io). If conn is NULL, or the pointer secure of *)
(* the connection (at s2n_connection__secure) is NULL, the error             *)
(* S2N_ERR_NULL is reported and the result is -1. Otherwise it writes, with  *)
(* s2n_stuffer_write_bytes and s2n_stuffer_write_uint8, and returns -1 as    *)
(* soon as one of the writes fails:                                          *)
(*  - legacy_version: the code of the smaller of the actual protocol version *)
(*    apv of the connection (the byte at                                     *)
(*    s2n_connection__actual_protocol_version) and TLS 1.2 (33), as for      *)
(*    s2n_server_supported_versions_send: for m = MIN (val apv) 33, the two  *)
(*    bytes m DIV 10 and m MOD 10 (0x0303 for TLS 1.2 and TLS 1.3), stored   *)
(*    in its frame and copied;                                               *)
(*  - random: the 32 bytes r at s2n_connection__handshake_params__server_   *)
(*    random;                                                                *)
(*  - legacy_session_id_echo: the length sidlen (the byte at                 *)
(*    s2n_connection__session_id_len) and the sidlen bytes sid at            *)
(*    s2n_connection__session_id, i.e. tls_vector 1 sid;                     *)
(*  - cipher_suite: the 2 bytes at s2n_cipher_suite__iana_value of the       *)
(*    cipher suite cs that the field cipher_suite of secure points to (the   *)
(*    16-bit code c, with these bytes tls_u16 c);                            *)
(*  - legacy_compression_method: the byte 0.                                 *)
(* With bdata, bsize, wc, hwm and fl the fields of io (as in                 *)
(* s2n_stuffer_write_bytes_spec.ml): if the 2 bytes of the version do not    *)
(* fit in the blob, the error is S2N_ERR_STUFFER_IS_FULL; if bdata and wc    *)
(* are both zero, it is S2N_ERR_NULL; if any later field does not fit (the   *)
(* 38 + sidlen bytes do not fit), it is S2N_ERR_STUFFER_IS_FULL. Otherwise   *)
(* the 38 + sidlen bytes at the write cursor of the blob data become         *)
(* ITLIST APPEND [tls_u16 v; r; tls_vector 1 sid; tls_u16 c; [word 0]] []    *)
(* for the code v of m: the bytes of tls_server_hello (ServerHello v r sid c *)
(* (word 0) e) of common/tls13.ml before the extensions e                    *)
(* (S2N_SERVER_HELLO_WRITE_MESSAGE_TLS_SERVER_HELLO below), the write cursor *)
(* advances by their number, the high water mark becomes the larger of       *)
(* itself and the new write cursor, and the result is 0. In all cases the    *)
(* writes change only the cursors of io and the unused part of its blob      *)
(* after the write cursor. It uses 48 bytes of stack for its frame and 160   *)
(* more for its callees.                                                     *)
(*                                                                           *)
(* As for s2n_stuffer_reserve_space, the statement covers only the cases     *)
(* where the bytes fit or the stuffer is not growable (bit 1 of fl is        *)
(* clear), in which s2n_stuffer_resize (which uses the heap) is not called,  *)
(* and it assumes the invariants of a valid stuffer that the callees need.   *)
(* It assumes that the connection and the cipher suite do not wrap around    *)
(* the end of the address space, so that the addresses of their fields are   *)
(* not NULL, and that the memory read (the connection, the pointer to the    *)
(* cipher suite and its code) is separate from the memory written.           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_spec.ml";;

(* The offsets of the fields of the connection must be installed, or the    *)
(* names below would be read as variables.                                  *)

let () =
  List.iter (fun n -> ignore(layout n))
   ["s2n_connection__secure"; "s2n_connection__actual_protocol_version";
    "s2n_connection__session_id_len"; "s2n_connection__session_id";
    "s2n_connection__handshake_params__server_random";
    "s2n_connection__handshake__io__write_cursor";
    "s2n_cipher_suite__iana_value"; "s2n_cipher_suite_size";
    "s2n_connection_size"];;

let S2N_SERVER_HELLO_WRITE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn secure cs apv sidlen sid r c bdata bsize wc hwm fl pc returnaddress
   stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(conn = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
            ea,el] /\
          (~(secure = word 0)
           ==> val cs + s2n_cipher_suite_size <= 2 EXP 64 /\
               ALL (nonoverlapping (secure,8))
                [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
                 conn,s2n_connection_size; bdata,val bsize] /\
               ALL (nonoverlapping
                     (word_add cs (word s2n_cipher_suite__iana_value),2))
                [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
                 conn,s2n_connection_size; bdata,val bsize] /\
               val wc <= val bsize /\
               (val bsize < val wc + 38 + val sidlen ==> ~bit 1 fl) /\
               val bdata + val bsize <= 2 EXP 64 /\
               ALL (nonoverlapping (bdata,val bsize))
                [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
                 word(pc + got_memmove),8;
                 word(pc + data_s_s2n_stack_traces_enabled),1;
                 word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
                 ea,el; conn,s2n_connection_size]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_server_hello_write_message) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64
                      (word_add conn (word s2n_connection__secure))) s =
               secure /\
               read (memory :> bytes64 secure) s = cs /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               apv /\
               read (memory :> bytes8
                      (word_add conn (word s2n_connection__session_id_len)))
                    s = sidlen /\
               read (memory :> bytelist
                      (word_add conn (word s2n_connection__session_id),
                       val sidlen)) s = sid /\
               read (memory :> bytelist(word_add conn
                      (word s2n_connection__handshake_params__server_random),
                      32)) s = r /\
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
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ secure = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val bsize < val wc + 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if bdata = word 0 /\ wc = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val bsize < val wc + 38 + val sidlen then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__handshake__io__write_cursor)))
                       s =
                  word(val wc + 38 + val sidlen) /\
                  read (memory :> bytes32(word_add conn (word
                         s2n_connection__handshake__io__high_water_mark)))
                       s =
                  word(MAX (val hwm) (val wc + 38 + val sidlen)) /\
                  read (memory :> bytelist
                         (word_add bdata (word(val wc)),38 + val sidlen)) s =
                  ITLIST APPEND
                   [tls_u16 (word(256 * (MIN (val apv) 33 DIV 10) +
                                  MIN (val apv) 33 MOD 10));
                    r; tls_vector 1 sid; tls_u16 c; [word 0]] []))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208)] ,,
           (if conn = word 0 \/ secure = word 0 \/ val bsize < val wc + 2
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if bdata = word 0 /\ wc = word 0 \/
                    val bsize < val wc + 38 + val sidlen
            then MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            val bsize - val wc);
                            memory :> bytes(word_add conn (word
                              s2n_connection__handshake__io__write_cursor),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),
                                            38 + val sidlen);
                            memory :> bytes(word_add conn (word
                              s2n_connection__handshake__io__write_cursor),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SERVER_HELLO_WRITE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_HELLO_WRITE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The bytes written are those of a ServerHello before its extensions.       *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_HELLO_WRITE_MESSAGE_TLS_SERVER_HELLO = prove
 (`!v r s c m e.
     tls_server_hello (ServerHello v r s c m e) =
     APPEND (ITLIST APPEND [tls_u16 v; r; tls_vector 1 s; tls_u16 c; [m]] [])
            (tls_option tls_extensions e)`,
  REWRITE_TAC[tls_server_hello; ITLIST; APPEND_NIL; APPEND_ASSOC]);;
