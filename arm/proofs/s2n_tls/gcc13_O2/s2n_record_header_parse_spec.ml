(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_record_header_parse(conn, h) in the image parses the 5-byte header of *)
(* a TLSPlaintext record (RFC 8446, 5.1: the content type, the 2 bytes of    *)
(* legacy_record_version and the 2-byte length of the fragment) from the     *)
(* struct s2n_stuffer header_in of the struct s2n_connection at conn (at     *)
(* s2n_connection__header_in; bdata, bsize, rc and wc are the data pointer   *)
(* and the size of its blob and its read and write cursors), into the 6      *)
(* bytes at h: the content type in the byte at h, the version in the 16-bit  *)
(* word at h + 2 and the length in the one at h + 4. With the 5 bytes at the *)
(* read cursor CONS t (APPEND (tls_u16 v) (tls_u16 len)) (tls_u16 of         *)
(* common/tls13.ml, the 2 bytes of a 16-bit number in network byte order),   *)
(* est the flag actual_protocol_version_established and apv the actual       *)
(* protocol version of the connection (s2n-tls's codes, e.g. 33 for TLS 1.2  *)
(* and 34 for TLS 1.3):                                                      *)
(*                                                                           *)
(*  - if fewer than 5 bytes are left before the write cursor, the error      *)
(*    S2N_ERR_BAD_MESSAGE is reported and the result is -1;                  *)
(*  - otherwise s2n_stuffer_read_uint8 reads t into the byte at h, which     *)
(*    fails with S2N_ERR_NULL for a NULL data pointer of the blob (the       *)
(*    result is then -1);                                                    *)
(*  - if est is set and t is not one of the content types 20 to 23           *)
(*    (change_cipher_spec, alert, handshake and application_data), the      *)
(*    error S2N_ERR_BAD_MESSAGE is reported and the result is -1;            *)
(*  - s2n_stuffer_read_uint16 reads v into the word at h + 2; the byte vb =  *)
(*    s2n_record_version_gcc13_O2 v below (10 * major + minor, modulo 256,   *)
(*    of the two bytes of v) is the version of the record in s2n-tls's       *)
(*    codes. If the flag record_version_recorded (bit 0 of the byte at       *)
(*    s2n_connection__client_hello__record_version_recorded) is clear, vb    *)
(*    is stored at s2n_connection__client_hello__legacy_record_version and   *)
(*    the flag is set (the version of the first record is recorded);        *)
(*  - if est is set and vb is not the smaller of apv and 33 (TLS 1.2), the   *)
(*    error S2N_ERR_BAD_MESSAGE is reported and the result is -1;            *)
(*  - otherwise s2n_stuffer_read_uint16 reads len into the word at h + 4,    *)
(*    s2n_stuffer_reread sets the read cursor of header_in to 0, and the     *)
(*    result is 0.                                                           *)
(*                                                                           *)
(* Relation with RFC 8446, 5.1: S2N_RECORD_HEADER_PARSE_TLS_RECORD below     *)
(* shows that the header bytes are those of a record tls_record (t,v,f)      *)
(* with len = LENGTH f, and S2N_RECORD_HEADER_PARSE_TLS_GET_PLAINTEXT that   *)
(* the decoder tls_get_plaintext of common/tls13.ml, on the header followed  *)
(* by bytes l, gives the record (t,v,f) with f the first val len bytes of l  *)
(* exactly when val len <= 2 EXP 14 and l has that many bytes. The function  *)
(* does not check the length: it accepts headers with 2 EXP 14 < val len,    *)
(* whose records the RFC's syntax excludes (record_overflow is not detected  *)
(* here). It does not check the version or the content type before est is   *)
(* set (any v and t are accepted, as the RFC's syntax does); once est is     *)
(* set it rejects the records whose version code is not that of the         *)
(* negotiated version (capped at TLS 1.2: 0x0303 for TLS 1.3, but also the   *)
(* other byte pairs with the same code modulo 256, such as 0x0021), whereas  *)
(* RFC 8446 says that legacy_record_version MUST be ignored, and it rejects  *)
(* the content types other than 20 to 23 (RFC 8446, 5: an unexpected record *)
(* type ends the connection).                                                *)
(*                                                                           *)
(* The code reads the fields of the connection without checking that conn   *)
(* is not NULL, so the statement assumes that (and that h is not NULL, and   *)
(* that the connection and h do not wrap around the end of the address      *)
(* space), as well as the invariants of a valid stuffer that the callees     *)
(* need. It uses 48 bytes of stack for its frame and 112 more for its        *)
(* callees.                                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reread_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_record_header_parse"; "s2n_connection_size";
   "s2n_connection__header_in"; "s2n_connection__header_in__blob__size";
   "s2n_connection__header_in__read_cursor";
   "s2n_connection__header_in__write_cursor";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__actual_protocol_version_established";
   "s2n_connection__client_hello__legacy_record_version";
   "s2n_connection__client_hello__record_version_recorded";
   "S2N_ERR_BAD_MESSAGE"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The version of a record in s2n-tls's codes, as the code computes it from  *)
(* the 16-bit v: 10 times the first byte plus the second, modulo 256.        *)
(* ------------------------------------------------------------------------- *)

let s2n_record_version_gcc13_O2 = new_definition
 `s2n_record_version_gcc13_O2 (v:int16):byte =
    word(10 * (val v DIV 256) + val v MOD 256)`;;

(* ------------------------------------------------------------------------- *)
(* The relation with the records of common/tls13.ml.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_HEADER_PARSE_TLS_RECORD = prove
 (`!t v f r.
     LENGTH f < 2 EXP 16
     ==> APPEND (tls_record (t,v,f)) r =
         APPEND (CONS t (APPEND (tls_u16 v) (tls_u16 (word(LENGTH f)))))
                (APPEND f r)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_record; tls_vector; tls_u16; APPEND; GSYM APPEND_ASSOC] THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_16; MOD_LT]);;

let S2N_RECORD_HEADER_PARSE_TLS_GET_PLAINTEXT = prove
 (`!t v len l.
     tls_get_plaintext (APPEND (CONS t (APPEND (tls_u16 v) (tls_u16 len))) l) =
     if val len <= 2 EXP 14 /\ val len <= LENGTH l
     then SOME((t,v,SUB_LIST(0,val len) l),
               SUB_LIST(val len,LENGTH l - val len) l)
     else NONE`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[tls_get_plaintext; tls_get_record; APPEND; tls_get_u8;
              NOT_CONS_NIL; HD; TL; tls_bind; GSYM APPEND_ASSOC] THEN
  REWRITE_TAC[REWRITE_RULE[] (MATCH_MP TLS_DECODES TLS_DECODES_GET_U16);
              tls_bind] THEN
  SUBGOAL_THEN
   `tls_get_uint 2 (APPEND (tls_u16 len) l) = SOME(val len,l)`
  ASSUME_TAC THENL
   [REWRITE_TAC[tls_u16] THEN
    MATCH_MP_TAC(REWRITE_RULE[]
     (MATCH_MP TLS_DECODES (SPEC `2` TLS_DECODES_GET_UINT))) THEN
    MP_TAC(ISPEC `len:int16` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_16] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[tls_get_vector; tls_bind; LE_0; tls_get_bytes] THEN
  ASM_CASES_TAC `val(len:int16) <= 2 EXP 14` THEN
  ASM_REWRITE_TAC[tls_bind] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[tls_bind]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_RECORD_HEADER_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn h bdata bsize rc wc t v len est apv fl lrv pc returnaddress
   stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 160),160))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(h = word 0) /\ val h + 6 <= 2 EXP 64 /\
     val rc <= val wc /\ val wc <= val bsize /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size; ea,el;
       h,6] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size; h,6;
       word_add conn (word s2n_connection__header_in),40;
       word_add conn
        (word s2n_connection__client_hello__legacy_record_version),2] /\
     ALL (nonoverlapping (h,6))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 160),160; tlsb,libs2n_tls_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_record_header_parse) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = h /\
               read (memory :> bytes64
                      (word_add conn (word s2n_connection__header_in))) s =
               bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__read_cursor))) s =
               rc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__header_in__write_cursor))) s =
               wc /\
               read (memory :> bytelist(word_add bdata (word(val rc)),5)) s =
               CONS t (APPEND (tls_u16 v) (tls_u16 len)) /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__actual_protocol_version_established)))
                    s = est /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               apv /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__client_hello__record_version_recorded)))
                    s = fl /\
               read (memory :> bytes8(word_add conn
                 (word s2n_connection__client_hello__legacy_record_version)))
                    s = lrv /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val wc < val rc + 5 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else if bdata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~(est = word 0) /\ ~(20 <= val t /\ val t <= 23) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else if ~(est = word 0) /\
                        ~(s2n_record_version_gcc13_O2 v =
                          (if val apv <= 33 then apv else word 33)) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes8 h) s = t /\
                  read (memory :> bytes16(word_add h (word 2))) s = v /\
                  read (memory :> bytes16(word_add h (word 4))) s = len /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__header_in__read_cursor))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add conn
                 (word s2n_connection__client_hello__legacy_record_version)))
                       s =
                  (if bit 0 fl then lrv else s2n_record_version_gcc13_O2 v) /\
                  read (memory :> bytes8(word_add conn
                 (word s2n_connection__client_hello__record_version_recorded)))
                       s = word_or fl (word 1)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(h,6);
                      memory :> bytes(word_add conn
                        (word s2n_connection__header_in__read_cursor),4);
                      memory :> bytes(word_add conn
                   (word s2n_connection__client_hello__legacy_record_version),
                        2);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 160),
                                      160)])`;;

let S2N_RECORD_HEADER_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_RECORD_HEADER_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
