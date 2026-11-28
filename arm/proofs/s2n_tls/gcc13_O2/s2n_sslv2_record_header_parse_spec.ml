(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_sslv2_record_header_parse(conn, record_type, client_protocol_version, *)
(* fragment_length) in the image parses the header of an SSL 2.0 compatible *)
(* CLIENT-HELLO (RFC 5246, E.2: a 2-byte length with the top bit set, the    *)
(* message type and the 2 bytes of the version) from the struct s2n_stuffer  *)
(* header_in of the struct s2n_connection at conn (bdata, bsize, rc and wc   *)
(* as in s2n_record_header_parse_spec.ml). With the 5 bytes at the read      *)
(* cursor APPEND (tls_u16 v) [t; ma; mi]:                                    *)
(*                                                                           *)
(*  - fewer than 5 bytes left: the error S2N_ERR_BAD_MESSAGE is reported and *)
(*    the result is -1;                                                      *)
(*  - otherwise s2n_stuffer_read_uint16 reads v into the 16-bit word at      *)
(*    fragment_length (S2N_ERR_NULL for a NULL data pointer of the blob);    *)
(*  - if bit 15 of v is clear (not an SSL 2.0 header) the error              *)
(*    S2N_ERR_BAD_MESSAGE is reported; otherwise the length n = v - 2^15 is  *)
(*    compared with the a bytes left in header_in (wc - (rc + 2), the 3      *)
(*    bytes of the rest of the header for a full header_in), and if n < a    *)
(*    the error S2N_ERR_BAD_MESSAGE is reported;                             *)
(*  - otherwise the word at fragment_length becomes n - a (the length of the *)
(*    rest of the message after the header), s2n_stuffer_read_uint8 reads t *)
(*    into the byte at record_type, s2n_stuffer_read_bytes reads ma and mi   *)
(*    into 2 bytes of the frame, the byte at client_protocol_version becomes *)
(*    10 * ma + mi (modulo 256, s2n-tls's code of the version),              *)
(*    s2n_stuffer_reread sets the read cursor of header_in to 0, and the     *)
(*    result is 0.                                                           *)
(*                                                                           *)
(* The message type t is not checked here. RFC 8446 (D.5) says that servers *)
(* are not recommended to accept such a CLIENT-HELLO, and MUST NOT negotiate *)
(* TLS 1.3 with one. The statement assumes that conn and the outputs are not *)
(* NULL (the code reads the fields of the connection without testing it),   *)
(* that they do not wrap around the end of the address space, and the        *)
(* invariants of a valid stuffer that the callees need. It uses 64 bytes of  *)
(* stack for its frame and 112 more for its callees.                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reread_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_sslv2_record_header_parse"; "s2n_connection_size";
   "s2n_connection__header_in"; "s2n_connection__header_in__blob__size";
   "s2n_connection__header_in__read_cursor";
   "s2n_connection__header_in__write_cursor";
   "S2N_ERR_BAD_MESSAGE"; "S2N_ERR_NULL"];;

let S2N_SSLV2_RECORD_HEADER_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn rt cpv fl bdata bsize rc wc v t ma mi pc returnaddress
   stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 176),176))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(rt = word 0) /\ ~(cpv = word 0) /\ ~(fl = word 0) /\
     val rc <= val wc /\ val wc <= val bsize /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size; ea,el;
       rt,1; cpv,1; fl,2] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size;
       rt,1; cpv,1; fl,2;
       word_add conn (word s2n_connection__header_in),40] /\
     ALLPAIRS nonoverlapping [rt,1; cpv,1; fl,2]
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 176),176; tlsb,libs2n_tls_size; ea,el] /\
     nonoverlapping (rt,1) (cpv,1) /\ nonoverlapping (rt,1) (fl,2) /\
     nonoverlapping (cpv,1) (fl,2)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_sslv2_record_header_parse) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [conn; rt; cpv; fl] s /\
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
               APPEND (tls_u16 v) [t; ma; mi] /\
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
                else if ~bit 15 v \/
                        val v - 32768 < val wc - (val rc + 2) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes16 fl) s =
                  word((val v - 32768) - (val wc - (val rc + 2))) /\
                  read (memory :> bytes8 rt) s = t /\
                  read (memory :> bytes8 cpv) s = word(10 * val ma + val mi) /\
                  read (memory :> bytes32(word_add conn
                         (word s2n_connection__header_in__read_cursor))) s =
                  word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(rt,1); memory :> bytes(cpv,1);
                      memory :> bytes(fl,2);
                      memory :> bytes(word_add conn
                        (word s2n_connection__header_in__read_cursor),4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 176),
                                      176)])`;;

let S2N_SSLV2_RECORD_HEADER_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SSLV2_RECORD_HEADER_PARSE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
