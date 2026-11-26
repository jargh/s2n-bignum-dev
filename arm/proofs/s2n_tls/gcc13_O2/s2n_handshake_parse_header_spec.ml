(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_parse_header(stuffer, message_type, length) in the image    *)
(* reads the header of a handshake message (RFC 8446, 4) from the stuffer:   *)
(* the type in one byte and the length of the body in three bytes. With the  *)
(* fields of the stuffer as in s2n_stuffer_read_bytes_spec.ml: if fewer than *)
(* 4 bytes are left before the write cursor, the error                       *)
(* S2N_ERR_SIZE_MISMATCH is reported and the result is -1; otherwise it      *)
(* calls s2n_stuffer_read_uint8(stuffer, message_type) and then              *)
(* s2n_stuffer_read_uint24(stuffer, length), and returns 0 if both return 0  *)
(* and -1 otherwise. So, if the 4 bytes of the blob data at the read cursor  *)
(* are CONS t (tls_uint 3 n) with n < 2 EXP 24 (tls_uint of common/tls13.ml, *)
(* the bytes of a number in network byte order), as they are when the        *)
(* unread bytes start with a handshake message tls_handshake (t,body), with  *)
(* n = LENGTH body, then the read cursor advances by 4, the byte t is stored *)
(* at message_type, the 32-bit n at length and the result is 0, unless the   *)
(* data pointer of the blob is NULL, when the error S2N_ERR_NULL is reported *)
(* and the result is -1. By TLS_DECODES_GET_U8 and TLS_DECODES_GET_UINT, t   *)
(* and n are what the decoders tls_get_u8 and then tls_get_uint 3 give from  *)
(* those bytes, as tls_get_handshake starts. It uses 32 bytes of stack for   *)
(* its frame and 112 more for its callees.                                   *)
(*                                                                           *)
(* The code reads the cursors of the stuffer without checking that the       *)
(* stuffer is not NULL, so the statement assumes that. It also assumes that  *)
(* message_type and length are not NULL (otherwise the callees report        *)
(* S2N_ERR_NULL), as well as the invariants of a valid stuffer that          *)
(* s2n_stuffer_read_bytes needs.                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint24_spec.ml";;

let S2N_HANDSHAKE_PARSE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer message_type length bdata bsize rc wc t n pc returnaddress
   stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 144),144))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\ ~(message_type = word 0) /\
     ~(length = word 0) /\
     val rc <= val wc /\ val wc <= val bsize /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size; ea,el;
       bdata,val bsize; message_type,1; length,4] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size;
       message_type,1] /\
     ALL (nonoverlapping (message_type,1))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size; ea,el;
       length,4] /\
     ALL (nonoverlapping (length,4))
      [word pc,libs2n_size; word_sub stackpointer (word 144),144] /\
     n < 2 EXP 24
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_parse_header) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               C_ARGUMENTS [stuffer; message_type; length] s /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytelist(word_add bdata (word(val rc)),4)) s =
               CONS t (tls_uint 3 n) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val wc < val rc + 4 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SIZE_MISMATCH
                else if bdata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word_add rc (word 4) /\
                  read (memory :> bytes8 message_type) s = t /\
                  read (memory :> bytes32 length) s = word n))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(message_type,1);
                      memory :> bytes(length,4);
                      memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 144),
                                      144)])`;;

let S2N_HANDSHAKE_PARSE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_PARSE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
