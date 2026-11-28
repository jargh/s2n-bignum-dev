(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_parse_record_type(stuffer, record_type) in the image takes the  *)
(* inner content type of a protected TLS 1.3 record (RFC 8446, 5.2: the      *)
(* plaintext TLSInnerPlaintext is the content, then the content type, which  *)
(* is not 0, then zeros of padding) off the end of the decrypted record in   *)
(* the struct s2n_stuffer at stuffer (bdata and bsize are the data pointer   *)
(* and the size of its blob, rc and wc its read and write cursors, and l the *)
(* wc bytes of the blob before the write cursor), storing it in the byte at  *)
(* record_type:                                                              *)
(*                                                                           *)
(*  - if more than 2^14 + 17 bytes are left to read (wc - rc > 16401), the   *)
(*    error S2N_ERR_MAX_INNER_PLAINTEXT_SIZE is reported and the result is   *)
(*    -1;                                                                    *)
(*  - otherwise the read cursor moves to wc (s2n_stuffer_skip_read), the     *)
(*    byte at record_type becomes 0, and the bytes are taken off the end one *)
(*    at a time (s2n_stuffer_rewind_read, s2n_stuffer_read_uint8 into the    *)
(*    byte at record_type, then s2n_stuffer_wipe_n of the byte) while they   *)
(*    are 0; if l has no byte other than 0, s2n_stuffer_rewind_read fails    *)
(*    with S2N_ERR_STUFFER_OUT_OF_DATA when no byte is left and the result   *)
(*    is -1; otherwise, with l = c, t, zeros (t not 0, the last byte of l    *)
(*    that is not 0; tls_unpad 0 (REVERSE l) = SOME(c,t,n) of               *)
(*    common/tls13.ml), the byte at record_type is t, the write cursor is    *)
(*    LENGTH c and s2n_stuffer_reread sets the read cursor to 0 (so the      *)
(*    stuffer holds the content c from its start); then if LENGTH c > 2^14   *)
(*    the error S2N_ERR_MAX_INNER_PLAINTEXT_SIZE is reported and the result  *)
(*    is -1, and otherwise the result is 0.                                  *)
(*                                                                           *)
(* So the code computes the decoder tls_decode_inner_plaintext of            *)
(* common/tls13.ml on l, except for the length limits: it rejects contents   *)
(* above 2^14 bytes (record_overflow in RFC 8446, 5.4) but accepts a         *)
(* TLSInnerPlaintext of up to 2^14 + 17 bytes (more than the 2^14 + 1 of the *)
(* RFC) if the padding makes up for it; and it scans the whole blob before   *)
(* the write cursor, not only the bytes from rc (the same for rc = 0). The   *)
(* proof file relates the two (S2N_TLS13_PARSE_RECORD_TYPE_DECODER). The     *)
(* bytes taken off are overwritten with the wipe pattern 0x77.               *)
(*                                                                           *)
(* The code reads the cursors without testing stuffer, so the statement      *)
(* assumes that stuffer, record_type and the data pointer are not NULL, and  *)
(* the invariants of a valid stuffer. It uses 32 bytes of stack for its      *)
(* frame and 80 more for its callees.                                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_wipe_n_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reread_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_parse_record_type"; "s2n_tls13_parse_record_type_loop1";
   "s2n_stuffer_rewind_read"; "S2N_ERR_MAX_INNER_PLAINTEXT_SIZE";
   "S2N_ERR_STUFFER_OUT_OF_DATA"; "S2N_ERR_NULL"];;

let S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer rt bdata bsize rc wc l pc returnaddress stackpointer
   tga mmf msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     ~(stuffer = word 0) /\ ~(rt = word 0) /\ ~(bdata = word 0) /\
     val rc <= val wc /\ val wc <= val bsize /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 112),112))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALL (nonoverlapping (stuffer,40))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 112),112; tlsb,libs2n_tls_size;
          ea,el; bdata,val bsize; rt,1] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 112),112; tlsb,libs2n_tls_size;
          ea,el; rt,1] /\
     ALL (nonoverlapping (rt,1))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8; word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word_sub stackpointer (word 112),112; tlsb,libs2n_tls_size;
          ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_parse_record_type) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = rt /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytelist(bdata,val wc)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if 16401 < val wc - val rc then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_MAX_INNER_PLAINTEXT_SIZE
                else if tls_unpad 0 (REVERSE l) = NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else
                  ?c t n. tls_unpad 0 (REVERSE l) = SOME(c,t,n) /\
                          (if 2 EXP 14 < LENGTH c then
                             read X0 s = word 0xffffffff /\
                             read (memory :> bytes32
                                    (word_add tlsb (word tls_s2n_errno))) s =
                             word S2N_ERR_MAX_INNER_PLAINTEXT_SIZE
                           else
                             read X0 s = word 0 /\
                             read (memory :> bytes8 rt) s = t /\
                             read (memory :> bytes32
                                    (word_add stuffer (word 24))) s =
                             word 0 /\
                             read (memory :> bytes32
                                    (word_add stuffer (word 28))) s =
                             word(LENGTH c) /\
                             read (memory :> bytelist(bdata,LENGTH c)) s =
                             c)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 112),112);
                      memory :> bytes(tlsb,libs2n_tls_size)] ,,
           (if 16401 < val wc - val rc
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(rt,1);
                            memory :> bytes(word_add stuffer (word 24),8);
                            memory :> bytes(bdata,val wc)]))`;;

let S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_PARSE_RECORD_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
