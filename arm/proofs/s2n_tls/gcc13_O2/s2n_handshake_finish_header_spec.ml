(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_finish_header(stuffer) in the image completes the handshake *)
(* message (RFC 8446, 4) at the start of the blob of the stuffer, begun by   *)
(* s2n_handshake_write_header, by writing the length of its body in the 3    *)
(* bytes after the type. With the fields of the stuffer as in                *)
(* s2n_stuffer_write_bytes_spec.ml and rc its read cursor (at 24): if fewer  *)
(* than 4 bytes are between the cursors, the error S2N_ERR_SIZE_MISMATCH is  *)
(* reported and the result is -1; otherwise, with len = wc - rc - 4, it      *)
(* calls s2n_stuffer_rewrite (both cursors become 0),                        *)
(* s2n_stuffer_skip_write(stuffer, 1), s2n_stuffer_write_uint24(stuffer,     *)
(* len) and s2n_stuffer_skip_write(stuffer, len), and returns 0 if all of    *)
(* them return 0 and -1 otherwise. So, if len < 2 EXP 24 and the data        *)
(* pointer of the blob is not NULL, the read cursor becomes 0, the write     *)
(* cursor wc - rc and the high water mark the larger of itself and wc - rc,  *)
(* the first wc - rc bytes of the blob, which were the type t, three bytes   *)
(* and the body, become tls_handshake (t,body) of common/tls13.ml, and the   *)
(* result is 0. Otherwise the result is -1, with the error reported by       *)
(* s2n_stuffer_write_uint24: S2N_ERR_INTEGER_OVERFLOW if len >= 2 EXP 24 (a  *)
(* body too long for the 3-byte length), after which the write cursor is 1,  *)
(* and S2N_ERR_NULL for a NULL data pointer of the blob, after which it is   *)
(* 4. (For a message written from the start of the blob, rc is 0 and the     *)
(* write cursor ends where it was.) It uses 32 bytes of stack for its frame  *)
(* and 176 more for its callees.                                             *)
(*                                                                           *)
(* The code reads the cursors of the stuffer without checking that the       *)
(* stuffer is not NULL, so the statement assumes that. It assumes the        *)
(* invariants of a valid stuffer that the code needs: the read cursor is at  *)
(* most the write cursor, which is at most the size of the blob, whose data  *)
(* do not wrap around the end of the address space. All the bytes that the   *)
(* callees reserve then fit in the blob, so s2n_stuffer_resize is not        *)
(* called.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_rewrite_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint24_spec.ml";;

let S2N_HANDSHAKE_FINISH_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer bdata bsize rc wc hwm fl t body pc returnaddress stackpointer
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ~(stuffer = word 0) /\
     val rc <= val wc /\ val wc <= val bsize /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size; ea,el;
       bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_finish_header) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes8 bdata) s = t /\
               read (memory :> bytelist(word_add bdata (word 4),
                                        val wc - val rc - 4)) s = body /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if val wc < val rc + 4 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SIZE_MISMATCH
                else if 2 EXP 24 <= val wc - val rc - 4 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INTEGER_OVERFLOW
                else if bdata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 28))) s =
                  word_sub wc rc /\
                  read (memory :> bytes32(word_add stuffer (word 32))) s =
                  word(MAX (val hwm) (val wc - val rc)) /\
                  read (memory :> bytelist(bdata,val wc - val rc)) s =
                  tls_handshake(t,body)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208)] ,,
           (if val wc < val rc + 4
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word 1),3);
                            memory :> bytes(word_add stuffer (word 24),12);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_HANDSHAKE_FINISH_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_FINISH_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
