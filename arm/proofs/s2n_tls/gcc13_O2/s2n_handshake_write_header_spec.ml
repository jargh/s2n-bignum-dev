(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_handshake_write_header(stuffer, message_type) in the image starts a   *)
(* handshake message (RFC 8446, 4) in the stuffer: the type in one byte and  *)
(* a 3-byte length, which is written as 0 here and set by                    *)
(* s2n_handshake_finish_header once the body is written. With the fields of  *)
(* the stuffer as in s2n_stuffer_write_bytes_spec.ml and rc its read cursor  *)
(* (at 24): if the stuffer has unread bytes (rc is not wc), the error        *)
(* S2N_ERR_HANDSHAKE_STATE is reported and the result is -1; otherwise it    *)
(* calls s2n_stuffer_write_uint8(stuffer, message_type) and then             *)
(* s2n_stuffer_write_uint24(stuffer, 0), and returns 0 if both return 0 and  *)
(* -1 otherwise. So, if the 4 bytes fit in the blob after the write cursor   *)
(* and the data pointer of the blob is not NULL, the bytes there become      *)
(* CONS t (tls_uint 3 0), the start of tls_handshake (t,body) of             *)
(* common/tls13.ml with the length still 0, the write cursor advances by 4,  *)
(* the high water mark becomes the larger of itself and the new write        *)
(* cursor, and the result is 0. Otherwise the result is -1, with the error   *)
(* reported by the callee that fails: S2N_ERR_STUFFER_IS_FULL if not even    *)
(* the type fits, S2N_ERR_NULL if the data pointer and the write cursor are  *)
(* both zero, S2N_ERR_STUFFER_IS_FULL if the length does not fit, and        *)
(* S2N_ERR_NULL for any other NULL data pointer. It uses 32 bytes of stack   *)
(* for its frame and 176 more for its callees.                               *)
(*                                                                           *)
(* The code reads the cursors of the stuffer without checking that the       *)
(* stuffer is not NULL, so the statement assumes that. As for                *)
(* s2n_stuffer_reserve_space, it covers only the cases where the 4 bytes fit *)
(* or the stuffer is not growable (bit 1 of fl is clear), in which           *)
(* s2n_stuffer_resize (which uses the heap) is not called, and it assumes    *)
(* the invariants of a valid stuffer that the callees need.                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint8_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_uint24_spec.ml";;

let S2N_HANDSHAKE_WRITE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer t bdata bsize rc wc hwm fl pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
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
     ~(stuffer = word 0) /\
     val wc <= val bsize /\
     (val bsize < val wc + 4 ==> ~bit 1 fl) /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (stuffer,40))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size; ea,el;
       bdata,val bsize] /\
     ALL (nonoverlapping (bdata,val bsize))
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_write_header) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\
               read (W1 :> bottom_16 :> bottom_8) s = t /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes32(word_add stuffer (word 32))) s = hwm /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if ~(wc = rc) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HANDSHAKE_STATE
                else if val bsize < val wc + 1 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if bdata = word 0 /\ wc = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val bsize < val wc + 4 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else if bdata = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 28))) s =
                  word_add wc (word 4) /\
                  read (memory :> bytes32(word_add stuffer (word 32))) s =
                  word(MAX (val hwm) (val wc + 4)) /\
                  read (memory :> bytelist(word_add bdata (word(val wc)),4))
                       s =
                  CONS t (tls_uint 3 0)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208)] ,,
           (if ~(wc = rc) \/ val bsize < val wc + 1
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if val bsize < val wc + 4
            then MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),1);
                            memory :> bytes(word_add stuffer (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(word_add bdata (word(val wc)),4);
                            memory :> bytes(word_add stuffer (word 28),8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_HANDSHAKE_WRITE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_HANDSHAKE_WRITE_HEADER_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
