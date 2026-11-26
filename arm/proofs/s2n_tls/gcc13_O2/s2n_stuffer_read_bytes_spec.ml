(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_read_bytes(stuffer, data, size) in the image: for the struct  *)
(* s2n_stuffer at stuffer (40 bytes: its blob, with the data pointer at 0    *)
(* and the 32-bit size at 8, then the 32-bit read and write cursors at 24    *)
(* and 28), if data and stuffer are not NULL and the size bytes from the     *)
(* read cursor are before the write cursor, the read cursor advances by size *)
(* and then, if the data pointer of the blob is not NULL, the size bytes of  *)
(* the blob data at the old read cursor are copied to data (by               *)
(* s2n_ensure_memmove_trace, which is not called for a size of zero) and the *)
(* result is 0. Otherwise the error is reported (s2n_errno becomes           *)
(* S2N_ERR_NULL for NULL data or stuffer, S2N_ERR_STUFFER_OUT_OF_DATA if     *)
(* fewer than size bytes are left, and S2N_ERR_NULL for a NULL data pointer  *)
(* of the blob, after the read cursor has advanced) and the result is -1. It *)
(* checks the stuffer twice with s2n_blob_validate first. It uses 48 bytes   *)
(* of stack for its frame and 16 more for its callees; if data or stuffer is *)
(* NULL, it writes no other memory than the stack and s2n-tls's thread-local *)
(* variables. The statement assumes the invariants of a valid stuffer that   *)
(* the code needs: the read cursor is at most the write cursor, which is at  *)
(* most the size of the blob, whose data do not wrap around the end of the   *)
(* address space.                                                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ensure_memmove_trace_spec.ml";;

let S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer data size bdata bsize rc wc x pc returnaddress stackpointer
   tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(data = word 0) /\ ~(stuffer = word 0)
      ==> val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize <= 2 EXP 64 /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + got_memmove),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size; ea,el;
            bdata,val bsize; data,val size] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (data,val size))
           [word pc,libs2n_size; word_sub stackpointer (word 64),64; ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_read_bytes) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = data /\ read W2 s = size /\
               read (memory :> bytes64 stuffer) s = bdata /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = bsize /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes(word_add bdata (word(val rc)),val size))
                    s = x /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if data = word 0 \/ stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val wc < val rc + val size then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word_add rc size /\
                  (if bdata = word 0 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_NULL
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes(data,val size)) s = x)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64)] ,,
           (if data = word 0 \/ stuffer = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(data,val size);
                            memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_READ_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
