(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_blob_slice(b, slice, offset, size) in the image: for structs s2n_blob *)
(* b and slice (as in s2n_blob_init_spec.ml; data and len are the data       *)
(* pointer and the size of b) and 32-bit unsigned offset and size, if b and  *)
(* slice are not NULL and offset + size is at most len, slice becomes the    *)
(* blob of the size bytes of b at offset: its data pointer is data + offset  *)
(* (NULL if data is NULL), its size is size, its allocated size is 0 and it  *)
(* is not growable, and the result is 0. Otherwise the error is reported and *)
(* the result is -1: s2n_errno becomes S2N_ERR_NULL for a NULL b or slice,   *)
(* S2N_ERR_INTEGER_OVERFLOW (reported by s2n_add_overflow) if the sum of     *)
(* offset and size does not fit in 32 bits, and S2N_ERR_SIZE_MISMATCH if it  *)
(* is larger than len. It uses 64 bytes of stack for its frame and 16 more   *)
(* for that of s2n_add_overflow.                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_add_overflow_spec.ml";;

let S2N_BLOB_SLICE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!b slice offset size data len pc returnaddress stackpointer tga tlsb
   ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(b = word 0) /\ ~(slice = word 0)
      ==> ALL (nonoverlapping (b,24))
           [word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (slice,24))
           [word pc,libs2n_size; word_sub stackpointer (word 80),80])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_blob_slice) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\ read X1 s = slice /\
               read W2 s = offset /\ read W3 s = size /\
               read (memory :> bytes64 b) s = data /\
               read (memory :> bytes32(word_add b (word 8))) s = len /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if b = word 0 \/ slice = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if 2 EXP 32 <= val offset + val size then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INTEGER_OVERFLOW
                else if val len < val offset + val size then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SIZE_MISMATCH
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 slice) s =
                  (if data = word 0 then word 0
                   else word_add data (word_zx offset)) /\
                  read (memory :> bytes32(word_add slice (word 8))) s = size /\
                  read (memory :> bytes32(word_add slice (word 12))) s =
                  word 0 /\
                  ~bit 0
                   (read (memory :> bytes8(word_add slice (word 16))) s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(slice,24);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 80),80)])`;;

let S2N_BLOB_SLICE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_BLOB_SLICE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
