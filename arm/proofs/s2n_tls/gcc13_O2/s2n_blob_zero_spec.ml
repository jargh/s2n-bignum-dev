(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_blob_zero(b) in the image: for the struct s2n_blob at b (as in        *)
(* s2n_blob_init_spec.ml; data, size and allocated are its data pointer, its *)
(* size and its allocated size) and n the larger of size and allocated, if b *)
(* is not NULL and data is not NULL unless n is zero, the n bytes at data    *)
(* become 0 (with a call of memset through the PLT if n is not zero) and the *)
(* result is 0; otherwise the error S2N_ERR_NULL is reported and the result  *)
(* is -1. It uses 16 bytes of stack for its frame.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!b data size allocated pc returnaddress stackpointer tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memset),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(b = word 0)
      ==> nonoverlapping (b,24) (word_sub stackpointer (word 16),16)) /\
     (~(b = word 0) /\ ~(data = word 0)
      ==> ALL (nonoverlapping (data,MAX (val size) (val allocated)))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16; ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_blob_zero) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\
               read (memory :> bytes64 b) s = data /\
               read (memory :> bytes32(word_add b (word 8))) s = size /\
               read (memory :> bytes32(word_add b (word 12))) s = allocated /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if b = word 0 \/
                   ~(MAX (val size) (val allocated) = 0) /\ data = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(data,MAX (val size) (val allocated)))
                       s = 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(data,MAX (val size) (val allocated));
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
