(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_blob_init(b, data, size) in the image: for the struct s2n_blob at b   *)
(* (24 bytes: the data pointer at 0, the 32-bit size at 8, the 32-bit        *)
(* allocated size at 12 and the growable flag in bit 0 of the byte at 16),   *)
(* if b is not NULL and data is not NULL unless size is zero, the fields     *)
(* become data, size, 0 and false and the result is 0; otherwise the error   *)
(* is reported (s2n_errno becomes S2N_ERR_NULL for a NULL b and              *)
(* S2N_ERR_SAFETY for NULL data with a nonzero size, the debug information   *)
(* is set and s2n_calculate_stacktrace is called) and the result is -1. It   *)
(* uses 16 bytes of stack for its frame.                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!b data size pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(b = word 0)
      ==> ALL (nonoverlapping (b,24))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 16),16; tlsb,libs2n_tls_size; ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_blob_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\ read X1 s = data /\ read W2 s = size /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if b = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~(size = word 0) /\ data = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 b) s = data /\
                  read (memory :> bytes32(word_add b (word 8))) s = size /\
                  read (memory :> bytes32(word_add b (word 12))) s = word 0 /\
                  ~bit 0 (read (memory :> bytes8(word_add b (word 16))) s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(b,24);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
