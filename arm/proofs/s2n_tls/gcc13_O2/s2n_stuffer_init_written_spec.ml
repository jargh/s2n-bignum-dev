(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_init_written(stuffer, b) in the image: for the struct         *)
(* s2n_stuffer at stuffer (as in s2n_stuffer_init_spec.ml) and the struct    *)
(* s2n_blob at b (whose 24 bytes are blob and whose size is size), if        *)
(* stuffer and b are not NULL, the stuffer becomes one whose blob is a copy  *)
(* of the blob at b and whose size bytes are all written: the read cursor    *)
(* becomes 0, the write cursor and the high water mark become size, the      *)
(* flags alloced, growable and tainted become false and the result is 0.     *)
(* Otherwise the error S2N_ERR_NULL is reported and the result is -1. After  *)
(* its own checks for NULL, it calls s2n_blob_validate for b and, after the  *)
(* copy, for the stuffer, and then s2n_stuffer_reserve_space for the size    *)
(* bytes, which always fit (so that s2n_stuffer_resize is not called). It    *)
(* uses 48 bytes of stack for its frame and 80 more for those of its         *)
(* callees.                                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_reserve_space_spec.ml";;

let S2N_STUFFER_INIT_WRITTEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer b blob size pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 128),128))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(stuffer = word 0) /\ ~(b = word 0)
      ==> ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size;
            ea,el; b,24] /\
          ALL (nonoverlapping (b,24))
           [word_sub stackpointer (word 128),128; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_init_written) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = b /\
               read (memory :> bytes(b,24)) s = blob /\
               read (memory :> bytes32(word_add b (word 8))) s = size /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if stuffer = word 0 \/ b = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes(stuffer,24)) s = blob /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 28))) s =
                  size /\
                  read (memory :> bytes32(word_add stuffer (word 32))) s =
                  size /\
                  ~bit 0
                   (read (memory :> bytes8(word_add stuffer (word 36))) s) /\
                  ~bit 1
                   (read (memory :> bytes8(word_add stuffer (word 36))) s) /\
                  ~bit 2
                   (read (memory :> bytes8(word_add stuffer (word 36))) s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 128),128)] ,,
           (if stuffer = word 0 \/ b = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(stuffer,40);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_STUFFER_INIT_WRITTEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_STUFFER_INIT_WRITTEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
