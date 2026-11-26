(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_init(stuffer, b) in the image: for the struct s2n_stuffer at  *)
(* stuffer (40 bytes: the struct s2n_blob at 0, as in s2n_blob_init_spec.ml, *)
(* the 32-bit read cursor at 24, write cursor at 28 and high water mark at   *)
(* 32, and the flags alloced, growable and tainted in bits 0, 1 and 2 of the *)
(* byte at 36) and the struct s2n_blob at b, if stuffer and b are not NULL,  *)
(* the blob of the stuffer becomes a copy of the 24 bytes at b, the cursors  *)
(* and the high water mark become 0, the three flags become false and the    *)
(* result is 0; otherwise the error S2N_ERR_NULL is reported (for a NULL b,  *)
(* by s2n_blob_validate) and the result is -1. It uses 32 bytes of stack for *)
(* its frame and 16 more for that of s2n_blob_validate.                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;

let S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer b blob pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(stuffer = word 0) /\ ~(b = word 0)
      ==> ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word_sub stackpointer (word 48),48;
            b,24] /\
          ALL (nonoverlapping (b,24))
           [word_sub stackpointer (word 48),48; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = b /\
               read (memory :> bytes(b,24)) s = blob /\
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
                  word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 32))) s =
                  word 0 /\
                  ~bit 0
                   (read (memory :> bytes8(word_add stuffer (word 36))) s) /\
                  ~bit 1
                   (read (memory :> bytes8(word_add stuffer (word 36))) s) /\
                  ~bit 2
                   (read (memory :> bytes8(word_add stuffer (word 36))) s)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(stuffer,40);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 48),48)])`;;

let S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
