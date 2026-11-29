(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_align_to(initial, alignment, out) in the image: for 32-bit unsigned   *)
(* initial and alignment, if out is not NULL and alignment is not 0, r is    *)
(* the least multiple of alignment that is at least initial, that is         *)
(* ((initial + alignment - 1) DIV alignment) * alignment (0 for an initial   *)
(* of 0, which the code handles apart; otherwise the code computes it in 64  *)
(* bits as ((initial - 1) DIV alignment + 1) * alignment). If r is less than *)
(* 2^32, the 32-bit word at out becomes r and the result is 0; otherwise the *)
(* error is reported (s2n_errno becomes S2N_ERR_NULL for a NULL out,         *)
(* S2N_ERR_SAFETY for an alignment of 0 and S2N_ERR_INTEGER_OVERFLOW for an  *)
(* r that does not fit in 32 bits, the debug information is set and          *)
(* s2n_calculate_stacktrace is called) and the result is -1. It uses 16      *)
(* bytes of stack for its frame.                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_align_to"; "S2N_ERR_NULL"; "S2N_ERR_SAFETY";
   "S2N_ERR_INTEGER_OVERFLOW"];;

let S2N_ALIGN_TO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!initial alignment out pc returnaddress stackpointer tga tlsb ea el ev.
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
     (~(out = word 0)
      ==> ALL (nonoverlapping (out,4))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_align_to) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = initial /\ read W1 s = alignment /\
               read X2 s = out /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if alignment = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if 2 EXP 32 <=
                        ((val initial + val alignment - 1) DIV val alignment) *
                        val alignment then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INTEGER_OVERFLOW
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32 out) s =
                  word(((val initial + val alignment - 1) DIV val alignment) *
                       val alignment)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(out,4);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let S2N_ALIGN_TO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_ALIGN_TO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
