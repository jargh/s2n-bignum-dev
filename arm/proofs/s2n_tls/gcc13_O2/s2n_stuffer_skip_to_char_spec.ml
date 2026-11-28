(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_skip_to_char(stuffer, target) in the image: for the struct    *)
(* s2n_stuffer at stuffer (as in s2n_stuffer_init_spec.ml; data is the data  *)
(* pointer of its blob and rc and wc its read and write cursors) and the     *)
(* byte c (the low byte of w1), it moves the read cursor forward to the      *)
(* first byte c among the bytes l that are left to read (from rc to wc), so  *)
(* that the next byte read is c, or to the write cursor if l has no c: the   *)
(* read cursor becomes rc + s2n_stc_index c l (below), and the result is 0.  *)
(* For a NULL stuffer s2n_stuffer_validate reports the error S2N_ERR_NULL    *)
(* and the result is -1. It uses 32 bytes of stack for its frame and 32 more *)
(* for s2n_stuffer_validate, and writes only the read cursor (on the path    *)
(* without error) and s2n-tls's thread-local variables (which the statement  *)
(* of s2n_stuffer_validate allows it to change on both paths).               *)
(* The statement assumes the invariants of a valid stuffer that the code     *)
(* needs: rc is at most wc, and the bytes before wc do not wrap around the   *)
(* end of the address space.                                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_validate_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_stuffer_skip_to_char"; "S2N_ERR_NULL"];;

(* The index of the first byte c in a list of bytes, or its length if it     *)
(* has none                                                                  *)

let s2n_stc_index = new_recursive_definition list_RECURSION
 `(s2n_stc_index (c:byte) [] = 0) /\
  (s2n_stc_index c (CONS h t) =
     if h = c then 0 else SUC(s2n_stc_index c t))`;;

let S2N_STUFFER_SKIP_TO_CHAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer c data rc wc l pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(stuffer = word 0)
      ==> val rc <= val wc /\ val data + val wc <= 2 EXP 64 /\
          ALL (nonoverlapping (stuffer,40))
           [word pc,libs2n_size; word_sub stackpointer (word 64),64;
            tlsb,libs2n_tls_size;
            word_add data (word(val rc)),val wc - val rc] /\
          ALL (nonoverlapping (word_add data (word(val rc)),val wc - val rc))
           [word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_skip_to_char) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\
               read (W1 :> bottom_16 :> bottom_8) s = c /\
               read (memory :> bytes64 stuffer) s = data /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytelist(word_add data (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if stuffer = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add stuffer (word 24))) s =
                  word(val rc + s2n_stc_index c l)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if stuffer = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 64),
                                            64)]
            else MAYCHANGE [memory :> bytes(word_add stuffer (word 24),4);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 64),
                                            64)]))`;;

let S2N_STUFFER_SKIP_TO_CHAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_STUFFER_SKIP_TO_CHAR_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
