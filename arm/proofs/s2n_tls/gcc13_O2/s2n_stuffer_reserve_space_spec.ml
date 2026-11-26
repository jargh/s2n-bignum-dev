(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_stuffer_reserve_space(stuffer, n) in the image: for the struct        *)
(* s2n_stuffer at stuffer (as in s2n_stuffer_init_spec.ml; size is the size  *)
(* of its blob, wc its write cursor and fl the byte of its flags) and a      *)
(* 32-bit unsigned n, if stuffer is not NULL and the n bytes after the write *)
(* cursor fit in the blob, the result is 0 and nothing else changes;         *)
(* otherwise the error is reported (s2n_errno becomes S2N_ERR_NULL for a     *)
(* NULL stuffer and S2N_ERR_STUFFER_IS_FULL if the bytes do not fit) and the *)
(* result is -1. It checks the stuffer with s2n_blob_validate first. It uses *)
(* 64 bytes of stack for its frame and 16 more for that of                   *)
(* s2n_blob_validate.                                                        *)
(*                                                                           *)
(* The statement covers only the cases where the bytes fit or the stuffer is *)
(* not growable (bit 1 of fl is clear): for bytes that do not fit in a       *)
(* growable stuffer, the code makes the stuffer grow with s2n_add_overflow   *)
(* and s2n_stuffer_resize, which uses the heap and for which there is no     *)
(* statement here. It also assumes the invariant of a valid stuffer that the *)
(* code needs: the write cursor is at most the size of the blob.             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;

let S2N_STUFFER_RESERVE_SPACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!stuffer n size wc fl pc returnaddress stackpointer tga tlsb ea el ev.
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
     (~(stuffer = word 0)
      ==> val wc <= val size /\
          (val size < val wc + val n ==> ~bit 1 fl) /\
          ALL (nonoverlapping (stuffer,40))
           [word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_reserve_space) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read W1 s = n /\
               read (memory :> bytes32(word_add stuffer (word 8))) s = size /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytes8(word_add stuffer (word 36))) s = fl /\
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
                else if val size < val wc + val n then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_IS_FULL
                else read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 80),80)])`;;

let S2N_STUFFER_RESERVE_SPACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_STUFFER_RESERVE_SPACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
