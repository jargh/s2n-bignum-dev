(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_sendv_with_offset_total_size(bufs, count, offs, out) in the image     *)
(* computes the number of bytes that s2n_sendv_with_offset has to send: for  *)
(* the array of count struct iovec (a 64-bit base address and a 64-bit       *)
(* length, 16 bytes each, the length at offset 8) at bufs, the total of the  *)
(* lengths less the offset offs (a 64-bit number of bytes of the first       *)
(* buffers to skip), stored as a 64-bit value at out, with the result 0.     *)
(*                                                                           *)
(*  - If out is NULL the error S2N_ERR_NULL is reported and the result is    *)
(*    -1, and so it is if bufs is NULL and count is positive (as a signed    *)
(*    64-bit number).                                                        *)
(*  - Otherwise the lengths are added up one by one, the first offs bytes    *)
(*    being skipped: while the remaining offset is positive as a signed      *)
(*    64-bit number, each length is reduced by the smaller of the length     *)
(*    and the remaining offset, which is reduced by the same amount. A       *)
(*    carry out of the running total is the error S2N_ERR_INVALID_ARGUMENT   *)
(*    (result -1). After the last entry, an offset that is not used up (it   *)
(*    was more than the total, or it was negative) and a total that is       *)
(*    negative as a signed 64-bit number are the same error. An empty array  *)
(*    (count <= 0) is accepted exactly for offs = 0, with the total 0.       *)
(*                                                                           *)
(* The result is therefore valid exactly if offs is at most the total of     *)
(* the lengths (the mathematical sum, s2n_svts_total_gcc13_O2 below), offs   *)
(* is below 2^63 and the total less offs is below 2^63 (s2n_svts_valid_      *)
(* gcc13_O2); the error reports set s2n_errno and the debug information     *)
(* (the stack traces being disabled) and the result is -1 in w0.             *)
(*                                                                           *)
(* The statement assumes that the number of entries is below 2^31 and that   *)
(* the stack frame of 16 bytes, the thread-local block, the array of iovecs  *)
(* and, for a non-NULL out, the 8 bytes at out are separate from each other, *)
(* from the image, its writable data (which has the GOT slots and the stack  *)
(* trace flag) and the environment (ea,el). The function writes out only on  *)
(* success and the thread-local block only on the errors. It uses 16 bytes   *)
(* of stack and calls no function but s2n_calculate_stacktrace (which uses   *)
(* none) and, through the PLT, __tls_get_addr.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_sendv_with_offset_total_size";
   "s2n_sendv_with_offset_total_size_loop1"; "libs2n_data";
   "libs2n_data_size"; "S2N_ERR_NULL"; "S2N_ERR_INVALID_ARGUMENT"];;

(* ------------------------------------------------------------------------- *)
(* The total of the lengths of a list of iovecs (base, length), the words of *)
(* the array in memory (16 bytes per entry), and the validity of an offset:  *)
(* at most the total, below 2^63, with the total less the offset below 2^63. *)
(* ------------------------------------------------------------------------- *)

let s2n_svts_total_gcc13_O2 = define
 `s2n_svts_total_gcc13_O2 ([]:(int64#int64)list) = 0 /\
  s2n_svts_total_gcc13_O2 (CONS (b,l) t) =
    val l + s2n_svts_total_gcc13_O2 t`;;

let s2n_svts_words_gcc13_O2 = define
 `s2n_svts_words_gcc13_O2 ([]:(int64#int64)list) = 0 /\
  s2n_svts_words_gcc13_O2 (CONS (b,l) t) =
    val b + 2 EXP 64 * val l + 2 EXP 128 * s2n_svts_words_gcc13_O2 t`;;

let s2n_svts_valid_gcc13_O2 = new_definition
 `s2n_svts_valid_gcc13_O2 (iovs:(int64#int64)list) (offs:int64) <=>
    val offs <= s2n_svts_total_gcc13_O2 iovs /\ val offs < 2 EXP 63 /\
    s2n_svts_total_gcc13_O2 iovs - val offs < 2 EXP 63`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SENDV_WITH_OFFSET_TOTAL_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!bufs (iovs:(int64#int64)list) offs out pc returnaddress stackpointer tga
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ LENGTH iovs < 2 EXP 31 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; tlsb,libs2n_tls_size; bufs,16 * LENGTH iovs] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; bufs,16 * LENGTH iovs] /\
     (~(out = word 0)
      ==> ALL (nonoverlapping (out,8))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            ea,el; word_sub stackpointer (word 16),16;
            tlsb,libs2n_tls_size; bufs,16 * LENGTH iovs])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_sendv_with_offset_total_size) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = bufs /\ read X1 s = word(LENGTH iovs) /\
               read X2 s = offs /\ read X3 s = out /\
               read (memory :> bytes(bufs,16 * LENGTH iovs)) s =
               s2n_svts_words_gcc13_O2 iovs /\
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
                else if bufs = word 0 /\ ~(iovs = []) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_svts_valid_gcc13_O2 iovs offs then
                  read X0 s = word 0 /\
                  read (memory :> bytes64 out) s =
                  word(s2n_svts_total_gcc13_O2 iovs - val offs)
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_ARGUMENT))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(out,8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let S2N_SENDV_WITH_OFFSET_TOTAL_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SENDV_WITH_OFFSET_TOTAL_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
