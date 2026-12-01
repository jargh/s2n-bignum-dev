(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_array_validate(array) in the image: the check of the struct s2n_array *)
(* at array (its memory, the struct s2n_blob at s2n_array__mem, offset 0,    *)
(* with the size size at 8 and the flags byte g at 16, whose bit 0 is the    *)
(* growable flag; the number of elements len at s2n_array__len and the       *)
(* element size es at s2n_array__element_size). The result is 0 if array is  *)
(* not NULL (which s2n_blob_validate checks for the blob), es is not 0, the  *)
(* product len * es (by s2n_mul_overflow, into a 32-bit word of the frame)   *)
(* fits in 32 bits and is at most size, and the blob is growable if size is  *)
(* not 0. Otherwise the error is reported and the result is -1: s2n_errno    *)
(* becomes S2N_ERR_NULL for a NULL array, S2N_ERR_SAFETY for es = 0,         *)
(* S2N_ERR_INTEGER_OVERFLOW (from s2n_mul_overflow) if the product does not  *)
(* fit, and S2N_ERR_SAFETY for a size less than the product or a non-zero    *)
(* size without the growable flag, in that order. The function uses 48 bytes *)
(* of stack for its frame and 16 below it for its callees; the stack is      *)
(* apart from the address 0, which s2n_mul_overflow tests the address of the *)
(* product for.                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_validate_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_mul_overflow_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_enlarge_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_array_validate"; "s2n_blob_validate"; "s2n_mul_overflow";
   "s2n_array__mem"; "s2n_array__len"; "s2n_array__element_size";
   "libs2n_data"; "libs2n_data_size"; "S2N_ERR_NULL"; "S2N_ERR_SAFETY";
   "S2N_ERR_INTEGER_OVERFLOW"];;

let () = assert (layout "s2n_array__mem" = 0 &&
                 layout "s2n_array__len" = 24 &&
                 layout "s2n_array__element_size" = 28);;

let S2N_ARRAY_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!array size g len es pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(array = word 0)
      ==> ALL (nonoverlapping (array,32))
           [word_sub stackpointer (word 64),64; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_array_validate) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = array /\
               (~(array = word 0)
                ==> read (memory :> bytes32(word_add array (word 8))) s =
                    size /\
                    read (memory :> bytes8(word_add array (word 16))) s = g /\
                    read (memory :> bytes32(word_add array
                           (word s2n_array__len))) s = len /\
                    read (memory :> bytes32(word_add array
                           (word s2n_array__element_size))) s = es) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if array = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if es = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else if 2 EXP 32 <= val len * val es then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INTEGER_OVERFLOW
                else if val size < val len * val es \/
                        ~(size = word 0) /\ ~bit 0 g then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else read X0 s = word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 64),64)])`;;

let S2N_ARRAY_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_ARRAY_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
