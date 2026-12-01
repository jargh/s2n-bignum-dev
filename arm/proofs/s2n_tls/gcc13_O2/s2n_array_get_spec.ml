(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_array_get(array, idx, ep) in the image: the address of the element    *)
(* with the 32-bit index idx of the struct s2n_array at array (as in         *)
(* s2n_array_validate_spec.ml, with the data pointer data of its memory at   *)
(* s2n_array__mem, offset 0), stored into the 64-bit word at ep: the array   *)
(* is checked with s2n_array_validate (whose errors make the result -1, with *)
(* its s2n_errno), then a NULL ep is reported as S2N_ERR_NULL and an index   *)
(* that is not less than len as S2N_ERR_ARRAY_INDEX_OOB (the result is then  *)
(* -1); otherwise the word at ep becomes data + idx * es (the product        *)
(* computed in 32 bits, which the checks of s2n_array_validate keep exact)   *)
(* and the result is 0. The function uses 48 bytes of stack for its frame    *)
(* and, below it, the 64 bytes of s2n_array_validate; the stack is apart     *)
(* from the address 0 (see s2n_array_validate_spec.ml).                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_validate_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_array_get"; "s2n_array_validate"; "s2n_array__mem"; "s2n_array__len";
   "s2n_array__element_size"; "libs2n_data"; "libs2n_data_size";
   "S2N_ERR_NULL"; "S2N_ERR_SAFETY"; "S2N_ERR_INTEGER_OVERFLOW";
   "S2N_ERR_ARRAY_INDEX_OOB"];;

let () = assert (layout "s2n_array__mem" = 0);;

let S2N_ARRAY_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!array idx ep data size g len es pc returnaddress stackpointer tga
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 112),112))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (ep,8))
         [word pc,libs2n_size; word_sub stackpointer (word 112),112] /\
     (~(array = word 0)
      ==> ALL (nonoverlapping (array,32))
           [word_sub stackpointer (word 112),112; tlsb,libs2n_tls_size])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_array_get) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = array /\ read W1 s = idx /\ read X2 s = ep /\
               (~(array = word 0)
                ==> read (memory :> bytes64 array) s = data /\
                    read (memory :> bytes32(word_add array (word 8))) s =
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
                else if ep = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val len <= val idx then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_ARRAY_INDEX_OOB
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 ep) s =
                  word_add data (word(val idx * val es))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(ep,8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word 112),
                                      112)])`;;

let S2N_ARRAY_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_ARRAY_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
