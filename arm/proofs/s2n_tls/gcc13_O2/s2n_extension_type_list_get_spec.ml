(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_type_list_get(list_type, extension_list) in the image: for  *)
(* the 32-bit list_type (in w0, an s2n_extension_list_id, of which there are *)
(* S2N_EXTENSION_LIST_IDS_COUNT = 10) and the pointer out (x1), if out is    *)
(* NULL the error S2N_ERR_NULL is reported, and if list_type is not below 10 *)
(* (as an unsigned number) the error S2N_ERR_SAFETY; the result is then -1.  *)
(* Otherwise the pointer at out becomes the address of the entry list_type   *)
(* of the table extension_lists of the library (data_extension_lists in its  *)
(* writable data: 10 structs s2n_extension_type_list of 16 bytes, the        *)
(* pointer to the extension types at 0 and their number in the byte at 8),   *)
(* and the result is 0. It uses 16 bytes of stack for its frame.             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layout of the struct s2n_extension_type_list and the number of the    *)
(* lists, which offsets.ml does not have (from gen_offsets.py with them      *)
(* added).                                                                   *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_extension_type_list_size",16;
  "s2n_extension_type_list__extension_types",0;
  "s2n_extension_type_list__extension_types_size",8;
  "s2n_extension_type_list__count",8;
  "s2n_extension_type_list__count_size",1;
  "S2N_EXTENSION_LIST_IDS_COUNT",10];;

let S2N_EXTENSION_TYPE_LIST_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!list_type out pc returnaddress stackpointer tga tlsb ea el ev.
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
      ==> ALL (nonoverlapping (out,8))
           [word pc,libs2n_size; word_sub stackpointer (word 16),16])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_extension_type_list_get) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = list_type /\ read X1 s = out /\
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
                else if S2N_EXTENSION_LIST_IDS_COUNT <= val list_type then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 out) s =
                  word(pc + data_extension_lists +
                       s2n_extension_type_list_size * val list_type)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if out = word 0 \/ S2N_EXTENSION_LIST_IDS_COUNT <= val list_type
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,8)]))`;;

let S2N_EXTENSION_TYPE_LIST_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_EXTENSION_TYPE_LIST_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
