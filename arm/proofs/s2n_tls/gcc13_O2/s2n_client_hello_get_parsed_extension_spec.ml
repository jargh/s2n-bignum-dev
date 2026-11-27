(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_hello_get_parsed_extension(extension_type, list, out) in the   *)
(* image looks up an extension in the table of the parsed extensions of a    *)
(* ClientHello. The type t is a 32-bit value in w0 (an IANA value), the     *)
(* table at list is the struct s2n_parsed_extensions_list of                 *)
(* s2n_extension_list_parse_spec.ml (21 entries of 32 bytes, the entry of    *)
(* the internal id k at 32 k, with the data pointer of its blob at 0 and its *)
(* 16-bit type at 24; edata k and etype k below), and out is a pointer to a  *)
(* pointer. If list or out is NULL, the error S2N_ERR_NULL is reported and   *)
(* the result is -1. Otherwise the internal id of the low 16 bits of t is    *)
(* computed by s2n_extension_supported_iana_value_to_id                      *)
(* (s2n_extension_id_gcc13_O2), which reports S2N_ERR_UNRECOGNIZED_EXTENSION *)
(* for a type that s2n-tls does not support; then, if the data pointer of   *)
(* the entry of the id is NULL (the extension was not received), the error   *)
(* S2N_ERR_EXTENSION_NOT_RECEIVED is reported, and if the type of the entry  *)
(* is not t, the error S2N_ERR_INVALID_PARSED_EXTENSIONS; in these cases the *)
(* result is -1. Otherwise the pointer at out becomes the address of the     *)
(* entry and the result is 0. It uses 64 bytes of stack for its frame and 16 *)
(* more for its callee (the id is a byte in the frame). The statement        *)
(* assumes the table data_s2n_extension_ianas_to_ids of the ids as           *)
(* s2n_extension_type_init makes it.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/\
       s2n_extension_supported_iana_value_to_id_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_parse_spec.ml";;

let () = ignore(layout "s2n_client_hello_get_parsed_extension");;
let () = ignore(layout "S2N_ERR_EXTENSION_NOT_RECEIVED");;
let () = ignore(layout "S2N_ERR_INVALID_PARSED_EXTENSIONS");;

let
S2N_CLIENT_HELLO_GET_PARSED_EXTENSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!t list out edata etype pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(list = word 0) /\ ~(out = word 0)
      ==> ALL (nonoverlapping (list,704))
           [word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size] /\
          ALL (nonoverlapping (out,8))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_client_hello_get_parsed_extension) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = t /\ read X1 s = list /\ read X2 s = out /\
               (!k. k < 21
                    ==> read (memory :> bytes64(word_add list (word(32 * k))))
                             s = edata k /\
                        read (memory :> bytes16
                               (word_add list (word(32 * k + 24)))) s =
                        etype k) /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        word(s2n_extension_id_gcc13_O2(word i))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if list = word 0 \/ out = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ~MEM (word_zx t) s2n_supported_extensions_gcc13_O2
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNRECOGNIZED_EXTENSION
                else if edata(s2n_extension_id_gcc13_O2(word_zx t)) = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_EXTENSION_NOT_RECEIVED
                else if ~(val(etype(s2n_extension_id_gcc13_O2(word_zx t))) =
                          val t)
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_PARSED_EXTENSIONS
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 out) s =
                  word_add list
                   (word(32 * s2n_extension_id_gcc13_O2(word_zx t)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),80)] ,,
           (if list = word 0 \/ out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,8);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CLIENT_HELLO_GET_PARSED_EXTENSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = assume_spec
S2N_CLIENT_HELLO_GET_PARSED_EXTENSION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
