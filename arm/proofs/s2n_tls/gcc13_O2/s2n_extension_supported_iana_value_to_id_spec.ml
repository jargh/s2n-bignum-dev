(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_extension_supported_iana_value_to_id(iana, out) in the image: for a   *)
(* 16-bit extension type iana (in the low half of w0) and a pointer out, if  *)
(* out is not NULL, the internal id of the extension is stored in the byte   *)
(* at out: for iana < 60 it is the byte at index iana of the table           *)
(* data_s2n_extension_ianas_to_ids (60 bytes in the writable data of the     *)
(* library, given here as the function ids); for iana >= 60 it is the index  *)
(* of iana in the list of the IANA values of the 21 supported extensions     *)
(* (the table rodata_s2n_supported_extensions of the image, whose values are *)
(* s2n_supported_extensions_gcc13_O2 below), found by a linear search, or 21 *)
(* if iana is not in the list (the values are distinct, and the statement    *)
(* gives the index as one at which the list has iana). The result is 0,      *)
(* unless the id is 21 (the id of an unsupported extension), in which case   *)
(* the error S2N_ERR_UNRECOGNIZED_EXTENSION is reported and the result is    *)
(* -1. For a NULL out the error S2N_ERR_NULL is reported and the result is   *)
(* -1. It uses 16 bytes of stack for its frame.                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

(* The 16-bit words of the table rodata_s2n_supported_extensions (the proof  *)
(* checks them against the image)                                            *)

let s2n_supported_extensions_gcc13_O2 = new_definition
 `s2n_supported_extensions_gcc13_O2:int16 list =
    [word 0xff01; word 0xfe01; word 0x0000; word 0x0001; word 0x0005;
     word 0x000a; word 0x000b; word 0x000d; word 0x0010; word 0x0012;
     word 0x0023; word 0x002b; word 0x0033; word 0x002c; word 0x0039;
     word 0x002d; word 0x0029; word 0x002a; word 0x0017; word 0x3374;
     word 0x002f]`;;

let
S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
 =
 `!iana out ids pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          word(pc + data_s2n_extension_ianas_to_ids),60;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(out = word 0)
      ==> ALL (nonoverlapping (out,1))
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 16),16; tlsb,libs2n_tls_size; ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_extension_supported_iana_value_to_id) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read (W0 :> bottom_16) s = iana /\ read X1 s = out /\
               (!i. i < 60
                    ==> read (memory :> bytes8
                               (word(pc + data_s2n_extension_ianas_to_ids +
                                     i))) s =
                        ids i) /\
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
                else if val iana < 60 then
                  read (memory :> bytes8 out) s = ids(val iana) /\
                  (if ids(val iana) = word 21 then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_UNRECOGNIZED_EXTENSION
                   else read X0 s = word 0)
                else if MEM iana s2n_supported_extensions_gcc13_O2 then
                  val(read (memory :> bytes8 out) s) < 21 /\
                  EL (val(read (memory :> bytes8 out) s))
                     s2n_supported_extensions_gcc13_O2 = iana /\
                  read X0 s = word 0
                else
                  read (memory :> bytes8 out) s = word 21 /\
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_UNRECOGNIZED_EXTENSION))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE [memory :> bytes(out,1);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = assume_spec
S2N_EXTENSION_SUPPORTED_IANA_VALUE_TO_ID_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
;;
