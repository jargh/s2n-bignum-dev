(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_x509_validator_set_max_chain_depth(validator, max_depth) in the       *)
(* image: for a NULL validator the error S2N_ERR_NULL is reported and the    *)
(* result is -1; otherwise, for a 16-bit max_depth of 0 the error            *)
(* S2N_ERR_INVALID_ARGUMENT is reported and the result is -1, and otherwise  *)
(* max_chain_depth of the struct s2n_x509_validator at validator (see        *)
(* s2n_x509_validator_init_spec.ml) becomes max_depth and the result is 0.   *)
(* The function uses 16 bytes of stack for its frame; it writes the          *)
(* thread-local block only on its error paths.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_init_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_x509_validator_set_max_chain_depth";
   "s2n_x509_validator__max_chain_depth"; "libs2n_data"; "libs2n_data_size";
   "S2N_ERR_NULL"; "S2N_ERR_INVALID_ARGUMENT"];;

let S2N_X509_VALIDATOR_SET_MAX_CHAIN_DEPTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!validator depth pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(validator = word 0)
      ==> ALL (nonoverlapping
                (word_add validator (word s2n_x509_validator__max_chain_depth),
                 2))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 16),16; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_x509_validator_set_max_chain_depth) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = validator /\
               read (W1 :> bottom_16) s = depth /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if validator = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if depth = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_ARGUMENT
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes16(word_add validator
                         (word s2n_x509_validator__max_chain_depth))) s =
                  depth))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if validator = word 0 \/ depth = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 16),
                                            16)]
            else MAYCHANGE [memory :> bytes(word_add validator
                              (word s2n_x509_validator__max_chain_depth),2);
                            memory :> bytes(word_sub stackpointer (word 16),
                                            16)]))`;;

let S2N_X509_VALIDATOR_SET_MAX_CHAIN_DEPTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_X509_VALIDATOR_SET_MAX_CHAIN_DEPTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
