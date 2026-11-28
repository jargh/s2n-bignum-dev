(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_signature_algorithm_get_pkey_type(alg, out) in the image: the key     *)
(* type (S2N_PKEY_TYPE_RSA 0, ECDSA 1, RSA_PSS 2, MLDSA 3) of the            *)
(* certificates that can make signatures of the 32-bit signature algorithm   *)
(* alg, as s2n_sig_alg_pkey_type_gcc13_O2 below gives it: RSA (1) and        *)
(* RSA-PSS with an RSA key (224) need RSA keys, ECDSA (3) ECDSA keys,        *)
(* RSA-PSS with a PSS key (225) RSA-PSS keys and ML-DSA (226) ML-DSA keys;   *)
(* the value 4 stands for the other algorithms, which have no key type. For  *)
(* a NULL out the error S2N_ERR_NULL is reported and the result is -1.       *)
(* Otherwise the 32-bit value -1 (S2N_PKEY_TYPE_UNKNOWN) is stored at out    *)
(* first; then, for a known algorithm, its key type is stored there and the  *)
(* result is 0, and for another one the error                                *)
(* S2N_ERR_INVALID_SIGNATURE_ALGORITHM is reported and the result is -1      *)
(* (an error report sets s2n_errno and the debug information and calls       *)
(* s2n_calculate_stacktrace). It uses 16 bytes of stack for its frame and    *)
(* writes s2n-tls's thread-local variables only on the error paths.          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = ignore(layout "S2N_ERR_INVALID_SIGNATURE_ALGORITHM");;

(* The key type of a signature algorithm, 4 for an algorithm with none       *)

let s2n_sig_alg_pkey_type_gcc13_O2 = new_definition
 `s2n_sig_alg_pkey_type_gcc13_O2 (alg:int32) =
    if alg = word 1 \/ alg = word 224 then 0
    else if alg = word 3 then 1
    else if alg = word 225 then 2
    else if alg = word 226 then 3
    else 4`;;

let S2N_SIGNATURE_ALGORITHM_GET_PKEY_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!alg out pc returnaddress stackpointer tga tlsb ea el ev.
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
           [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
            word(pc + data_s_s2n_stack_traces_enabled),1;
            word_sub stackpointer (word 16),16; tlsb,libs2n_tls_size;
            ea,el])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_signature_algorithm_get_pkey_type) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = alg /\ read X1 s = out /\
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
                else if s2n_sig_alg_pkey_type_gcc13_O2 alg < 4 then
                  read X0 s = word 0 /\
                  read (memory :> bytes32 out) s =
                  word(s2n_sig_alg_pkey_type_gcc13_O2 alg)
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32 out) s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_SIGNATURE_ALGORITHM))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if out = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else if s2n_sig_alg_pkey_type_gcc13_O2 alg < 4
            then MAYCHANGE [memory :> bytes(out,4)]
            else MAYCHANGE [memory :> bytes(out,4);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SIGNATURE_ALGORITHM_GET_PKEY_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SIGNATURE_ALGORITHM_GET_PKEY_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
