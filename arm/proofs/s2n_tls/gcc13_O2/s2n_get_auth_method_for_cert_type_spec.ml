(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_get_auth_method_for_cert_type(t, method) in the image: the            *)
(* authentication method of a cipher suite (S2N_AUTHENTICATION_RSA 0 or      *)
(* S2N_AUTHENTICATION_ECDSA 1) that a certificate of the key type t (a       *)
(* 32-bit value, S2N_PKEY_TYPE_RSA 0, ECDSA 1, RSA_PSS 2, MLDSA 3) can       *)
(* serve. For t 0 or 2 the 32-bit value 0 is stored at method, for t 1 the   *)
(* value 1, and the result is 0; for any other t (MLDSA keys and unknown     *)
(* types) nothing is stored, the error S2N_ERR_CERT_TYPE_UNSUPPORTED is      *)
(* reported (s2n_errno is set, the debug information is set and              *)
(* s2n_calculate_stacktrace is called) and the result is -1. It uses 16      *)
(* bytes of stack for its frame (none for t 1) and writes s2n-tls's          *)
(* thread-local variables only on the error path.                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;

let () = ignore(layout "S2N_ERR_CERT_TYPE_UNSUPPORTED");;

let S2N_GET_AUTH_METHOD_FOR_CERT_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!t out pc returnaddress stackpointer tga tlsb ea el ev.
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
     ALL (nonoverlapping (out,4))
         [word pc,libs2n_size; word_sub stackpointer (word 16),16]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_get_auth_method_for_cert_type) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = t /\ read X1 s = out /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if t = word 0 \/ t = word 1 \/ t = word 2 then
                  read X0 s = word 0 /\
                  read (memory :> bytes32 out) s =
                  (if t = word 1 then word 1 else word 0)
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_CERT_TYPE_UNSUPPORTED))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)] ,,
           (if t = word 0 \/ t = word 1 \/ t = word 2
            then MAYCHANGE [memory :> bytes(out,4)]
            else MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_GET_AUTH_METHOD_FOR_CERT_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_GET_AUTH_METHOD_FOR_CERT_TYPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
