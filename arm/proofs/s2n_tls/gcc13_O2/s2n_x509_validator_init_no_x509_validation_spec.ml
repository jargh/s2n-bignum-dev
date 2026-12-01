(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_x509_validator_init_no_x509_validation(validator) in the image: for   *)
(* a NULL validator the error S2N_ERR_NULL is reported and the result is -1. *)
(* Otherwise, for the struct s2n_x509_validator at validator (see            *)
(* s2n_x509_validator_init_spec.ml), the trust store and the store context   *)
(* become NULL, skip_cert_validation 1, check_stapled_ocsp 0 and             *)
(* max_chain_depth 7, the certificate chain from the wire becomes a new      *)
(* empty stack r from OPENSSL_sk_new_null (called through the PLT, with the  *)
(* contract of s2n_x509_validator_init_spec.ml as a hypothesis; r may be     *)
(* NULL, which the code does not test), the state 1, the CRL lookup list     *)
(* NULL, the validation info 0 and cert_validation_cb_invoked 0, and the     *)
(* result is 0. The padding bytes of the struct (at 20, 36 and 53) keep      *)
(* their values, given by the ghost vt of the 36 bytes from offset 20; the   *)
(* X.509 objects of AWS-LC's region (ka,kl) other than r keep their values,  *)
(* and r is new. The function uses 32 bytes of stack for its frame, and      *)
(* OPENSSL_sk_new_null the sk bytes below it.                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_init_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_x509_validator_init_no_x509_validation"; "got_OPENSSL_sk_new_null";
   "s2n_x509_validator_size"; "s2n_x509_validator__state"; "libs2n_data";
   "libs2n_data_size"; "S2N_ERR_NULL"];;

let S2N_X509_VALIDATOR_INIT_NO_X509_VALIDATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!validator vt m pc returnaddress stackpointer snf sk ka kl
   (xv:num->int64->x509_obj option) (xo:num->K) tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     openssl_sk_new_null_contract snf ea el ev sk ka kl xv xo /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 32)),sk + 32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(validator = word 0)
      ==> ALL (nonoverlapping (validator,s2n_x509_validator_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word(sk + 32)),sk + 32;
            tlsb,libs2n_tls_size; ea,el; ka,kl])
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_x509_validator_init_no_x509_validation) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = validator /\
               (~(validator = word 0)
                ==> read (memory :> bytes(word_add validator (word 20),36))
                         s = vt) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_new_null))) s =
               snf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if validator = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64(word_add validator
                         (word s2n_x509_validator__trust_store))) s =
                  word 0 /\
                  read (memory :> bytes64(word_add validator
                         (word s2n_x509_validator__store_ctx))) s = word 0 /\
                  read (memory :> bytes8(word_add validator
                         (word s2n_x509_validator__skip_cert_validation))) s =
                  word 1 /\
                  read (memory :> bytes8(word_add validator
                         (word s2n_x509_validator__check_stapled_ocsp))) s =
                  word 0 /\
                  read (memory :> bytes16(word_add validator
                         (word s2n_x509_validator__max_chain_depth))) s =
                  word 7 /\
                  read (memory :> bytes32(word_add validator
                         (word s2n_x509_validator__state))) s = word 1 /\
                  read (memory :> bytes64(word_add validator
                         (word s2n_x509_validator__crl_lookup_list))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add validator
                         (word s2n_x509_validator__cert_validation_info))) s =
                  word 0 /\
                  read (memory :> bytes8(word_add validator
                    (word s2n_x509_validator__cert_validation_cb_invoked))) s =
                  word 0 /\
                  read (memory :> bytes32(word_add validator (word 20))) s =
                  word(vt MOD 2 EXP 32) /\
                  read (memory :> bytes32(word_add validator (word 36))) s =
                  word(vt DIV 2 EXP 128 MOD 2 EXP 32) /\
                  read (memory :> bytes(word_add validator (word 53),3)) s =
                  vt DIV 2 EXP 264 /\
                  ?r m'. read (memory :> bytes64(word_add validator
                          (word s2n_x509_validator__cert_chain_from_wire))) s =
                         r /\
                         read (memory :> bytes(ka,kl)) s = m' /\
                         x509_frame xv xo m [r] m' /\
                         (~(r = word 0)
                          ==> xv m r = NONE /\
                              xv m' r = SOME(X509_cert_stack 0))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if validator = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer (word 32),
                                            32)]
            else MAYCHANGE [memory :> bytes(validator,s2n_x509_validator_size);
                            memory :> bytes(word_sub stackpointer
                                             (word(sk + 32)),sk + 32);
                            memory :> bytes(ka,kl)]))`;;

let S2N_X509_VALIDATOR_INIT_NO_X509_VALIDATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_X509_VALIDATOR_INIT_NO_X509_VALIDATION_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
