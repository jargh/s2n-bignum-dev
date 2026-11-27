(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_is_cipher_suite_valid_for_auth(conn, cs) in the image: whether the    *)
(* server of the struct s2n_connection at conn has a certificate for the     *)
(* authentication method of the struct s2n_cipher_suite at cs, the 32-bit   *)
(* value auth at s2n_cipher_suite__auth_method. For a NULL cs the error      *)
(* S2N_ERR_NULL is reported and the result is -1. The result is 0 for the    *)
(* method 2 (TLS 1.3 suites, whose authentication is not tied to the suite). *)
(* Otherwise the code tries the certificate types 0, 1 and 2 in this order   *)
(* (RSA, ECDSA and RSA-PSS keys, whose methods are 0, 1 and 0): for each    *)
(* type t whose method is auth it calls                                      *)
(* s2n_get_compatible_cert_chain_and_key(conn, t), and the result is 0 as    *)
(* soon as that is not NULL; if none is found, the error                     *)
(* S2N_ERR_CERT_TYPE_UNSUPPORTED is reported and the result is -1. So the    *)
(* result is 0 just when s2n_valid_for_auth_gcc13_O2 below holds of auth and *)
(* the certificates c0, c1 and c2 that s2n_compatible_cert_gcc13_O2 gives    *)
(* for the three types (from the fields of the connection and of its         *)
(* configuration in the precondition; those of a NULL cs are not read). It   *)
(* uses 48 bytes of stack for its frame, which the connection, the           *)
(* configuration and the suite must not overlap, and writes s2n-tls's       *)
(* thread-local variables only on the error paths.                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_compatible_cert_chain_and_key_spec.ml";;

let () = ignore(layout "s2n_cipher_suite__auth_method");;

(* Whether a certificate is available for the method auth, given the         *)
(* certificates for the types 0, 1 and 2 (NULL if there is none).            *)

let s2n_valid_for_auth_gcc13_O2 = new_definition
 `s2n_valid_for_auth_gcc13_O2 (auth:int32) (c0:int64) (c1:int64)
                              (c2:int64) <=>
    auth = word 2 \/
    auth = word 0 /\ (~(c0 = word 0) \/ ~(c2 = word 0)) \/
    auth = word 1 /\ ~(c1 = word 0)`;;

let S2N_IS_CIPHER_SUITE_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn cs auth ex wc em wm config dc pc returnaddress stackpointer
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 48),48))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el; conn,s2n_connection_size;
          config,s2n_config_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     (~(cs = word 0)
      ==> nonoverlapping (cs,s2n_cipher_suite_size)
                         (word_sub stackpointer (word 48),48))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_is_cipher_suite_valid_for_auth) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = cs /\
               (~(cs = word 0)
                ==> read (memory :> bytes32(word_add cs
                           (word s2n_cipher_suite__auth_method))) s = auth) /\
               read (memory :> bytes8(word_add conn (word
                 s2n_connection__handshake_params__exact_sni_match_exists)))
                    s = ex /\
               read (memory :> bytes8(word_add conn (word
                 s2n_connection__handshake_params__wc_sni_match_exists)))
                    s = wc /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
               (!t. t < 3
                    ==> read (memory :> bytes64(word_add conn (word
                          (s2n_connection__handshake_params__exact_sni_matches
                           + 8 * t)))) s = em t /\
                        read (memory :> bytes64(word_add conn (word
                          (s2n_connection__handshake_params__wc_sni_matches +
                           8 * t)))) s = wm t /\
                        read (memory :> bytes64(word_add config (word
                          (s2n_config__default_certs_by_type + 8 * t)))) s =
                        dc t) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if cs = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_valid_for_auth_gcc13_O2 auth
                         (s2n_compatible_cert_gcc13_O2 ex wc (em 0) (wm 0)
                           (dc 0))
                         (s2n_compatible_cert_gcc13_O2 ex wc (em 1) (wm 1)
                           (dc 1))
                         (s2n_compatible_cert_gcc13_O2 ex wc (em 2) (wm 2)
                           (dc 2))
                then read X0 s = word 0
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_CERT_TYPE_UNSUPPORTED))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),48)] ,,
           (if ~(cs = word 0) /\
               s2n_valid_for_auth_gcc13_O2 auth
                (s2n_compatible_cert_gcc13_O2 ex wc (em 0) (wm 0) (dc 0))
                (s2n_compatible_cert_gcc13_O2 ex wc (em 1) (wm 1) (dc 1))
                (s2n_compatible_cert_gcc13_O2 ex wc (em 2) (wm 2) (dc 2))
            then MAYCHANGE [memory :> bytes(word_sub stackpointer (word 48),
                                            48)]
            else MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_IS_CIPHER_SUITE_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_IS_CIPHER_SUITE_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
