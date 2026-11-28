(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_signature_algorithms_get_legacy_default(conn, mode, out) in the       *)
(* image: the signature scheme that the struct s2n_connection at conn uses   *)
(* before TLS 1.2, which has no negotiation of signature algorithms: the     *)
(* scheme ecdsa_sha1 (the structure s2n_ecdsa_sha1) for ECDSA                *)
(* authentication and rsa_pkcs1_md5_sha1 (s2n_rsa_pkcs1_md5_sha1) otherwise. *)
(* For the 32-bit mode 1 (S2N_CLIENT) the authentication is the method of    *)
(* the client's certificate type ptype (the 32-bit field                     *)
(* handshake_params.client_cert_pkey_type), as                               *)
(* s2n_get_auth_method_for_cert_type gives it (ECDSA for the type 1, RSA for *)
(* 0 and 2, and an error S2N_ERR_CERT_TYPE_UNSUPPORTED for other types); for *)
(* any other mode it is the 32-bit field auth_method of the cipher suite cs  *)
(* (the first field of the struct s2n_crypto_parameters at secure, the       *)
(* pointer at s2n_connection__secure), ECDSA for 1 (S2N_AUTHENTICATION_      *)
(* ECDSA). The address of the scheme is read from its GOT slot (filled by    *)
(* the loader) and stored at out, and the result is 0. For a NULL conn, and  *)
(* in a mode other than 1 for a NULL secure or cs, the error S2N_ERR_NULL is *)
(* reported and the result is -1. It uses 48 bytes of stack for its frame    *)
(* and 16 more for its callee, which the connection, the parameters and the  *)
(* suite must not overlap, and writes s2n-tls's thread-local variables only  *)
(* on the error paths.                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_auth_method_for_cert_type_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["got_s2n_rsa_pkcs1_md5_sha1"; "data_s2n_rsa_pkcs1_md5_sha1";
   "got_s2n_ecdsa_sha1"; "data_s2n_ecdsa_sha1"; "s2n_connection__secure";
   "s2n_connection__handshake_params__client_cert_pkey_type";
   "s2n_cipher_suite__auth_method"];;

let S2N_SIGNATURE_ALGORITHMS_GET_LEGACY_DEFAULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn mode out secure cs auth ptype pc returnaddress stackpointer
   tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 64),64))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (out,8))
         [word pc,libs2n_size; word_sub stackpointer (word 64),64] /\
     (~(conn = word 0)
      ==> nonoverlapping (conn,s2n_connection_size)
                         (word_sub stackpointer (word 64),64) /\
          (~(secure = word 0)
           ==> nonoverlapping (secure,8)
                              (word_sub stackpointer (word 64),64) /\
               (~(cs = word 0)
                ==> nonoverlapping (cs,s2n_cipher_suite_size)
                                   (word_sub stackpointer (word 64),64))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_signature_algorithms_get_legacy_default) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = mode /\ read X2 s = out /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = secure /\
                    read (memory :> bytes32(word_add conn (word
                     s2n_connection__handshake_params__client_cert_pkey_type)))
                      s = ptype /\
                    (~(secure = word 0)
                     ==> read (memory :> bytes64 secure) s = cs /\
                         (~(cs = word 0)
                          ==> read (memory :> bytes32(word_add cs
                                 (word s2n_cipher_suite__auth_method))) s =
                              auth))) /\
               read (memory :> bytes64(word(pc + got_s2n_rsa_pkcs1_md5_sha1)))
                    s = word(pc + data_s2n_rsa_pkcs1_md5_sha1) /\
               read (memory :> bytes64(word(pc + got_s2n_ecdsa_sha1))) s =
               word(pc + data_s2n_ecdsa_sha1) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if mode = word 1 then
                  (if ptype = word 0 \/ ptype = word 1 \/ ptype = word 2 then
                     read X0 s = word 0 /\
                     read (memory :> bytes64 out) s =
                     (if ptype = word 1 then word(pc + data_s2n_ecdsa_sha1)
                      else word(pc + data_s2n_rsa_pkcs1_md5_sha1))
                   else
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_CERT_TYPE_UNSUPPORTED)
                else if secure = word 0 \/ cs = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else
                  read X0 s = word 0 /\
                  read (memory :> bytes64 out) s =
                  (if auth = word 1 then word(pc + data_s2n_ecdsa_sha1)
                   else word(pc + data_s2n_rsa_pkcs1_md5_sha1))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 64),64)] ,,
           (if ~(conn = word 0) /\
               (if mode = word 1
                then ptype = word 0 \/ ptype = word 1 \/ ptype = word 2
                else ~(secure = word 0) /\ ~(cs = word 0))
            then MAYCHANGE [memory :> bytes(out,8)]
            else MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_SIGNATURE_ALGORITHMS_GET_LEGACY_DEFAULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
 S2N_SIGNATURE_ALGORITHMS_GET_LEGACY_DEFAULT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
