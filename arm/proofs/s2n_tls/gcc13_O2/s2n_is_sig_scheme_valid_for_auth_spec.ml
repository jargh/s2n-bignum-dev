(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_is_sig_scheme_valid_for_auth(conn, scheme) in the image: whether the  *)
(* struct s2n_connection at conn has a certificate with which it can sign    *)
(* with the struct s2n_signature_scheme at scheme, and whether that agrees   *)
(* with the negotiated cipher suite. For a NULL conn, secure (the pointer at *)
(* s2n_connection__secure), scheme or cipher suite cs (the first field of    *)
(* the struct s2n_crypto_parameters at secure) the error S2N_ERR_NULL is     *)
(* reported and the result is -1. Otherwise the result is 0 just when        *)
(* s2n_sig_auth_error_gcc13_O2 below is 0, and it is -1 with that error code *)
(* in s2n_errno otherwise. With t the key type of the 32-bit signature       *)
(* algorithm alg of the scheme (s2n_sig_alg_pkey_type_gcc13_O2, from         *)
(* s2n_signature_algorithm_get_pkey_type, which reports                      *)
(* S2N_ERR_INVALID_SIGNATURE_ALGORITHM for other algorithms), the            *)
(* certificate is c t, the struct s2n_cert_chain_and_key that                *)
(* s2n_get_compatible_cert_chain_and_key gives for t (from the fields ex,    *)
(* wc, em t, wm t and dc t of the connection and of its configuration, as in *)
(* s2n_get_compatible_cert_chain_and_key_spec.ml); there must be one         *)
(* (S2N_ERR_NULL otherwise). For TLS 1.3 (the byte v at                      *)
(* s2n_connection__actual_protocol_version above 33) and an ECDSA (t 1) or   *)
(* ML-DSA (t 3) key, the private key pk t, the chain ch t and its first      *)
(* certificate hd t must not be NULL (S2N_ERR_NULL), and that certificate    *)
(* must have the key type t (the 32-bit hpt t) and its key the curve of the  *)
(* scheme (hnid t, the 32-bit info.public_key_nid, equal to the 32-bit       *)
(* libcrypto_nid cnid of the struct s2n_ecc_named_curve at the scheme's      *)
(* signature_curve) or, for ML-DSA, the parameters of the scheme (its 16-bit *)
(* libcrypto_nid lnid), S2N_ERR_SAFETY otherwise. A client (the 32-bit mode  *)
(* not 0) then accepts the scheme. A server also needs the key exchange kex  *)
(* of the suite (the pointer s2n_cipher_suite__key_exchange_alg; NULL gives  *)
(* S2N_ERR_NULL) to be ephemeral (bit 0 of its first byte eph) for an        *)
(* RSA-PSS key (S2N_ERR_SAFETY otherwise), and, unless the 32-bit            *)
(* authentication method auth of the suite is 2 (the TLS 1.3 suites, which   *)
(* leave the authentication to the signature algorithms), the method of the  *)
(* key type (s2n_get_auth_method_for_cert_type: ECDSA 1 for t 1, RSA 0 for 0 *)
(* and 2, S2N_ERR_CERT_TYPE_UNSUPPORTED for t 3) to be auth (S2N_ERR_SAFETY  *)
(* otherwise). The fields of NULL pointers are not read; the curve is read   *)
(* only for ECDSA in TLS 1.3. The function uses 80 bytes of stack for its    *)
(* frame and 16 more for its callees, which the structures it reads must not *)
(* overlap; it writes s2n-tls's thread-local variables on the error paths.   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_algorithm_get_pkey_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_compatible_cert_chain_and_key_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_get_auth_method_for_cert_type_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* The layouts of the structs s2n_signature_scheme, s2n_ecc_named_curve,     *)
(* s2n_cert_chain_and_key, s2n_cert_chain and s2n_cert, which offsets.ml     *)
(* does not have (from gen_offsets.py with the structures added).            *)
(* ------------------------------------------------------------------------- *)

install_layout [
  "s2n_signature_scheme_size",56;
  "s2n_signature_scheme__iana_value",0;
  "s2n_signature_scheme__iana_value_size",2;
  "s2n_signature_scheme__hash_alg",16;
  "s2n_signature_scheme__hash_alg_size",4;
  "s2n_signature_scheme__sig_alg",20;
  "s2n_signature_scheme__sig_alg_size",4;
  "s2n_signature_scheme__minimum_protocol_version",24;
  "s2n_signature_scheme__minimum_protocol_version_size",1;
  "s2n_signature_scheme__maximum_protocol_version",25;
  "s2n_signature_scheme__maximum_protocol_version_size",1;
  "s2n_signature_scheme__libcrypto_nid",26;
  "s2n_signature_scheme__libcrypto_nid_size",2;
  "s2n_signature_scheme__signature_curve",32;
  "s2n_signature_scheme__signature_curve_size",8;
  "s2n_ecc_named_curve_size",32;
  "s2n_ecc_named_curve__iana_id",0;
  "s2n_ecc_named_curve__iana_id_size",2;
  "s2n_ecc_named_curve__libcrypto_nid",4;
  "s2n_ecc_named_curve__libcrypto_nid_size",4;
  "s2n_cert_chain_and_key_size",88;
  "s2n_cert_chain_and_key__cert_chain",0;
  "s2n_cert_chain_and_key__cert_chain_size",8;
  "s2n_cert_chain_and_key__private_key",8;
  "s2n_cert_chain_and_key__private_key_size",8;
  "s2n_cert_chain_size",16;
  "s2n_cert_chain__head",8;
  "s2n_cert_chain__head_size",8;
  "s2n_cert_size",112;
  "s2n_cert__pkey_type",0;
  "s2n_cert__pkey_type_size",4;
  "s2n_cert__info__public_key_nid",64;
  "s2n_cert__info__public_key_nid_size",4];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__secure"; "s2n_connection__mode";
   "s2n_connection__actual_protocol_version";
   "s2n_cipher_suite__key_exchange_alg"; "s2n_cipher_suite__auth_method";
   "s2n_kex__is_ephemeral"; "S2N_ERR_INVALID_SIGNATURE_ALGORITHM";
   "S2N_ERR_CERT_TYPE_UNSUPPORTED"];;

(* ------------------------------------------------------------------------- *)
(* The error of the function for the fields of the connection and the        *)
(* scheme that it reads (0 if the scheme is valid), the cases in the order   *)
(* of the code. c t, pk t, ch t, hd t, hpt t and hnid t are the certificate  *)
(* for the key type t and its fields. s2n_sig_auth_mode_error_gcc13_O2 is    *)
(* the error of the checks after the key, by the mode, the key exchange and  *)
(* the authentication method, for the key type t.                            *)
(* ------------------------------------------------------------------------- *)

let s2n_sig_auth_mode_error_gcc13_O2 = new_definition
 `s2n_sig_auth_mode_error_gcc13_O2 (mode:int32) (auth:int32) (kex:int64)
     (eph:byte) (t:num) =
    if ~(mode = word 0) then 0
    else if kex = word 0 then S2N_ERR_NULL
    else if ~bit 0 eph /\ t = 2 then S2N_ERR_SAFETY
    else if auth = word 2 then 0
    else if t = 3 then S2N_ERR_CERT_TYPE_UNSUPPORTED
    else if auth = word(if t = 1 then 1 else 0) then 0
    else S2N_ERR_SAFETY`;;

let s2n_sig_auth_error_gcc13_O2 = new_definition
 `s2n_sig_auth_error_gcc13_O2 (v:byte) (mode:int32) (auth:int32)
     (kex:int64) (eph:byte) (alg:int32) (lnid:int16) (cnid:int32)
     (c:num->int64) (pk:num->int64) (ch:num->int64) (hd:num->int64)
     (hpt:num->int32) (hnid:num->int32) =
    let t = s2n_sig_alg_pkey_type_gcc13_O2 alg in
    if 4 <= t then S2N_ERR_INVALID_SIGNATURE_ALGORITHM
    else if c t = word 0 then S2N_ERR_NULL
    else if 33 < val v /\ (t = 1 \/ t = 3) /\
            (pk t = word 0 \/ ch t = word 0 \/ hd t = word 0)
    then S2N_ERR_NULL
    else if 33 < val v /\ (t = 1 \/ t = 3) /\
            ~(hpt t = word t /\
              hnid t = (if t = 1 then cnid else word_zx lnid))
    then S2N_ERR_SAFETY
    else s2n_sig_auth_mode_error_gcc13_O2 mode auth kex eph t`;;

let S2N_IS_SIG_SCHEME_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn scheme secure cs v mode auth kex eph alg lnid curve cnid ex wc em wm
   config dc pk ch hd hpt hnid pc returnaddress stackpointer tga tlsb ea el
   ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 96),96))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (word_sub stackpointer (word 96),96))
           [conn,s2n_connection_size; config,s2n_config_size] /\
          (~(secure = word 0)
           ==> nonoverlapping (secure,8)
                              (word_sub stackpointer (word 96),96) /\
               (~(cs = word 0)
                ==> nonoverlapping (cs,s2n_cipher_suite_size)
                     (word_sub stackpointer (word 96),96) /\
                    (~(kex = word 0)
                     ==> nonoverlapping (kex,1)
                          (word_sub stackpointer (word 96),96))))) /\
     (~(scheme = word 0)
      ==> ALL (nonoverlapping (word_sub stackpointer (word 96),96))
           [scheme,s2n_signature_scheme_size; word_add curve (word 4),4]) /\
     (!t. t < 4 /\
          ~(s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t) = word 0)
          ==> nonoverlapping
               (s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t),16)
               (word_sub stackpointer (word 96),96) /\
              (~(ch t = word 0)
               ==> nonoverlapping (word_add (ch t) (word 8),8)
                    (word_sub stackpointer (word 96),96) /\
                   (~(hd t = word 0)
                    ==> nonoverlapping (hd t,68)
                         (word_sub stackpointer (word 96),96))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_is_sig_scheme_valid_for_auth) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = scheme /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = secure /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    v /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes8(word_add conn (word
                    s2n_connection__handshake_params__exact_sni_match_exists)))
                         s = ex /\
                    read (memory :> bytes8(word_add conn (word
                      s2n_connection__handshake_params__wc_sni_match_exists)))
                         s = wc /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    (!t. t < 4
                         ==> read (memory :> bytes64(word_add conn (word
                         (s2n_connection__handshake_params__exact_sni_matches +
                          8 * t)))) s = em t /\
                             read (memory :> bytes64(word_add conn (word
                         (s2n_connection__handshake_params__wc_sni_matches +
                          8 * t)))) s = wm t /\
                             read (memory :> bytes64(word_add config (word
                               (s2n_config__default_certs_by_type + 8 * t))))
                                  s = dc t) /\
                    (~(secure = word 0)
                     ==> read (memory :> bytes64 secure) s = cs /\
                         (~(cs = word 0)
                          ==> read (memory :> bytes64(word_add cs
                                (word s2n_cipher_suite__key_exchange_alg))) s =
                              kex /\
                              read (memory :> bytes32(word_add cs
                                (word s2n_cipher_suite__auth_method))) s =
                              auth /\
                              (~(kex = word 0)
                               ==> read (memory :> bytes8 kex) s = eph)))) /\
               (~(scheme = word 0)
                ==> read (memory :> bytes32(word_add scheme
                           (word s2n_signature_scheme__sig_alg))) s = alg /\
                    read (memory :> bytes16(word_add scheme
                           (word s2n_signature_scheme__libcrypto_nid))) s =
                    lnid /\
                    read (memory :> bytes64(word_add scheme
                           (word s2n_signature_scheme__signature_curve))) s =
                    curve /\
                    read (memory :> bytes32(word_add curve
                           (word s2n_ecc_named_curve__libcrypto_nid))) s =
                    cnid) /\
               (!t. t < 4 /\
                    ~(s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t) =
                      word 0)
                    ==> read (memory :> bytes64
                               (s2n_compatible_cert_gcc13_O2 ex wc (em t)
                                 (wm t) (dc t))) s = ch t /\
                        read (memory :> bytes64(word_add
                               (s2n_compatible_cert_gcc13_O2 ex wc (em t)
                                 (wm t) (dc t))
                               (word s2n_cert_chain_and_key__private_key))) s =
                        pk t /\
                        (~(ch t = word 0)
                         ==> read (memory :> bytes64(word_add (ch t)
                                    (word s2n_cert_chain__head))) s = hd t /\
                             (~(hd t = word 0)
                              ==> read (memory :> bytes32 (hd t)) s = hpt t /\
                                  read (memory :> bytes32(word_add (hd t)
                                    (word s2n_cert__info__public_key_nid))) s =
                                  hnid t))) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ secure = word 0 \/ scheme = word 0 \/
                   cs = word 0
                then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_sig_auth_error_gcc13_O2 v mode auth kex eph alg
                         lnid cnid
                         (\t. s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t)
                                (dc t))
                         pk ch hd hpt hnid = 0
                then read X0 s = word 0
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(s2n_sig_auth_error_gcc13_O2 v mode auth kex eph alg
                        lnid cnid
                        (\t. s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t)
                               (dc t))
                        pk ch hd hpt hnid)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 96),96);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_IS_SIG_SCHEME_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_IS_SIG_SCHEME_VALID_FOR_AUTH_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
