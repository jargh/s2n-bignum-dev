(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_conn_update_required_handshake_hashes(conn) in the image sets the     *)
(* array of required hash algorithms of the handshake of the struct          *)
(* s2n_connection at conn: the bytes at                                      *)
(* s2n_connection__handshake__required_hash_algs + a for the                 *)
(* s2n_hash_algorithm values a from 0 to 8, which                            *)
(* s2n_handshake_is_hash_required reads (see                                 *)
(* s2n_conn_update_handshake_hashes_spec.ml). If conn or the parameters sec  *)
(* (the pointer at s2n_connection__secure) is NULL the error S2N_ERR_NULL is *)
(* reported and the result is -1. Otherwise the nine bytes become 0, and     *)
(* with ver the byte at s2n_connection__actual_protocol_version:             *)
(*                                                                           *)
(*  - if ver is at most 33 (TLS 1.2): if the type of client authentication   *)
(*    of the connection (s2n_connection_get_client_auth_type, which reports  *)
(*    S2N_ERR_NULL if the configuration cfg is NULL) is not 0                *)
(*    (S2N_CERT_AUTH_NONE) and the type of the current handshake message     *)
(*    (s2n_conn_get_current_message_type) is at most 9, every byte becomes   *)
(*    1; otherwise, if ver is at most 29 the error S2N_ERR_SAFETY is         *)
(*    reported, for ver from 30 to 32 (SSLv3 to TLS 1.1) the bytes of MD5    *)
(*    (1) and SHA1 (2) become 1, and for ver 33 the byte of the hash         *)
(*    algorithm of the PRF becomes 1;                                        *)
(*  - if ver is 34 (TLS 1.3) the byte of the hash algorithm of the PRF       *)
(*    becomes 1, and above 34 the error S2N_ERR_SAFETY is reported.          *)
(*                                                                           *)
(* The hash algorithm of the PRF is that of the 32-bit HMAC algorithm prf at *)
(* s2n_cipher_suite__prf_alg of the cipher suite cs (the pointer at          *)
(* s2n_crypto_parameters__cipher_suite of sec, which the code does not test  *)
(* for NULL), from s2n_hmac_hash_alg (s2n_hmac_hash_alg_spec.ml), which      *)
(* reports S2N_ERR_HMAC_INVALID_ALGORITHM for a prf above 8. The result is   *)
(* 0 if no error is reported, and -1 otherwise, the bytes being 0 then.      *)
(*                                                                           *)
(* The message type is that of s2n_conn_get_current_message_type_spec.ml,    *)
(* with its tables, and the type of client authentication that of            *)
(* s2n_connection_get_client_auth_type_spec.ml; the statement assumes the    *)
(* bounds and the separations of the structures that those specs need, and   *)
(* that the structures read are apart from the bytes written. The function   *)
(* uses 64 bytes of stack for its frame, and its callees 16 below it.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/tls13_tables.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_hash_alg_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_get_current_message_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_client_auth_type_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_conn_update_required_handshake_hashes"; "s2n_hmac_hash_alg";
   "s2n_conn_get_current_message_type";
   "s2n_connection_get_client_auth_type"; "data_tls13_handshakes";
   "data_handshakes"; "s2n_connection_size"; "s2n_config_size";
   "s2n_connection__secure"; "s2n_connection__actual_protocol_version";
   "s2n_connection__handshake__required_hash_algs";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__config";
   "s2n_connection__client_cert_auth_type_overridden";
   "s2n_connection__client_cert_auth_type"; "s2n_connection__mode";
   "s2n_config__client_cert_auth_type_overridden";
   "s2n_config__client_cert_auth_type";
   "s2n_crypto_parameters__cipher_suite"; "s2n_cipher_suite__prf_alg";
   "S2N_ERR_NULL"; "S2N_ERR_SAFETY"; "S2N_ERR_HMAC_INVALID_ALGORITHM"];;

let S2N_CONN_UPDATE_REQUIRED_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sec ver cs prf sm htype mn hs12 cfg cov ctype mode fov ftype pc
   returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ALL (nonoverlapping (word_sub stackpointer (word 80),80))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 80),80; tlsb,libs2n_tls_size;
            ea,el] /\
          (~(sec = word 0)
           ==> (val ver <= 33
                ==> val htype < 256 /\ val mn < 32 /\
                    (~(cfg = word 0)
                     ==> ALL (nonoverlapping (cfg,s2n_config_size))
                          [word_sub stackpointer (word 80),80;
                           conn,s2n_connection_size])) /\
               (32 < val ver /\ val ver <= 34
                ==> ALL (nonoverlapping
                          (word_add sec
                            (word s2n_crypto_parameters__cipher_suite),8))
                     [word_sub stackpointer (word 80),80;
                      conn,s2n_connection_size] /\
                    ALL (nonoverlapping
                          (word_add cs (word s2n_cipher_suite__prf_alg),4))
                     [word_sub stackpointer (word 80),80;
                      conn,s2n_connection_size])))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_conn_update_required_handshake_hashes) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = sec /\
                    (~(sec = word 0)
                     ==> read (memory :> bytes8(word_add conn
                          (word s2n_connection__actual_protocol_version))) s =
                         ver /\
                         (val ver <= 33
                          ==> read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__state_machine)))
                                s = sm /\
                              read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                                s = htype /\
                              read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__message_number)))
                                s = mn /\
                              read (memory :> bytes64(word_add conn
                                     (word s2n_connection__config))) s = cfg /\
                              read (memory :> bytes8(word_add conn
                     (word s2n_connection__client_cert_auth_type_overridden)))
                                s = cov /\
                              read (memory :> bytes32(word_add conn
                                (word s2n_connection__client_cert_auth_type)))
                                s = ctype /\
                              read (memory :> bytes32(word_add conn
                                     (word s2n_connection__mode))) s = mode /\
                              (~(cfg = word 0)
                               ==> read (memory :> bytes8(word_add cfg
                          (word s2n_config__client_cert_auth_type_overridden)))
                                     s = fov /\
                                   read (memory :> bytes32(word_add cfg
                                    (word s2n_config__client_cert_auth_type)))
                                     s = ftype)) /\
                         (32 < val ver /\ val ver <= 34
                          ==> read (memory :> bytes64(word_add sec
                                (word s2n_crypto_parameters__cipher_suite)))
                                s = cs /\
                              read (memory :> bytes32(word_add cs
                                     (word s2n_cipher_suite__prf_alg))) s =
                              prf))) /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ sec = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if val ver <= 33 /\ cfg = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  ALL (\a. read (memory :> bytes8(word_add conn
                      (word(s2n_connection__handshake__required_hash_algs +
                            a)))) s = word 0)
                      [0; 1; 2; 3; 4; 5; 6; 7; 8]
                else if val ver <= 33 /\
                        ~(s2n_client_auth_type_gcc13_O2 cov ctype fov ftype
                            mode = word 0) /\
                        val(word(s2n_conn_message_type_gcc13_O2 sm hs12
                                   (val htype) (val mn)):int32) <= 9 then
                  read X0 s = word 0 /\
                  ALL (\a. read (memory :> bytes8(word_add conn
                      (word(s2n_connection__handshake__required_hash_algs +
                            a)))) s = word 1)
                      [0; 1; 2; 3; 4; 5; 6; 7; 8]
                else if val ver <= 29 \/ 34 < val ver then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SAFETY /\
                  ALL (\a. read (memory :> bytes8(word_add conn
                      (word(s2n_connection__handshake__required_hash_algs +
                            a)))) s = word 0)
                      [0; 1; 2; 3; 4; 5; 6; 7; 8]
                else if val ver <= 32 then
                  read X0 s = word 0 /\
                  ALL (\a. read (memory :> bytes8(word_add conn
                      (word(s2n_connection__handshake__required_hash_algs +
                            a)))) s =
                      (if a = 1 \/ a = 2 then word 1 else word 0))
                      [0; 1; 2; 3; 4; 5; 6; 7; 8]
                else if 8 < val prf then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HMAC_INVALID_ALGORITHM /\
                  ALL (\a. read (memory :> bytes8(word_add conn
                      (word(s2n_connection__handshake__required_hash_algs +
                            a)))) s = word 0)
                      [0; 1; 2; 3; 4; 5; 6; 7; 8]
                else
                  read X0 s = word 0 /\
                  ALL (\a. read (memory :> bytes8(word_add conn
                      (word(s2n_connection__handshake__required_hash_algs +
                            a)))) s =
                      (if a = EL (val prf) s2n_hmac_hash_algs_gcc13_O2
                       then word 1 else word 0))
                      [0; 1; 2; 3; 4; 5; 6; 7; 8]))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 80),80)] ,,
           (if conn = word 0 \/ sec = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_add conn
                     (word s2n_connection__handshake__required_hash_algs),9);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CONN_UPDATE_REQUIRED_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CONN_UPDATE_REQUIRED_HANDSHAKE_HASHES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
