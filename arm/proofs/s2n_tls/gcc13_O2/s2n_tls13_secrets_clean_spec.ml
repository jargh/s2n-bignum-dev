(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_secrets_clean(conn) in the image: the wiping of the secrets of  *)
(* the TLS 1.3 key schedule that are no longer needed once the handshake is  *)
(* over, for the struct s2n_connection at conn. It tests conn, the crypto    *)
(* parameters sec (at s2n_connection__secure) and their cipher suite cs for  *)
(* NULL (S2N_ERR_NULL). If the protocol version of the connection (the byte  *)
(* at s2n_connection__actual_protocol_version) is at most 33 (TLS 1.2) the   *)
(* result is 0 and nothing is written. Otherwise, with the length hl of the  *)
(* digests of the PRF alg of cs (s2n_hmac_digest_size, 0 if that fails), it  *)
(* zeroes the hl bytes of the extract secret, of the client's early secret   *)
(* and of the client's and the server's handshake secrets (s2n_blob_zero of  *)
(* a blob in its frame; -1 as soon as one fails), and sets the extract       *)
(* secret type of the connection to 0 (S2N_NONE_SECRET); the result is 0.    *)
(*                                                                           *)
(* The statement is for the PRFs of TLS 1.3, alg 4 or 5, and assumes that    *)
(* conn, sec and cs are not NULL and the memory read apart from the memory   *)
(* written. The function uses 80 bytes of stack for its frame, and its       *)
(* callees 32 below it.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_zero_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_without_context_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_secrets_clean"; "s2n_hmac_digest_size_fn"; "s2n_blob_zero";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__secrets__extract_secret_type";
   "s2n_tls13_secret_extract"; "s2n_tls13_secret_client_early";
   "s2n_tls13_secret_client_hs"; "s2n_tls13_secret_server_hs";
   "got_memset"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_SECRETS_CLEAN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn sec cs alg ver pc returnaddress stackpointer tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     (val alg = 4 \/ val alg = 5) /\
     ~(conn = word 0) /\ ~(sec = word 0) /\ ~(cs = word 0) /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; sec,8; word_add cs (word s2n_cipher_suite__prf_alg),4] /\
     ALL (nonoverlapping (word_sub stackpointer (word 112),112))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; word 0,1;
          conn,s2n_connection_size; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; word 0,1; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_secrets_clean) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = alg /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__actual_protocol_version))) s =
               ver /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               (33 < val ver
                ==> read (memory :> bytes32(word_add conn (word
                          s2n_connection__secrets__extract_secret_type))) s =
                    word 0 /\
                    read (memory :> bytes(word_add conn
                           (word s2n_tls13_secret_extract),
                           EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                    0 /\
                    read (memory :> bytes(word_add conn
                           (word s2n_tls13_secret_client_early),
                           EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                    0 /\
                    read (memory :> bytes(word_add conn
                           (word s2n_tls13_secret_client_hs),
                           EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                    0 /\
                    read (memory :> bytes(word_add conn
                           (word s2n_tls13_secret_server_hs),
                           EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                    0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 112),112);
                      memory :> bytes(word_add conn
                                 (word s2n_tls13_secret_extract),192);
                      memory :> bytes(word_add conn (word
                        s2n_connection__secrets__extract_secret_type),4);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_TLS13_SECRETS_CLEAN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_SECRETS_CLEAN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
