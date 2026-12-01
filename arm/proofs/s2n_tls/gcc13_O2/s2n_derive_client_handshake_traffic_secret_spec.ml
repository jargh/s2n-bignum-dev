(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_derive_client_handshake_traffic_secret(conn, output) in the image:    *)
(* the secret client_handshake_traffic_secret of the TLS 1.3 key schedule    *)
(* (RFC 8446, 7.1), Derive-Secret(Secret, "c hs traffic", Messages) of the   *)
(* current extract secret, into the struct s2n_blob at out (output), and the *)
(* key of the client's Finished message from it (finished_key, RFC 8446,     *)
(* 4.4.4), for the struct s2n_connection at conn. It tests conn and out for  *)
(* NULL (S2N_ERR_NULL), calls s2n_derive_secret_with_context(conn, 2, label, *)
(* SERVER_HELLO, out) (the input secret type 2 is S2N_HANDSHAKE_SECRET) with *)
(* the label blob s2n_tls13_label_client_handshake_traffic_secret (read      *)
(* through its GOT slot) and, if that returns 0,                             *)
(* s2n_tls13_compute_finished_key(conn, out, finished) for the blob in its   *)
(* frame of the length hl of the digests of the PRF alg                      *)
(* (s2n_hmac_digest_size) at s2n_connection__handshake__client_finished; the *)
(* result is 0 if both return 0 and -1 otherwise.                            *)
(*                                                                           *)
(* So, with the statements of s2n_derive_secret_with_context_spec.ml and     *)
(* s2n_tls13_compute_finished_key_spec.ml: the error                         *)
(* S2N_ERR_SECRET_SCHEDULE_STATE if the extract secret is not that of type 2 *)
(* or the current message is not SERVER_HELLO, and otherwise, on success,    *)
(* the size of out is hl and its hl bytes are the secret, tls_derive_secret  *)
(* (s2n_hmac_hash_gcc13_O2 H alg) (s2n_hmac_block_gcc13_O2 alg) hl sb        *)
(* (tls_ascii "c hs traffic") ms for the hl bytes sb of the extract secret   *)
(* and the messages ms whose Transcript-Hash the handshake hashes cache, the *)
(* finished length of the connection is hl, and the first hl bytes of its    *)
(* client_finished are tls_hkdf_expand_label of the secret with the label    *)
(* tls_ascii "finished", an empty context and the length hl (the result is   *)
(* -1 if the finished length byte fl was neither 0 nor hl).                  *)
(*                                                                           *)
(* The statement assumes that conn and out are not NULL, the other           *)
(* assumptions of s2n_derive_secret_with_context (with the labels in the     *)
(* writable data of the library, s2n_tls13_label_gcc13_O2) and of            *)
(* s2n_tls13_compute_finished_key, the connection apart from the library,    *)
(* the thread-local block, AWS-LC's region and the fields of the crypto      *)
(* parameters and the cipher suite read, the field secure of the connection  *)
(* apart from out and its buffer (which may be in the connection), and the   *)
(* buffer of out apart from the Finished fields. The function uses 64 bytes  *)
(* of stack for its frame, and its callees 1712 + sk below it.               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_without_context_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_with_context_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_compute_finished_key_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_derive_client_handshake_traffic_secret";
   "s2n_derive_secret_with_context"; "s2n_hmac_digest_size_fn";
   "s2n_tls13_compute_finished_key";
   "got_s2n_tls13_label_client_handshake_traffic_secret";
   "data_s2n_tls13_label_client_handshake_traffic_secret";
   "data_s2n_tls13_label_client_handshake_traffic_secret_data";
   "got_s2n_tls13_label_finished"; "data_s2n_tls13_label_finished";
   "data_s2n_tls13_label_finished_data";
   "s2n_connection__handshake__client_finished";
   "s2n_connection__handshake__finished_len"; "SERVER_HELLO";
   "S2N_ERR_SECRET_SCHEDULE_STATE"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_DERIVE_CLIENT_HANDSHAKE_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn out sec cs alg est hs sb ms odata osize olen sm htype mn hs12 fips
   fl mds (H:num->byte list->byte list) HL m pc returnaddress stackpointer
   tga nwf fcf dif mdf duf szf fnf xff cpf mmf msf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     memmove_contract mmf ea el ev /\ memset_contract msf ea el ev /\
     (val alg = 4 \/ val alg = 5) /\
     HL(val alg) = EL (val alg) s2n_hash_digest_sizes_gcc13_O2 /\
     EL (val alg) s2n_hmac_digest_sizes_gcc13_O2 <= olen /\
     ~bit 0 fips /\ val htype < 256 /\ val mn < 32 /\
     ~(conn = word 0) /\ ~(out = word 0) /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4] /\
     ALL (nonoverlapping (word_add conn (word s2n_connection__secure),8))
         [out,12; odata,olen] /\
     ALL (nonoverlapping (sec,8))
         [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen] /\
     ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4))
         [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     nonoverlapping (word(pc + libs2n_data):int64,libs2n_data_size)
                    (word 0,1) /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1776)),sk + 1776))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
          conn,s2n_connection_size; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4;
          word_add hs (word s2n_handshake_hashes__transcript_hash_digest),48;
          out,12; odata,olen] /\
     ALL (nonoverlapping (word_add conn (word s2n_tls13_secret_extract),48))
         [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen; word 0,1] /\
     ALL (nonoverlapping
           (word_add hs (word s2n_handshake_hashes__transcript_hash_digest),
            48))
         [tlsb,libs2n_tls_size; ka,kl; out,12; word 0,1] /\
     ALL (nonoverlapping (out,12))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; odata,olen;
          word_add conn (word s2n_connection__handshake__client_finished),48;
          word_add conn (word s2n_connection__handshake__finished_len),1] /\
     ALL (nonoverlapping (odata,olen))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
          word_add conn (word s2n_connection__handshake__client_finished),48;
          word_add conn (word s2n_connection__handshake__finished_len),1]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_derive_client_handshake_traffic_secret) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = out /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__secrets__extract_secret_type))) s =
               est /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = alg /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__hashes))) s = hs /\
               read (memory :> bytelist(word_add conn
                      (word s2n_tls13_secret_extract),
                      EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s = sb /\
               read (memory :> bytelist(word_add hs
                      (word s2n_handshake_hashes__transcript_hash_digest),
                      EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
               tls_transcript_hash (s2n_hmac_hash_gcc13_O2 H (val alg)) ms /\
               s2n_tls13_label_gcc13_O2 pc
                 got_s2n_tls13_label_client_handshake_traffic_secret
                 data_s2n_tls13_label_client_handshake_traffic_secret
                 data_s2n_tls13_label_client_handshake_traffic_secret_data
                 "c hs traffic" s /\
               s2n_tls13_label_gcc13_O2 pc got_s2n_tls13_label_finished
                 data_s2n_tls13_label_finished
                 data_s2n_tls13_label_finished_data "finished" s /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__finished_len))) s =
               fl /\
               read (memory :> bytes64 out) s = odata /\
               read (memory :> bytes32(word_add out (word 8))) s = osize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__state_machine))) s =
               sm /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__handshake_type))) s =
               htype /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__message_number))) s =
               mn /\
               read (memory :> bytes(word(pc + data_tls13_handshakes),32768))
                    s =
               num_of_wordlist tls13_handshakes_gcc13_O2 /\
               read (memory :> bytes(word(pc + data_handshakes),32768)) s =
               hs12 /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     evp_md_ctx_frame mdr ko m (word 0) m') /\
               (if est = word 2 /\
                   s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                     (val mn) = SERVER_HELLO
                then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 8))) s =
                  word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                  read (memory :> bytelist
                         (odata,EL (val alg) s2n_hmac_digest_sizes_gcc13_O2))
                       s =
                  tls_derive_secret (s2n_hmac_hash_gcc13_O2 H (val alg))
                    (s2n_hmac_block_gcc13_O2 (val alg))
                    (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb
                    (tls_ascii "c hs traffic") ms /\
                  read (memory :> bytes8(word_add conn
                         (word s2n_connection__handshake__finished_len))) s =
                  word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                  read (memory :> bytelist
                         (word_add conn
                           (word s2n_connection__handshake__client_finished),
                          EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)) s =
                  tls_hkdf_expand_label (s2n_hmac_hash_gcc13_O2 H (val alg))
                    (s2n_hmac_block_gcc13_O2 (val alg))
                    (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2)
                    (tls_derive_secret (s2n_hmac_hash_gcc13_O2 H (val alg))
                      (s2n_hmac_block_gcc13_O2 (val alg))
                      (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb
                      (tls_ascii "c hs traffic") ms)
                    (tls_ascii "finished") []
                    (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) \/
                  read X0 s = word 0xffffffff
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SECRET_SCHEDULE_STATE))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1776)),
                                      sk + 1776);
                      memory :> bytes(word_add out (word 8),4);
                      memory :> bytes(odata,olen);
                      memory :> bytes(word_add conn
                        (word s2n_connection__handshake__client_finished),48);
                      memory :> bytes(word_add conn
                        (word s2n_connection__handshake__finished_len),1);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_DERIVE_CLIENT_HANDSHAKE_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_DERIVE_CLIENT_HANDSHAKE_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
