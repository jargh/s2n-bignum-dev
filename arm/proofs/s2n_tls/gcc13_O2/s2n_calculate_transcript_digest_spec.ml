(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_calculate_transcript_digest(conn) in the image computes the           *)
(* Transcript-Hash of the handshake so far (RFC 8446, 4.4.1) into the        *)
(* transcript_hash_digest of the handshake hashes hs (the pointer at         *)
(* s2n_connection__handshake__hashes) of the struct s2n_connection at conn,  *)
(* with the hash function of the PRF of the connection's cipher suite: the   *)
(* 32-bit HMAC algorithm prf at s2n_cipher_suite__prf_alg of the cipher      *)
(* suite cs (the pointer at s2n_crypto_parameters__cipher_suite of the       *)
(* parameters sec at s2n_connection__secure, neither of which the code tests *)
(* for NULL). If conn or hs is NULL the error S2N_ERR_NULL is reported, and  *)
(* if prf is above 8 the error S2N_ERR_HMAC_INVALID_ALGORITHM (from          *)
(* s2n_hmac_hash_alg); the result is then -1. Otherwise the hash algorithm h *)
(* of prf (s2n_hmac_hash_alg_spec.ml) and its digest length d                *)
(* (s2n_hash_digest_size_spec.ml) give the blob of the d bytes of            *)
(* transcript_hash_digest (s2n_blob_init); the state of h is copied into the *)
(* workspace (s2n_handshake_copy_hash_state, which reports                   *)
(* S2N_ERR_HASH_INVALID_ALGORITHM for h = 0, the PRF S2N_HMAC_NONE), and the *)
(* digest of the workspace is written into the blob (s2n_hash_digest). If    *)
(* AWS-LC's copy or digest fails (S2N_ERR_HASH_COPY_FAILED or                *)
(* S2N_ERR_HASH_DIGEST_FAILED, the latter also if the length HL h of the     *)
(* digests is above d) the result is -1, and the workspace's context is      *)
(* still a context, with the other contexts keeping their relations; on the  *)
(* error paths before the copy AWS-LC's region does not change.              *)
(*                                                                           *)
(* With the handshake hashes as in s2n_handshake_hashes_new_spec.ml, where   *)
(* the state of h has absorbed tls_transcript (H h) ms for a list ms of      *)
(* handshake messages (each with its header; common/tls13_hkdf.ml), the      *)
(* result is otherwise 0 and the first HL h bytes of transcript_hash_digest  *)
(* are tls_transcript_hash (H h) ms, the Transcript-Hash of the messages     *)
(* (whose definition replaces the first ClientHello by its message_hash when *)
(* the second message is a HelloRetryRequest; in the code that replacement   *)
(* is done in the hash state itself, by                                      *)
(* s2n_server_hello_retry_recreate_transcript). The hash states of the       *)
(* algorithms 1 to 7 are unchanged, and the workspace is consistent with (h, *)
(* no bytes, not ready), with only its context changed in AWS-LC. Any byte   *)
(* list bs is tls_transcript (H h) [bs], so the statement covers any bytes   *)
(* the state has absorbed.                                                   *)
(*                                                                           *)
(* The statement assumes that the PRF is not S2N_HMAC_SHA512 (6): its digest *)
(* of 64 bytes would not fit the 48 bytes of transcript_hash_digest (the     *)
(* cipher suites of TLS 1.3, RFC 8446, B.4, have SHA-256 and SHA-384). It    *)
(* has the relocated slots of the copy and digest functions in the table     *)
(* data_s2n_evp_hash and the contracts of the AWS-LC functions as            *)
(* preconditions. The function uses 64 bytes of stack for its frame and,     *)
(* below it, 16 bytes for its first three callees and sk + 96 for the last   *)
(* two.                                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_hash_alg_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_copy_hash_state_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_calculate_transcript_digest"; "s2n_hmac_hash_alg";
   "s2n_hash_digest_size_fn"; "s2n_blob_init";
   "s2n_handshake_copy_hash_state"; "s2n_hash_digest";
   "s2n_connection__handshake__hashes"; "s2n_connection__secure";
   "s2n_crypto_parameters__cipher_suite"; "s2n_cipher_suite__prf_alg";
   "s2n_handshake_hashes__transcript_hash_digest";
   "s2n_handshake_hashes__hash_workspace"; "data_s2n_evp_hash";
   "s2n_hash__copy"; "s2n_hash__digest"; "got_EVP_MD_CTX_copy_ex";
   "got_EVP_MD_CTX_md"; "got_EVP_MD_CTX_size"; "got_EVP_DigestFinal_ex";
   "got_EVP_DigestFinalXOF"; "S2N_ERR_NULL";
   "S2N_ERR_HMAC_INVALID_ALGORITHM"; "S2N_ERR_HASH_INVALID_ALGORITHM";
   "S2N_ERR_HASH_COPY_FAILED"; "S2N_ERR_HASH_DIGEST_FAILED"];;

let S2N_CALCULATE_TRANSCRIPT_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn hs sec cs prf h ms ctx bss wa wr mds (H:num->byte list->byte list)
   HL m pc returnaddress stackpointer tga cpf mdf szf fnf xff sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 160)),sk + 160))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     (~(conn = word 0)
      ==> nonoverlapping (word_sub stackpointer (word(sk + 160)),sk + 160)
           (word_add conn (word s2n_connection__handshake__hashes),8) /\
          ALL (nonoverlapping
                (word_add conn (word s2n_connection__handshake__hashes),8))
           [word pc,libs2n_size; tlsb,libs2n_tls_size; ka,kl] /\
          (~(hs = word 0)
           ==> ALL (nonoverlapping
                     (word_sub stackpointer (word(sk + 160)),sk + 160))
                [word_add conn (word s2n_connection__secure),8; sec,8;
                 word_add cs (word s2n_cipher_suite__prf_alg),4;
                 hs,s2n_handshake_hashes_size] /\
               ALL (nonoverlapping (hs,s2n_handshake_hashes_size))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 tlsb,libs2n_tls_size; ea,el; ka,kl;
                 word_add conn (word s2n_connection__handshake__hashes),8] /\
               val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
               ~(val prf = 6) /\
               (val prf <= 8
                ==> EL (val prf) s2n_hmac_hash_algs_gcc13_O2 = h) /\
               bss h = tls_transcript (H h) ms))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_calculate_transcript_digest) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__handshake__hashes))) s =
                    hs /\
                    (~(hs = word 0)
                     ==> read (memory :> bytes64(word_add conn
                                (word s2n_connection__secure))) s = sec /\
                         read (memory :> bytes64(word_add sec
                           (word s2n_crypto_parameters__cipher_suite))) s =
                         cs /\
                         read (memory :> bytes32(word_add cs
                                (word s2n_cipher_suite__prf_alg))) s = prf /\
                         s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss
                           wa wr s)) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xff /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ hs = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m
                else if 8 < val prf then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HMAC_INVALID_ALGORITHM /\
                  read (memory :> bytes(ka,kl)) s = m
                else if h = 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_HASH_INVALID_ALGORITHM /\
                  read (memory :> bytes(ka,kl)) s = m
                else
                  (read X0 s = word 0 /\
                   HL h <= EL h s2n_hash_digest_sizes_gcc13_O2 /\
                   read (memory :> bytelist(word_add hs
                     (word s2n_handshake_hashes__transcript_hash_digest),
                     HL h)) s =
                   tls_transcript_hash (H h) ms /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx
                          (\a. if a = 0 then [] else bss a) h F s /\
                        evp_md_ctx_frame mdr ko m (ctx 0) m') \/
                  (read X0 s = word 0xffffffff /\
                   (read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_COPY_FAILED \/
                    read (memory :> bytes32
                           (word_add tlsb (word tls_s2n_errno))) s =
                    word S2N_ERR_HASH_DIGEST_FAILED) /\
                   ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        mdr m' (ctx 0) 0 [] /\
                        evp_md_ctx_frame mdr ko m (ctx 0) m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 160)),
                                      sk + 160)] ,,
           (if conn = word 0 \/ hs = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
            else MAYCHANGE
                  [memory :> bytes(word_add hs
                     (word s2n_handshake_hashes__transcript_hash_digest),48);
                   memory :> bytes(word_add hs
                     (word s2n_handshake_hashes__hash_workspace),24);
                   memory :> bytes(ka,kl);
                   memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CALCULATE_TRANSCRIPT_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CALCULATE_TRANSCRIPT_DIGEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
