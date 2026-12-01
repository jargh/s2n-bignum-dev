(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_derive_secret_with_context(conn, input_secret_type, label,            *)
(* transcript_end_msg, output) in the image: Derive-Secret(Secret, Label,    *)
(* Messages) of the TLS 1.3 key schedule (RFC 8446, 7.1) for the struct      *)
(* s2n_connection at conn, from its current extract secret and the           *)
(* Transcript-Hash of the handshake that the handshake hashes cache, into    *)
(* the struct s2n_blob at out (output), for the label blob at label. The     *)
(* error S2N_ERR_SECRET_SCHEDULE_STATE is reported (and the result is -1) if *)
(* the 32-bit extract_secret_type est of the connection is not the 32-bit    *)
(* ist (input_secret_type), or if the type of the current message of the     *)
(* handshake (s2n_conn_get_current_message_type: s2n_conn_message_type_     *)
(* gcc13_O2 sm hs12 htype mn of s2n_conn_get_current_message_type_spec.ml)   *)
(* is not the 32-bit emt (transcript_end_msg). Otherwise, with the 32-bit    *)
(* PRF alg of the cipher suite cs (the pointer at                            *)
(* s2n_crypto_parameters__cipher_suite of the parameters sec at              *)
(* s2n_connection__secure) and the length hl of its digests from             *)
(* s2n_hmac_digest_size (0 if that fails), it builds in its frame the blob   *)
(* of the hl bytes sb of the extract secret (at s2n_tls13_secret_extract of  *)
(* the connection) and the blob of the first hl bytes of the                 *)
(* transcript_hash_digest of the handshake hashes hs (the pointer at         *)
(* s2n_connection__handshake__hashes), and calls s2n_derive_secret(alg,      *)
(* secret, label, context, out); the result is 0 if that returns 0 and -1    *)
(* otherwise.                                                                *)
(*                                                                           *)
(* So, outside FIPS mode (a precondition, as for s2n_derive_secret), when    *)
(* the cached digest is tls_transcript_hash (s2n_hmac_hash_gcc13_O2 H alg)   *)
(* ms for a list ms of handshake messages (as s2n_calculate_transcript_      *)
(* digest leaves it), on success the size of out is hl and its hl bytes are  *)
(* tls_derive_secret (s2n_hmac_hash_gcc13_O2 H alg) (s2n_hmac_block_gcc13_O2 *)
(* alg) hl sb lb ms of common/tls13_hkdf.ml for the bytes lb of the label,   *)
(* Derive-Secret(Secret, Label, Messages); in every case every relation of a *)
(* context of AWS-LC that held before still holds.                           *)
(*                                                                           *)
(* The statement is for the PRFs of the cipher suites of TLS 1.3, alg 4      *)
(* (HMAC-SHA256) or 5 (HMAC-SHA384), as for s2n_derive_secret_without_       *)
(* context. It assumes that conn, label and out are not NULL (the code tests *)
(* conn and out, but all callers pass their own), that the indices of the    *)
(* table of handshakes are in range (as s2n_conn_get_current_message_type    *)
(* does), that the buffer of out (data odata, olen bytes; its old size is    *)
(* not read) has at least hl bytes, and that the memory read is apart from   *)
(* the memory written. The function uses 128 bytes of stack for its frame,   *)
(* and s2n_derive_secret 1584 + sk below it.                                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_get_current_message_type_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_derive_secret_without_context_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_derive_secret_with_context"; "s2n_derive_secret";
   "s2n_hmac_digest_size_fn"; "s2n_conn_get_current_message_type";
   "s2n_connection__secure"; "s2n_connection__secrets__extract_secret_type";
   "s2n_connection__handshake__hashes";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_crypto_parameters__cipher_suite"; "s2n_cipher_suite__prf_alg";
   "s2n_handshake_hashes__transcript_hash_digest"; "s2n_connection_size";
   "s2n_tls13_secret_extract"; "data_tls13_handshakes"; "data_handshakes";
   "got_memset"; "got_EVP_MD_CTX_new"; "got_EVP_MD_CTX_free";
   "data_s2n_fips_mode_enabled"; "s2n_hash__free";
   "S2N_ERR_SECRET_SCHEDULE_STATE"];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_DERIVE_SECRET_WITH_CONTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn ist label emt out sec cs alg est hs sb ms ldata lsize lb odata osize
   olen sm htype mn hs12 fips mds (H:num->byte list->byte list) HL m pc
   returnaddress stackpointer tga nwf fcf dif mdf duf szf fnf xff cpf mmf
   msf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea
   el ev.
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
     ~(conn = word 0) /\ ~(label = word 0) /\ ~(out = word 0) /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1712)),sk + 1712))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1;
          conn,s2n_connection_size; sec,8;
          word_add cs (word s2n_cipher_suite__prf_alg),4;
          word_add hs (word s2n_handshake_hashes__transcript_hash_digest),48;
          label,12; ldata,val lsize; out,12; odata,olen] /\
     ALL (nonoverlapping (word_add conn (word s2n_tls13_secret_extract),48))
         [tlsb,libs2n_tls_size; ka,kl; out,12; odata,olen; word 0,1] /\
     ALL (nonoverlapping
           (word_add hs (word s2n_handshake_hashes__transcript_hash_digest),
            48))
         [tlsb,libs2n_tls_size; ka,kl; out,12; word 0,1] /\
     ALL (nonoverlapping (label,12)) [tlsb,libs2n_tls_size; ka,kl; out,12] /\
     ALL (nonoverlapping (ldata,val lsize))
         [tlsb,libs2n_tls_size; ka,kl; out,12; word 0,1] /\
     ALL (nonoverlapping (out,12))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; odata,olen] /\
     ALL (nonoverlapping (odata,olen))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl; word 0,1]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_derive_secret_with_context) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read W1 s = ist /\ read X2 s = label /\
               read W3 s = emt /\ read X4 s = out /\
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
               read (memory :> bytes64 label) s = ldata /\
               read (memory :> bytes32(word_add label (word 8))) s = lsize /\
               read (memory :> bytelist(ldata,val lsize)) s = lb /\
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
               (if est = ist /\
                   s2n_conn_message_type_gcc13_O2 sm hs12 (val htype)
                     (val mn) = val emt
                then
                  read X0 s = word 0 /\
                  read (memory :> bytes32(word_add out (word 8))) s =
                  word(EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) /\
                  read (memory :> bytelist
                         (odata,EL (val alg) s2n_hmac_digest_sizes_gcc13_O2))
                       s =
                  tls_derive_secret (s2n_hmac_hash_gcc13_O2 H (val alg))
                    (s2n_hmac_block_gcc13_O2 (val alg))
                    (EL (val alg) s2n_hmac_digest_sizes_gcc13_O2) sb lb ms \/
                  read X0 s = word 0xffffffff
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_SECRET_SCHEDULE_STATE))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 1712)),
                                      sk + 1712);
                      memory :> bytes(word_add out (word 8),4);
                      memory :> bytes(odata,olen);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_DERIVE_SECRET_WITH_CONTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_DERIVE_SECRET_WITH_CONTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
