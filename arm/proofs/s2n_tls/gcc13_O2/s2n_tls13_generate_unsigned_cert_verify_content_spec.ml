(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_tls13_generate_unsigned_cert_verify_content(conn, unsigned_content,   *)
(* mode) in the image: the content that a CertificateVerify message signs    *)
(* (RFC 8446, 4.4.3), into the struct s2n_stuffer at us (unsigned_content),  *)
(* for the struct s2n_connection at conn and the 32-bit s2n_mode mode. With  *)
(* the keys of TLS 1.3 for the connection (a struct s2n_tls13_keys in the    *)
(* frame, zeroed with memset and set up by s2n_tls13_keys_from_conn, which   *)
(* gives the hash algorithm ha of the PRF of the cipher suite and its digest *)
(* length), it copies the state of ha of the handshake hashes hs of the      *)
(* connection into the workspace of hs (s2n_handshake_copy_hash_state),      *)
(* takes its digest into a zeroed buffer of the frame (s2n_hash_digest),     *)
(* gives the stuffer a new block of 98 bytes more than the digest            *)
(* (s2n_stuffer_alloc) and writes into it (s2n_stuffer_write_bytes) the 64   *)
(* spaces and the context string with its zero byte from the image, for the  *)
(* client (mode 1) or the server (any other mode), and the digest; then it   *)
(* frees the keys (s2n_tls13_keys_free, whose result it ignores). The result *)
(* is 0, or -1 if a step fails (with the error of the step, which the        *)
(* statement does not specify; S2N_ERR_NULL for NULL hashes).                *)
(*                                                                           *)
(* With the handshake hashes as in s2n_handshake_hashes_new_spec.ml, the     *)
(* state of ha having absorbed tls_transcript (H ha) ms (see                 *)
(* s2n_calculate_transcript_digest_spec.ml), on success the 98 + HL ha bytes *)
(* of the block are tls_certificate_verify_content server (tls_transcript_   *)
(* hash (H ha) ms) below, with server unless mode is 1: the content of 4.4.3 *)
(* (64 octets 32, the context string, a 0 byte and the Transcript-Hash), the *)
(* stuffer is the alloced stuffer of the block with its write cursor at the  *)
(* end, the allocator has the block in front of the live blocks of h, and    *)
(* the handshake hashes are unchanged except for the workspace (consistent   *)
(* with ha, no bytes and not ready). In every case the contexts other than   *)
(* the workspace's keep their relations (and the workspace's context is      *)
(* still a context), and on failure the stuffer is either not alloced (with  *)
(* the live blocks of h) or alloced with a block of the allocator in front   *)
(* of them, what s2n_stuffer_free needs.                                     *)
(*                                                                           *)
(* s2n_tls13_keys_from_conn and s2n_tls13_keys_free are not verified here:   *)
(* their behaviour is the contract hypotheses                                *)
(* s2n_tls13_keys_from_conn_contract_gcc13_O2 and                            *)
(* s2n_tls13_keys_free_contract_gcc13_O2 below (they wrap                    *)
(* s2n_tls13_keys_init, s2n_hmac_new and s2n_hmac_free), to be discharged    *)
(* when the key schedule is verified. From zeroed keys,                      *)
(* s2n_tls13_keys_from_conn makes new AWS-LC contexts for the four hash      *)
(* states of the HMAC state of the keys (or leaves NULL, or the              *)
(* implementation NULL), different where they are not NULL                   *)
(* (s2n_tls13_keys_distinct_gcc13_O2 of s2n_tls13_keys_init_spec.ml), keeps  *)
(* the relations of every other context, and on success sets the hash        *)
(* algorithm ha and s2n's digest length of ha; s2n_tls13_keys_free, for      *)
(* contexts that are different where they are not NULL (two hash states with *)
(* the same context would have it freed twice), destroys only the contexts   *)
(* of those four states. Their preconditions are the slots of the image that *)
(* their callees read.                                                       *)
(*                                                                           *)
(* The statement assumes that conn, hs and us are not NULL, that the 40      *)
(* bytes of the stuffer are 0 (as its callers make them), that ha is a hash  *)
(* algorithm with a digest, from 1 to 7 (the PRFs of the cipher suites of    *)
(* TLS 1.3 are 4 and 5, SHA-256 and SHA-384; for 0 and 8 the content would   *)
(* not be a hash of the transcript), with s2n's digest length HL ha, and     *)
(* that alloc h (98 + HL ha) = (p,h1). The allocator and AWS-LC's region are *)
(* as in s2n_stuffer_alloc_spec.ml and s2n_hash_digest_spec.ml; the          *)
(* connection, the handshake hashes and the stuffer are apart from the owned *)
(* regions. The struct s2n_tls13_keys (592 bytes) has the hash algorithm at  *)
(* 4, the digest length (8 bits) at 8 and the HMAC state at 160, with its    *)
(* hash states at 176, 232, 288 and 344 (the names below, from               *)
(* gen_offsets.py). The function uses 736 bytes of stack for its frame and,  *)
(* below it, sk + 208 for its callees.                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_copy_hash_state_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_write_bytes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_keys_init_spec.ml";;

install_layout [
  "s2n_tls13_keys_size",592;
  "s2n_tls13_keys__hash_algorithm",4;
  "s2n_tls13_keys__hash_algorithm_size",4;
  "s2n_tls13_keys__size",8;
  "s2n_tls13_keys__size_size",1;
  "s2n_tls13_keys__hmac",160;
  "s2n_tls13_keys__hmac_size",432;
  "s2n_tls13_keys__hmac__inner",176;
  "s2n_tls13_keys__hmac__inner_just_key",232;
  "s2n_tls13_keys__hmac__outer",288;
  "s2n_tls13_keys__hmac__outer_just_key",344];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_tls13_generate_unsigned_cert_verify_content";
   "s2n_tls13_keys_from_conn"; "s2n_tls13_keys_free";
   "s2n_handshake_copy_hash_state"; "s2n_hash_digest"; "s2n_stuffer_alloc";
   "s2n_stuffer_write_bytes"; "s2n_connection__handshake__hashes";
   "s2n_connection__secure"; "s2n_crypto_parameters__cipher_suite";
   "s2n_cipher_suite__prf_alg"; "s2n_handshake_hashes__hash_workspace";
   "s2n_handshake_hashes_size"; "data_s2n_evp_hash"; "s2n_hash__copy";
   "s2n_hash__digest"; "s2n_hash__free"; "s2n_evp_hash_copy";
   "s2n_evp_hash_digest"; "s2n_evp_hash_free"; "got_EVP_MD_CTX_copy_ex";
   "got_EVP_MD_CTX_md"; "got_EVP_MD_CTX_size"; "got_EVP_DigestFinal_ex";
   "got_EVP_DigestFinalXOF"; "got_EVP_MD_CTX_new"; "got_EVP_MD_CTX_free";
   "got_malloc"; "got_free"; "got_memset"; "got_memmove";
   "data_s2n_mem_malloc_cb"; "data_s2n_mem_free_cb"; "data_initialized";
   "s2n_mem_malloc_no_mlock_impl"; "s2n_mem_free_no_mlock_impl";
   "s2n_connection_size"];;

(* ------------------------------------------------------------------------- *)
(* The content of a CertificateVerify signature (RFC 8446, 4.4.3): 64 octets *)
(* 32 (spaces), the context string of the server or the client, a 0 byte     *)
(* and the content (the Transcript-Hash of the handshake).                   *)
(* ------------------------------------------------------------------------- *)

let tls_certificate_verify_context = new_definition
 `tls_certificate_verify_context server =
    tls_ascii (if server then "TLS 1.3, server CertificateVerify"
               else "TLS 1.3, client CertificateVerify")`;;

let tls_certificate_verify_content = new_definition
 `tls_certificate_verify_content server (th:byte list) =
    APPEND (REPLICATE 64 (word 32:byte))
     (APPEND (tls_certificate_verify_context server) (CONS (word 0) th))`;;

let LENGTH_TLS_CERTIFICATE_VERIFY_CONTEXT = prove
 (`!server. LENGTH(tls_certificate_verify_context server) = 33`,
  GEN_TAC THEN REWRITE_TAC[tls_certificate_verify_context] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LENGTH_TLS_ASCII; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let LENGTH_TLS_CERTIFICATE_VERIFY_CONTENT = prove
 (`!server th. LENGTH(tls_certificate_verify_content server th) =
               98 + LENGTH th`,
  REWRITE_TAC[tls_certificate_verify_content; LENGTH_APPEND;
              LENGTH_REPLICATE; LENGTH_TLS_CERTIFICATE_VERIFY_CONTEXT;
              LENGTH] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The four hash states of the HMAC state of the keys at keys, and the       *)
(* implementation i and the context c of such a hash state. What             *)
(* s2n_hash_free needs of them is stated for the four states at once, so     *)
(* that the conditions stay single facts (not case splits) along a proof:    *)
(* the implementations are NULL or s2n_evp_hash                              *)
(* (s2n_tls13_keys_impls_gcc13_O2), the contexts NULL or contexts with the   *)
(* initial relation (s2n_tls13_keys_ctxs_gcc13_O2), and new contexts NULL or *)
(* without a relation before (s2n_tls13_keys_fresh_gcc13_O2).                *)
(* ------------------------------------------------------------------------- *)

let s2n_tls13_keys_state_gcc13_O2 = new_definition
 `s2n_tls13_keys_state_gcc13_O2 (keys:int64) i =
    word_add keys (word(s2n_tls13_keys__hmac__inner + 56 * i))`;;

let s2n_tls13_keys_hash_gcc13_O2 = new_definition
 `s2n_tls13_keys_hash_gcc13_O2 (st:int64) (i:int64) (c:int64)
     (s:armstate) <=>
    read (memory :> bytes64 st) s = i /\
    read (memory :> bytes64(word_add st (word 32))) s = c`;;

let s2n_tls13_keys_impls_gcc13_O2 = new_definition
 `s2n_tls13_keys_impls_gcc13_O2 (pc:num) (l:int64 list) <=>
    ALL (\i. i = word 0 \/ i = word(pc + data_s2n_evp_hash)) l`;;

let s2n_tls13_keys_fresh_gcc13_O2 = new_definition
 `s2n_tls13_keys_fresh_gcc13_O2 (mdr:num->int64->num->byte list->bool)
     (m:num) (l:int64 list) <=>
    ALL (\c. c = word 0 \/ !a bs. ~mdr m c a bs) l`;;

let s2n_tls13_keys_ctxs_gcc13_O2 = new_definition
 `s2n_tls13_keys_ctxs_gcc13_O2 (mdr:num->int64->num->byte list->bool)
     (m:num) (l:int64 list) <=>
    ALL (\c. c = word 0 \/ mdr m c 0 []) l`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_tls13_keys_from_conn(keys, conn), for the connection  *)
(* conn whose cipher suite cs (of the parameters sec) has the PRF prf, with  *)
(* the hash algorithm ha.                                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_tls13_keys_from_conn_contract_gcc13_O2 = new_definition
 `s2n_tls13_keys_from_conn_contract_gcc13_O2 (pc:num) (conn:int64)
    (sec:int64) (cs:int64) (prf:int32) (ha:num) (tga:int64) (nwf:int64)
    (sk:num) (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
    (ko:num->K) (tlsb:int64) (ea:int64) (el:num) (ev:num) <=>
    !keys m returnaddress stackpointer.
      aligned 16 stackpointer /\ ~(keys = word 0) /\
      ALL (nonoverlapping (word_sub stackpointer (word(sk + 128)),
                           sk + 128))
          [word 0,1; word pc,libs2n_size;
           word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
           ea,el; ka,kl; keys,592;
           word_add conn (word s2n_connection__secure),8; sec,8;
           word_add cs (word s2n_cipher_suite__prf_alg),4] /\
      ALL (nonoverlapping (keys,592))
          [word 0,1; word pc,libs2n_size;
           word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
           ea,el; ka,kl]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
                read PC s = word(pc + s2n_tls13_keys_from_conn) /\
                read X30 s = returnaddress /\
                read SP s = stackpointer /\
                read X0 s = keys /\ read X1 s = conn /\
                read (memory :> bytes(keys,592)) s = 0 /\
                read (memory :> bytes64(word_add conn
                       (word s2n_connection__secure))) s = sec /\
                read (memory :> bytes64(word_add sec
                       (word s2n_crypto_parameters__cipher_suite))) s = cs /\
                read (memory :> bytes32(word_add cs
                       (word s2n_cipher_suite__prf_alg))) s = prf /\
                read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                tga /\
                read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
                nwf /\
                read (memory :> bytes8
                       (word(pc + data_s_s2n_stack_traces_enabled))) s =
                word 0 /\
                read (memory :> bytes(ea,el)) s = ev /\
                read (memory :> bytes(ka,kl)) s = m)
           (\s. read PC s = returnaddress /\
                ?m' i0 i1 i2 i3 c0 c1 c2 c3.
                  read (memory :> bytes(ka,kl)) s = m' /\
                  evp_md_ctx_frame mdr ko m (word 0) m' /\
                  s2n_tls13_keys_hash_gcc13_O2
                    (s2n_tls13_keys_state_gcc13_O2 keys 0) i0 c0 s /\
                  s2n_tls13_keys_hash_gcc13_O2
                    (s2n_tls13_keys_state_gcc13_O2 keys 1) i1 c1 s /\
                  s2n_tls13_keys_hash_gcc13_O2
                    (s2n_tls13_keys_state_gcc13_O2 keys 2) i2 c2 s /\
                  s2n_tls13_keys_hash_gcc13_O2
                    (s2n_tls13_keys_state_gcc13_O2 keys 3) i3 c3 s /\
                  s2n_tls13_keys_impls_gcc13_O2 pc [i0; i1; i2; i3] /\
                  s2n_tls13_keys_ctxs_gcc13_O2 mdr m' [c0; c1; c2; c3] /\
                  s2n_tls13_keys_fresh_gcc13_O2 mdr m [c0; c1; c2; c3] /\
                  s2n_tls13_keys_distinct_gcc13_O2 [c0; c1; c2; c3] /\
                  (read X0 s = word 0 /\
                   read (memory :> bytes32(word_add keys
                          (word s2n_tls13_keys__hash_algorithm))) s =
                   word ha /\
                   read (memory :> bytes8(word_add keys
                          (word s2n_tls13_keys__size))) s =
                   word(EL ha s2n_hash_digest_sizes_gcc13_O2) \/
                   read X0 s = word 0xffffffff))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
            MAYCHANGE [memory :> bytes(word_sub stackpointer
                                         (word(sk + 128)),sk + 128);
                       memory :> bytes(keys,592);
                       memory :> bytes(ka,kl);
                       memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_tls13_keys_free(keys), for keys whose four hash       *)
(* states can be freed, with the contexts c0, c1, c2 and c3, different where *)
(* they are not NULL (s2n_tls13_keys_distinct_gcc13_O2 of                    *)
(* s2n_tls13_keys_init_spec.ml).                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_tls13_keys_free_contract_gcc13_O2 = new_definition
 `s2n_tls13_keys_free_contract_gcc13_O2 (pc:num) (tga:int64) (fcf:int64)
    (sk:num) (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
    (ko:num->K) (tlsb:int64) (ea:int64) (el:num) (ev:num) <=>
    !keys i0 i1 i2 i3 c0 c1 c2 c3 m returnaddress stackpointer.
      aligned 16 stackpointer /\ ~(keys = word 0) /\
      s2n_tls13_keys_impls_gcc13_O2 pc [i0; i1; i2; i3] /\
      s2n_tls13_keys_ctxs_gcc13_O2 mdr m [c0; c1; c2; c3] /\
      s2n_tls13_keys_distinct_gcc13_O2 [c0; c1; c2; c3] /\
      ALL (nonoverlapping (word_sub stackpointer (word(sk + 128)),
                           sk + 128))
          [word 0,1; word pc,libs2n_size;
           word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
           ea,el; ka,kl; keys,592] /\
      ALL (nonoverlapping (keys,592))
          [word 0,1; word pc,libs2n_size;
           word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
           ea,el; ka,kl]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
                read PC s = word(pc + s2n_tls13_keys_free) /\
                read X30 s = returnaddress /\
                read SP s = stackpointer /\
                read X0 s = keys /\
                s2n_tls13_keys_hash_gcc13_O2
                  (s2n_tls13_keys_state_gcc13_O2 keys 0) i0 c0 s /\
                s2n_tls13_keys_hash_gcc13_O2
                  (s2n_tls13_keys_state_gcc13_O2 keys 1) i1 c1 s /\
                s2n_tls13_keys_hash_gcc13_O2
                  (s2n_tls13_keys_state_gcc13_O2 keys 2) i2 c2 s /\
                s2n_tls13_keys_hash_gcc13_O2
                  (s2n_tls13_keys_state_gcc13_O2 keys 3) i3 c3 s /\
                read (memory :> bytes64
                       (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
                word(pc + s2n_evp_hash_free) /\
                read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                tga /\
                read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
                fcf /\
                read (memory :> bytes8
                       (word(pc + data_s_s2n_stack_traces_enabled))) s =
                word 0 /\
                read (memory :> bytes(ea,el)) s = ev /\
                read (memory :> bytes(ka,kl)) s = m)
           (\s. read PC s = returnaddress /\
                ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                       [c0; c1; c2; c3] m')
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
            MAYCHANGE [memory :> bytes(word_sub stackpointer
                                         (word(sk + 128)),sk + 128);
                       memory :> bytes(word_add keys
                                        (word s2n_tls13_keys__hmac),432);
                       memory :> bytes(ka,kl);
                       memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn us mode hs sec cs prf ha ms ctx bss wa wr mds
   (H:num->byte list->byte list) HL m h cont p h1 pc returnaddress
   stackpointer regions align (heap_repr:H->armstate->bool) live alloc free
   fm ff msf mmf tga cpf mdf szf fnf xff nwf fcf sk ka kl
   (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     s2n_tls13_keys_from_conn_contract_gcc13_O2 pc conn sec cs prf ha tga nwf
       sk ka kl mdr ko tlsb ea el ev /\
     s2n_tls13_keys_free_contract_gcc13_O2 pc tga fcf sk ka kl mdr ko tlsb
       ea el ev /\
     alloc h (98 + HL ha) = (p,h1) /\
     1 <= ha /\ ha <= 7 /\ HL ha = EL ha s2n_hash_digest_sizes_gcc13_O2 /\
     bss ha = tls_transcript (H ha) ms /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 944)),sk + 944]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 944)),sk + 944))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; sec,8;
       word_add cs (word s2n_cipher_suite__prf_alg),4] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 944)),sk + 944] /\
     ~(hs = word 0) /\ val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
     ALL (nonoverlapping (hs,s2n_handshake_hashes_size)) regions /\
     ALL (nonoverlapping (hs,s2n_handshake_hashes_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 944)),sk + 944;
       conn,s2n_connection_size] /\
     ~(us = word 0) /\
     ALL (nonoverlapping (us,40)) regions /\
     ALL (nonoverlapping (us,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 944)),sk + 944;
       conn,s2n_connection_size; hs,s2n_handshake_hashes_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_tls13_generate_unsigned_cert_verify_content) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = us /\ read W2 s = mode /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__hashes))) s = hs /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__secure))) s = sec /\
               read (memory :> bytes64(word_add sec
                      (word s2n_crypto_parameters__cipher_suite))) s = cs /\
               read (memory :> bytes32(word_add cs
                      (word s2n_cipher_suite__prf_alg))) s = prf /\
               s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\
               read (memory :> bytes(us,40)) s = 0 /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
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
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               ?m'.
                 read (memory :> bytes(ka,kl)) s = m' /\
                 s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                   [word 0; ctx 0] m' /\
                 mdr m' (ctx 0) 0 [] /\
                 ((read X0 s = word 0 /\ 1 <= ha /\ ha <= 7 /\
                   ~(p = word 0) /\
                   heap_repr h1 s /\
                   live h1 = CONS (p,98 + HL ha) (live h) /\
                   read (memory :> bytes64 us) s = p /\
                   read (memory :> bytes32(word_add us (word 8))) s =
                   word(98 + HL ha) /\
                   read (memory :> bytes32(word_add us (word 12))) s =
                   word(98 + HL ha) /\
                   bit 0 (read (memory :> bytes8(word_add us (word 16))) s) /\
                   read (memory :> bytes32(word_add us (word 24))) s =
                   word 0 /\
                   read (memory :> bytes32(word_add us (word 28))) s =
                   word(98 + HL ha) /\
                   read (memory :> bytes32(word_add us (word 32))) s =
                   word(98 + HL ha) /\
                   read (memory :> bytes8(word_add us (word 36))) s = word 1 /\
                   read (memory :> bytelist(p,98 + HL ha)) s =
                   tls_certificate_verify_content (~(val mode = 1))
                     (tls_transcript_hash (H ha) ms) /\
                   s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx
                     (\a. if a = 0 then [] else bss a) ha F s) \/
                  (read X0 s = word 0xffffffff /\
                   ?h'. heap_repr h' s /\
                        (bit 0 (read (memory :> bytes8(word_add us (word 36)))
                                     s)
                         ==> ~(read (memory :> bytes64 us) s = word 0) /\
                             bit 0 (read (memory :> bytes8
                                           (word_add us (word 16))) s) /\
                             read (memory :> bytes32(word_add us (word 8))) s =
                             read (memory :> bytes32(word_add us (word 12)))
                                  s /\
                             live h' =
                             CONS (read (memory :> bytes64 us) s,
                                   val(read (memory :> bytes32
                                              (word_add us (word 12))) s))
                                  (live h)) /\
                        (~bit 0 (read (memory :> bytes8(word_add us (word 36)))
                                      s)
                         ==> live h' = live h))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 944)),
                                      sk + 944);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(us,40);
                      memory :> bytes(word_add hs
                        (word s2n_handshake_hashes__hash_workspace),24)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_TLS13_GENERATE_UNSIGNED_CERT_VERIFY_CONTENT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
