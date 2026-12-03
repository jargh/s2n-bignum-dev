(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_server_hello_retry_recreate_transcript(conn) in the image, after a    *)
(* HelloRetryRequest, puts in the transcript hashes, in place of the first   *)
(* ClientHello, the synthetic handshake message of type message_hash whose   *)
(* body is the hash of the ClientHello (RFC 8446, 4.4.1), for the struct     *)
(* s2n_connection at conn with the handshake hashes hs (the pointer at       *)
(* s2n_connection__handshake__hashes). If conn or hs is NULL the error       *)
(* S2N_ERR_NULL is reported and the result is -1. Otherwise, with the keys   *)
(* of TLS 1.3 for the connection (a struct s2n_tls13_keys in the frame,      *)
(* zeroed with memset and set up by s2n_tls13_keys_from_conn, which gives    *)
(* the hash algorithm ha of the PRF of the cipher suite and its digest       *)
(* length d), it copies the state of ha of hs into the workspace of hs       *)
(* (s2n_handshake_copy_hash_state), takes the d bytes of its digest into a   *)
(* zeroed buffer of the frame (s2n_hash_digest), resets the state of ha      *)
(* (s2n_handshake_reset_hash_state), and then gives to                       *)
(* s2n_conn_update_handshake_hashes the 4 bytes 254, 0, 0, d (the type       *)
(* message_hash and the 24-bit length of the body) and the d bytes of the    *)
(* digest, each as a blob of the frame (s2n_blob_init). After the keys are   *)
(* set up it frees them on every path (s2n_tls13_keys_free, whose result it  *)
(* ignores). The result is 0, or -1 if a step fails (with the error of the   *)
(* step, which the statement does not specify).                              *)
(*                                                                           *)
(* With the handshake hashes as in s2n_handshake_hashes_new_spec.ml (the     *)
(* state of each algorithm a from 1 to 7 consistent with (a, bss a)) and the *)
(* bytes rq a of the algorithms that the connection requires (as in          *)
(* s2n_conn_update_handshake_hashes_spec.ml), on success ha is from 1 to 7,  *)
(* and with mh = tls_message_hash (H ha) (bss ha) of common/tls13_hkdf.ml    *)
(* (the message_hash message for the bytes that the state of ha had          *)
(* absorbed) the state of ha has absorbed exactly mh if the connection       *)
(* requires ha (and nothing otherwise), each other required state has        *)
(* absorbed mh after its bytes, the other states are unchanged, and the      *)
(* workspace is consistent with (ha, no bytes, not ready): the bytes         *)
(* s2n_shrrt_bss_gcc13_O2 rq ha mh bss below. So when the state of ha had    *)
(* absorbed the first ClientHello ch1, after a HelloRetryRequest hrr and the *)
(* messages that follow it the state has absorbed their transcript as        *)
(* tls_transcript prescribes it, and its digest is tls_transcript_hash of    *)
(* the messages (S2N_SHRRT_TRANSCRIPT below). In every case the contexts     *)
(* other than the eight of the hashes keep their relations.                  *)
(*                                                                           *)
(* s2n_tls13_keys_from_conn, s2n_tls13_keys_free and                         *)
(* s2n_handshake_reset_hash_state are not verified here: their behaviour is  *)
(* the contract hypotheses below. The first two are those of                 *)
(* s2n_tls13_generate_unsigned_cert_verify_content_spec.ml (copied: from     *)
(* zeroed keys, new AWS-LC contexts for the four hash states of the HMAC     *)
(* state of the keys, different where they are not NULL, and on success the  *)
(* hash algorithm ha and s2n's digest length of ha; freeing, for such        *)
(* contexts, destroys only those four contexts). The third resets the state  *)
(* of an algorithm alg from 1 to 7 in the handshake hashes (with             *)
(* s2n_handshake_get_hash_state_ptr and s2n_hash_reset): the result 0 and    *)
(* the state consistent with (alg, no bytes, ready), or -1 with its context  *)
(* still a context; only that context's relations change.                    *)
(*                                                                           *)
(* The proof files of the three functions derive these contracts from their  *)
(* theorems (S2N_TLS13_KEYS_FROM_CONN_SHRRT_CONTRACT_GCC13_O2,               *)
(* S2N_TLS13_KEYS_FREE_SHRRT_CONTRACT_GCC13_O2 and                           *)
(* S2N_HANDSHAKE_RESET_HASH_STATE_SHRRT_CONTRACT_GCC13_O2), given the        *)
(* contracts of the AWS-LC functions that they call (EVP_MD_CTX_new,         *)
(* EVP_MD_CTX_free, EVP_MD_CTX_reset and EVP_DigestInit_ex) and, for a PRF   *)
(* prf at most 8, that ha is the hash algorithm of prf (EL (val prf)         *)
(* s2n_hmac_hash_algs_gcc13_O2 of s2n_hmac_hash_alg_spec.ml). The version on *)
(* the theorems of the callees (the CALLEES statement at the end) has those  *)
(* hypotheses in place of the three contracts, so that no contract of a      *)
(* function of the image is left.                                            *)
(*                                                                           *)
(* The statement assumes that conn, hs and the stack are apart from the      *)
(* memory written, that the hash states do not wrap around the end of        *)
(* memory, that no state has absorbed 2 EXP 63 bytes or more, that ha is an  *)
(* s2n_hash_algorithm (at most 8) and that HL ha is s2n's digest length of   *)
(* ha for ha from 1 to 7. The struct s2n_tls13_keys (592 bytes) has the hash *)
(* algorithm at 4, the digest length (8 bits) at 8 and the HMAC state at     *)
(* 160, with its hash states at 176, 232, 288 and 344 (the names below, as   *)
(* in s2n_tls13_generate_unsigned_cert_verify_content_spec.ml). The function *)
(* uses 752 bytes of stack for its frame and, below it, sk + 128 for its     *)
(* callees.                                                                  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "common/tls13.ml";;
needs "common/tls13_hkdf.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_size_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_digest_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_copy_hash_state_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_update_handshake_hashes_spec.ml";;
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
  ["s2n_server_hello_retry_recreate_transcript";
   "s2n_tls13_keys_from_conn"; "s2n_tls13_keys_free";
   "s2n_handshake_copy_hash_state"; "s2n_hash_digest";
   "s2n_handshake_reset_hash_state"; "s2n_blob_init";
   "s2n_conn_update_handshake_hashes"; "s2n_connection__handshake__hashes";
   "s2n_connection__handshake__required_hash_algs";
   "s2n_connection__secure"; "s2n_crypto_parameters__cipher_suite";
   "s2n_cipher_suite__prf_alg"; "s2n_handshake_hashes__hash_workspace";
   "s2n_handshake_hashes_size"; "data_s2n_evp_hash"; "s2n_hash__copy";
   "s2n_hash__digest"; "s2n_hash__reset"; "s2n_hash__init";
   "s2n_hash__update"; "s2n_hash__free"; "s2n_evp_hash_copy";
   "s2n_evp_hash_digest"; "s2n_evp_hash_reset"; "s2n_evp_hash_init";
   "s2n_evp_hash_update"; "s2n_evp_hash_free"; "data_s2n_evp_mds";
   "got_EVP_MD_CTX_copy_ex"; "got_EVP_MD_CTX_md"; "got_EVP_MD_CTX_size";
   "got_EVP_DigestFinal_ex"; "got_EVP_DigestFinalXOF";
   "got_EVP_MD_CTX_reset"; "got_EVP_DigestInit_ex"; "got_EVP_DigestUpdate";
   "got_EVP_MD_CTX_new"; "got_EVP_MD_CTX_free"; "got_memset";
   "s2n_connection_size"; "S2N_ERR_NULL"];;

(* ------------------------------------------------------------------------- *)
(* The bytes absorbed by the hash states afterwards, for the required        *)
(* algorithms rq, the hash algorithm ha of the PRF, the message_hash message *)
(* mh and the bytes bss before: the state of ha starts again from no bytes,  *)
(* the required states absorb mh, and the workspace has no bytes.            *)
(* ------------------------------------------------------------------------- *)

let s2n_shrrt_bss_gcc13_O2 = new_definition
 `s2n_shrrt_bss_gcc13_O2 (rq:num->byte) ha (mh:byte list)
                         (bss:num->byte list) a =
    if a = 0 then []
    else if s2n_conn_hash_updated_gcc13_O2 rq a
    then APPEND (if a = ha then [] else bss a) mh
    else if a = ha then [] else bss a`;;

(* ------------------------------------------------------------------------- *)
(* The transcript of RFC 8446, 4.4.1 after a HelloRetryRequest: that of the  *)
(* first ClientHello ch1, the HelloRetryRequest hrr and the messages rest    *)
(* that follow it is the message_hash message of ch1 followed by hrr and     *)
(* rest, which the state of the PRF's hash absorbs after this function when  *)
(* it had absorbed ch1 (the transcript tls_transcript H [ch1] of ch1), so    *)
(* that its digest is then tls_transcript_hash of the messages.              *)
(* ------------------------------------------------------------------------- *)

let S2N_SHRRT_TRANSCRIPT = prove
 (`!(H:byte list->byte list) ch1 hrr rest.
     tls_hello_retry_request hrr
     ==> tls_transcript H [ch1] = ch1 /\
         tls_transcript H (CONS ch1 (CONS hrr rest)) =
         APPEND (tls_message_hash H ch1) (ITLIST APPEND (CONS hrr rest) []) /\
         tls_transcript_hash H (CONS ch1 (CONS hrr rest)) =
         H(APPEND (tls_message_hash H ch1)
                  (ITLIST APPEND (CONS hrr rest) []))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_transcript_hash; tls_transcript; LENGTH; ITLIST;
              APPEND_NIL] THEN
  REWRITE_TAC[ARITH_RULE `~(2 <= SUC 0) /\ 2 <= SUC(SUC n)`; num_CONV `1`;
              EL; HD; TL] THEN
  ASM_REWRITE_TAC[ITLIST]);;

(* ------------------------------------------------------------------------- *)
(* The four hash states of the HMAC state of the keys at keys, and a hash    *)
(* state that s2n_hash_free can free, with the context c: the implementation *)
(* NULL or s2n_evp_hash, and the context NULL or with the initial relation   *)
(* (as in s2n_tls13_generate_unsigned_cert_verify_content_spec.ml).          *)
(* ------------------------------------------------------------------------- *)

let s2n_shrrt_keys_state_gcc13_O2 = new_definition
 `s2n_shrrt_keys_state_gcc13_O2 (keys:int64) i =
    word_add keys (word(s2n_tls13_keys__hmac__inner + 56 * i))`;;

let s2n_shrrt_keys_hash_gcc13_O2 = new_definition
 `s2n_shrrt_keys_hash_gcc13_O2 (pc:num)
     (mdr:num->int64->num->byte list->bool) (m:num) (st:int64) (c:int64)
     (s:armstate) <=>
    (read (memory :> bytes64 st) s = word 0 \/
     read (memory :> bytes64 st) s = word(pc + data_s2n_evp_hash)) /\
    read (memory :> bytes64(word_add st (word 32))) s = c /\
    (c = word 0 \/ mdr m c 0 [])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_tls13_keys_from_conn(keys, conn), for the connection  *)
(* conn whose cipher suite cs (of the parameters sec) has the PRF prf, with  *)
(* the hash algorithm ha.                                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_shrrt_keys_from_conn_contract_gcc13_O2 = new_definition
 `s2n_shrrt_keys_from_conn_contract_gcc13_O2 (pc:num) (conn:int64)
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
                ?m' c0 c1 c2 c3.
                  read (memory :> bytes(ka,kl)) s = m' /\
                  evp_md_ctx_frame mdr ko m (word 0) m' /\
                  s2n_shrrt_keys_hash_gcc13_O2 pc mdr m'
                    (s2n_shrrt_keys_state_gcc13_O2 keys 0) c0 s /\
                  s2n_shrrt_keys_hash_gcc13_O2 pc mdr m'
                    (s2n_shrrt_keys_state_gcc13_O2 keys 1) c1 s /\
                  s2n_shrrt_keys_hash_gcc13_O2 pc mdr m'
                    (s2n_shrrt_keys_state_gcc13_O2 keys 2) c2 s /\
                  s2n_shrrt_keys_hash_gcc13_O2 pc mdr m'
                    (s2n_shrrt_keys_state_gcc13_O2 keys 3) c3 s /\
                  ALL (\c. c = word 0 \/ !a bs. ~mdr m c a bs)
                      [c0; c1; c2; c3] /\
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

let s2n_shrrt_keys_free_contract_gcc13_O2 = new_definition
 `s2n_shrrt_keys_free_contract_gcc13_O2 (pc:num) (tga:int64) (fcf:int64)
    (sk:num) (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
    (ko:num->K) (tlsb:int64) (ea:int64) (el:num) (ev:num) <=>
    !keys c0 c1 c2 c3 m returnaddress stackpointer.
      aligned 16 stackpointer /\ ~(keys = word 0) /\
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
                s2n_shrrt_keys_hash_gcc13_O2 pc mdr m
                  (s2n_shrrt_keys_state_gcc13_O2 keys 0) c0 s /\
                s2n_shrrt_keys_hash_gcc13_O2 pc mdr m
                  (s2n_shrrt_keys_state_gcc13_O2 keys 1) c1 s /\
                s2n_shrrt_keys_hash_gcc13_O2 pc mdr m
                  (s2n_shrrt_keys_state_gcc13_O2 keys 2) c2 s /\
                s2n_shrrt_keys_hash_gcc13_O2 pc mdr m
                  (s2n_shrrt_keys_state_gcc13_O2 keys 3) c3 s /\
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
(* The contract of s2n_handshake_reset_hash_state(conn, alg), for the        *)
(* handshake hashes hs of conn (as in s2n_handshake_hashes_new_spec.ml) and  *)
(* an algorithm alg from 1 to 7: on success the state of alg is consistent   *)
(* with (alg, no bytes, ready) and the other states are unchanged, and       *)
(* otherwise the states are still live; only the context of alg changes.     *)
(* ------------------------------------------------------------------------- *)

let s2n_shrrt_reset_hash_state_contract_gcc13_O2 = new_definition
 `s2n_shrrt_reset_hash_state_contract_gcc13_O2 (pc:num) (mds:num->int64)
    (tga:int64) (rsf:int64) (dif:int64) (sk:num) (ka:int64) (kl:num)
    (mdr:num->int64->num->byte list->bool) (ko:num->K) (tlsb:int64)
    (ea:int64) (el:num) (ev:num) <=>
    !conn hs alg ctx bss wa wr m returnaddress stackpointer.
      aligned 16 stackpointer /\ ~(conn = word 0) /\ ~(hs = word 0) /\
      1 <= alg /\ alg <= 7 /\
      val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
      ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),
                           sk + 112))
          [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
           tlsb,libs2n_tls_size; ea,el; ka,kl;
           word_add conn (word s2n_connection__handshake__hashes),8;
           hs,s2n_handshake_hashes_size] /\
      ALL (nonoverlapping (hs,s2n_handshake_hashes_size))
          [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
           tlsb,libs2n_tls_size; ea,el; ka,kl]
      ==> ensures arm
           (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
                read PC s = word(pc + s2n_handshake_reset_hash_state) /\
                read X30 s = returnaddress /\
                read SP s = stackpointer /\
                read X0 s = conn /\ read W1 s = word alg /\
                read (memory :> bytes64(word_add conn
                       (word s2n_connection__handshake__hashes))) s = hs /\
                s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr
                  s /\
                read (memory :> bytes64
                       (word(pc + data_s2n_evp_hash + s2n_hash__reset))) s =
                word(pc + s2n_evp_hash_reset) /\
                read (memory :> bytes64
                       (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
                word(pc + s2n_evp_hash_init) /\
                read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
                s2n_evp_mds_gcc13_O2 mds /\
                read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                tga /\
                read (memory :> bytes64(word(pc + got_EVP_MD_CTX_reset))) s =
                rsf /\
                read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
                dif /\
                read (memory :> bytes8
                       (word(pc + data_s_s2n_stack_traces_enabled))) s =
                word 0 /\
                read (memory :> bytes(ea,el)) s = ev /\
                read (memory :> bytes(ka,kl)) s = m)
           (\s. read PC s = returnaddress /\
                ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     evp_md_ctx_frame mdr ko m (ctx alg) m' /\
                     ((read X0 s = word 0 /\
                       s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx
                         (\a. if a = alg then [] else bss a) wa wr s) \/
                      (read X0 s = word 0xffffffff /\
                       s2n_handshake_hashes_live_gcc13_O2 pc mdr m' hs ctx
                         s)))
           (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
            MAYCHANGE [memory :> bytes(word_sub stackpointer
                                         (word(sk + 112)),sk + 112);
                       memory :> bytes(word_add hs
                                        (word(56 * (alg - 1) + 8)),16);
                       memory :> bytes(ka,kl);
                       memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn hs sec cs prf ha rq ctx bss wa wr mds (H:num->byte list->byte list)
   HL m pc returnaddress stackpointer tga msf cpf mdf szf fnf xff duf rsf
   dif nwf fcf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xff ea el ev sk ka kl mdr ko H HL /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     s2n_shrrt_keys_from_conn_contract_gcc13_O2 pc conn sec cs prf ha tga
       nwf sk ka kl mdr ko tlsb ea el ev /\
     s2n_shrrt_keys_free_contract_gcc13_O2 pc tga fcf sk ka kl mdr ko tlsb
       ea el ev /\
     s2n_shrrt_reset_hash_state_contract_gcc13_O2 pc mds tga rsf dif sk ka
       kl mdr ko tlsb ea el ev /\
     ha <= 8 /\
     (1 <= ha /\ ha <= 7 ==> HL ha = EL ha s2n_hash_digest_sizes_gcc13_O2) /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 880)),sk + 880))
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
       ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; ka,kl] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            tlsb,libs2n_tls_size; ea,el; ka,kl;
            word_sub stackpointer (word(sk + 880)),sk + 880] /\
          (~(hs = word 0)
           ==> ALL (nonoverlapping
                     (word_sub stackpointer (word(sk + 880)),sk + 880))
                [sec,8; word_add cs (word s2n_cipher_suite__prf_alg),4;
                 hs,s2n_handshake_hashes_size] /\
               ALL (nonoverlapping (hs,s2n_handshake_hashes_size))
                [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
                 tlsb,libs2n_tls_size; ea,el; ka,kl;
                 conn,s2n_connection_size] /\
               val hs + s2n_handshake_hashes_size <= 2 EXP 64 /\
               ALL (\a. LENGTH(bss a) < 2 EXP 63) [1; 2; 3; 4; 5; 6; 7]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s =
               word(pc + s2n_server_hello_retry_recreate_transcript) /\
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
                         ALL (\a. read (memory :> bytes8
                               (word_add conn
                 (word(s2n_connection__handshake__required_hash_algs + a))))
                               s = rq a)
                             [1; 2; 3; 4; 5; 6] /\
                         s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss
                           wa wr s)) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__reset))) s =
               word(pc + s2n_evp_hash_reset) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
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
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_reset))) s =
               rsf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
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
                else
                  ?m'. read (memory :> bytes(ka,kl)) s = m' /\
                       s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                         (CONS (word 0)
                           (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)) m' /\
                       ((read X0 s = word 0 /\ 1 <= ha /\ ha <= 7 /\
                         s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx
                           (s2n_shrrt_bss_gcc13_O2 rq ha
                             (tls_message_hash (H ha) (bss ha)) bss) ha F s) \/
                        read X0 s = word 0xffffffff)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 880)),
                                      sk + 880);
                      memory :> bytes(hs,392);
                      memory :> bytes(word_add hs
                        (word s2n_handshake_hashes__hash_workspace),24);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The version on the theorems of the callees: the three contracts replaced  *)
(* by the hypotheses of the lemmas that give them (s2n_shrrt_callee_hyps     *)
(* sec, for the pointer sec to the connection's parameters; also for         *)
(* s2n_server_hello_retry_send_spec.ml). s2n_shrrt_replace_hyps stmt r       *)
(* replaces each antecedent c of stmt that r lists by the list for c (as     *)
(* s2n_cks_replace_hyps of s2n_client_key_share_parse_ecc_spec.ml), and      *)
(* S2N_SHRRT_CALLEES_TAC main lemmas proves the version from the theorem     *)
(* main and the lemmas.                                                      *)
(* ------------------------------------------------------------------------- *)

let s2n_shrrt_replace_hyps stmt r =
  let vs,bod = strip_forall stmt in
  let ant,con = dest_imp bod in
  let cjs = itlist (fun c acc -> (try assoc c r with Failure _ -> [c]) @ acc)
             (conjuncts ant) [] in
  let rec dedup l =
    match l with [] -> [] | h::t -> h :: dedup (filter (fun x -> x <> h) t) in
  let stmt' = list_mk_forall(vs,mk_imp(list_mk_conj(dedup cjs),con)) in
  if subset (frees stmt') (frees stmt) then stmt'
  else failwith "s2n_shrrt_replace_hyps: new free variables";;

let s2n_shrrt_nhyps t = length(conjuncts(lhand(snd(strip_forall t))));;

let s2n_shrrt_callee_hyps sec =
  map (fun (c,l) -> vsubst [sec,`sec:int64`] c,
                    map (vsubst [sec,`sec:int64`]) l)
  [`s2n_shrrt_keys_from_conn_contract_gcc13_O2 pc conn sec cs prf ha tga
     nwf sk ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb
     ea el ev`,
   [`evp_md_ctx_new_contract nwf ea el ev sk ka kl
      (mdr:num->int64->num->byte list->bool) (ko:num->K)`;
    `val(prf:int32) <= 8 ==> ha = EL (val prf) s2n_hmac_hash_algs_gcc13_O2`];
   `s2n_shrrt_keys_free_contract_gcc13_O2 pc tga fcf sk ka kl
     (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev`,
   [`evp_md_ctx_free_contract fcf ea el ev sk ka kl
      (mdr:num->int64->num->byte list->bool) (ko:num->K)`];
   `s2n_shrrt_reset_hash_state_contract_gcc13_O2 pc mds tga rsf dif sk ka
     kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev`,
   [`evp_md_ctx_reset_contract rsf ea el ev sk ka kl
      (mdr:num->int64->num->byte list->bool) (ko:num->K)`;
    `evp_digestinit_ex_contract dif ea el ev sk ka kl
      (mdr:num->int64->num->byte list->bool) (ko:num->K) mds`]];;

let S2N_SHRRT_CALLEES_TAC main lemmas =
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC(SPEC_ALL main) THEN
  ASM_REWRITE_TAC[] THEN RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
  REPEAT CONJ_TAC THEN
  FIRST (map (fun th -> MATCH_MP_TAC th THEN REWRITE_TAC[ALL] THEN
                        ASM_REWRITE_TAC[] THEN NO_TAC) lemmas);;

let S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  s2n_shrrt_replace_hyps
   S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
   (s2n_shrrt_callee_hyps `sec:int64`);;

let () = assert
  (s2n_shrrt_nhyps
    S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
   s2n_shrrt_nhyps
    S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT + 2);;

let S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SERVER_HELLO_RETRY_RECREATE_TRANSCRIPT_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
