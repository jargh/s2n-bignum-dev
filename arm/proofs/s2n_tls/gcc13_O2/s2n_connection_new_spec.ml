(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_new(mode) in the image: allocates and sets up a new        *)
(* connection (a struct s2n_connection of s2n_connection_size = 4280 bytes)  *)
(* for the 32-bit mode (S2N_SERVER 0 or S2N_CLIENT 1) and returns its        *)
(* address, or NULL if any step fails. In turn it                            *)
(*                                                                           *)
(*  - gets a block of 4280 bytes with s2n_alloc on a blob in its frame and   *)
(*    zeroes it with s2n_blob_zero: the block p is the connection;           *)
(*  - fetches the default configuration (s2n_fetch_default_config: one of    *)
(*    the three default configurations in the writable data, chosen by the   *)
(*    bytes data_s2n_use_default_tls13_config_flag and                       *)
(*    data_s2n_fips_mode_enabled, see s2n_cn_default_config_gcc13_O2) and    *)
(*    sets it with s2n_connection_set_config, which stores it at             *)
(*    s2n_connection__config and initializes the X.509 validator from it;    *)
(*  - stores the mode at s2n_connection__mode;                               *)
(*  - makes the stuffers alert_in (over the 2 bytes of alert_in_data),       *)
(*    header_in (over the 5 bytes of header_in_data) and                     *)
(*    client_ticket_to_decrypt (over the 138 bytes of ticket_ext_data) with  *)
(*    s2n_blob_init on the blob of the frame and s2n_stuffer_init;           *)
(*  - creates the PRF working space (s2n_prf_new: a block of 560 bytes, its  *)
(*    address at s2n_connection__prf_space) and the handshake hashes         *)
(*    (s2n_handshake_hashes_new: a block of 496 bytes, its address at        *)
(*    s2n_connection__handshake__hashes);                                    *)
(*  - makes the growable stuffers out, buffer_in and handshake.io empty      *)
(*    with s2n_stuffer_growable_alloc(.., 0) (no memory is allocated);       *)
(*  - starts the write timer (s2n_timer_start with the monotonic clock       *)
(*    callback of the configuration, which stores the time at                *)
(*    s2n_connection__write_timer);                                          *)
(*  - and finally wipes the connection with s2n_connection_wipe, which       *)
(*    resets it to its initial state (it keeps the configuration, the mode,  *)
(*    the PRF space and the handshake hashes, and may allocate further       *)
(*    blocks, such as the initial and secure crypto parameters).             *)
(*                                                                           *)
(* The result is the connection p if every step succeeds and NULL (0)        *)
(* otherwise; on failure the block of the connection, if it was allocated,   *)
(* is not freed. The statement says of the result what the callees' specs    *)
(* give: either it is 0, or it is the block p (live in the final state h'),  *)
(* with the mode stored and the PRF space and the handshake hashes live      *)
(* blocks whose addresses are in the connection. In both cases every block   *)
(* live at the start is live at the end with its contents cont.              *)
(*                                                                           *)
(* The allocator is as in s2n_connection_free_spec.ml (the contracts of      *)
(* utils/alloc_inblock.ml, since the connection is a live block that the     *)
(* callees write: the proof sees the allocator with the block carved out);   *)
(* alloc h 4280 = (p,h1) is the allocation of the connection. The functions  *)
(* of the C library, of AWS-LC and the clock callback have contracts (that   *)
(* of the clock has the slot of clock_gettime in the GOT, which holds cgf    *)
(* and which the default clock reads, as a fact of its precondition, as the  *)
(* statement). The                                                           *)
(* decoders of AWS-LC's region (ka,kl) are tied as in the specs of the       *)
(* callees (s2n_connection_free_spec.ml): each group of contracts has an     *)
(* other-decoder, which its calls keep, and the tie of each says which of    *)
(* the decoders of the objects it determines: ko for the digest contracts,   *)
(* kko for EVP_PKEY_free (whose calls change the key objects kv, so that kko *)
(* does not determine kv), xo, dho and ao for the X.509, DH and AEAD         *)
(* contracts.                                                                *)
(*                                                                           *)
(* What was wrong: the statements as first committed gave the digest         *)
(* contracts and the contract of EVP_PKEY_free the same other-decoder ko,    *)
(* with the tie that ko determines kv. A call of EVP_PKEY_free on a live key *)
(* changes kv and keeps ko, so that contract is false at every live key and  *)
(* the antecedents could hold only in a library in which no key object ever  *)
(* exists, which no real AWS-LC is: the theorems said nothing about the real *)
(* library. Found by agent a133, repaired on 2026-12-06 as in                *)
(* s2n_connection_free_spec.ml: the contract of EVP_PKEY_free has its own    *)
(* kko, with the tie of the key agreement group (xv, dhv, mdr, aeadv, blkv,  *)
(* cipv), and the tie of ko no longer mentions kv. The proofs use the        *)
(* contract at NULL keys only (a fresh connection has none).                 *)
(*                                                                           *)
(* Of the callees, s2n_connection_set_config and s2n_connection_wipe have no *)
(* spec files yet: statements for them, for the fresh connection of this     *)
(* function only, are assumed below (S2N_CN_SET_CONFIG_FRESH,                *)
(* S2N_CN_WIPE_FRESH); s2n_fetch_default_config (and its two leaf callees)   *)
(* is proved in the proof file.                                              *)
(*                                                                           *)
(* The function uses 80 bytes of stack for its frame (the saved registers    *)
(* and the blob at offset 56) and, below it, the stack of its callees, at    *)
(* most sk + 1664 bytes (s2n_connection_wipe): sk + 1744 bytes in all, which *)
(* must not contain the address 0.                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/utils/alloc_inblock.ml";;
needs "arm/proofs/s2n_tls/crypto_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_aead_contracts.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_zero_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_prf_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_growable_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_timer_start_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_dh_params_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_new"; "s2n_fetch_default_config";
   "s2n_use_default_tls13_config"; "s2n_is_in_fips_mode";
   "s2n_connection_set_config"; "s2n_connection_wipe"; "s2n_alloc";
   "s2n_blob_zero"; "s2n_blob_init"; "s2n_stuffer_init"; "s2n_prf_new";
   "s2n_handshake_hashes_new"; "s2n_stuffer_growable_alloc";
   "s2n_timer_start"; "s2n_connection_size"; "s2n_connection__config";
   "s2n_connection__mode"; "s2n_connection__write_timer";
   "s2n_connection__initial"; "s2n_connection__prf_space";
   "s2n_connection__header_in_data"; "s2n_connection__header_in";
   "s2n_connection__buffer_in"; "s2n_connection__in"; "s2n_connection__out";
   "s2n_connection__alert_in_data"; "s2n_connection__alert_in";
   "s2n_connection__handshake__io"; "s2n_connection__handshake__hashes";
   "s2n_connection__ticket_ext_data";
   "s2n_connection__client_ticket_to_decrypt";
   "s2n_connection__x509_validator"; "s2n_x509_validator__store_ctx";
   "s2n_x509_validator__cert_chain_from_wire";
   "s2n_x509_validator__crl_lookup_list"; "s2n_prf_working_space_size";
   "s2n_handshake_hashes_size"; "s2n_config_size";
   "s2n_config__monotonic_clock"; "s2n_config__monotonic_clock_ctx";
   "data_s2n_use_default_tls13_config_flag"; "data_s2n_fips_mode_enabled";
   "data_s2n_default_tls13_config"; "data_s2n_default_fips_config";
   "data_s2n_default_config"; "data_s_s2n_stack_traces_enabled";
   "data_s2n_mem_malloc_cb"; "data_s2n_mem_free_cb"; "data_initialized";
   "data_s2n_evp_hash"; "data_s2n_evp_mds"; "s2n_hash__init";
   "s2n_hash__update"; "s2n_hash__digest"; "s2n_hash__copy";
   "s2n_hash__reset"; "s2n_hash__free"; "s2n_evp_hash_init";
   "s2n_evp_hash_update"; "s2n_evp_hash_digest"; "s2n_evp_hash_copy";
   "s2n_evp_hash_reset"; "s2n_evp_hash_free"; "s2n_mem_malloc_no_mlock_impl";
   "s2n_mem_free_no_mlock_impl"; "got_malloc"; "got_free"; "got_memset";
   "got_memmove"; "got_memcpy"; "got_tls_get_addr"; "got_EVP_MD_CTX_new";
   "got_EVP_MD_CTX_free"; "got_EVP_MD_CTX_reset"; "got_EVP_DigestInit_ex";
   "got_EVP_MD_CTX_md"; "got_EVP_DigestUpdate"; "got_EVP_MD_CTX_size";
   "got_EVP_DigestFinal_ex"; "got_EVP_DigestFinalXOF";
   "got_EVP_MD_CTX_copy_ex"; "got_EVP_CIPHER_CTX_new"; "got_OPENSSL_malloc";
   "got_EVP_AEAD_CTX_zero"; "got_EVP_CIPHER_CTX_free";
   "got_EVP_AEAD_CTX_free"; "got_X509_STORE_CTX_new";
   "got_X509_STORE_CTX_free"; "got_OPENSSL_sk_new_null";
   "got_OPENSSL_sk_pop_free_ex"; "got_globdat_X509_free";
   "got_EVP_PKEY_free"; "got_DH_free"; "got_clock_gettime";
   "got_s2n_null_cipher_suite";
   "data_s2n_null_cipher_suite"; "libs2n_data"; "libs2n_data_size";
   "libs2n_size"; "libs2n_tls_size"; "tls_s2n_errno"];;

let () = assert
 (map layout
   ["s2n_connection_size"; "s2n_connection__config"; "s2n_connection__mode";
    "s2n_connection__write_timer"; "s2n_connection__initial";
    "s2n_connection__prf_space"; "s2n_connection__header_in_data";
    "s2n_connection__header_in"; "s2n_connection__buffer_in";
    "s2n_connection__in"; "s2n_connection__out";
    "s2n_connection__alert_in_data"; "s2n_connection__alert_in";
    "s2n_connection__handshake__io"; "s2n_connection__handshake__hashes";
    "s2n_connection__ticket_ext_data";
    "s2n_connection__client_ticket_to_decrypt";
    "s2n_connection__x509_validator"; "s2n_x509_validator__store_ctx";
    "s2n_x509_validator__cert_chain_from_wire";
    "s2n_x509_validator__crl_lookup_list"; "s2n_prf_working_space_size";
    "s2n_handshake_hashes_size"; "s2n_config_size";
    "s2n_config__monotonic_clock"; "s2n_config__monotonic_clock_ctx"] =
  [4280; 8; 92; 104; 168; 1608; 1624; 1632; 1672; 1712; 1752; 1808; 1816;
   1872; 1912; 3856; 4000; 3592; 8; 24; 40; 560; 496; 552; 88; 112]);;

(* ------------------------------------------------------------------------- *)
(* Short names for the fields of the X.509 validator of the connection (the  *)
(* store context, the certificate chain and the CRL lookup list).            *)
(* ------------------------------------------------------------------------- *)

install_layout
 ["s2n_cn_vctx",
  layout "s2n_connection__x509_validator" +
  layout "s2n_x509_validator__store_ctx";
  "s2n_cn_vch",
  layout "s2n_connection__x509_validator" +
  layout "s2n_x509_validator__cert_chain_from_wire";
  "s2n_cn_vcrl",
  layout "s2n_connection__x509_validator" +
  layout "s2n_x509_validator__crl_lookup_list"];;

let () = assert
 (map layout ["s2n_cn_vctx"; "s2n_cn_vch"; "s2n_cn_vcrl"] =
  [3600; 3616; 3632]);;

(* ------------------------------------------------------------------------- *)
(* The default configuration that s2n_fetch_default_config returns, for the  *)
(* bytes t13 (data_s2n_use_default_tls13_config_flag) and fips               *)
(* (data_s2n_fips_mode_enabled): the TLS 1.3 default configuration if bit 0  *)
(* of t13 is set, otherwise the FIPS one if bit 0 of fips is set, and        *)
(* otherwise the plain default configuration.                                *)
(* ------------------------------------------------------------------------- *)

let s2n_cn_default_config_gcc13_O2 = new_definition
 `s2n_cn_default_config_gcc13_O2 (pc:num) (t13:byte) (fips:byte) =
    if bit 0 t13 then word(pc + data_s2n_default_tls13_config):int64
    else if bit 0 fips then word(pc + data_s2n_default_fips_config)
    else word(pc + data_s2n_default_config)`;;

(* ------------------------------------------------------------------------- *)
(* An empty growable stuffer at st, as s2n_stuffer_growable_alloc(st, 0)     *)
(* leaves it: an empty blob (data NULL, size and allocated 0, flags 0), the  *)
(* cursors and the high water mark 0, and the flags byte 3 (alloced and      *)
(* growable).                                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_cn_empty_growable_gcc13_O2 = new_definition
 `s2n_cn_empty_growable_gcc13_O2 (st:int64) (s:armstate) <=>
    read (memory :> bytes64 st) s = word 0 /\
    read (memory :> bytes32(word_add st (word 8))) s = word 0 /\
    read (memory :> bytes32(word_add st (word 12))) s = word 0 /\
    read (memory :> bytes8(word_add st (word 16))) s = word 0 /\
    read (memory :> bytes32(word_add st (word 24))) s = word 0 /\
    read (memory :> bytes32(word_add st (word 28))) s = word 0 /\
    read (memory :> bytes32(word_add st (word 32))) s = word 0 /\
    read (memory :> bytes8(word_add st (word 36))) s = word 3`;;

(* ------------------------------------------------------------------------- *)
(* s2n_connection_set_config(conn, config) for a fresh connection: the 4280  *)
(* bytes of conn are 0 except the mode at 92, the 32-bit word at 2036 and    *)
(* the 16-bit word at 2064 (the fields that s2n_connection_wipe sets before  *)
(* it calls the function). The function stores the configuration config at   *)
(* s2n_connection__config, initializes the connection's X.509 validator      *)
(* from the configuration's trust store (s2n_x509_validator_init, see its    *)
(* spec: a new store context ctx and a new certificate chain ch of AWS-LC,   *)
(* or no store context when the configuration skips X.509 validation; the    *)
(* CRL lookup list is NULL), copies the verify-host callback and its data    *)
(* from the configuration, and sets flags and limits from it (the maximum    *)
(* fragment length at 2064 and the halfword at 4116, the PSK mode at 1544    *)
(* and bits of the flags word at 0; bits 0, 7 and 8 of the flags, the corked *)
(* I/O and the managed I/O bits, are not set). On a failure (a certificate   *)
(* that the security policy rejects, several default certificates for a      *)
(* client, an allocation failure of AWS-LC, ...) the error is reported and   *)
(* the result is -1, otherwise the result is 0. The function writes only the *)
(* fields of the connection listed in the frame, the thread-local block,     *)
(* AWS-LC's region and its stack: 192 bytes for its frame and below it that  *)
(* of its callees, sk + 176 at most for a fresh connection                   *)
(* (s2n_x509_validator_wipe), within sk + 400 in all. The statement is       *)
(* assumed: a spec file of the function is still to be written.              *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_SET_CONFIG_FRESH_STMT =
 `!conn config mode v1 v2 m pc returnaddress stackpointer xnf snf xcf xpf x9f
   sk ka kl (xv:num->int64->x509_obj option) (xo:num->K) tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     x509_store_ctx_new_contract xnf ea el ev sk ka kl xv xo /\
     openssl_sk_new_null_contract snf ea el ev sk ka kl xv xo /\
     x509_store_ctx_free_contract xcf ea el ev sk ka kl xv xo /\
     openssl_sk_pop_free_ex_contract xpf ea el ev sk ka kl xv xo pc x9f /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 400)),sk + 400))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (conn,s2n_connection_size))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word(sk + 400)),sk + 400;
          tlsb,libs2n_tls_size; ea,el; ka,kl] /\
     ALL (nonoverlapping (config,s2n_config_size))
         [word pc,libs2n_size; word_sub stackpointer (word(sk + 400)),sk + 400;
          conn,s2n_connection_size; tlsb,libs2n_tls_size; ka,kl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_set_config) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = config /\
               read (memory :> bytes(conn,92)) s = 0 /\
               read (memory :> bytes32(word_add conn (word 92))) s = mode /\
               read (memory :> bytes(word_add conn (word 96),1940)) s = 0 /\
               read (memory :> bytes32(word_add conn (word 2036))) s = v1 /\
               read (memory :> bytes(word_add conn (word 2040),24)) s = 0 /\
               read (memory :> bytes16(word_add conn (word 2064))) s = v2 /\
               read (memory :> bytes(word_add conn (word 2066),2214)) s = 0 /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_new))) s =
               xnf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_new_null))) s =
               snf /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_free))) s =
               xcf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_pop_free_ex)))
                    s = xpf /\
               read (memory :> bytes64(word(pc + got_globdat_X509_free))) s =
               x9f /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m)
          (\s. read PC s = returnaddress /\
               (read X0 s = word 0xffffffff \/
                read X0 s = word 0 /\
                read (memory :> bytes64(word_add conn
                       (word s2n_connection__config))) s = config /\
                (?fl. read (memory :> bytes32 conn) s = fl /\
                      ~bit 0 fl /\ ~bit 7 fl /\ ~bit 8 fl) /\
                (?ctx ch m'.
                   read (memory :> bytes64(word_add conn (word s2n_cn_vctx)))
                        s = ctx /\
                   read (memory :> bytes64(word_add conn (word s2n_cn_vch)))
                        s = ch /\
                   read (memory :> bytes64(word_add conn (word s2n_cn_vcrl)))
                        s = word 0 /\
                   read (memory :> bytes(ka,kl)) s = m' /\
                   (ctx = word 0 \/ xv m' ctx = SOME X509_store_ctx) /\
                   (ch = word 0 \/ ?n. xv m' ch = SOME(X509_cert_stack n)) /\
                   x509_frame xv xo m [ctx; ch] m')))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(conn,4);
                      memory :> bytes(word_add conn (word 8),8);
                      memory :> bytes(word_add conn (word 1544),4);
                      memory :> bytes(word_add conn (word 2064),2);
                      memory :> bytes(word_add conn (word 3592),56);
                      memory :> bytes(word_add conn (word 3768),17);
                      memory :> bytes(word_add conn (word 4116),2);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(word_sub stackpointer (word(sk + 400)),
                                      sk + 400)])`;;

let S2N_CN_SET_CONFIG_FRESH = assume_spec S2N_CN_SET_CONFIG_FRESH_STMT;;

(* ------------------------------------------------------------------------- *)
(* s2n_connection_wipe(conn) for the connection as s2n_connection_new has    *)
(* made it before the call (a block of the allocator, here apart from the    *)
(* owned regions as in the specs of the other callees: the proof of          *)
(* s2n_connection_new uses it in the model with the block carved out):       *)
(*                                                                           *)
(*  - the configuration config at 8, the mode at 92, bits 0, 7 and 8 of the  *)
(*    flags word at 0 clear (no corked or managed I/O);                      *)
(*  - the PRF working space p1 at s2n_connection__prf_space, a live block of *)
(*    560 bytes holding the HMAC state of the algorithm 0 with the empty key *)
(*    (s2n_hmac_state_gcc13_O2, see s2n_hmac_new_spec.ml), and the handshake *)
(*    hashes p2 at s2n_connection__handshake__hashes, a live block of 496    *)
(*    bytes holding fresh hash states (s2n_handshake_hashes_gcc13_O2, see    *)
(*    s2n_handshake_hashes_new_spec.ml);                                     *)
(*  - the X.509 validator with the store context ctx and the chain ch of     *)
(*    AWS-LC (or NULL) and no CRL lookup list;                               *)
(*  - the stuffers alert_in, header_in and client_ticket_to_decrypt over     *)
(*    their arrays in the connection, with cursors 0 and no flags; the       *)
(*    growable stuffers out, buffer_in and handshake.io empty (flags byte    *)
(*    3); the stuffers in and post_handshake.in and the blobs and pointers   *)
(*    that the function releases all 0: no key, no DH parameters, no key     *)
(*    shares or KEM parameters, no client certificate chain or CT response   *)
(*    (the kex_params at 592 to 1032 and the handshake_params at 1032 to     *)
(*    1152), no crypto parameters (initial and secure at 168 and 176), no    *)
(*    PSK list (1552 to 1584), no async offload operation (3648 to 3768), no *)
(*    client ticket or session secret (3792 to 3856), no status response,    *)
(*    QUIC transport parameters or raw ClientHello (2648 to 2776), no        *)
(*    overridden protocols, cookie or certificate authorities (4040 to 4112) *)
(*    and no early data context (4128 to 4152).                              *)
(*                                                                           *)
(* The function wipes the hashes and the PRF space, releases the (absent)    *)
(* keys, PSKs and blobs, allocates the initial and secure crypto parameters  *)
(* and the buffer of handshake.io, zeroes the connection and sets it up      *)
(* again (the configuration with s2n_connection_set_config, the mode, the    *)
(* saved stuffers, the PRF space and the hashes), and returns 0, or -1 if a  *)
(* step fails. It frees no block: every block live before is live after,     *)
(* and the live blocks other than p1 and p2 (which are wiped) keep their     *)
(* contents cont. On success the mode, p1 and p2 are in the connection. The  *)
(* frame is the connection, the thread-local block, AWS-LC's region, the     *)
(* owned regions and its stack: 432 bytes for its frame and below it that of *)
(* its callees, sk + 1232 at most (s2n_crypto_parameters_new), sk + 1664 in  *)
(* all. The hypotheses are the contracts of the functions its callees call   *)
(* (the digest contracts have the other-decoder ko, EVP_PKEY_free its own    *)
(* kko, see the header) and the GOT slot of s2n_null_cipher_suite, which     *)
(* s2n_crypto_parameters_wipe reads.                                         *)
(* The statement is assumed: a spec file of the function is still to be      *)
(* written.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_WIPE_FRESH_STMT =
 `!conn config mode fl ctx ch p1 ictx ikctx octx okctx p2 hctx ab hb tb
   mds (H:num->byte list->byte list) HL m h cont pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free fm ff sk tga
   msf mmf mcf nwf fcf rsf dif mdf duf szf fnf xof cpf ccf mlf zf cff aff xnf
   snf xcf xpf x9f pkf dff ka kl (mdr:num->int64->num->byte list->bool)
   (ko:num->K) (aeadv:num->int64->(num#byte list)option)
   (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
   (xv:num->int64->x509_obj option) (xo:num->K)
   (kv:num->int64->kex_obj option) (dhv:num->int64->bool) (dho:num->K)
   tlsb ea el ev (kko:num->K).
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     memcpy_contract mcf ea el ev /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_reset_contract rsf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xof ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     evp_cipher_ctx_new_contract ccf ea el ev sk ka kl aeadv blkv cipv ao /\
     openssl_malloc_contract mlf ea el ev sk ka kl aeadv blkv cipv ao /\
     evp_aead_ctx_zero_contract zf ea el ev sk ka kl aeadv blkv cipv ao /\
     evp_cipher_ctx_free_contract cff ea el ev sk ka kl aeadv blkv cipv ao /\
     evp_aead_ctx_free_contract aff ea el ev sk ka kl aeadv blkv cipv ao /\
     x509_store_ctx_new_contract xnf ea el ev sk ka kl xv xo /\
     openssl_sk_new_null_contract snf ea el ev sk ka kl xv xo /\
     x509_store_ctx_free_contract xcf ea el ev sk ka kl xv xo /\
     openssl_sk_pop_free_ex_contract xpf ea el ev sk ka kl xv xo pc x9f /\
     evp_pkey_free_contract pkf ea el ev sk ka kl kv kko /\
     dh_free_contract dff ea el ev sk ka kl dhv dho /\
     (!m1 m2. ko m1 = ko m2
              ==> xv m1 = xv m2 /\ dhv m1 = dhv m2 /\
                  aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. kko m1 = kko m2
              ==> xv m1 = xv m2 /\ dhv m1 = dhv m2 /\ mdr m1 = mdr m2 /\
                  aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. xo m1 = xo m2
              ==> kv m1 = kv m2 /\ dhv m1 = dhv m2 /\ mdr m1 = mdr m2 /\
                  aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. dho m1 = dho m2
              ==> kv m1 = kv m2 /\ xv m1 = xv m2 /\ mdr m1 = mdr m2 /\
                  aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ao m1 = ao m2
              ==> mdr m1 = mdr m2 /\ xv m1 = xv m2 /\ kv m1 = kv m2 /\
                  dhv m1 = dhv m2) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 1664)),sk + 1664]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1664)),sk + 1664))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 1664)),sk + 1664] /\
     ALL (nonoverlapping (config,s2n_config_size))
      [word pc,libs2n_size; word_sub stackpointer (word(sk + 1664)),sk + 1664;
       conn,s2n_connection_size; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (config,s2n_config_size)) regions /\
     ~bit 0 fl /\ ~bit 7 fl /\ ~bit 8 fl /\
     (ctx = word 0 \/ xv m ctx = SOME X509_store_ctx) /\
     (ch = word 0 \/ ?n. xv m ch = SOME(X509_cert_stack n)) /\
     ~(p1 = word 0) /\ MEM (p1,s2n_prf_working_space_size) (live h) /\
     ~(p2 = word 0) /\ MEM (p2,s2n_handshake_hashes_size) (live h) /\
     s2n_blobv_data ab = word_add conn (word s2n_connection__alert_in_data) /\
     s2n_blobv_size ab = word 2 /\ s2n_blobv_alloc ab = word 0 /\
     ~bit 0 (s2n_blobv_flags ab) /\
     s2n_blobv_data hb = word_add conn (word s2n_connection__header_in_data) /\
     s2n_blobv_size hb = word 5 /\ s2n_blobv_alloc hb = word 0 /\
     ~bit 0 (s2n_blobv_flags hb) /\
     s2n_blobv_data tb =
     word_add conn (word s2n_connection__ticket_ext_data) /\
     s2n_blobv_size tb = word 138 /\ s2n_blobv_alloc tb = word 0 /\
     ~bit 0 (s2n_blobv_flags tb)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes32 conn) s = fl /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__config))) s = config /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__mode))) s = mode /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__initial),16)) s = 0 /\
               read (memory :> bytes(word_add conn (word 592),560)) s = 0 /\
               read (memory :> bytes(word_add conn (word 1552),32)) s = 0 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__prf_space))) s = p1 /\
               s2n_hmac_state_gcc13_O2 pc mds mdr H m p1 ictx ikctx octx
                 okctx 0 [] [] s /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__header_in),24)) s = hb /\
               read (memory :> bytes32(word_add conn (word 1656))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn (word 1660))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn (word 1664))) s =
               word 0 /\
               ~bit 0 (read (memory :> bytes8(word_add conn (word 1668))) s) /\
               ~bit 1 (read (memory :> bytes8(word_add conn (word 1668))) s) /\
               ~bit 2 (read (memory :> bytes8(word_add conn (word 1668))) s) /\
               s2n_cn_empty_growable_gcc13_O2
                 (word_add conn (word s2n_connection__buffer_in)) s /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__in),40)) s = 0 /\
               s2n_cn_empty_growable_gcc13_O2
                 (word_add conn (word s2n_connection__out)) s /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__alert_in),24)) s = ab /\
               read (memory :> bytes32(word_add conn (word 1840))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn (word 1844))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn (word 1848))) s =
               word 0 /\
               ~bit 0 (read (memory :> bytes8(word_add conn (word 1852))) s) /\
               ~bit 1 (read (memory :> bytes8(word_add conn (word 1852))) s) /\
               ~bit 2 (read (memory :> bytes8(word_add conn (word 1852))) s) /\
               s2n_cn_empty_growable_gcc13_O2
                 (word_add conn (word s2n_connection__handshake__io)) s /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__hashes))) s = p2 /\
               s2n_handshake_hashes_gcc13_O2 pc mds mdr m p2 hctx (\a. []) 0
                 T s /\
               read (memory :> bytes(word_add conn (word 2648),128)) s = 0 /\
               read (memory :> bytes64(word_add conn (word s2n_cn_vctx))) s =
               ctx /\
               read (memory :> bytes64(word_add conn (word s2n_cn_vch))) s =
               ch /\
               read (memory :> bytes64(word_add conn (word s2n_cn_vcrl))) s =
               word 0 /\
               read (memory :> bytes(word_add conn (word 3648),120)) s = 0 /\
               read (memory :> bytes(word_add conn (word 3792),64)) s = 0 /\
               read (memory :> bytes(word_add conn
                      (word s2n_connection__client_ticket_to_decrypt),24)) s =
               tb /\
               read (memory :> bytes32(word_add conn (word 4024))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn (word 4028))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn (word 4032))) s =
               word 0 /\
               ~bit 0 (read (memory :> bytes8(word_add conn (word 4036))) s) /\
               ~bit 1 (read (memory :> bytes8(word_add conn (word 4036))) s) /\
               ~bit 2 (read (memory :> bytes8(word_add conn (word 4036))) s) /\
               read (memory :> bytes(word_add conn (word 4040),72)) s = 0 /\
               read (memory :> bytes(word_add conn (word 4128),24)) s = 0 /\
               read (memory :> bytes(word_add conn (word 4160),40)) s = 0 /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_reset))) s =
               rsf /\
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
               xof /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_new))) s =
               ccf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_malloc))) s =
               mlf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_zero))) s =
               zf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_free))) s =
               aff /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_new))) s =
               xnf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_new_null))) s =
               snf /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_free))) s =
               xcf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_pop_free_ex)))
                    s = xpf /\
               read (memory :> bytes64(word(pc + got_globdat_X509_free))) s =
               x9f /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pkf /\
               read (memory :> bytes64(word(pc + got_DH_free))) s = dff /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher_suite)))
                 s = word(pc + data_s2n_null_cipher_suite) /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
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
                      (word(pc + data_s2n_evp_hash + s2n_hash__reset))) s =
               word(pc + s2n_evp_hash_reset) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b (live h) ==> MEM b (live h')) /\
                     ALL (\blk. read (memory :> bytes blk) s = cont blk)
                         (FILTER (\(q,n). ~(q = p1) /\ ~(q = p2)) (live h))) /\
               (read X0 s = word 0xffffffff \/
                read X0 s = word 0 /\
                read (memory :> bytes32(word_add conn
                       (word s2n_connection__mode))) s = mode /\
                read (memory :> bytes64(word_add conn
                       (word s2n_connection__prf_space))) s = p1 /\
                read (memory :> bytes64(word_add conn
                       (word s2n_connection__handshake__hashes))) s = p2))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(word_sub stackpointer (word(sk + 1664)),
                                      sk + 1664)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_CN_WIPE_FRESH = assume_spec S2N_CN_WIPE_FRESH_STMT;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!mode t13 fips clk cctx fr frl h cont p h1 mds (H:num->byte list->byte list)
   HL m pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff sk tga msf mmf mcf nwf
   fcf rsf dif mdf duf szf fnf xof cpf ccf mlf zf cff aff xnf snf xcf xpf x9f
   pkf dff ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
   (cipv:num->int64->C option) (ao:num->L) (xv:num->int64->x509_obj option)
   (xo:num->K) (kv:num->int64->kex_obj option) (dhv:num->int64->bool)
   (dho:num->K) tlsb ea el ev (kko:num->K) cgf.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract_ib fm ea el ev sk regions heap_repr live alloc /\
     free_contract_ib ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     memcpy_contract mcf ea el ev /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_reset_contract rsf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xof ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     evp_cipher_ctx_new_contract ccf ea el ev sk ka kl aeadv blkv cipv ao /\
     openssl_malloc_contract mlf ea el ev sk ka kl aeadv blkv cipv ao /\
     evp_aead_ctx_zero_contract zf ea el ev sk ka kl aeadv blkv cipv ao /\
     evp_cipher_ctx_free_contract cff ea el ev sk ka kl aeadv blkv cipv ao /\
     evp_aead_ctx_free_contract aff ea el ev sk ka kl aeadv blkv cipv ao /\
     x509_store_ctx_new_contract xnf ea el ev sk ka kl xv xo /\
     openssl_sk_new_null_contract snf ea el ev sk ka kl xv xo /\
     x509_store_ctx_free_contract xcf ea el ev sk ka kl xv xo /\
     openssl_sk_pop_free_ex_contract xpf ea el ev sk ka kl xv xo pc x9f /\
     evp_pkey_free_contract pkf ea el ev sk ka kl kv kko /\
     dh_free_contract dff ea el ev sk ka kl dhv dho /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev fr frl cctx cgf /\
     (!m1 m2. ko m1 = ko m2
              ==> xv m1 = xv m2 /\ dhv m1 = dhv m2 /\
                  aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. kko m1 = kko m2
              ==> xv m1 = xv m2 /\ dhv m1 = dhv m2 /\ mdr m1 = mdr m2 /\
                  aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. xo m1 = xo m2
              ==> kv m1 = kv m2 /\ dhv m1 = dhv m2 /\ mdr m1 = mdr m2 /\
                  aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. dho m1 = dho m2
              ==> kv m1 = kv m2 /\ xv m1 = xv m2 /\ mdr m1 = mdr m2 /\
                  aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ao m1 = ao m2
              ==> mdr m1 = mdr m2 /\ xv m1 = xv m2 /\ kv m1 = kv m2 /\
                  dhv m1 = dhv m2) /\
     alloc h s2n_connection_size = (p,h1) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; fr,frl;
       word_sub stackpointer (word(sk + 1744)),sk + 1744]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1744)),sk + 1744))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; fr,frl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl; fr,frl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       fr,frl] /\
     ALL (nonoverlapping (fr,frl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_new) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read W0 s = mode /\
               read (memory :> bytes8
                      (word(pc + data_s2n_use_default_tls13_config_flag))) s =
               t13 /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
               read (memory :> bytes64(word_add
                      (s2n_cn_default_config_gcc13_O2 pc t13 fips)
                      (word s2n_config__monotonic_clock))) s = clk /\
               read (memory :> bytes64(word_add
                      (s2n_cn_default_config_gcc13_O2 pc t13 fips)
                      (word s2n_config__monotonic_clock_ctx))) s = cctx /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_reset))) s =
               rsf /\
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
               xof /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_new))) s =
               ccf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_malloc))) s =
               mlf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_zero))) s =
               zf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_free))) s =
               aff /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_new))) s =
               xnf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_new_null))) s =
               snf /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_free))) s =
               xcf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_pop_free_ex)))
                    s = xpf /\
               read (memory :> bytes64(word(pc + got_globdat_X509_free))) s =
               x9f /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pkf /\
               read (memory :> bytes64(word(pc + got_DH_free))) s = dff /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher_suite)))
                 s = word(pc + data_s2n_null_cipher_suite) /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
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
                      (word(pc + data_s2n_evp_hash + s2n_hash__reset))) s =
               word(pc + s2n_evp_hash_reset) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h) /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b (live h) ==> MEM b (live h')) /\
                     (read X0 s = word 0 \/
                      read X0 s = p /\ ~(p = word 0) /\
                      MEM (p,s2n_connection_size) (live h') /\
                      read (memory :> bytes32(word_add p
                             (word s2n_connection__mode))) s = mode /\
                      (?p1 p2.
                         read (memory :> bytes64(word_add p
                                (word s2n_connection__prf_space))) s = p1 /\
                         MEM (p1,s2n_prf_working_space_size) (live h') /\
                         read (memory :> bytes64(word_add p
                                (word s2n_connection__handshake__hashes))) s =
                         p2 /\
                         MEM (p2,s2n_handshake_hashes_size) (live h')))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl); memory :> bytes(fr,frl);
                      memory :> bytes(word_sub stackpointer (word(sk + 1744)),
                                      sk + 1744)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_CONNECTION_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CONNECTION_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
