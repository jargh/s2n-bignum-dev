(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The environment of the top-level theorem: the primitives of the RFC side  *)
(* built from the parameters of the contracts of the library (s2n_prims_of), *)
(* the contracts of AWS-LC and of the C library for the imports of the image *)
(* (the s2n_lib_ definitions), the heap and the apartness of the regions,    *)
(* the fairness of the callbacks (s2n_recv_contract_of1,                     *)
(* s2n_send_contract_of1 of s2n_io_fair.ml: the two flags fair_r and         *)
(* fair_w), and the bundle s2n_srv_env_hyp that the step theorem and the run *)
(* lemma assume.                                                             *)
(*                                                                           *)
(* A DEPLOYMENT ASSUMPTION (H-AWSLC, below s2n_srv_apart_fixed): the         *)
(* contracts of AWS-LC keep all its objects in one region (ka,kl) apart from *)
(* the allocator's regions, which holds of a deployment where AWS-LC has an  *)
(* allocator of its own and not of the default build, where it allocates     *)
(* from the same heap as s2n-tls: for that build the hypotheses of the       *)
(* theorem cannot be met and the theorem says nothing about it.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_mem.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_io_fair.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_public_random_contract_ek.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_lib_vc_hvc_spec.ml";;

let () = ignore(layout "s2n_public_random");;

(* ------------------------------------------------------------------------- *)
(* H-SK: THE TWO WINDOWS OF THE LIBRARY'S STACK (the only place of the two   *)
(* numerals: the definitions below are built with them). A contract of a     *)
(* library function (AWS-LC, the allocator, the C library) says that a call  *)
(* uses at most a window of bytes below its stack pointer and changes       *)
(* nothing else of the stack. A contract at a window gives the contract at   *)
(* every larger window, not at a smaller one, and some statements of the     *)
(* committed specs need their contracts at a window that is fixed by their   *)
(* own stack numerals (the key share callback and what it calls, the record  *)
(* layer, the lookup in the domain-name map). So the environment has two     *)
(* windows, both hypotheses about the image that are measured on the code    *)
(* and not proved here (the figures of the review, with lazy binding of the  *)
(* imports, the worst case):                                                 *)
(*  - s2n_skw = 3072, the SMALL class: the digest and AEAD functions, the    *)
(*    allocator and the functions of the key share callback; they use up to  *)
(*    about 2100 bytes (the decoding of a point of a key share), 1700 (an    *)
(*    AEAD seal) and 1200 (a digest); the conjunct s2n_lib_small of the      *)
(*    library part of the environment has their contracts at this window;    *)
(*  - s2n_skmax = 24576, the bound of the parameter sk of the BIG class (the *)
(*    contracts of s2n_lib_prims: signing, key agreement, KEM, X.509 and the *)
(*    other functions, and the small ones again at sk): the sender side is   *)
(*    generic in sk <= s2n_skmax; the largest users are ECDSA (2600 to       *)
(*    5200), the derivation of a shared secret (up to 5900), RSA-PSS (18700) *)
(*    and the encapsulation of ML-KEM-1024 (23800).                          *)
(* ------------------------------------------------------------------------- *)

let s2n_skw = 3072;;
let s2n_skmax = 24576;;

(* ------------------------------------------------------------------------- *)
(* The primitives of the RFC side from the parameters of the contracts: the  *)
(* signature of the content c by the key k under the TLS scheme ss is what   *)
(* the signing contracts give: SIGN of the context of the key, the digest of *)
(* the scheme, the PSS padding (6) and the salt length of the digest (-1)    *)
(* for RSASSA-PSS and the defaults dps k of the key otherwise               *)
(* (s2n_pkey_evp_sign_ctx_gcc13_O2), for the digest H of c, and some random  *)
(* choices r. The validity of a key share entry is that of the image: the    *)
(* length of the share of the group and the library's verdict ptv (below).   *)
(* ------------------------------------------------------------------------- *)

let tls_scheme_halg = new_definition
 `tls_scheme_halg (ss:int16) =
    if ss = word 0x0403 \/ ss = word 0x0804 \/ ss = word 0x0809 then 4
    else if ss = word 0x0503 \/ ss = word 0x0805 \/ ss = word 0x080a then 5
    else if ss = word 0x0603 \/ ss = word 0x0806 \/ ss = word 0x080b then 6
    else 0`;;

let tls_scheme_pss = new_definition
 `tls_scheme_pss (ss:int16) <=>
    ss = word 0x0804 \/ ss = word 0x0805 \/ ss = word 0x0806 \/
    ss = word 0x0809 \/ ss = word 0x080a \/ ss = word 0x080b`;;

let tls_sigf_of = new_definition
 `tls_sigf_of (H:tls_hashf)
              (SIGN:evp_sign_ctx->byte list->num->byte list)
              (dps:num->int32#int32) : tls_sigf =
    \k ss c sg. ?r. sg = SIGN (Evp_sign_ctx k (tls_scheme_halg ss)
                                (if tls_scheme_pss ss then word 6
                                 else FST(dps k))
                                (if tls_scheme_pss ss then word 0xffffffff
                                 else SND(dps k)))
                              (H (tls_scheme_halg ss) c) r`;;

(* The size of the key share entry of a group (its NID): the share_size of   *)
(* the curve in the image's table (32 for x25519, 65, 97 and 133 for the     *)
(* NIST curves, uncompressed points), which the image checks before it hands *)
(* the bytes to the library.                                                 *)

let tls_nid_share_size = new_definition
 `tls_nid_share_size (nid:num) =
    if nid = 948 then 32 else if nid = 415 then 65
    else if nid = 715 then 97 else if nid = 716 then 133 else 0`;;

let s2n_prims_of = new_definition
 `s2n_prims_of (H:tls_hashf) (SEAL:tls_sealf) (OPEN:tls_openf)
               (pub:tls_pubf) (pt:tls_ptf) (dh:tls_dhf)
               (ptv:num->byte list->bool)
               (SIGN:evp_sign_ctx->byte list->num->byte list)
               (dps:num->int32#int32) =
    TlsPrims H SEAL OPEN pub pt dh
      (\nid bs. LENGTH bs = tls_nid_share_size nid /\ ptv nid bs)
      (tls_sigf_of H SIGN dps)`;;

(* The verdict of the library on a key share entry (RFC 8446, 4.2.8.2: an    *)
(* invalid entry is an illegal_parameter error; the image instead ignores    *)
(* the entry and goes on): EVP_PKEY_set1_tls_encodedpoint(pkey, bytes), for  *)
(* a key with the parameters of the group g and a share of the size of the   *)
(* group, succeeds (1) exactly when ptv g bytes, the point being valid. This *)
(* is stronger than the contract of crypto_kex_contracts.ml, which lets any  *)
(* call fail, and than a real AWS-LC when an allocation fails: the claim     *)
(* assumes no resource failure in decoding a share (section 8, H-NOFAIL).    *)

let s2n_ptv_contract = new_definition
 `s2n_ptv_contract (f:int64) (ea:int64) (el:num) (ev:num) (sk:num)
     (ka:int64) (kl:num) (kv:num->int64->kex_obj option)
     (ptv:num->byte list->bool) <=>
    !pkey inp len bs m g stackpointer returnaddress.
        aligned 16 stackpointer /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ea,el) /\
        nonoverlapping (word_sub stackpointer (word sk),sk) (ka,kl) /\
        nonoverlapping (ka,kl) (ea,el) /\
        kv m pkey = SOME(Kex_pkey(Evp_pkey_params g)) /\
        val len = tls_nid_share_size g
        ==> ensures arm
             (\s. read PC s = f /\
                  read SP s = stackpointer /\
                  read X30 s = returnaddress /\
                  C_ARGUMENTS [pkey; inp; len] s /\
                  read (memory :> bytelist(inp,val len)) s = bs /\
                  read (memory :> bytes(ea,el)) s = ev /\
                  read (memory :> bytes(ka,kl)) s = m)
             (\s. read PC s = returnaddress /\
                  ?r. read X0 s = r /\
                      (word_zx r:int32 = word 1 <=> ptv g bs))
             (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
              MAYCHANGE [X18; X30] ,,
              MAYCHANGE [memory :> bytes(word_sub stackpointer (word sk),sk);
                         memory :> bytes(ka,kl)])`;;

(* The length law of an AEAD: the sealed text is the plaintext and the tag   *)
(* (16 bytes for AES-GCM and ChaCha20-Poly1305): hypothesis on SEAL (the     *)
(* contract of EVP_AEAD_CTX_seal gives no length). OPEN inverting SEAL is    *)
(* not needed by the statements (only by the witnesses).                     *)

let s2n_aead_len_law = new_definition
 `s2n_aead_len_law (SEAL:tls_sealf) <=>
    !a k n aad p. LENGTH(SEAL a k n aad p) = LENGTH p + 16`;;

(* The lengths of the digests: the algorithms 1 to 8 of s2n-tls (MD5, SHA-1, *)
(* SHA-224, SHA-256, SHA-384, SHA-512, MD5_SHA1 and SHAKE256 with 64 bytes   *)
(* of output) have the lengths of s2n_hash_digest_sizes_gcc13_O2 (hypothesis *)
(* on HL: the contracts only say that the digests of H have the length HL).  *)

let s2n_hash_sizes_law = new_definition
 `s2n_hash_sizes_law (HL:num->num) <=>
    HL 1 = 16 /\ HL 2 = 20 /\ HL 3 = 28 /\ HL 4 = 32 /\ HL 5 = 48 /\
    HL 6 = 64 /\ HL 7 = 36 /\ HL 8 = 64`;;

(* D1b-xiv (a205): the digests of the algorithms 1 to 7 of H have the        *)
(* lengths HL (the contracts of the digest group give the length of the      *)
(* digest only for the calls that succeed, and the transcript after a        *)
(* HelloRetryRequest has 4 + LENGTH (H a CH1) bytes of the first hello).     *)

let s2n_hfr_hlaw = new_definition
 `s2n_hfr_hlaw (H:tls_hashf) (HL:num->num) <=>
    !a x. 1 <= a /\ a <= 7 ==> LENGTH (H a x) = HL a`;;

(* D1b-xv (a205): the hash function of the library has the digests of the   *)
(* empty string at the algorithms 4 (SHA-256) and 5 (SHA-384) of             *)
(* s2n_hash_algorithm: the bytes that s2n_init stores in the data of the     *)
(* image (s2n_lib_init, toplevel_mem.ml) are those digests, so that          *)
(* s2n_tls13_empty_digests_gcc13_O2 (the hypothesis of the key schedule      *)
(* functions that derive a secret without context) follows from the          *)
(* environment and the state. The fact is about the function H alone (the    *)
(* environment of the library has no state); the memory fact is in the       *)
(* state part of the environment.                                            *)

let s2n_hfr_empty_digests = new_definition
 `s2n_hfr_empty_digests (H:tls_hashf) <=>
    H 4 [] = s2n_empty_digest_sha256 /\ H 5 [] = s2n_empty_digest_sha384`;;

(* ------------------------------------------------------------------------- *)
(* The contracts of the digest group, for the imports at imp "NAME".         *)
(* ------------------------------------------------------------------------- *)

let s2n_lib_digest = new_definition
 `s2n_lib_digest (imp:string->int64) (ea:int64) (el:num) (ev:num) (sk:num)
    (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool) (mo:num->K)
    (mds:num->int64) (H:tls_hashf) (HL:num->num) <=>
    evp_md_ctx_new_contract (imp "EVP_MD_CTX_new") ea el ev sk ka kl mdr mo /\
    evp_md_ctx_free_contract (imp "EVP_MD_CTX_free") ea el ev sk ka kl mdr
      mo /\
    evp_md_ctx_reset_contract (imp "EVP_MD_CTX_reset") ea el ev sk ka kl mdr
      mo /\
    evp_md_ctx_copy_ex_contract (imp "EVP_MD_CTX_copy_ex") ea el ev sk ka kl
      mdr mo /\
    evp_md_ctx_md_contract (imp "EVP_MD_CTX_md") ea el ev sk ka kl mdr mds /\
    evp_md_ctx_size_contract (imp "EVP_MD_CTX_size") ea el ev sk ka kl mdr
      HL /\
    evp_digestinit_ex_contract (imp "EVP_DigestInit_ex") ea el ev sk ka kl
      mdr mo mds /\
    evp_digestupdate_contract (imp "EVP_DigestUpdate") ea el ev sk ka kl mdr
      mo /\
    evp_digestfinal_ex_contract (imp "EVP_DigestFinal_ex") ea el ev sk ka kl
      mdr mo H HL /\
    evp_digestfinalxof_contract (imp "EVP_DigestFinalXOF") ea el ev sk ka kl
      mdr mo H HL`;;

(* ------------------------------------------------------------------------- *)
(* The AEAD group: the contexts, the algorithms' objects, OPENSSL_malloc and *)
(* the cipher contexts of the session keys.                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_lib_aead = new_definition
 `s2n_lib_aead (imp:string->int64) (ea:int64) (el:num) (ev:num) (sk:num)
    (ka:int64) (kl:num) (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
    (aeads:num->int64) (SEAL:tls_sealf) (OPEN:tls_openf) <=>
    evp_aead_contract (imp "EVP_aead_aes_128_gcm_tls13") ea el ev sk ka kl
      aeadv blkv cipv ao (aeads 5) /\
    evp_aead_contract (imp "EVP_aead_aes_256_gcm_tls13") ea el ev sk ka kl
      aeadv blkv cipv ao (aeads 6) /\
    evp_aead_contract (imp "EVP_aead_chacha20_poly1305") ea el ev sk ka kl
      aeadv blkv cipv ao (aeads 7) /\
    evp_aead_ctx_zero_contract (imp "EVP_AEAD_CTX_zero") ea el ev sk ka kl
      aeadv blkv cipv ao /\
    evp_aead_ctx_init_contract (imp "EVP_AEAD_CTX_init") ea el ev sk ka kl
      aeadv blkv cipv ao aeads /\
    evp_aead_ctx_seal_contract (imp "EVP_AEAD_CTX_seal") ea el ev sk ka kl
      aeadv blkv cipv ao SEAL /\
    evp_aead_ctx_open_contract (imp "EVP_AEAD_CTX_open") ea el ev sk ka kl
      aeadv blkv cipv ao OPEN /\
    evp_aead_ctx_cleanup_contract (imp "EVP_AEAD_CTX_cleanup") ea el ev sk ka
      kl aeadv blkv cipv ao /\
    evp_aead_ctx_free_contract (imp "EVP_AEAD_CTX_free") ea el ev sk ka kl
      aeadv blkv cipv ao /\
    openssl_malloc_contract (imp "OPENSSL_malloc") ea el ev sk ka kl aeadv
      blkv cipv ao /\
    evp_cipher_ctx_new_contract (imp "EVP_CIPHER_CTX_new") ea el ev sk ka kl
      aeadv blkv cipv ao /\
    evp_cipher_ctx_free_contract (imp "EVP_CIPHER_CTX_free") ea el ev sk ka
      kl aeadv blkv cipv ao`;;

(* ------------------------------------------------------------------------- *)
(* The key agreement group (and the KEM functions): EVP_PKEY_*, EC_KEY_* and *)
(* OPENSSL_free, with the verdict contract of the key share (s2n_ptv_        *)
(* contract).                                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_lib_kex = new_definition
 `s2n_lib_kex (imp:string->int64) (ea:int64) (el:num) (ev:num) (sk:num)
    (ka:int64) (kl:num) (kv:num->int64->kex_obj option) (kko:num->M)
    (pub:tls_pubf) (pt:tls_ptf) (dh:tls_dhf) (ptv:num->byte list->bool)
    (kct:num->byte list->num->byte list)
    (kss:num->byte list->num->byte list) <=>
    evp_pkey_new_contract (imp "EVP_PKEY_new") ea el ev sk ka kl kv kko /\
    evp_pkey_free_contract (imp "EVP_PKEY_free") ea el ev sk ka kl kv kko /\
    evp_pkey_set_type_contract (imp "EVP_PKEY_set_type") ea el ev sk ka kl kv
      kko /\
    evp_pkey_ctx_new_id_contract (imp "EVP_PKEY_CTX_new_id") ea el ev sk ka
      kl kv kko /\
    evp_pkey_ctx_new_contract (imp "EVP_PKEY_CTX_new") ea el ev sk ka kl kv
      kko /\
    evp_pkey_ctx_free_contract (imp "EVP_PKEY_CTX_free") ea el ev sk ka kl
      kv kko /\
    evp_pkey_ctx_init_contract (imp "EVP_PKEY_paramgen_init") ea el ev sk ka
      kl kv kko /\
    evp_pkey_ctx_init_contract (imp "EVP_PKEY_keygen_init") ea el ev sk ka kl
      kv kko /\
    evp_pkey_ctx_init_contract (imp "EVP_PKEY_derive_init") ea el ev sk ka kl
      kv kko /\
    evp_pkey_ctx_set_ec_paramgen_curve_nid_contract
      (imp "EVP_PKEY_CTX_set_ec_paramgen_curve_nid") ea el ev sk ka kl kv
      kko /\
    evp_pkey_paramgen_contract (imp "EVP_PKEY_paramgen") ea el ev sk ka kl kv
      kko /\
    evp_pkey_keygen_contract (imp "EVP_PKEY_keygen") ea el ev sk ka kl kv
      kko /\
    evp_pkey_derive_set_peer_contract (imp "EVP_PKEY_derive_set_peer") ea el
      ev sk ka kl kv kko /\
    evp_pkey_derive_contract (imp "EVP_PKEY_derive") ea el ev sk ka kl kv kko
      dh /\
    evp_pkey_get1_ec_key_contract (imp "EVP_PKEY_get1_EC_KEY") ea el ev sk ka
      kl kv kko /\
    ec_key_check_contract (imp "EC_KEY_check_key") ea el ev sk ka kl kv kko /\
    ec_key_check_contract (imp "EC_KEY_check_fips") ea el ev sk ka kl kv
      kko /\
    ec_key_free_contract (imp "EC_KEY_free") ea el ev sk ka kl kv kko /\
    evp_pkey_get1_tls_encodedpoint_contract
      (imp "EVP_PKEY_get1_tls_encodedpoint") ea el ev sk ka kl kv kko pub /\
    evp_pkey_set1_tls_encodedpoint_contract
      (imp "EVP_PKEY_set1_tls_encodedpoint") ea el ev sk ka kl kv kko pt /\
    s2n_ptv_contract (imp "EVP_PKEY_set1_tls_encodedpoint") ea el ev sk ka kl
      kv ptv /\
    openssl_free_contract (imp "OPENSSL_free") ea el ev sk ka kl kv kko /\
    evp_pkey_kem_new_raw_public_key_contract
      (imp "EVP_PKEY_kem_new_raw_public_key") ea el ev sk ka kl kv kko /\
    evp_pkey_encapsulate_contract (imp "EVP_PKEY_encapsulate") ea el ev sk ka
      kl kv kko kct kss`;;

(* ------------------------------------------------------------------------- *)
(* The signing group.                                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_lib_sign = new_definition
 `s2n_lib_sign (imp:string->int64) (ea:int64) (el:num) (ev:num) (sk:num)
    (ka:int64) (kl:num) (mdr:num->int64->num->byte list->bool)
    (mds:num->int64) (H:tls_hashf) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (sko:num->N) (ksz:num->int32)
    (SIGN:evp_sign_ctx->byte list->num->byte list)
    (dps:num->int32#int32) <=>
    evp_pkey_size_contract (imp "EVP_PKEY_size") ea el ev sk ka kl pkv ksz /\
    evp_pkey_ctx_new_sign_contract (imp "EVP_PKEY_CTX_new") ea el ev sk ka kl
      pkv scv mdr sko dps /\
    evp_pkey_ctx_free_sign_contract (imp "EVP_PKEY_CTX_free") ea el ev sk ka
      kl pkv scv mdr sko /\
    evp_pkey_sign_init_contract (imp "EVP_PKEY_sign_init") ea el ev sk ka kl
      pkv scv mdr sko /\
    evp_pkey_ctx_set_signature_md_contract
      (imp "EVP_PKEY_CTX_set_signature_md") ea el ev sk ka kl pkv scv mdr sko
      mds /\
    evp_pkey_ctx_set_rsa_padding_contract
      (imp "EVP_PKEY_CTX_set_rsa_padding") ea el ev sk ka kl pkv scv mdr
      sko /\
    evp_pkey_ctx_set_rsa_pss_saltlen_contract
      (imp "EVP_PKEY_CTX_set_rsa_pss_saltlen") ea el ev sk ka kl pkv scv mdr
      sko /\
    evp_pkey_sign_contract (imp "EVP_PKEY_sign") ea el ev sk ka kl pkv scv
      mdr sko SIGN /\
    evp_md_ctx_set_pkey_ctx_contract (imp "EVP_MD_CTX_set_pkey_ctx") ea el ev
      sk ka kl pkv scv mpc mdr sko /\
    evp_digestsignfinal_contract (imp "EVP_DigestSignFinal") ea el ev sk ka
      kl pkv scv mpc mdr sko H SIGN`;;

(* ------------------------------------------------------------------------- *)
(* The X.509 and DH functions that the connection's wipe and free call, and  *)
(* the random generator (RAND_public_bytes keeps every decoder: rko).        *)
(* ------------------------------------------------------------------------- *)

let s2n_lib_misc = new_definition
 `s2n_lib_misc (pc:num) (imp:string->int64) (ea:int64) (el:num) (ev:num)
    (sk:num) (ka:int64) (kl:num) (xv:num->int64->x509_obj option)
    (xo:num->X) (dhv:num->int64->bool) (dho:num->D) (rko:num->R) <=>
    x509_store_ctx_new_contract (imp "X509_STORE_CTX_new") ea el ev sk ka kl
      xv xo /\
    x509_store_ctx_free_contract (imp "X509_STORE_CTX_free") ea el ev sk ka
      kl xv xo /\
    openssl_sk_new_null_contract (imp "OPENSSL_sk_new_null") ea el ev sk ka
      kl xv xo /\
    openssl_sk_pop_free_ex_contract (imp "OPENSSL_sk_pop_free_ex") ea el ev
      sk ka kl xv xo pc (imp "X509_free") /\
    dh_free_contract (imp "DH_free") ea el ev sk ka kl dhv dho /\
    rand_public_bytes_contract (imp "RAND_public_bytes") ea el ev sk ka kl
      rko`;;

(* ------------------------------------------------------------------------- *)
(* The functions of the C library of the call tree that the committed specs  *)
(* state as contracts of their own: strlen, memcmp, strcmp, the table of     *)
(* __ctype_tolower_loc (tl, tt), clock_gettime (the default clock) and       *)
(* setsockopt (cork, uncork, quickack). nanosleep is a contract of the       *)
(* error blinding (s2n_connection_apply_error_blinding_callees_spec.ml).     *)
(* ------------------------------------------------------------------------- *)

let s2n_lib_libc = new_definition
 `s2n_lib_libc (imp:string->int64) (ea:int64) (el:num) (ev:num) (sk:num)
    (eloc:int64) (tl:int64) (tt:int64) <=>
    s2n_alpns_strlen_contract (imp "strlen") ea el ev /\
    s2n_cipher_suite_from_iana_memcmp_contract (imp "memcmp") ea el ev /\
    s2n_connection_get_key_exchange_group_strcmp_contract (imp "strcmp") ea
      el ev /\
    s2n_bctl_tolower_loc_contract (imp "__ctype_tolower_loc") ea el ev tl
      tt /\
    s2n_default_monotonic_clock_clock_gettime_contract (imp "clock_gettime")
      eloc ea el ev /\
    s2n_socket_write_cork_setsockopt_contract (imp "setsockopt") eloc ea el
      ev /\
    nanosleep_contract (imp "nanosleep") ea el ev sk`;;

(* ------------------------------------------------------------------------- *)
(* THE TIES between the decoders of AWS-LC's region: the other-decoder of a  *)
(* group is kept by its calls and determines the decoders that its calls do  *)
(* not change (those of the other groups). A real AWS-LC satisfies them with *)
(* go m = the tuple of all decoders that the group's calls do not change.    *)
(* They are the ties of the specs of s2n_connection_new, _wipe, _free,       *)
(* _wipe_keys, s2n_crypto_parameters_new, _new_keep, _wipe, _free,           *)
(* s2n_tls13_key_schedule_set_key and s2n_server_key_schedule, and the       *)
(* composition of the digest group's ko with the signing decoders (s2n_      *)
(* tls13_cert_verify_send): mo determines pkv, scv and sko. ro is the        *)
(* residual that every group keeps; the groups of kex (kko) and signing      *)
(* (sko) do not determine each other's context decoders (EVP_PKEY_CTX_new    *)
(* creates a context that both kv and scv see). The key objects of the       *)
(* certificates of the configuration (pkv, which s2n_cfg_rel reads) are kept *)
(* by the calls of the key exchange: kko determines pkv (the key agreement   *)
(* creates and frees its own keys and contexts and does not touch the        *)
(* private keys of the certificates). The same holds of the AEAD group: ao   *)
(* determines pkv, scv and sko too (H-AEAD-KEYS, a hypothesis about the      *)
(* library: the calls of the record layer, EVP_AEAD_CTX_init, _seal, _open,  *)
(* _cleanup and _free and the allocation of their contexts, do not touch the *)
(* private keys of the certificates nor the signing contexts; without it a   *)
(* protected record would leave the key objects of the configuration         *)
(* undetermined).                                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_lib_ties = new_definition
 `s2n_lib_ties (mdr:num->int64->num->byte list->bool) (mo:num->K)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ao:num->L)
    (kv:num->int64->kex_obj option) (kko:num->M)
    (pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
    (sko:num->N) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q) <=>
    (!m1 m2. mo m1 = mo m2
             ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                 cipv m1 = cipv m2 /\ kv m1 = kv m2 /\ pkv m1 = pkv m2 /\
                 scv m1 = scv m2 /\ sko m1 = sko m2 /\ xv m1 = xv m2 /\
                 dhv m1 = dhv m2 /\ ro m1 = ro m2) /\
    (!m1 m2. ao m1 = ao m2
             ==> mdr m1 = mdr m2 /\ kv m1 = kv m2 /\ xv m1 = xv m2 /\
                 dhv m1 = dhv m2 /\ ro m1 = ro m2 /\ pkv m1 = pkv m2 /\
                 scv m1 = scv m2 /\ sko m1 = sko m2) /\
    (!m1 m2. kko m1 = kko m2
             ==> mdr m1 = mdr m2 /\ aeadv m1 = aeadv m2 /\
                 blkv m1 = blkv m2 /\ cipv m1 = cipv m2 /\
                 pkv m1 = pkv m2 /\ xv m1 = xv m2 /\ dhv m1 = dhv m2 /\
                 ro m1 = ro m2) /\
    (!m1 m2. sko m1 = sko m2
             ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                 cipv m1 = cipv m2 /\ xv m1 = xv m2 /\ dhv m1 = dhv m2 /\
                 ro m1 = ro m2) /\
    (!m1 m2. xo m1 = xo m2
             ==> mdr m1 = mdr m2 /\ aeadv m1 = aeadv m2 /\
                 blkv m1 = blkv m2 /\ cipv m1 = cipv m2 /\ kv m1 = kv m2 /\
                 dhv m1 = dhv m2 /\ ro m1 = ro m2) /\
    (!m1 m2. dho m1 = dho m2
             ==> mdr m1 = mdr m2 /\ aeadv m1 = aeadv m2 /\
                 blkv m1 = blkv m2 /\ cipv m1 = cipv m2 /\ kv m1 = kv m2 /\
                 xv m1 = xv m2 /\ ro m1 = ro m2) /\
    (!m1 m2. rko m1 = rko m2
             ==> mdr m1 = mdr m2 /\ aeadv m1 = aeadv m2 /\
                 blkv m1 = blkv m2 /\ cipv m1 = cipv m2 /\ kv m1 = kv m2 /\
                 pkv m1 = pkv m2 /\ scv m1 = scv m2 /\ xv m1 = xv m2 /\
                 dhv m1 = dhv m2 /\ ro m1 = ro m2)`;;

(* The last conjunct of s2n_lib_prims is an assumption about the key size    *)
(* function ksz of the signing contracts (the result of EVP_PKEY_size for a  *)
(* key): at most 17405 = 17413 - 4 - 4 (the size of handshake.io less the 4  *)
(* bytes of the header of a message and the 4 bytes of the header of the     *)
(* signature of a CertificateVerify): it holds for the RSA keys up to 16384  *)
(* bits and for the EC keys that the library accepts. The CertificateVerify  *)
(* handler needs it for the room of the signature in handshake.io.           *)

let s2n_lib_prims = new_definition
 `s2n_lib_prims (pc:num) (imp:string->int64) (ea:int64) (el:num) (ev:num)
    (sk:num) (ka:int64) (kl:num) (eloc:int64)
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
    (H:tls_hashf) (HL:num->num)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ao:num->L) (aeads:num->int64)
    (SEAL:tls_sealf) (OPEN:tls_openf) (kv:num->int64->kex_obj option)
    (kko:num->M) (pub:tls_pubf) (pt:tls_ptf) (dh:tls_dhf)
    (ptv:num->byte list->bool) (kct:num->byte list->num->byte list)
    (kss:num->byte list->num->byte list) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (ksz:num->int32) (sko:num->N)
    (SIGN:evp_sign_ctx->byte list->num->byte list)
    (dps:num->int32#int32) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q)
    (tl:int64) (tt:int64) <=>
    s2n_lib_digest imp ea el ev sk ka kl mdr mo mds H HL /\
    s2n_lib_aead imp ea el ev sk ka kl aeadv blkv cipv ao aeads SEAL OPEN /\
    s2n_lib_kex imp ea el ev sk ka kl kv kko pub pt dh ptv kct kss /\
    s2n_lib_sign imp ea el ev sk ka kl mdr mds H pkv scv mpc sko ksz SIGN
      dps /\
    s2n_lib_misc pc imp ea el ev sk ka kl xv xo dhv dho rko /\
    s2n_lib_libc imp ea el ev sk eloc tl tt /\
    s2n_lib_ties mdr mo aeadv blkv cipv ao kv kko pkv scv sko xv xo dhv dho
      rko ro /\
    (!k. val(ksz k) <= 17405)`;;

(* ------------------------------------------------------------------------- *)
(* THE SMALL CLASS (H-SK above): the contracts of the functions that the key *)
(* share callback calls, at the window s2n_skw (the statements of s2n_       *)
(* client_key_share_recv_gen_spec.ml and s2n_client_key_share_recv_gen_kv_   *)
(* spec.ml take them at that window; malloc and free in the form of the      *)
(* heap with the blocks inside it, from which the form of the callback is    *)
(* ALLOC_IB_MALLOC_OLD and ALLOC_IB_FREE_OLD), the digest and AEAD groups    *)
(* at s2n_skw, for the statements with a stack numeral of their own (the     *)
(* record layer: at most 4032 of library and 3568 less 64 for the AEAD seal; *)
(* the lookup in the domain-name map: 4096 less 352), and RAND_public_bytes  *)
(* and nanosleep, which the error blinding takes at 3904 and 4016 (the       *)
(* lemmas S2N_SKM3_* of s2n_skmono3_spec.ml give those windows).             *)
(*                                                                           *)
(* D1b-xiv (a238): s2n_lib_vcs, below, is a conjunct of s2n_srv_env_lib of   *)
(* its own, not part of s2n_lib_ks: s2n_lib_small is in the second witness   *)
(* of toplevel_env_sat.ml, whose contracts are proved by running the code    *)
(* mov x0,#0 ; ret, and the contracts of the decoder of a key share cannot   *)
(* be met by it (they say that the library does not fail).                   *)
(* ------------------------------------------------------------------------- *)

let s2n_lib_ks = new_definition
 (subst [mk_small_numeral s2n_skw, `skw:num`]
 `s2n_lib_ks (imp:string->int64) (ea:int64) (el:num) (ev:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (kko:num->M) (pt:tls_ptf)
    (regions:(int64#num)list) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (alloc:H->num->int64#H) (free:H->int64->H) <=>
    evp_pkey_new_contract (imp "EVP_PKEY_new") ea el ev skw ka kl kv kko /\
    evp_pkey_set_type_contract (imp "EVP_PKEY_set_type") ea el ev skw ka kl
      kv kko /\
    evp_pkey_set1_tls_encodedpoint_contract
      (imp "EVP_PKEY_set1_tls_encodedpoint") ea el ev skw ka kl kv kko pt /\
    evp_pkey_ctx_new_id_contract (imp "EVP_PKEY_CTX_new_id") ea el ev skw ka
      kl kv kko /\
    evp_pkey_ctx_init_contract (imp "EVP_PKEY_paramgen_init") ea el ev skw ka
      kl kv kko /\
    evp_pkey_ctx_set_ec_paramgen_curve_nid_contract
      (imp "EVP_PKEY_CTX_set_ec_paramgen_curve_nid") ea el ev skw ka kl kv
      kko /\
    evp_pkey_paramgen_contract (imp "EVP_PKEY_paramgen") ea el ev skw ka kl
      kv kko /\
    evp_pkey_ctx_free_contract (imp "EVP_PKEY_CTX_free") ea el ev skw ka kl
      kv kko /\
    evp_pkey_free_contract (imp "EVP_PKEY_free") ea el ev skw ka kl kv kko /\
    malloc_contract_ib (imp "malloc") ea el ev skw regions heap_repr live
      alloc /\
    free_contract_ib (imp "free") ea el ev skw regions heap_repr live free`);;

let s2n_lib_small = new_definition
 (subst [mk_small_numeral s2n_skw, `skw:num`]
 `s2n_lib_small (imp:string->int64) (ea:int64) (el:num) (ev:num) (ka:int64)
    (kl:num) (mdr:num->int64->num->byte list->bool) (mo:num->K)
    (mds:num->int64) (H:tls_hashf) (HL:num->num)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ao:num->L) (aeads:num->int64)
    (SEAL:tls_sealf) (OPEN:tls_openf) (kv:num->int64->kex_obj option)
    (kko:num->M) (pt:tls_ptf) (rko:num->R) (regions:(int64#num)list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H) <=>
    s2n_lib_digest imp ea el ev skw ka kl mdr mo mds H HL /\
    s2n_lib_aead imp ea el ev skw ka kl aeadv blkv cipv ao aeads SEAL OPEN /\
    s2n_lib_ks imp ea el ev ka kl kv kko pt regions heap_repr live alloc
      free /\
    rand_public_bytes_contract (imp "RAND_public_bytes") ea el ev skw ka kl
      rko /\
    nanosleep_contract (imp "nanosleep") ea el ev skw`);;

(* D1b-xiv (a238, H_VC, H-NOFAIL): s2n_lib_vc (s2n_lib_vc_hvc_spec.ml),     *)
(* seven contracts of the functions that the decoder of a point of a key     *)
(* share calls (EVP_PKEY_new, EVP_PKEY_set_type for X25519, EVP_PKEY_set1_   *)
(* tls_encodedpoint with the verdict ptv and the key, the creation and the   *)
(* set-up of the context of an EC curve and EVP_PKEY_paramgen): one ensures  *)
(* each, with the post of the generic contract and no failure of the         *)
(* library, at the window s2n_skw. This is the named deployment hypothesis   *)
(* H-NOFAIL: no resource failure (allocation) in decoding a key share;       *)
(* without it the image skips a valid share and answers with a               *)
(* HelloRetryRequest where the server of RFC 8446 sends a ServerHello. Each  *)
(* contract implies the generic one at the arguments of its precondition.    *)

let s2n_lib_vcs = new_definition
 (subst [mk_small_numeral s2n_skw, `skw:num`]
 `s2n_lib_vcs (imp:string->int64) (ea:int64) (el:num) (ev:num) (ka:int64)
    (kl:num) (kv:num->int64->kex_obj option) (kko:num->M) (pt:tls_ptf)
    (ptv:num->byte list->bool) <=>
    s2n_lib_vc imp ea el ev skw ka kl kv kko pt ptv tls_nid_share_size`);;

(* ------------------------------------------------------------------------- *)
(* THE RANDOM NUMBER FUNCTION OF THE IMAGE: s2n_public_random(bound, out)    *)
(* draws numbers with s2n_get_public_random_data (RAND_public_bytes, a       *)
(* small-class function) until one is below the largest multiple of the      *)
(* bound. Its contract in the EK form (s2n_public_random_contract_ek.ml,     *)
(* which implies the committed s2n_public_random_contract_gcc13_O2) is an    *)
(* environment hypothesis, not a theorem: the loop ends only if the          *)
(* generator does not return rejected numbers for ever (a liveness           *)
(* assumption: H-RNG-ERR, class ENV of CONTRACT_AUDIT.md), and it says what  *)
(* the error blinding needs of the error code. It is stated at the window    *)
(* s2n_skw of the generator (its own frames are the 112 bytes of the         *)
(* contract); the statements that take it at the window 3904 of the error    *)
(* blinding use S2N_SKM3_PUBLIC_RANDOM_EK_MONO (with the generator's         *)
(* contract of the small class).                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_lib_rng = new_definition
 (subst [mk_small_numeral s2n_skw, `skw:num`]
 `s2n_lib_rng (pc:num) (imp:string->int64) (ea:int64) (el:num) (ev:num)
    (ka:int64) (kl:num) (rko:num->R) (tlsb:int64) <=>
    s2n_public_random_contract_ek_gcc13_O2 (word(pc + s2n_public_random)) pc
      (imp "__tls_get_addr") (imp "RAND_public_bytes") skw ka kl rko tlsb ea
      el ev`);;


(* ------------------------------------------------------------------------- *)
(* The application traffic keys (RFC 8446, 7.3) installed at the end of the  *)
(* handshake (2.10 of the review): the session keys of the server and the    *)
(* client in the crypto parameters sec of the connection (the pointer at     *)
(* s2n_connection__secure) hold, as AEAD contexts (the pointer at offset 8   *)
(* of the session key, 16 and 32 of sec: the decoder aeadv of AWS-LC's       *)
(* region (ka,kl) gives its algorithm and key), the algorithm of the suite   *)
(* and the keys of the server's and the client's application traffic         *)
(* secrets; their implicit IVs (12 bytes) are the IVs; and both sequence     *)
(* numbers are 0 (s2n_tls13_key_schedule_set_key, in the spec of             *)
(* s2n_server_key_schedule). ms is the transcript of the whole handshake.    *)
(* ------------------------------------------------------------------------- *)

let s2n_rel_keys = new_definition
 `s2n_rel_keys (P:tls_prims)
    (aeadv:num->int64->(num#byte list)option) (ka:int64) (kl:num)
    (conn:int64) (ms:(byte list)list) (ss:byte list) (s:armstate) <=>
    let H = tls_p_H P and c = tls_ms_suite ms in
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s in
    let sts = tls_s_ap_secret H c ss (tls_ms_to_sfin ms)
    and cts = tls_c_ap_secret H c ss (tls_ms_to_sfin ms) in
    ~(sec = word 0) /\
    aeadv (read (memory :> bytes(ka,kl)) s)
      (read (memory :> bytes64
        (word_add sec (word s2n_crypto_parameters__server_key__evp_aead_ctx)))
        s) = SOME(tls_suite_aead c,tls_traffic_key H c sts) /\
    aeadv (read (memory :> bytes(ka,kl)) s)
      (read (memory :> bytes64
        (word_add sec (word s2n_crypto_parameters__client_key__evp_aead_ctx)))
        s) = SOME(tls_suite_aead c,tls_traffic_key H c cts) /\
    read (memory :> bytelist
           (word_add sec (word s2n_crypto_parameters__server_implicit_iv),
            12)) s = tls_traffic_iv H c sts /\
    read (memory :> bytelist
           (word_add sec (word s2n_crypto_parameters__client_implicit_iv),
            12)) s = tls_traffic_iv H c cts /\
    read (memory :> bytes64
           (word_add sec (word s2n_crypto_parameters__server_sequence_number)))
         s = word 0 /\
    read (memory :> bytes64
           (word_add sec (word s2n_crypto_parameters__client_sequence_number)))
         s = word 0`;;

(* ------------------------------------------------------------------------- *)
(* The heap blocks of the connection that the invariant names: the           *)
(* connection itself, the PRF working space, the handshake hashes and the    *)
(* two crypto parameters (each non-NULL pointer is a live block of the       *)
(* allocator state h). The other blocks of the connection (the buffers of    *)
(* its stuffers, the blobs) are a part of the invariant still to write       *)
(* (section 7.3 of the design).                                              *)
(* ------------------------------------------------------------------------- *)

let s2n_srv_heap = new_definition
 `s2n_srv_heap (conn:int64) (live:H->(int64#num)list) (h:H)
               (s:armstate) <=>
    MEM (conn,s2n_connection_size) (live h) /\
    (let ps = read (memory :> bytes64
                (word_add conn (word s2n_connection__prf_space))) s
     and hsp = read (memory :> bytes64
                (word_add conn (word s2n_connection__handshake__hashes))) s
     and p1 = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s
     and p2 = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s in
     (~(ps = word 0) ==> MEM (ps,s2n_prf_working_space_size) (live h)) /\
     (~(hsp = word 0) ==> MEM (hsp,s2n_handshake_hashes_size) (live h)) /\
     (~(p1 = word 0) ==> MEM (p1,s2n_crypto_parameters_size) (live h)) /\
     (~(p2 = word 0) ==> MEM (p2,s2n_crypto_parameters_size) (live h)))`;;

(* ------------------------------------------------------------------------- *)
(* The regions apart. The stack window of the call (the w bytes below the    *)
(* stack pointer, plus the sk of the library functions, hold the frames of   *)
(* the function and of everything it calls: for s2n_negotiate 131072 (the    *)
(* statements of the extension writers need sk + w >= 65888), a bound to     *)
(* check in the proofs of the drivers), the thread-local block, the memory   *)
(* of AWS-LC, the callbacks' region and errno are separate from              *)
(* the image, the library's data and the regions of the allocator (the       *)
(* connection and everything it owns lie in these), and none of them (nor    *)
(* the image or the stack window) contains a byte of the first page, the     *)
(* 4096 bytes at address 0 (a callee tests pointers and fields at small      *)
(* offsets of NULL: s2n_extension_send_gen and the specs above it). The      *)
(* data of the image ends below 2^64 (the loader maps it as one block). The  *)
(* status variable *blocked of a call is chosen by the application at each   *)
(* call: it is apart from the same regions, but it belongs to the            *)
(* environment of that call (s2n_srv_env_stack), not to the one of the run   *)
(* (item R.2 of the third review). The conjuncts with (ka,kl) are the formal *)
(* side of the deployment assumption H-AWSLC below.                          *)
(* ------------------------------------------------------------------------- *)

let s2n_srv_apart_fixed = new_definition
 `s2n_srv_apart_fixed (pc:num) (tlsb:int64) (ea:int64) (el:num) (ka:int64)
     (kl:num) (io:int64) (iol:num) (eloc:int64)
     (regions:(int64#num)list) <=>
    ALLPAIRS nonoverlapping
      [word 0,4096; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; io,iol; eloc,4]
      regions /\
    ALL (nonoverlapping (word 0,4096))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; io,iol; eloc,4] /\
    ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; ka,kl; io,iol; eloc,4] /\
    ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       io,iol; eloc,4] /\
    ALL (nonoverlapping (io,iol))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       eloc,4] /\
    ALL (nonoverlapping (eloc,4))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
    ALL (nonoverlapping (ea,el))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size]`;;

(* ------------------------------------------------------------------------- *)
(* H-AWSLC, A DEPLOYMENT ASSUMPTION OF THE STATEMENT: the objects of AWS-LC  *)
(* are in a region of their own. The contracts of AWS-LC (crypto_*_          *)
(* contracts.ml) keep all the library's own state in ONE region (ka,kl): the *)
(* digest, AEAD and cipher contexts, the key objects and the others live in  *)
(* it, the decoders (mds, mdr, blkv, aeadv, cipv, kv and the others) read    *)
(* them from its contents m = read (memory :> bytes(ka,kl)) s, every         *)
(* contract changes at most (ka,kl) and the stack window of the call, and    *)
(* s2n_srv_apart_fixed puts (ka,kl) apart from the regions of the allocator, *)
(* where the connection and every other block of s2n-tls live. This holds    *)
(* of a deployment in which AWS-LC has an allocator of its own: the          *)
(* application installs the allocation functions of the library              *)
(* (CRYPTO_set_mem_functions, before s2n_init and before any other call into *)
(* the library) on a pool that is disjoint from what s2n-tls allocates, and  *)
(* (ka,kl) is that pool. It does NOT hold of the default build, where        *)
(* AWS-LC and s2n-tls allocate from the same heap of the C library: the      *)
(* objects of AWS-LC (24 are reachable from the connection in a handshake)   *)
(* lie among the blocks of s2n-tls without overlapping them, so that every   *)
(* single region that holds all of them has blocks of s2n-tls inside it (it  *)
(* does at each of the 828 call boundaries of the regression of the          *)
(* internal part: the hull of the objects holds 16 of 39 blocks at the       *)
(* fresh connection), and then either the apartness or the frames of the     *)
(* contracts are false of the real library. The contracts are hypotheses     *)
(* that the link does not check (CONTRACT_AUDIT.md): for a default build the *)
(* hypotheses of the step theorem cannot be met and the theorem says         *)
(* NOTHING about it (the statement is vacuous there, not false). With a      *)
(* pool (the regression drives the image both ways), all the objects are in  *)
(* the pool and no block of s2n-tls overlaps it, at every boundary. A        *)
(* version without this assumption makes the objects of AWS-LC heap blocks   *)
(* of the allocator model, which its contracts may change (they allocate     *)
(* and free with the allocator and the decoders read blocks of the heap      *)
(* instead of a region): TOPLEVEL_DESIGN.md, section 8, item 18, estimates   *)
(* it.                                                                       *)
(* ------------------------------------------------------------------------- *)

(* The stack window of one call (w bytes below the stack pointer, and the sk *)
(* of the library functions) is apart from all of these and from the         *)
(* regions: it depends on the call, the rest of the environment does not.    *)

let s2n_srv_apart_stack = new_definition
 `s2n_srv_apart_stack (pc:num) (sk:num) (w:num) (stackpointer:int64)
     (tlsb:int64) (ea:int64) (el:num) (ka:int64) (kl:num) (blocked:int64)
     (io:int64) (iol:num) (eloc:int64) (regions:(int64#num)list) <=>
    ALL (nonoverlapping (word_sub stackpointer (word(sk + w)),sk + w))
      (APPEND [word 0,4096; word pc,libs2n_size;
               word(pc + libs2n_data),libs2n_data_size;
               ea,el; tlsb,libs2n_tls_size; ka,kl; blocked,4; io,iol; eloc,4]
              regions) /\
    ALL (nonoverlapping (blocked,4))
      (APPEND [word 0,4096; word pc,libs2n_size;
               word(pc + libs2n_data),libs2n_data_size;
               ea,el; tlsb,libs2n_tls_size; ka,kl; io,iol; eloc,4]
              regions)`;;

let s2n_srv_apart = new_definition
 `s2n_srv_apart (pc:num) (sk:num) (w:num) (stackpointer:int64) (tlsb:int64)
     (ea:int64) (el:num) (ka:int64) (kl:num) (blocked:int64)
     (io:int64) (iol:num) (eloc:int64) (regions:(int64#num)list) <=>
    s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
    s2n_srv_apart_stack pc sk w stackpointer tlsb ea el ka kl blocked io iol
      eloc regions`;;

(* ------------------------------------------------------------------------- *)
(* The callbacks of the connection (the contracts of the receive and the     *)
(* send callback of the committed specs, s2n_connection_recv_stuffer_spec.ml *)
(* and s2n_connection_send_stuffer_spec.ml) are the contracts of             *)
(* s2n_io_fair.ml, single ensures statements that carry BOTH decoders of the *)
(* region (io,iol): the committed contract with the clause that the call     *)
(* leaves the other decoder as it was (a receive does not change the bytes   *)
(* sent, outp; a send does not change the input to deliver, inp: the         *)
(* committed contracts say nothing of it, and the postcondition of a driver, *)
(* the escape and the invariant need it), and, if the flag fair_r (fair_w)   *)
(* holds, the fair clause: a call that is asked for something and has input  *)
(* to deliver (is asked to send something) delivers (sends) at least a byte  *)
(* or fails with an error other than EAGAIN (errno 11, which the library     *)
(* reports as blocking). Without the fair clause a callback may fail with    *)
(* EAGAIN for ever and the call is blocked on read with input pending (on    *)
(* write at any call: item 2.9 of the second review), which says nothing     *)
(* against the server (section 3.2 of the design: no spurious stall is a     *)
(* claim about fair callbacks only). The two ensures statements of the first *)
(* drafts (the committed contract and the fair clause as two statements)     *)
(* cannot give both facts about one return.                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* THE ENVIRONMENT of the statements, in one definition: the image at pc;    *)
(* the stack; the allocator (the model and the contracts of malloc and free  *)
(* of the image's imports); the contracts of __tls_get_addr, __errno_        *)
(* location, memset, memmove and memcpy; the contracts of AWS-LC, of the C   *)
(* library functions of the call tree and the ties of the decoders           *)
(* (s2n_lib_prims); the hypotheses on SEAL that no contract of the library   *)
(* gives (s2n_aead_len_law); the callbacks of the connection (the receive    *)
(* callback fair_r or not, the send callback fair_w or not) with the state   *)
(* of the region (io,iol); and the                                           *)
(* apartness of the regions. The decoders and functions are the parameters   *)
(* of the contracts (principle 6 of CRYPTO_CONTRACTS.md).                    *)
(* ------------------------------------------------------------------------- *)

let s2n_srv_env_lib = new_definition
 `s2n_srv_env_lib (pc:num) (imp:string->int64) (sk:num) (w:num) (cbw:num)
    (tlsb:int64) (ea:int64) (el:num) (ev:num)
    (ka:int64) (kl:num) (conn:int64) (io:int64) (iol:num)
    (eloc:int64) (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64)
      (rctx:int64)
    (sctx:int64) (inpf:num->byte list) (outpf:num->byte list)
    (intr:num->num) (regions:(int64#num)list) (align:num)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H)
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
    (H:tls_hashf) (HL:num->num)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ao:num->L) (aeads:num->int64)
    (SEAL:tls_sealf) (OPEN:tls_openf) (kv:num->int64->kex_obj option)
    (kko:num->M) (pub:tls_pubf) (pt:tls_ptf) (dh:tls_dhf)
    (ptv:num->byte list->bool) (kct:num->byte list->num->byte list)
    (kss:num->byte list->num->byte list) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (ksz:num->int32) (sko:num->N)
    (SIGN:evp_sign_ctx->byte list->num->byte list)
    (dps:num->int32#int32) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q)
    (tl:int64) (tt:int64) <=>
    aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
    pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
    ~(conn = word 0) /\ (256 <= cbw /\ cbw <= w) /\
    allocator_model regions align heap_repr live alloc free /\
    malloc_contract_ib (imp "malloc") ea el ev sk regions heap_repr live
      alloc /\
    free_contract_ib (imp "free") ea el ev sk regions heap_repr live free /\
    tls_get_addr_contract (imp "__tls_get_addr") ea el ev
      (s2n_tls_vars_gcc13_O2 pc tlsb) /\
    s2n_connection_recv_stuffer_errno_location_contract
      (imp "__errno_location") eloc ea el ev /\
    memset_contract (imp "memset") ea el ev /\
    memmove_contract (imp "memmove") ea el ev /\
    memcpy_contract (imp "memcpy") ea el ev /\
    s2n_lib_prims pc imp ea el ev sk ka kl eloc mdr mo mds H HL aeadv blkv
      cipv ao aeads SEAL OPEN kv kko pub pt dh ptv kct kss pkv scv mpc ksz
      sko SIGN dps xv xo dhv dho rko ro tl tt /\
    ALL (\(a:int64,n:num). val a + n < 2 EXP 64) regions /\
    s2n_aead_len_law SEAL /\ s2n_hash_sizes_law HL /\ s2n_hfr_hlaw H HL /\
    s2n_hfr_empty_digests H /\
    (~(recvf = word 0)
     ==> s2n_recv_contract_of1 fair_r recvf cbw pc (imp "__tls_get_addr")
           tlsb ea el ev eloc rctx io iol inpf outpf intr) /\
    (~(sendf = word 0)
     ==> s2n_send_contract_of1 fair_w sendf cbw pc (imp "__tls_get_addr")
           tlsb ea el ev eloc sctx io iol inpf outpf intr) /\
    s2n_srv_apart_fixed pc tlsb ea el ka kl io iol eloc regions /\
    s2n_lib_vcs imp ea el ev ka kl kv kko pt ptv /\
    s2n_lib_small imp ea el ev ka kl mdr mo mds H HL aeadv blkv cipv ao aeads
      SEAL OPEN kv kko pt rko regions heap_repr live alloc free /\
    s2n_lib_rng pc imp ea el ev ka kl rko tlsb`;;

(* The per-call part: the stack pointer is aligned and has room for the      *)
(* window (sk + w), *blocked is not NULL, the regions are apart (above), and *)
(* sk <= s2n_skmax = 24576 (H-SK above): the contracts of the library        *)
(* functions (AWS-LC, the allocator, the C library) at the window sk allow   *)
(* each of them at most sk bytes of stack; the statements that need their    *)
(* contracts at a smaller window of their own (the key share callback and    *)
(* what it calls, the record layer, the lookup) take them from the small     *)
(* class s2n_lib_small, at the window s2n_skw = 3072, whatever sk is. It is  *)
(* a hypothesis about the image, the stack depth of the library functions    *)
(* that a call reaches, which is measured on the code and not proved here;   *)
(* the satisfiability of the environment is shown with sk = s2n_skmax and    *)
(* the small class at s2n_skw (toplevel_env_sat.ml).                         *)

let s2n_srv_env_stack = new_definition
 (subst [mk_small_numeral s2n_skmax, `skmax:num`]
 `s2n_srv_env_stack (pc:num) (sk:num) (w:num) (stackpointer:int64)
     (tlsb:int64) (ea:int64) (el:num) (ka:int64) (kl:num) (blocked:int64)
     (io:int64) (iol:num) (eloc:int64) (regions:(int64#num)list) <=>
    aligned 16 stackpointer /\ sk + w <= val stackpointer /\
    ~(blocked = word 0) /\
    s2n_srv_apart_stack pc sk w stackpointer tlsb ea el ka kl blocked io iol
      eloc regions /\
    sk <= skmax`);;

let s2n_srv_env_hyp = new_definition
 `s2n_srv_env_hyp (pc:num) (imp:string->int64) (sk:num) (w:num) (cbw:num)
    (stackpointer:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num)
    (ka:int64) (kl:num) (conn:int64) (blocked:int64) (io:int64) (iol:num)
    (eloc:int64) (fair_r:bool) (fair_w:bool) (recvf:int64) (sendf:int64)
      (rctx:int64)
    (sctx:int64) (inpf:num->byte list) (outpf:num->byte list)
    (intr:num->num) (regions:(int64#num)list) (align:num)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H)
    (mdr:num->int64->num->byte list->bool) (mo:num->K) (mds:num->int64)
    (H:tls_hashf) (HL:num->num)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ao:num->L) (aeads:num->int64)
    (SEAL:tls_sealf) (OPEN:tls_openf) (kv:num->int64->kex_obj option)
    (kko:num->M) (pub:tls_pubf) (pt:tls_ptf) (dh:tls_dhf)
    (ptv:num->byte list->bool) (kct:num->byte list->num->byte list)
    (kss:num->byte list->num->byte list) (pkv:num->int64->num option)
    (scv:num->int64->evp_sign_ctx option) (mpc:num->int64->int64)
    (ksz:num->int32) (sko:num->N)
    (SIGN:evp_sign_ctx->byte list->num->byte list)
    (dps:num->int32#int32) (xv:num->int64->x509_obj option) (xo:num->X)
    (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q)
    (tl:int64) (tt:int64) <=>
    s2n_srv_env_lib pc imp sk w cbw tlsb ea el ev ka kl conn io iol
      eloc fair_r fair_w recvf sendf rctx sctx inpf outpf intr regions align
        heap_repr
      live alloc free mdr mo mds H HL aeadv blkv cipv ao aeads SEAL OPEN kv
      kko pub pt dh ptv kct kss pkv scv mpc ksz sko SIGN dps xv xo dhv dho
      rko ro tl tt /\
    s2n_srv_env_stack pc sk w stackpointer tlsb ea el ka kl blocked io iol
      eloc regions`;;
