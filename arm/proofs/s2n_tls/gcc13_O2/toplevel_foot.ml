(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* THE HEAP PART OF THE INVARIANT: where the invariant reads, outside the    *)
(* connection and the regions of the environment, and the blocks that the    *)
(* connection owns (TOPLEVEL_DESIGN.md, 7.3 (8)).                            *)
(*                                                                           *)
(* The memory part and the internal part follow pointers of the connection:  *)
(* the configuration, its security policy and the tables of the policy, the  *)
(* certificate chains and keys of the configuration, the domain-name map,    *)
(* the cipher suite, the curve and the signature scheme that the connection  *)
(* stores. A handler of the handshake changes the connection and the blocks  *)
(* that the connection owns; the statement about it keeps the rest of the    *)
(* invariant only if what the invariant reads outside them is apart from     *)
(* what the handler changes. This file says where: s2n_fp_foreign is the     *)
(* list of the regions (address and length) that the memory part and the     *)
(* internal part read through pointers into memory that is not the           *)
(* connection's, in the order and with the structure of the definitions of   *)
(* s2n_cfg_rel, s2n_cfg_ok, s2n_conn_suite and s2n_int_choice (each region   *)
(* is one read, so that the read set is the explicit list; the regions of    *)
(* the whole chain of the policy, s2n_pol_regions of toplevel_mem.ml, are    *)
(* in it too), and s2n_int_heap                                              *)
(* says that every one of them is a static object of the image (the policy   *)
(* tables, the suites, the curves and the signature schemes: B7 of the       *)
(* ClientHello analysis) or lies inside a live block of the allocator model  *)
(* that is apart from every block that the connection owns.                  *)
(*                                                                           *)
(* The blocks that the connection owns (s2n_owned): the connection itself    *)
(* (s2n_connection_size bytes), the PRF working space, the handshake hashes, *)
(* the initial and secure crypto parameters, the blob of each stuffer that   *)
(* owns one (the flag alloced: header_in, buffer_in, in, out, alert_in and   *)
(* handshake.io; those of header_in, in and alert_in are views and have no   *)
(* block of their own), and the blob of the stored ClientHello (raw_message) *)
(* when it is not NULL. They are the blocks that the code of the handlers    *)
(* allocates, frees and writes; AWS-LC's objects are in the region (ka,kl)   *)
(* of the environment. The owned blocks are live and pairwise disjoint (in   *)
(* the allocator model different live blocks are disjoint; the conjunct says *)
(* it for the list, so that the blocks of two stuffers are different).       *)
(* Everything that the invariant follows from the connection to memory       *)
(* outside the owned blocks, the image and the regions of AWS-LC and of the  *)
(* callbacks is in a block of the application's (the configuration and what  *)
(* it points to: the blocks that the application allocated with the same     *)
(* allocator) that no handler may change, and the statement of a handler     *)
(* then gets their apartness from the stack window, the thread-local block   *)
(* and the owned blocks from the allocator model and s2n_srv_apart_fixed.    *)
(*                                                                           *)
(* How the conjunct is established and kept (the proofs are those of INV_0   *)
(* and of the handlers): the application creates the configuration and the   *)
(* certificates before the connection and does not change them while the     *)
(* connection exists (the same hypothesis as for s2n_cfg_rel, which reads    *)
(* them); the connection's own blocks come from malloc, which returns blocks *)
(* disjoint from the live ones (the allocator model), and the code frees     *)
(* only blocks that it owns; the policy tables are in the image.             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_mem.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__config"; "s2n_connection__security_policy_override";
   "s2n_config__security_policy"; "s2n_config__default_certs_by_type";
   "s2n_config__domain_name_to_cert_map";
   "s2n_security_policy__cipher_preferences";
   "s2n_security_policy__ecc_preferences";
   "s2n_security_policy__signature_preferences";
   "s2n_security_policy__kem_preferences";
   "s2n_kem_preferences__tls13_kem_group_count";
   "s2n_cipher_preferences__suites"; "s2n_cipher_suite__iana_value";
   "s2n_ecc_preferences__ecc_curves";
   "s2n_signature_preferences__signature_schemes";
   "s2n_cert_chain_and_key__cert_chain"; "s2n_cert_chain_and_key__private_key";
   "s2n_cert_chain__head"; "s2n_cert__raw__data"; "s2n_cert__raw__size";
   "s2n_cert__next"; "s2n_cert__pkey_type"; "s2n_cert__info__public_key_nid";
   "s2n_pkey__pkey"; "s2n_map__capacity"; "s2n_map__table";
   "s2n_map_entry__key"; "s2n_map_entry__value"; "s2n_blob__size";
   "s2n_config__use_tickets"; "s2n_config__quic_enabled";
   "s2n_config__use_session_cache"; "s2n_config__client_hello_cb";
   "s2n_config__psk_selection_cb"; "s2n_config__async_pkey_cb";
   "s2n_config__async_offload_cb"; "s2n_config__key_log_cb";
   "s2n_config__session_ticket_cb"; "s2n_config__on_handshake_event";
   "s2n_config__on_timing_checkpoint_cb"; "s2n_config__monotonic_clock";
   "s2n_config__client_cert_auth_type"; "s2n_config__alert_behavior";
   "s2n_config__server_max_early_data_size"; "s2n_config__early_data_cb";
   "s2n_config__cache_delete";
   "s2n_connection__secure"; "s2n_crypto_parameters__cipher_suite";
   "s2n_connection__kex_params__server_ecc_evp_params";
   "s2n_ecc_evp_params__negotiated_curve";
   "s2n_connection__handshake_params__server_cert_sig_scheme";
   "s2n_connection__prf_space"; "s2n_connection__handshake__hashes";
   "s2n_connection__initial"; "s2n_connection__header_in";
   "s2n_connection__buffer_in"; "s2n_connection__in"; "s2n_connection__out";
   "s2n_connection__alert_in"; "s2n_connection__handshake__io";
   "s2n_connection__client_hello__raw_message__data";
   "s2n_connection__client_hello__raw_message__size";
   "s2n_connection__header_in_data"; "s2n_config_size";
   "s2n_connection__alert_in_data";
   "s2n_connection_size"; "s2n_prf_working_space_size";
   "s2n_handshake_hashes_size"; "s2n_crypto_parameters_size";
   "libs2n_size"; "libs2n_data"; "libs2n_data_size";
   "s2n_cipher_suite__record_alg"; "s2n_cipher_suite_size"];;

(* The record algorithm of a cipher suite is the struct that the field      *)
(* record_alg of the suite points to: 24 bytes in the data of the image (the *)
(* cipher object, the hmac algorithm, the flags and, at the offset 16, the   *)
(* 64-bit encryption limit: the number of bytes that a key encrypts); its    *)
(* layout is installed in toplevel_mem.ml.                                   *)

(* ------------------------------------------------------------------------- *)
(* The regions that the two reads of s2n_rd_be16 and the arrays of the       *)
(* policy tables read: s2n_fp_suites arr cs s is the regions read by         *)
(* s2n_suites_rel arr cs s, s2n_fp_codes those of s2n_codes_rel and          *)
(* s2n_fp_read_codes those of s2n_read_codes: the pointer in the array and   *)
(* what it points to.                                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_fp_be16 = new_definition
 `s2n_fp_be16 (a:int64) : (int64#num)list = [a,1; word_add a (word 1),1]`;;

let s2n_fp_suites = define
 `(s2n_fp_suites (arr:int64) ([]:int16 list) (s:armstate) =
    ([]:(int64#num)list)) /\
  (s2n_fp_suites arr (CONS c cs) s =
     CONS (arr,8)
      (APPEND (s2n_fp_be16 (word_add (read (memory :> bytes64 arr) s)
                                     (word s2n_cipher_suite__iana_value)))
              (s2n_fp_suites (word_add arr (word 8)) cs s)))`;;

let s2n_fp_codes = define
 `(s2n_fp_codes (arr:int64) ([]:int16 list) (s:armstate) =
    ([]:(int64#num)list)) /\
  (s2n_fp_codes arr (CONS c cs) s =
     CONS (arr,8)
      (CONS (read (memory :> bytes64 arr) s,2)
            (s2n_fp_codes (word_add arr (word 8)) cs s)))`;;

let s2n_fp_read_codes = define
 `(s2n_fp_read_codes (arr:int64) 0 (s:armstate) = ([]:(int64#num)list)) /\
  (s2n_fp_read_codes arr (SUC n) s =
     CONS (arr,8)
      (CONS (read (memory :> bytes64 arr) s,2)
            (s2n_fp_read_codes (word_add arr (word 8)) n s)))`;;

(* ------------------------------------------------------------------------- *)
(* The regions read by the certificates of the configuration: the link of    *)
(* each node of a chain, its size, the pointer to its bytes and the bytes,   *)
(* the next link (s2n_chain_rel); for a certificate with key (s2n_cert_rel   *)
(* without the read of AWS-LC's region by pkv) the chain and the key         *)
(* structure, the pointer to the key object, the head of the chain and the   *)
(* key type and the key number of the leaf. Also the extents of the structs  *)
(* that the callees of the Certificate and CertificateVerify messages read:  *)
(* the chain and key struct (88 bytes), the private key struct (48) and each *)
(* node of the chain (112 bytes).                                            *)
(* ------------------------------------------------------------------------- *)

let s2n_fp_chain = define
 `(s2n_fp_chain (link:int64) ([]:(byte list)list) (s:armstate) =
    [link,8]) /\
  (s2n_fp_chain link (CONS c cs) s =
     CONS (link,8)
      (let p = read (memory :> bytes64 link) s in
       CONS (p,s2n_cert_size)
       (CONS (word_add p (word s2n_cert__raw__size),4)
        (CONS (word_add p (word s2n_cert__raw__data),8)
         (CONS (read (memory :> bytes64
                       (word_add p (word s2n_cert__raw__data))) s,LENGTH c)
               (s2n_fp_chain (word_add p (word s2n_cert__next)) cs s))))))`;;

let s2n_fp_cert = new_definition
 `s2n_fp_cert (chk:int64) (cert:tls_cert) (s:armstate) : (int64#num)list =
    let cch = read (memory :> bytes64
                (word_add chk (word s2n_cert_chain_and_key__cert_chain))) s
    and pkey = read (memory :> bytes64
                (word_add chk (word s2n_cert_chain_and_key__private_key))) s in
    let leaf = read (memory :> bytes64
                (word_add cch (word s2n_cert_chain__head))) s in
    APPEND [word_add chk (word s2n_cert_chain_and_key__cert_chain),8;
            word_add chk (word s2n_cert_chain_and_key__private_key),8;
            chk,s2n_cert_chain_and_key_size; pkey,48;
            word_add pkey (word s2n_pkey__pkey),8;
            word_add cch (word s2n_cert_chain__head),8;
            word_add leaf (word s2n_cert__pkey_type),4;
            word_add leaf (word s2n_cert__info__public_key_nid),4]
           (s2n_fp_chain (word_add cch (word s2n_cert_chain__head))
                         (tls_cert_chain cert) s)`;;

let s2n_fp_certs = define
 `(s2n_fp_certs ([]:(num#int64)list) ([]:tls_cert list) (s:armstate) =
    ([]:(int64#num)list)) /\
  (s2n_fp_certs ([]:(num#int64)list) (CONS c cs) s = []) /\
  (s2n_fp_certs (CONS p ps) ([]:tls_cert list) s = []) /\
  (s2n_fp_certs (CONS p ps) (CONS c cs) s =
     APPEND (s2n_fp_cert (SND p) c s) (s2n_fp_certs ps cs s))`;;

(* the four slots of the default certificates in the configuration           *)

let s2n_fp_default_certs = new_definition
 `s2n_fp_default_certs (config:int64) : (int64#num)list =
    MAP (\t. (word_add config
                (word(s2n_config__default_certs_by_type + 8 * t)),8))
        [0;1;2;3]`;;

(* ------------------------------------------------------------------------- *)
(* The regions read by s2n_cfg_rel through pointers (not the two fields of   *)
(* the connection): the security policy in the configuration, the four       *)
(* pointers and the KEM preferences of the policy, the preference tables,    *)
(* the default certificates of the configuration with their chains and keys. *)
(* The region of the KEM group count is listed whether or not the pointer is *)
(* NULL (the definition reads it only if it is not: for NULL it is a region  *)
(* of the first page, which s2n_int_heap allows); the read of AWS-LC's       *)
(* region by the decoder pkv is not in this list (it is the region (ka,kl)). *)
(* ------------------------------------------------------------------------- *)

let s2n_fp_cfg_rel = new_definition
 `s2n_fp_cfg_rel (cfg:tls_cfg) (conn:int64) (s:armstate) : (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s
    and override = read (memory :> bytes64
                  (word_add conn
                    (word s2n_connection__security_policy_override))) s in
    let cpolicy = read (memory :> bytes64
                  (word_add config (word s2n_config__security_policy))) s in
    let policy = if override = word 0 then cpolicy else override in
    let cp = read (memory :> bytes64
               (word_add policy
                 (word s2n_security_policy__cipher_preferences))) s
    and ep = read (memory :> bytes64
               (word_add policy
                 (word s2n_security_policy__ecc_preferences))) s
    and sp = read (memory :> bytes64
               (word_add policy
                 (word s2n_security_policy__signature_preferences))) s
    and kem = read (memory :> bytes64
               (word_add policy
                 (word s2n_security_policy__kem_preferences))) s in
    APPEND
     [word_add config (word s2n_config__security_policy),8;
      word_add policy (word s2n_security_policy__cipher_preferences),8;
      word_add policy (word s2n_security_policy__ecc_preferences),8;
      word_add policy (word s2n_security_policy__signature_preferences),8;
      word_add policy (word s2n_security_policy__kem_preferences),8;
      cp,2; word_add cp (word s2n_cipher_preferences__suites),8;
      ep,1; word_add ep (word s2n_ecc_preferences__ecc_curves),8;
      sp,1; word_add sp (word s2n_signature_preferences__signature_schemes),8]
     (APPEND
       [word_add kem (word s2n_kem_preferences__tls13_kem_group_count),1]
       (APPEND
         (s2n_fp_suites (read (memory :> bytes64
                          (word_add cp (word s2n_cipher_preferences__suites)))
                          s) (tls_cfg_suites cfg) s)
         (APPEND
           (s2n_fp_codes (read (memory :> bytes64
                           (word_add ep
                             (word s2n_ecc_preferences__ecc_curves))) s)
                         (tls_cfg_groups cfg) s)
           (APPEND
             (s2n_fp_read_codes (read (memory :> bytes64
                (word_add sp
                  (word s2n_signature_preferences__signature_schemes))) s)
                (val(read (memory :> bytes8 sp) s)) s)
             (APPEND (s2n_fp_default_certs config)
                     (s2n_fp_certs (s2n_default_certs config s)
                                   (tls_cfg_certs cfg) s))))))`;;

(* ------------------------------------------------------------------------- *)
(* The regions read by s2n_cfg_ok through the configuration: its flag bytes  *)
(* and callbacks, and, if there is a domain-name map, the map, its table and *)
(* the values of the entries that are in use (s2n_map_entry_ok: the size of  *)
(* the key and, when it is not 0, the value and the four pointers that it    *)
(* points to, which are the 32 bytes of the value block). Also the extents   *)
(* that the lookup of a name reads in whole: the map struct (24 bytes), its  *)
(* table (48 bytes an entry) and, of an entry in use, the pointer to the     *)
(* bytes of the key with the bytes, and the block of the value (32 bytes).   *)
(* ------------------------------------------------------------------------- *)

let s2n_fp_map_entry = new_definition
 `s2n_fp_map_entry (tbl:int64) (n:num) (s:armstate) : (int64#num)list =
    let e = word_add tbl (word(48 * n)) in
    CONS (word_add e (word (s2n_map_entry__key + s2n_blob__size)),4)
     (if read (memory :> bytes32
          (word_add e (word (s2n_map_entry__key + s2n_blob__size)))) s =
         word 0
      then []
      else let v = read (memory :> bytes64
                     (word_add e (word s2n_map_entry__value))) s in
           CONS (word_add e (word s2n_map_entry__key),8)
            (CONS (read (memory :> bytes64
                    (word_add e (word s2n_map_entry__key))) s,
                   val(read (memory :> bytes32
                     (word_add e (word (s2n_map_entry__key + s2n_blob__size))))
                     s))
             (CONS (word_add e (word s2n_map_entry__value),8)
               [v,32])))`;;

let s2n_fp_map_only = define
 `(s2n_fp_map_only (tbl:int64) 0 (s:armstate) = ([]:(int64#num)list)) /\
  (s2n_fp_map_only tbl (SUC n) s =
     APPEND (s2n_fp_map_entry tbl n s) (s2n_fp_map_only tbl n s))`;;

let s2n_fp_cfg_ok = new_definition
 `s2n_fp_cfg_ok (conn:int64) (s:armstate) : (int64#num)list =
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    let map = read (memory :> bytes64
                (word_add config (word s2n_config__domain_name_to_cert_map)))
                s in
    let tbl = read (memory :> bytes64
                (word_add map (word s2n_map__table))) s
    and cap = val(read (memory :> bytes32
                (word_add map (word s2n_map__capacity))) s) in
    APPEND
     [word_add config (word s2n_config__use_tickets),1;
      word_add config (word s2n_config__quic_enabled),1;
      word_add config (word s2n_config__use_session_cache),1;
      word_add config (word s2n_config__client_hello_cb),8;
      word_add config (word s2n_config__psk_selection_cb),8;
      word_add config (word s2n_config__async_pkey_cb),8;
      word_add config (word s2n_config__async_offload_cb),8;
      word_add config (word s2n_config__key_log_cb),8;
      word_add config (word s2n_config__session_ticket_cb),8;
      word_add config (word s2n_config__on_handshake_event),8;
      word_add config (word s2n_config__on_timing_checkpoint_cb),8;
      word_add config (word s2n_config__monotonic_clock),8;
      word_add config (word s2n_config__client_cert_auth_type),4;
      word_add config (word s2n_config__alert_behavior),4;
      word_add config (word s2n_config__server_max_early_data_size),4;
      word_add config (word s2n_config__early_data_cb),8;
      word_add config (word s2n_config__cache_delete),8;
      word_add config (word s2n_config__domain_name_to_cert_map),8]
     (APPEND (s2n_fp_default_certs config)
       (if map = word 0 then []
        else APPEND [word_add map (word s2n_map__table),8;
                     word_add map (word s2n_map__capacity),4;
                     map,24; tbl,48 * cap]
               (s2n_fp_map_only tbl cap s)))`;;

(* ------------------------------------------------------------------------- *)
(* The regions that the internal part reads through the pointers that the    *)
(* connection stores: the IANA value of the cipher suite of the secure       *)
(* crypto parameters (s2n_conn_suite), and, once a message is in the         *)
(* messages processed, the curve and the signature scheme chosen and the     *)
(* algorithm of the PRF in the struct of the suite (s2n_int_choice: ms are   *)
(* the messages of its argument). The field of the PRF of the suite struct   *)
(* is listed with the IANA value whatever the messages: the struct, a        *)
(* static object of the image (or of the application), is apart from the    *)
(* connection and the blocks that it owns.                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_fp_suite = new_definition
 `s2n_fp_suite (conn:int64) (s:armstate) : (int64#num)list =
    let cs = read (memory :> bytes64
                (word_add (read (memory :> bytes64
                            (word_add conn (word s2n_connection__secure))) s)
                          (word s2n_crypto_parameters__cipher_suite))) s in
    let ra = read (memory :> bytes64
                (word_add cs (word s2n_cipher_suite__record_alg))) s in
    APPEND (s2n_fp_be16 (word_add cs (word s2n_cipher_suite__iana_value)))
           [word_add cs (word s2n_cipher_suite__prf_alg),4;
            word_add cs (word s2n_cipher_suite__record_alg),8;
            word_add ra (word s2n_record_algorithm__encryption_limit),8;
            cs,s2n_cipher_suite_size; ra,s2n_record_algorithm_size]`;;

let s2n_fp_choice = new_definition
 `s2n_fp_choice (ms:(byte list)list) (conn:int64) (s:armstate) :
    (int64#num)list =
    if ms = [] then []
    else [read (memory :> bytes64
          (word_add conn (word
            (s2n_connection__kex_params__server_ecc_evp_params +
             s2n_ecc_evp_params__negotiated_curve)))) s,2;
          read (memory :> bytes64
          (word_add conn (word
            s2n_connection__handshake_params__server_cert_sig_scheme))) s,2;
          word_add (read (memory :> bytes64
                     (word_add (read (memory :> bytes64
                                 (word_add conn
                                   (word s2n_connection__secure))) s)
                               (word s2n_crypto_parameters__cipher_suite))) s)
                   (word s2n_cipher_suite__prf_alg),4]`;;

(* The foreign footprint: what the invariant reads through the pointers of   *)
(* the connection into memory that the connection does not own. The group of *)
(* the key exchange (s2n_int_kex) is read from the curve that the connection *)
(* points to, which is NULL until a curve is chosen: s2n_fp_kex always has   *)
(* the region, and the first page, the 4096 bytes at address 0, which the    *)
(* environment keeps apart from everything that a call writes, is among the  *)
(* places that a foreign region may be in (s2n_int_heap).                    *)

(* the extent of the configuration of the connection: the whole struct, so   *)
(* that a callee that reads other fields of it can rely on it as a block     *)

let s2n_fp_config = new_definition
 `s2n_fp_config (conn:int64) (s:armstate) : (int64#num)list =
    [read (memory :> bytes64
       (word_add conn (word s2n_connection__config))) s,s2n_config_size]`;;

let s2n_fp_kex = new_definition
 `s2n_fp_kex (conn:int64) (s:armstate) : (int64#num)list =
    [read (memory :> bytes64
       (word_add conn (word
         (s2n_connection__kex_params__server_ecc_evp_params +
          s2n_ecc_evp_params__negotiated_curve)))) s,2]`;;

let s2n_fp_foreign = new_definition
 `s2n_fp_foreign (cfg:tls_cfg) (conn:int64) (ms:(byte list)list)
                 (s:armstate) : (int64#num)list =
    APPEND (s2n_fp_config conn s)
     (APPEND (s2n_fp_cfg_rel cfg conn s)
      (APPEND (s2n_fp_cfg_ok conn s)
       (APPEND (s2n_pol_regions conn s)
        (APPEND (s2n_fp_suite conn s)
         (APPEND (s2n_fp_kex conn s) (s2n_fp_choice ms conn s))))))`;;

(* ------------------------------------------------------------------------- *)
(* The blocks that the connection owns: the connection, the PRF working      *)
(* space, the handshake hashes, the initial and the secure crypto            *)
(* parameters (each if not NULL), the blob of every stuffer that owns it     *)
(* (the flag alloced, bit 0 of the byte at 36 of the stuffer; a NULL blob    *)
(* is no block; handshake.io always owns its blob, s2n_int_hio says so, and  *)
(* the flags byte is not read here: the handlers of the messages write it)   *)
(* and the stored ClientHello (raw_message) if it is not NULL. The list has  *)
(* twelve regions in this order, whatever the state: a block that is absent  *)
(* is the empty region at address 0 (the empty region is apart from every    *)
(* region), so that the facts about pairs of blocks are plain conjuncts.     *)
(* ------------------------------------------------------------------------- *)

let s2n_owned = new_definition
 `s2n_owned (conn:int64) (s:armstate) : (int64#num)list =
    let rd64 = (\off. read (memory :> bytes64 (word_add conn (word off))) s)
    and rd32 = (\off. val(read (memory :> bytes32
                           (word_add conn (word off))) s))
    and rd8 = (\off. read (memory :> bytes8 (word_add conn (word off))) s) in
    let stf = (\off. if bit 0 (rd8 (off + 36))
                     then s2n_fp_blk (rd64 off) (rd32 (off + 8))
                     else (word 0,0)) in
    [conn,s2n_connection_size;
     s2n_fp_blk (rd64 s2n_connection__prf_space) s2n_prf_working_space_size;
     s2n_fp_blk (rd64 s2n_connection__handshake__hashes)
                s2n_handshake_hashes_size;
     s2n_fp_blk (rd64 s2n_connection__initial) s2n_crypto_parameters_size;
     s2n_fp_blk (rd64 s2n_connection__secure) s2n_crypto_parameters_size;
     stf s2n_connection__header_in; stf s2n_connection__buffer_in;
     stf s2n_connection__in; stf s2n_connection__out;
     stf s2n_connection__alert_in;
     s2n_fp_blk (rd64 s2n_connection__handshake__io)
                (rd32 (s2n_connection__handshake__io + 8));
     s2n_fp_blk (rd64 s2n_connection__client_hello__raw_message__data)
                (rd32 s2n_connection__client_hello__raw_message__size)]`;;

(* ------------------------------------------------------------------------- *)
(* The shape of the buffers, which the reads of the invariant through them   *)
(* rely on: the stuffer header_in is a view of the 5 bytes inside the        *)
(* connection (the inline buffer of the record header); buffer_in and out    *)
(* own their blobs (a handshake that has not finished never frees them:      *)
(* s2n_connection_wipe makes them with the allocator and the code of the     *)
(* handshake only resizes them); and the stuffer `in`, a view of buffer_in   *)
(* after the record header; a NULL blob has the size 0 in all six stuffers  *)
(* (the invariant of the blobs of s2n-tls, which the release build does not  *)
(* check), so that the bytes pending in `in` and in the record header        *)
(* (s2n_srv_pending_in) and the bytes of out lie in the connection or in the *)
(* blobs that it owns.                                                       *)
(* ------------------------------------------------------------------------- *)

(* D1b-xii (a231): the last two conjuncts: the stuffer alert_in is a view of *)
(* the 2 bytes that the connection has for it (the inline buffer of the      *)
(* alert: the data pointer is the address of that buffer inside the          *)
(* connection and the size is 2), as header_in is a view of the 5 bytes of   *)
(* the record header.                                                        *)

let s2n_int_shape = new_definition
 `s2n_int_shape (conn:int64) (s:armstate) <=>
    read (memory :> bytes64
      (word_add conn (word s2n_connection__header_in))) s =
    word_add conn (word s2n_connection__header_in_data) /\
    read (memory :> bytes32
      (word_add conn (word (s2n_connection__header_in + 8)))) s = word 5 /\
    bit 0 (read (memory :> bytes8
      (word_add conn (word (s2n_connection__buffer_in + 36)))) s) /\
    bit 0 (read (memory :> bytes8
      (word_add conn (word (s2n_connection__out + 36)))) s) /\
    ALL (\off. read (memory :> bytes64 (word_add conn (word off))) s = word 0
               ==> read (memory :> bytes32
                     (word_add conn (word (off + 8)))) s = word 0)
        [s2n_connection__header_in; s2n_connection__buffer_in;
         s2n_connection__in; s2n_connection__out; s2n_connection__alert_in;
         s2n_connection__handshake__io] /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__alert_in))) s =
    word_add conn (word s2n_connection__alert_in_data) /\
    read (memory :> bytes32
      (word_add conn (word (s2n_connection__alert_in + 8)))) s = word 2`;;

(* ------------------------------------------------------------------------- *)
(* The blobs of the five stuffers other than handshake.io (the data and      *)
(* the allocated size: the shape that the callees of the read and send       *)
(* chains need; handshake.io has them in s2n_int_hio). For each of the       *)
(* five, the end of the blob does not wrap, and when the stuffer owns its    *)
(* blob (the flag alloced) the size is at most the allocated size, a NULL    *)
(* blob has no allocated bytes, and the blob is a live block with its        *)
(* allocated size (in the allocator that the deployment assumes, without     *)
(* mlock, it is allocated with the size that was asked for). header_in and   *)
(* alert_in are views of the connection, not owning; buffer_in and out are   *)
(* growable stuffers (bits 0 and 1 of the flags byte), untainted until       *)
(* they have a blob, and with a blob of a growable kind (bit 0 of the byte   *)
(* at the offset 16 of the blob); in, the stuffer of the record that is      *)
(* read, owns an empty blob or is a view; a buffer_in that has a blob has    *)
(* at least the 16384 bytes that the first read allocates (the handlers of   *)
(* the handshake never shrink it). Established by s2n_connection_wipe (the   *)
(* blobs are empty) and by the first read (buffer_in) and the first write    *)
(* (out), which allocate exactly the size asked for; kept by the handlers    *)
(* of the handshake, which only move the cursors.                            *)
(* ------------------------------------------------------------------------- *)

(* D1b-xii (a231): the last conjunct: the stuffer alert_in is not growable   *)
(* (bit 1 of its flags byte is clear: it neither owns nor resizes its view). *)

let s2n_int_blobs = new_definition
 `s2n_int_blobs (conn:int64) (live:H->(int64#num)list) (h:H)
                (s:armstate) <=>
    ALL (\off.
          let st = word_add conn (word off) in
          let data = read (memory :> bytes64 st) s
          and size = val(read (memory :> bytes32 (word_add st (word 8))) s)
          and alc = val(read (memory :> bytes32 (word_add st (word 12))) s)
          and fl = read (memory :> bytes8 (word_add st (word 36))) s in
          val data + size < 2 EXP 64 /\
          (bit 0 fl
           ==> size <= alc /\ (data = word 0 ==> alc = 0) /\
               (~(data = word 0) ==> MEM (data,alc) (live h))))
        [s2n_connection__header_in; s2n_connection__buffer_in;
         s2n_connection__in; s2n_connection__out;
         s2n_connection__alert_in] /\
    ~bit 0 (read (memory :> bytes8
              (word_add conn (word (s2n_connection__header_in + 36)))) s) /\
    ~bit 0 (read (memory :> bytes8
              (word_add conn (word (s2n_connection__alert_in + 36)))) s) /\
    ALL (\off.
          let st = word_add conn (word off) in
          let data = read (memory :> bytes64 st) s
          and grow = read (memory :> bytes8 (word_add st (word 16))) s
          and fl = read (memory :> bytes8 (word_add st (word 36))) s in
          bit 0 fl /\ bit 1 fl /\
          (data = word 0 ==> ~bit 2 fl) /\
          (~(data = word 0) ==> bit 0 grow))
        [s2n_connection__buffer_in; s2n_connection__out] /\
    (let st = word_add conn (word s2n_connection__in) in
     bit 0 (read (memory :> bytes8 (word_add st (word 36))) s)
     ==> read (memory :> bytes64 st) s = word 0 /\
         read (memory :> bytes32 (word_add st (word 8))) s = word 0 /\
         read (memory :> bytes32 (word_add st (word 12))) s = word 0) /\
    (let st = word_add conn (word s2n_connection__buffer_in) in
     ~(read (memory :> bytes64 st) s = word 0)
     ==> 16384 <= val(read (memory :> bytes32 (word_add st (word 8))) s)) /\
    ~bit 1 (read (memory :> bytes8
              (word_add conn (word (s2n_connection__alert_in + 36)))) s)`;;

(* ------------------------------------------------------------------------- *)
(* THE HEAP CONJUNCT of the internal part (a conjunct of s2n_srv_int_core    *)
(* and of s2n_drv_int_core): the blocks that the connection owns are live    *)
(* and pairwise disjoint (the empty regions of absent blocks excepted), and  *)
(* every region that the invariant reads through pointers into memory that   *)
(* is not the connection's is in the image (the code and read-only data, or  *)
(* the writable data), or in the first page (a NULL pointer that the code    *)
(* reads through: the curve of the key exchange before it is chosen), or in  *)
(* a live block and apart from the blocks that the connection owns. The     *)
(* configuration, the chain-and-key struct of each default certificate and   *)
(* its private key struct (48 bytes) are whole blocks of the allocator. ms   *)
(* are the messages that the stored choices are about (those of the trace    *)
(* and of the event in flight, as in s2n_int_choice).                        *)
(*                                                                           *)
(* The blocks that the connection owns are apart from the configuration     *)
(* block too (the last conjunct: the stored hello, the buffers and the       *)
(* hashes are other blocks of the allocator than the configuration).         *)
(*                                                                           *)
(* The regions behind the configuration (the chain-and-key structs of the    *)
(* default certificates with their chains and keys, the domain-name map, its *)
(* table and the pieces of its entries) are apart from the configuration     *)
(* block: the configuration is a whole block of the allocator and the blocks *)
(* that it points to are other blocks (the lift of a handler carves the      *)
(* configuration out of the regions of the allocator, so that a region       *)
(* inside it could not be one of the foreign regions of the last disjunct).  *)
(* ------------------------------------------------------------------------- *)

let s2n_int_heap = new_definition
 `s2n_int_heap (pc:num) (cfg:tls_cfg) (conn:int64)
    (live:H->(int64#num)list) (h:H) (ms:(byte list)list)
    (s:armstate) <=>
    s2n_int_shape conn s /\ s2n_int_blobs conn live h s /\
    ALL (\b. SND b = 0 \/ MEM b (live h)) (s2n_owned conn s) /\
    PAIRWISE nonoverlapping (s2n_owned conn s) /\
    (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
     MEM (config,s2n_config_size) (live h) /\
     ALL (\p. MEM (SND p,s2n_cert_chain_and_key_size) (live h) /\
              MEM (read (memory :> bytes64
                    (word_add (SND p)
                      (word s2n_cert_chain_and_key__private_key))) s,48)
                  (live h))
         (s2n_default_certs config s)) /\
    (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
     let map = read (memory :> bytes64
                (word_add config (word s2n_config__domain_name_to_cert_map)))
                s in
     let tbl = read (memory :> bytes64
                (word_add map (word s2n_map__table))) s
     and cap = val(read (memory :> bytes32
                (word_add map (word s2n_map__capacity))) s) in
     ALL (\r. SND r = 0 \/ nonoverlapping r (config,s2n_config_size))
         (APPEND (s2n_fp_certs (s2n_default_certs config s)
                               (tls_cfg_certs cfg) s)
                 (if map = word 0 then []
                  else APPEND [map,24; tbl,48 * cap]
                              (s2n_fp_map_only tbl cap s)))) /\
    ALL (\r. EX (contained r) [word 0,4096; word pc,libs2n_size;
                               word(pc + libs2n_data),libs2n_data_size] \/
             (EX (contained r) (live h) /\
              ALL (nonoverlapping r) (s2n_owned conn s)))
        (s2n_fp_foreign cfg conn ms s) /\
    (let config = read (memory :> bytes64
                    (word_add conn (word s2n_connection__config))) s in
     ALL (\r. SND r = 0 \/ nonoverlapping r (config,s2n_config_size))
         (s2n_owned conn s))`;;
