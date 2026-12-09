(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* What the lifts of the two hello handlers (s2n_server_hello_retry_send     *)
(* and s2n_server_hello_send, s2n_contracts_discharged_hssh.ml) need of the  *)
(* image and of the connection beyond the invariant of the top-level         *)
(* statement. The lemmas of the lifts take each group as a hypothesis in     *)
(* the form "the environment (or the invariant) implies it", so that the     *)
(* group can be moved into s2n_srv_env, the heap part or the invariant       *)
(* when it is added there, and the hypothesis is then proved by unfolding.   *)
(*                                                                           *)
(*  - s2n_hssh_data pc mds s: the bytes of the writable data of the image    *)
(*    that are not relocated slots (s2n_srv_env has the slots and the        *)
(*    tables only). Two origins, marked in the definition:                   *)
(*      STATIC: the initializers of the image (the loader copies them and    *)
(*      nothing writes them: the random of the HelloRetryRequest, the count  *)
(*      and the types of the extension lists, the table of the extension     *)
(*      ids, the descriptors of the curves, the TLS 1.3 cipher suites);      *)
(*      INIT: what s2n_init leaves (the table of the digest algorithms of    *)
(*      AWS-LC, mds: the hypothesis that the library is initialised).        *)
(*  - s2n_hssh_regions pc conn s: the pointers that the connection holds     *)
(*    point to the static objects of the library: the negotiated curve and   *)
(*    the cipher suite of the secure crypto parameters (the committed        *)
(*    theorems read them through pointers: they need the objects in the      *)
(*    data of the library, whose contents s2n_hssh_data gives).              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_lift.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hssh_rfc.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_hello_retry_send_callbacks_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["data_hello_retry_req_random"; "data_extension_lists";
   "data_s2n_extension_ianas_to_ids"; "data_s2n_evp_mds";
   "data_s2n_server_supported_versions_extension";
   "data_s2n_server_cookie_extension"; "data_s2n_server_key_share_extension";
   "data_s2n_server_psk_extension"; "s2n_extension_type_list_size";
   "s2n_extension_type_list__count"; "s2n_extension_type__iana_value";
   "s2n_extension_type__is_response"; "s2n_extension_type__minimum_version";
   "data_s2n_ecc_curve_x25519"; "data_s2n_ecc_curve_secp521r1";
   "data_s2n_ecc_curve_secp384r1"; "data_s2n_ecc_curve_secp256r1";
   "data_s2n_tls13_chacha20_poly1305_sha256";
   "data_s2n_tls13_aes_256_gcm_sha384"; "data_s2n_tls13_aes_128_gcm_sha256";
   "s2n_cipher_suite__iana_value"; "s2n_cipher_suite__prf_alg";
   "s2n_ecdhe_server_curve"; "s2n_ecdhe_client_pkey"; "s2n_kss_pq_skg";
   "s2n_connection__kex_params__client_ecc_evp_params__negotiated_curve";
   "s2n_connection__secure"; "s2n_crypto_parameters__cipher_suite";
   "libs2n_data"; "libs2n_data_size"];;

(* ------------------------------------------------------------------------- *)
(* The data of the image, in the order of the conjuncts of s2n_hssh_data     *)
(* (the values are those of the ELF of the image, tmp-free: read with the    *)
(* loader's layout; the fields of an extension type are iana_value (16       *)
(* bits), is_response (8) and minimum_version (16 bits at 4), those of a     *)
(* curve descriptor iana (16 bits at 0), libcrypto nid (32 bits at 4) and    *)
(* share size (8 bits at 16)):                                               *)
(*                                                                           *)
(*  1 STATIC (initializer): the 32 bytes of the random of the                *)
(*    HelloRetryRequest;                                                     *)
(*  2 STATIC: the counts of the lists hello_retry_request_extensions (entry  *)
(*    1 of extension_lists) and tls13_server_hello_extensions (entry 3): 3;  *)
(*  3 STATIC: the types supported_versions (43, response, from version 0),   *)
(*    cookie (44, not a response, from 34), key_share (51, response, 34) and *)
(*    pre_shared_key (41, response, 34);                                     *)
(*  4 STATIC: the table of the ids of the 60 ianas of the extensions;        *)
(*  5 INIT (what s2n_init leaves: the library is initialised): the table of  *)
(*    the digest algorithms of AWS-LC is that of the objects mds;            *)
(*  6 STATIC: the descriptors of x25519 (29, nid 948, 32 bytes), secp521r1   *)
(*    (25, 716, 133), secp384r1 (24, 715, 97) and secp256r1 (23, 415, 65);   *)
(*  7 STATIC: the three TLS 1.3 cipher suites with their iana values and the *)
(*    prf algorithm of s2n-tls (SHA-256: 4, SHA-384: 5).                     *)
(* ------------------------------------------------------------------------- *)

let s2n_hssh_data = new_definition
 `s2n_hssh_data (pc:num) (mds:num->int64) (s:armstate) <=>
    read (memory :> bytes(word(pc + data_hello_retry_req_random),32)) s =
    num_of_bytelist tls_hello_retry_request_random /\
    read (memory :> bytes8(word(pc + data_extension_lists +
          s2n_extension_type_list_size * 1 +
          s2n_extension_type_list__count))) s = word 3 /\
    read (memory :> bytes8(word(pc + data_extension_lists +
          s2n_extension_type_list_size * 3 +
          s2n_extension_type_list__count))) s = word 3 /\
    read (memory :> bytes16(word(pc +
          data_s2n_server_supported_versions_extension +
          s2n_extension_type__iana_value))) s = word 43 /\
    read (memory :> bytes8(word(pc +
          data_s2n_server_supported_versions_extension +
          s2n_extension_type__is_response))) s = word 1 /\
    read (memory :> bytes16(word(pc +
          data_s2n_server_supported_versions_extension +
          s2n_extension_type__minimum_version))) s = word 0 /\
    read (memory :> bytes16(word(pc + data_s2n_server_cookie_extension +
          s2n_extension_type__iana_value))) s = word 44 /\
    read (memory :> bytes8(word(pc + data_s2n_server_cookie_extension +
          s2n_extension_type__is_response))) s = word 0 /\
    read (memory :> bytes16(word(pc + data_s2n_server_cookie_extension +
          s2n_extension_type__minimum_version))) s = word 34 /\
    read (memory :> bytes16(word(pc + data_s2n_server_key_share_extension +
          s2n_extension_type__iana_value))) s = word 51 /\
    read (memory :> bytes8(word(pc + data_s2n_server_key_share_extension +
          s2n_extension_type__is_response))) s = word 1 /\
    read (memory :> bytes16(word(pc + data_s2n_server_key_share_extension +
          s2n_extension_type__minimum_version))) s = word 34 /\
    read (memory :> bytes16(word(pc + data_s2n_server_psk_extension +
          s2n_extension_type__iana_value))) s = word 41 /\
    read (memory :> bytes8(word(pc + data_s2n_server_psk_extension +
          s2n_extension_type__is_response))) s = word 1 /\
    read (memory :> bytes16(word(pc + data_s2n_server_psk_extension +
          s2n_extension_type__minimum_version))) s = word 34 /\
    (!i. i < 60
         ==> read (memory :> bytes8(word(pc +
               data_s2n_extension_ianas_to_ids + i))) s =
             word(s2n_extension_id_gcc13_O2(word i))) /\
    read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
    s2n_evp_mds_gcc13_O2 mds /\
    read (memory :> bytes16(word(pc + data_s2n_ecc_curve_x25519))) s =
    word 29 /\
    read (memory :> bytes32(word(pc + data_s2n_ecc_curve_x25519 + 4))) s =
    word 948 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_x25519 + 16))) s =
    word 32 /\
    read (memory :> bytes16(word(pc + data_s2n_ecc_curve_secp521r1))) s =
    word 25 /\
    read (memory :> bytes32(word(pc + data_s2n_ecc_curve_secp521r1 + 4))) s =
    word 716 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp521r1 + 16))) s =
    word 133 /\
    read (memory :> bytes16(word(pc + data_s2n_ecc_curve_secp384r1))) s =
    word 24 /\
    read (memory :> bytes32(word(pc + data_s2n_ecc_curve_secp384r1 + 4))) s =
    word 715 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp384r1 + 16))) s =
    word 97 /\
    read (memory :> bytes16(word(pc + data_s2n_ecc_curve_secp256r1))) s =
    word 23 /\
    read (memory :> bytes32(word(pc + data_s2n_ecc_curve_secp256r1 + 4))) s =
    word 415 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp256r1 + 16))) s =
    word 65 /\
    read (memory :> bytelist(word(pc +
          data_s2n_tls13_aes_128_gcm_sha256 + s2n_cipher_suite__iana_value),
          2)) s = [word 0x13; word 0x01] /\
    read (memory :> bytes32(word(pc + data_s2n_tls13_aes_128_gcm_sha256 +
          s2n_cipher_suite__prf_alg))) s = word 4 /\
    read (memory :> bytelist(word(pc +
          data_s2n_tls13_aes_256_gcm_sha384 + s2n_cipher_suite__iana_value),
          2)) s = [word 0x13; word 0x02] /\
    read (memory :> bytes32(word(pc + data_s2n_tls13_aes_256_gcm_sha384 +
          s2n_cipher_suite__prf_alg))) s = word 5 /\
    read (memory :> bytelist(word(pc +
          data_s2n_tls13_chacha20_poly1305_sha256 +
          s2n_cipher_suite__iana_value),2)) s = [word 0x13; word 0x03] /\
    read (memory :> bytes32(word(pc + data_s2n_tls13_chacha20_poly1305_sha256 +
          s2n_cipher_suite__prf_alg))) s = word 4`;;

(* ------------------------------------------------------------------------- *)
(* The pointers of the connection to the static objects of the library: the  *)
(* negotiated curve of the server and the cipher suite of the secure crypto  *)
(* parameters are descriptors of the table of the image.                     *)
(* ------------------------------------------------------------------------- *)

let s2n_hssh_regions = new_definition
 `s2n_hssh_regions (pc:num) (conn:int64) (s:armstate) <=>
    (let curve = read (memory :> bytes64
           (word_add conn (word s2n_ecdhe_server_curve))) s
     and secure = read (memory :> bytes64
           (word_add conn (word s2n_connection__secure))) s in
     let cs = read (memory :> bytes64
           (word_add secure (word s2n_crypto_parameters__cipher_suite))) s in
     MEM curve [word(pc + data_s2n_ecc_curve_x25519);
                word(pc + data_s2n_ecc_curve_secp521r1);
                word(pc + data_s2n_ecc_curve_secp384r1);
                word(pc + data_s2n_ecc_curve_secp256r1)] /\
     MEM cs [word(pc + data_s2n_tls13_aes_128_gcm_sha256);
             word(pc + data_s2n_tls13_aes_256_gcm_sha384);
             word(pc + data_s2n_tls13_chacha20_poly1305_sha256)])`;;

(* ------------------------------------------------------------------------- *)
(* The handlers that change AWS-LC's region (the digest contexts, the key    *)
(* objects) cannot be blind to it: the parts of the invariant that read the  *)
(* region only through the decoders of AWS-LC (the AEAD contexts, the key    *)
(* objects, the keys of the certificates) are blind to every change that     *)
(* keeps the values of those decoders, and the part with the hashes is       *)
(* shown by the handler itself.                                              *)
(*                                                                           *)
(*  - s2n_hssh_core_nh: s2n_hsl_int_core_nohio without the hashes;           *)
(*  - s2n_hssh_rest_nh: s2n_hsl_rest without the hashes (the rest of the     *)
(*    invariant that the handler does not describe: S2N_HSSH_REST_SPLIT);    *)
(*  - s2n_hssh_blind J K W ds ka kl s: J holds at every state s' that has K *)
(*    and whose memory agrees with that of s outside the regions W of the    *)
(*    footprint and whose region of AWS-LC (ka,kl), which W contains, has    *)
(*    the values of the decoders ds of the region of s (the generalisation   *)
(*    of s2n_hsl_blind of s2n_hsl_defs.ml, which is the case without the     *)
(*    decoders and K). K is what the handler gives of its own writes that    *)
(*    the invariant reads: the HelloRetryRequest resets the bitmap of the    *)
(*    requests received, which the stored ClientHello (s2n_int_ch) reads.    *)
(* ------------------------------------------------------------------------- *)

let s2n_hssh_core_nh = new_definition
 `s2n_hssh_core_nh (pc:num) (ka:int64) (kl:num)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate) <=>
    s2n_srv_out conn (tls_g_out P g) s /\
    s2n_rel_rec P conn (tls_g_tr g) (tls_g_ri g) (tls_g_ro g) (tls_g_ss g)
      s /\
    s2n_hsl_int_bufs_nohio conn live h s /\
    s2n_int_sid conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_ch conn live h (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_misc conn g s /\
    s2n_int_secrets P conn (tls_g_ss g) (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_choice cfg conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_aead P ka kl aeadv blkv cipv conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_ss g) s /\
    s2n_int_kex P ka kl kv conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (tls_g_fl g)
      (tls_g_ss g) s /\
    s2n_int_heap pc cfg conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_fresh conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_suite pc conn s /\
    s2n_int_scheme pc conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_out pc conn live h g s /\
    s2n_int_map P conn s`;;

let S2N_HSSH_CORE_SPLIT = prove
 (`!(pc:num) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate).
     s2n_hsl_int_core_nohio pc ka kl mds mdr blkv aeadv cipv kv P cfg conn
       live h g s <=>
     s2n_hssh_core_nh pc ka kl blkv aeadv cipv kv P cfg conn live h g s /\
     s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs (tls_g_tr g))
       (tls_g_fl g) s`,
  REWRITE_TAC[s2n_hsl_int_core_nohio; s2n_hssh_core_nh] THEN
  CONV_TAC TAUT);;

let s2n_hssh_rest_nh = new_definition
 `s2n_hssh_rest_nh (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate) <=>
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_srv_mem_in pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_ri g) (tls_g_rest g) s /\
    s2n_hssh_core_nh pc ka kl blkv aeadv cipv kv P cfg conn live h g s /\
    s2n_srv_heap conn live h s`;;

let S2N_HSSH_REST_SPLIT = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate).
     s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s <=>
     s2n_hssh_rest_nh pc imp hs12 sm12 pkv ka kl blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs (tls_g_tr g))
       (tls_g_fl g) s`,
  REWRITE_TAC[s2n_hsl_rest; s2n_hssh_rest_nh; S2N_HSSH_CORE_SPLIT] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The part of the invariant of a send handler of the first hello without    *)
(* the stored ClientHello (s2n_int_ch): since D1b-iii the clause of s2n_int_ *)
(* ch on the bitmap of the requests received (the bits of supported_versions *)
(* and key_share are set unless a HelloRetryRequest is in the trace) depends *)
(* on the messages through tls_has_hrr, and the HelloRetryRequest handler    *)
(* zeroes the bitmap: the stored ClientHello is the one part whose blindness *)
(* to the regions written is stated with the messages AFTER the handler.     *)
(* ------------------------------------------------------------------------- *)

let s2n_hssh_core_nc = new_definition
 `s2n_hssh_core_nc (pc:num) (ka:int64) (kl:num)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate) <=>
    s2n_srv_out conn (tls_g_out P g) s /\
    s2n_rel_rec P conn (tls_g_tr g) (tls_g_ri g) (tls_g_ro g) (tls_g_ss g)
      s /\
    s2n_hsl_int_bufs_nohio conn live h s /\
    s2n_int_sid conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_misc conn g s /\
    s2n_int_secrets P conn (tls_g_ss g) (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_choice cfg conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_aead P ka kl aeadv blkv cipv conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_ss g) s /\
    s2n_int_kex P ka kl kv conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (tls_g_fl g)
      (tls_g_ss g) s /\
    s2n_int_heap pc cfg conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_fresh conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_suite pc conn s /\
    s2n_int_scheme pc conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_out pc conn live h g s /\
    s2n_int_map P conn s`;;

let S2N_HSSH_CORE_NC_SPLIT = prove
 (`!(pc:num) (ka:int64) (kl:num)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate).
     s2n_hssh_core_nh pc ka kl blkv aeadv cipv kv P cfg conn live h g s <=>
     s2n_hssh_core_nc pc ka kl blkv aeadv cipv kv P cfg conn live h g s /\
     s2n_int_ch conn live h (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
       s`,
  REWRITE_TAC[s2n_hssh_core_nh; s2n_hssh_core_nc] THEN CONV_TAC TAUT);;

let s2n_hssh_rest_nc = new_definition
 `s2n_hssh_rest_nc (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate) <=>
    inpf (read (memory :> bytes(io,iol)) s) = tls_g_inp g /\
    outpf (read (memory :> bytes(io,iol)) s) = tls_g_S g /\
    s2n_srv_mem_in pc imp hs12 sm12 pkv ka kl conn recvf sendf rctx sctx cfg
      (tls_g_tr g) (tls_g_ri g) (tls_g_rest g) s /\
    s2n_hssh_core_nc pc ka kl blkv aeadv cipv kv P cfg conn live h g s /\
    s2n_srv_heap conn live h s`;;

let S2N_HSSH_REST_NC_SPLIT = prove
 (`!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (h:H) (g:tls_ghost) (s:armstate).
     s2n_hssh_rest_nh pc imp hs12 sm12 pkv ka kl blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s <=>
     s2n_hssh_rest_nc pc imp hs12 sm12 pkv ka kl blkv aeadv cipv kv P cfg
       conn recvf sendf rctx sctx io iol inpf outpf live h g s /\
     s2n_int_ch conn live h (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
       s`,
  REWRITE_TAC[s2n_hssh_rest_nh; s2n_hssh_rest_nc; S2N_HSSH_CORE_NC_SPLIT] THEN
  CONV_TAC TAUT);;

let s2n_hssh_blind = new_definition
 `s2n_hssh_blind (J:armstate->bool) (K:armstate->bool) (W:(int64#num)list)
    (ds:num->D) (ka:int64) (kl:num) (s:armstate) <=>
    !s'. (!a:int64. ALL (nonoverlapping (a,1)) W
                    ==> read (memory :> bytes8 a) s' =
                        read (memory :> bytes8 a) s) /\
         ds (read (memory :> bytes(ka,kl)) s') =
         ds (read (memory :> bytes(ka,kl)) s) /\
         K s'
         ==> J s'`;;

(* ------------------------------------------------------------------------- *)
(* The HelloRetryRequest. What the image's handler needs of the position of  *)
(* the driver, of the connection and of the ClientHello that the invariant   *)
(* does not state (the handler sends the HelloRetryRequest only when the     *)
(* client's key share did not give a usable group):                          *)
(*                                                                           *)
(*  - s2n_hssh_hrr_pos: the entry of the tables at the position is the       *)
(*    HELLO_RETRY_MSG (the same message type as the ServerHello: the         *)
(*    tables tell them apart), and the trace is the first ClientHello alone  *)
(*    (the driver sends a HelloRetryRequest for the first one only). It is   *)
(*    knowledge of the driver, a part of foot;                               *)
(*  - s2n_hssh_hrr_conn: the connection state of the HelloRetryRequest: no   *)
(*    key object of the client and no curve of the client (its key share was *)
(*    not usable; the invariant says the curve is NULL after the             *)
(*    HelloRetryRequest and the handler keeps the key exchange parameters),  *)
(*    no kem group of the server, the versions TLS 1.3 (34) of the           *)
(*    connection and of the server, an empty cookie, the extensions          *)
(*    supported_versions (43) and key_share (51) requested (the bits of the  *)
(*    bitmap of the requests received), room for the message in the stuffer  *)
(*    handshake.io (1024 bytes at least: the driver resizes it to its        *)
(*    fragment size), a session id of at most 32 bytes (RFC 8446, 4.1.2),   *)
(*    and the blob of handshake.io                                           *)
(*    is none of the blocks of the handshake hashes, of the secure crypto    *)
(*    parameters and of the initial ones (the invariant has them as live     *)
(*    blocks, pairwise apart: PAIRWISE nonoverlapping of the owned blocks;   *)
(*    the lemma takes the pointers apart);                                   *)
(*  - s2n_hssh_hrr_ch: the first ClientHello has a key_share extension but   *)
(*    no key share for the group of the curve that the connection stores.    *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__actual_protocol_version";
   "s2n_connection__server_protocol_version"; "s2n_connection__cookie__size";
   "s2n_connection__extension_requests_received";
   "s2n_connection__extension_requests_sent";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__state_machine";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__message_number";
   "s2n_connection__handshake__hashes"; "s2n_connection__session_id_len";
   "s2n_connection__session_id"; "s2n_connection__initial";
   "s2n_crypto_parameters__client_record_mac";
   "s2n_connection__handshake__client_hello_received";
   "s2n_connection__client_hello__parsed";
   "s2n_connection__handshake_params__server_random";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_handshake_hashes_size"];;

let s2n_hssh_hrr_pos = new_definition
 `s2n_hssh_hrr_pos (conn:int64) (hs12:num) (g:tls_ghost) (s:armstate) <=>
    s2n_conn_message_type_gcc13_O2
     (read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__state_machine))) s)
     hs12
     (val(read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__handshake_type))) s))
     (val(read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__message_number))) s)) =
    HELLO_RETRY_MSG /\
    (?m1. tls_g_tr g = [EvMsg T m1])`;;

let s2n_hssh_hrr_conn = new_definition
 `s2n_hssh_hrr_conn (conn:int64) (s:armstate) <=>
    read (memory :> bytes64 (word_add conn (word s2n_ecdhe_client_pkey))) s =
    word 0 /\
    read (memory :> bytes64 (word_add conn (word
      s2n_connection__kex_params__client_ecc_evp_params__negotiated_curve)))
      s = word 0 /\
    read (memory :> bytes64 (word_add conn (word s2n_kss_pq_skg))) s =
    word 0 /\
    read (memory :> bytes8 (word_add conn
          (word s2n_connection__actual_protocol_version))) s = word 34 /\
    read (memory :> bytes8 (word_add conn
          (word s2n_connection__server_protocol_version))) s = word 34 /\
    read (memory :> bytes32 (word_add conn
          (word s2n_connection__cookie__size))) s = word 0 /\
    (let rcv = read (memory :> bytes(word_add conn
          (word s2n_connection__extension_requests_received),3)) s in
     ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 43)) /\
     ODD(rcv DIV 2 EXP s2n_extension_id_gcc13_O2 (word 51))) /\
    1024 <= val(read (memory :> bytes32 (word_add conn
          (word s2n_connection__handshake__io__blob__size))) s) /\
    val(read (memory :> bytes8 (word_add conn
          (word s2n_connection__session_id_len))) s) <= 32 /\
    ~(read (memory :> bytes64 (word_add conn
          (word s2n_connection__handshake__io__blob__data))) s =
      read (memory :> bytes64 (word_add conn
          (word s2n_connection__handshake__hashes))) s) /\
    ~(read (memory :> bytes64 (word_add conn
          (word s2n_connection__handshake__io__blob__data))) s =
      read (memory :> bytes64 (word_add conn
          (word s2n_connection__secure))) s) /\
    ~(read (memory :> bytes64 (word_add conn
          (word s2n_connection__handshake__io__blob__data))) s =
      read (memory :> bytes64 (word_add conn
          (word s2n_connection__initial))) s)`;;

let s2n_hssh_hrr_ch = new_definition
 `s2n_hssh_hrr_ch (ms:(byte list)list) (g:int16) <=>
    tls_opt_all
     (\ch. ~(tls_ch_ext ch tls_ext_key_share = NONE) /\
           ~tls_has_share ch g)
     (tls_ms_ch ms)`;;

let s2n_hssh_hrr_inv = new_definition
 `s2n_hssh_hrr_inv (conn:int64) (g:tls_ghost) (s:armstate) <=>
    s2n_hssh_hrr_conn conn s /\
    s2n_hssh_hrr_ch (tls_ev_msgs (tls_g_tr g))
     (read (memory :> bytes16 (read (memory :> bytes64
        (word_add conn (word s2n_ecdhe_server_curve))) s)) s)`;;

(* ------------------------------------------------------------------------- *)
(* The four digest contexts of the keyed HMAC of the initial crypto          *)
(* parameters (s2n_int_hashes, D1b-xii B2) are not among the eight digest    *)
(* contexts of the handshake hashes (the pointers at the offsets 32, 88,     *)
(* 144, 200, 256, 312, 368 and 472 of the block of the hashes). The          *)
(* handler of the HelloRetryRequest changes the decoders of AWS-LC's region  *)
(* at the contexts of the handshake hashes only (and at the NULL pointer,    *)
(* the frame of its callees): the contexts of the HMAC are kept only if they *)
(* are not among them. NOT IN THE INVARIANT OF D1b-xiii (the distinctness of *)
(* the twelve context pointers is item D1b-xiv of the list of a228 and       *)
(* a205): the foot of the handler states it, so that the lemma is proved on  *)
(* the repaired form; with D1b-xiv it follows from the invariant and the     *)
(* conjunct leaves the foot.                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_hssh_hash_dist = new_definition
 `s2n_hssh_hash_dist (pc:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (ka:int64) (kl:num)
    (P:tls_prims) (conn:int64) (s:armstate) <=>
    (let hs = read (memory :> bytes64
          (word_add conn (word s2n_connection__handshake__hashes))) s
     and ini = read (memory :> bytes64
          (word_add conn (word s2n_connection__initial))) s in
     !ictx ikctx octx okctx mkey.
       s2n_hmac_keyed_gcc13_O2 pc mds mdr (tls_p_H P)
         (read (memory :> bytes(ka,kl)) s)
         (word_add ini (word s2n_crypto_parameters__client_record_mac))
         ictx ikctx octx okctx 0 mkey s
       ==> ALL (\q. ALL (\off. ~(q = read (memory :> bytes64
                                (word_add hs (word off))) s))
                        [32; 56 + 32; 112 + 32; 168 + 32; 224 + 32;
                         280 + 32; 336 + 32; 440 + 32])
               [ictx; ikctx; octx; okctx])`;;

(* ------------------------------------------------------------------------- *)
(* The message of the HelloRetryRequest that the handler writes, as a        *)
(* function of the state at its entry: the ServerHello with the random of   *)
(* the HelloRetryRequest, the session id of the connection, the cipher       *)
(* suite and the key_share extension for the group of the curve that the     *)
(* connection stored (the version, the supported_versions and the cookie     *)
(* are the same in every state of the scope: S2N_HSSH_HRR_EXTS).             *)
(* ------------------------------------------------------------------------- *)

let s2n_hssh_hrr_msg = new_definition
 `s2n_hssh_hrr_msg (conn:int64) (s:armstate) : byte list =
    tls_handshake (tls_msg_server_hello,
      tls_server_hello
       (s2n_hssh_hrr_sh
         (read (memory :> bytelist
            (word_add conn (word s2n_connection__session_id),
             val(read (memory :> bytes8
                   (word_add conn (word s2n_connection__session_id_len)))
                 s))) s)
         (s2n_conn_suite conn s)
         (read (memory :> bytes16 (read (memory :> bytes64
            (word_add conn (word s2n_ecdhe_server_curve))) s)) s)))`;;

(* ------------------------------------------------------------------------- *)
(* The footprint of the handler: the blindness of the rest of the invariant  *)
(* (without the hashes) to the regions that the handler writes, up to the    *)
(* decoders of AWS-LC's region that it keeps, and the position.              *)
(*                                                                           *)
(* The condition K on the state after the handler is what the handler gives *)
(* of its own writes that the invariant reads: the bitmap of the requests    *)
(* received is zero (the stored ClientHello and the clause of the            *)
(* HelloRetryRequest of s2n_int_fresh), and the flag bytes of the            *)
(* connection are those of the entry with the bits that the handler clears   *)
(* (the flag client_hello_received, bit 0 of the byte at 2056, and the flag  *)
(* parsed of the stored ClientHello, bit 4 of the byte at 3586): the other   *)
(* bits of the two bytes are read by s2n_cfg_ok (renegotiation, bit 3) and   *)
(* s2n_int_fresh (asynchronous callback blocked and SSLv2, bits 2 and 5).    *)
(* The stored ClientHello (s2n_int_ch) is the one part stated with the       *)
(* messages after the handler (the trace and the HelloRetryRequest): the     *)
(* bitmap of the requests received is zero, and its clause on the bits of    *)
(* supported_versions and key_share holds unless a HelloRetryRequest is in   *)
(* the trace.                                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_hssh_hrr_foot = new_definition
 `s2n_hssh_hrr_foot (n:num) (pc:num) (imp:string->int64) (hs12:num)
    (sm12:num) (pkv:num->int64->num option) (ka:int64) (kl:num)
    (mds:num->int64) (mdr:num->int64->num->byte list->bool)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (sk:num) (tlsb:int64)
    (sp:int64) (h:H) (g:tls_ghost) (s:armstate) <=>
    s2n_hssh_blind
     (\s'. s2n_hssh_rest_nc pc imp hs12 sm12 pkv ka kl blkv aeadv cipv kv P
             cfg conn recvf sendf rctx sctx io iol inpf outpf live h g s' /\
           s2n_int_ch conn live h
             (APPEND (tls_ev_msgs (tls_g_tr g)) [s2n_hssh_hrr_msg conn s])
             s')
     (\s'. read (memory :> bytes(word_add conn
              (word s2n_connection__extension_requests_received),3)) s' = 0 /\
           read (memory :> bytes8 (word_add conn
              (word s2n_connection__handshake__client_hello_received))) s' =
           word_and (read (memory :> bytes8 (word_add conn
              (word s2n_connection__handshake__client_hello_received))) s)
              (word 254) /\
           read (memory :> bytes8 (word_add conn
              (word s2n_connection__client_hello__parsed))) s' =
           word_and (read (memory :> bytes8 (word_add conn
              (word s2n_connection__client_hello__parsed))) s)
              (word 239))
     [word_sub sp (word(sk + n)),sk + n; tlsb,libs2n_tls_size; ka,kl;
      read (memory :> bytes64 (word_add conn
        (word s2n_connection__handshake__hashes))) s,
      s2n_handshake_hashes_size;
      read (memory :> bytes64 (word_add conn
        (word s2n_connection__handshake__io__blob__data))) s,
      val(read (memory :> bytes32 (word_add conn
        (word s2n_connection__handshake__io__blob__size))) s);
      word_add conn (word s2n_connection__handshake_params__server_random),32;
      word_add conn (word s2n_connection__handshake__io__read_cursor),13;
      word_add conn (word s2n_connection__extension_requests_sent),6;
      word_add conn
        (word s2n_connection__handshake__client_hello_received),1;
      word_add conn (word s2n_connection__client_hello__parsed),1]
     (\m. (aeadv m,blkv m,cipv m,kv m,pkv m)) ka kl s /\
    s2n_hssh_hrr_pos conn hs12 g s /\
    s2n_hssh_hash_dist pc mds mdr ka kl P conn s`;;
