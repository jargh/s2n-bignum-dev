(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_connection_free(conn) in the image, for a connection conn that is     *)
(* itself the live block (conn,s2n_connection_size) of the allocator (as     *)
(* s2n_connection_new makes it). In turn it                                  *)
(*                                                                           *)
(*  - wipes the keys (s2n_connection_wipe_keys, see its spec: the public     *)
(*    keys, the X.509 validator, the DH parameters, the key shares, the KEM  *)
(*    parameters, the client's certificate chain and the certificate         *)
(*    transparency response; the blobs are released and the AWS-LC objects   *)
(*    freed),                                                                *)
(*  - releases the pre-shared keys (s2n_psk_parameters_wipe on the PSK       *)
(*    parameters: the blobs of each PSK and the memory of the array),        *)
(*  - frees the PRF working space (s2n_prf_free) and the handshake hashes    *)
(*    (s2n_handshake_hashes_free on the pointer at s2n_connection__handshake *)
(*    __hashes),                                                             *)
(*  - if the connection manages its receive I/O (bit 8 of the 32-bit word at *)
(*    offset 0), frees the 12-byte receive context with s2n_free_object and  *)
(*    clears the recv callback and the bit; likewise the send context, the   *)
(*    send callback and bit 7 if it manages its send I/O,                    *)
(*  - releases six blobs with s2n_free (the client ticket, the status        *)
(*    response, our and the peer's QUIC transport parameters, the server's   *)
(*    early data context and the TLS 1.3 session secret) and five stuffers   *)
(*    with s2n_stuffer_free (buffer_in, in, out, the handshake io and the    *)
(*    post-handshake input),                                                 *)
(*  - wipes the X.509 validator again (now empty, so that its result, which  *)
(*    the code ignores, is 0), frees the async offload operation with        *)
(*    s2n_async_offload_op_free, the raw ClientHello with                    *)
(*    s2n_client_hello_free_raw_message, three more blobs with s2n_free (the *)
(*    overridden application protocols, the cookie and the certificate       *)
(*    authorities) and the initial and secure crypto parameters with         *)
(*    s2n_crypto_parameters_free,                                            *)
(*  - and finally frees the connection's own block with                      *)
(*    s2n_free_object(&conn, 4280): its bytes are zeroed and it is freed.    *)
(*                                                                           *)
(* The code returns -1 as soon as a callee fails; under the preconditions    *)
(* below (those of the callees) the only callee that can fail is the         *)
(* op_data_free callback fp of the async operation (a contract hypothesis of *)
(* s2n_async_offload_op_free_spec.ml with the 32-bit result r): if fp is not *)
(* NULL and r is not 0, the result is -1, the blocks released before (all    *)
(* but those of the raw ClientHello, the last three blobs, the crypto        *)
(* parameters and the connection) are freed, and the connection is still a   *)
(* live block, with its contents unspecified; the other live blocks are      *)
(* those of h but the freed ones and the connection, with their contents     *)
(* cont (their order relative to the connection is not stated: the proof     *)
(* sees the allocator with the connection's block carved out of its          *)
(* regions, see utils/alloc_inblock.ml). Otherwise the result is             *)
(* 0 and every block owned through the connection is freed, and finally the  *)
(* connection's own block: the allocator ends in a state whose live blocks   *)
(* are those of h but the freed ones (s2n_cf_freed1, s2n_cf_freed2 and conn) *)
(* and keep their contents cont.                                             *)
(*                                                                           *)
(* The statement assumes the preconditions of the callees for the fields of  *)
(* the connection (see their specs): blobs and stuffers as s2n-tls makes     *)
(* them (s2n_blob_freeable), the PRF space, the handshake hashes and the     *)
(* crypto parameters NULL or live blocks with their AWS-LC contexts, the     *)
(* managed I/O contexts NULL or live blocks of 12 bytes, the addresses of    *)
(* all the blocks released different, and s2n-tls initialized. The decoders  *)
(* of AWS-LC's region (ka,kl) are tied together as in the specs of           *)
(* s2n_connection_wipe_keys and s2n_crypto_parameters_free, and in addition  *)
(* the frees of keys, X.509 objects and DH keys keep the digest, AEAD and    *)
(* cipher objects (as AWS-LC does), which the later frees need. On success   *)
(* the digest contexts other than the 28 freed ones keep their relations     *)
(* and the AEAD and cipher objects other than the freed contexts are         *)
(* unchanged (the freed ones are gone); the state of the keys, X.509         *)
(* objects and DH keys at the end is not stated, as the spec of              *)
(* s2n_crypto_parameters_free does not keep them.                            *)
(*                                                                           *)
(* The function uses 48 bytes of stack for its frame and, below it, the      *)
(* stack of its callees, at most sk + 304 bytes (s2n_psk_parameters_wipe;    *)
(* the callback of the async operation may use n <= sk + 272 bytes below the *)
(* 32 of s2n_async_offload_op_free): sk + 352 bytes in all, which must not   *)
(* contain the address 0. The region (cr,cl) that the callback writes is     *)
(* apart from everything else. The connection being a live block, the        *)
(* allocator's contracts are those of utils/alloc_inblock.ml                 *)
(* (malloc_contract_ib, free_contract_ib).                                   *)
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
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_wipe_keys_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_parameters_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_prf_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_object_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_x509_validator_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_async_offload_op_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_hello_free_raw_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_crypto_parameters_free_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection_free"; "s2n_connection_wipe_keys";
   "s2n_psk_parameters_wipe"; "s2n_prf_free"; "s2n_handshake_hashes_free";
   "s2n_free_object"; "s2n_free"; "s2n_stuffer_free";
   "s2n_x509_validator_wipe"; "s2n_async_offload_op_free";
   "s2n_client_hello_free_raw_message"; "s2n_crypto_parameters_free";
   "s2n_connection_size"; "s2n_prf_working_space_size";
   "s2n_handshake_hashes_size"; "s2n_crypto_parameters_size";
   "s2n_connection__prf_space"; "s2n_connection__handshake__hashes";
   "s2n_connection__psk_params"; "s2n_connection__x509_validator";
   "s2n_connection__async_offload_op"; "s2n_connection__initial";
   "s2n_connection__secure"; "got_malloc"; "got_free"; "got_memset";
   "got_memmove"; "got_tls_get_addr"; "got_EVP_PKEY_free";
   "got_X509_STORE_CTX_free"; "got_OPENSSL_sk_pop_free_ex";
   "got_globdat_X509_free"; "got_DH_free"; "got_EVP_MD_CTX_free";
   "got_EVP_CIPHER_CTX_free"; "got_EVP_AEAD_CTX_free";
   "data_s2n_evp_hash"; "s2n_hash__free"; "s2n_evp_hash_free";
   "data_s_s2n_stack_traces_enabled"; "data_s2n_mem_malloc_cb";
   "data_s2n_mem_free_cb"; "data_initialized";
   "s2n_mem_malloc_no_mlock_impl"; "s2n_mem_free_no_mlock_impl";
   "libs2n_data"; "libs2n_data_size"; "libs2n_size"; "libs2n_tls_size"];;

(* ------------------------------------------------------------------------- *)
(* Short names for the fields of the connection that the function reads      *)
(* (offsets.ml has them with names too long for a line); the offsets of the  *)
(* fields of the PSK parameters are those of the connection.                 *)
(* ------------------------------------------------------------------------- *)

let s2n_cf_field f = layout("s2n_connection__" ^ f);;

install_layout
 ["s2n_cf_flags", 0;
  "s2n_cf_send", s2n_cf_field "send";
  "s2n_cf_recv", s2n_cf_field "recv";
  "s2n_cf_sctx", s2n_cf_field "send_io_context";
  "s2n_cf_rctx", s2n_cf_field "recv_io_context";
  "s2n_cf_initial", s2n_cf_field "initial";
  "s2n_cf_secure", s2n_cf_field "secure";
  "s2n_cf_psk", s2n_cf_field "psk_params";
  "s2n_cf_psk_data", s2n_cf_field "psk_params__psk_list__mem__data";
  "s2n_cf_psk_size", s2n_cf_field "psk_params__psk_list__mem__size";
  "s2n_cf_psk_alloc", s2n_cf_field "psk_params__psk_list__mem__allocated";
  "s2n_cf_psk_flags", s2n_cf_field "psk_params__psk_list__mem__growable";
  "s2n_cf_psk_len", s2n_cf_field "psk_params__psk_list__len";
  "s2n_cf_psk_es", s2n_cf_field "psk_params__psk_list__element_size";
  "s2n_cf_prf", s2n_cf_field "prf_space";
  "s2n_cf_hashes", s2n_cf_field "handshake__hashes";
  "s2n_cf_ticket", s2n_cf_field "client_ticket";
  "s2n_cf_status", s2n_cf_field "status_response";
  "s2n_cf_oqtp", s2n_cf_field "our_quic_transport_parameters";
  "s2n_cf_pqtp", s2n_cf_field "peer_quic_transport_parameters";
  "s2n_cf_edctx", s2n_cf_field "server_early_data_context";
  "s2n_cf_sess", s2n_cf_field "tls13_ticket_fields__session_secret";
  "s2n_cf_bufin", s2n_cf_field "buffer_in";
  "s2n_cf_bufin_fl", s2n_cf_field "buffer_in__alloced";
  "s2n_cf_in", s2n_cf_field "in";
  "s2n_cf_in_fl", s2n_cf_field "in__alloced";
  "s2n_cf_out", s2n_cf_field "out";
  "s2n_cf_out_fl", s2n_cf_field "out__alloced";
  "s2n_cf_hsio", s2n_cf_field "handshake__io";
  "s2n_cf_hsio_fl", s2n_cf_field "handshake__io__alloced";
  "s2n_cf_phin", s2n_cf_field "post_handshake__in";
  "s2n_cf_phin_fl", s2n_cf_field "post_handshake__in__alloced";
  "s2n_cf_validator", s2n_cf_field "x509_validator";
  "s2n_cf_async", s2n_cf_field "async_offload_op";
  "s2n_cf_async_free", s2n_cf_field "async_offload_op__op_data_free";
  "s2n_cf_chraw", s2n_cf_field "client_hello__raw_message";
  "s2n_cf_apo", s2n_cf_field "application_protocols_overridden";
  "s2n_cf_cookie", s2n_cf_field "cookie";
  "s2n_cf_cauth", s2n_cf_field "cert_authorities"];;

let () = assert
 (map layout
   ["s2n_cf_send"; "s2n_cf_recv"; "s2n_cf_sctx"; "s2n_cf_rctx";
    "s2n_cf_initial"; "s2n_cf_secure"; "s2n_cf_psk"; "s2n_cf_psk_data";
    "s2n_cf_psk_size"; "s2n_cf_psk_alloc"; "s2n_cf_psk_flags";
    "s2n_cf_psk_len"; "s2n_cf_psk_es"; "s2n_cf_prf"; "s2n_cf_hashes";
    "s2n_cf_ticket"; "s2n_cf_status"; "s2n_cf_oqtp"; "s2n_cf_pqtp";
    "s2n_cf_edctx"; "s2n_cf_sess"; "s2n_cf_bufin"; "s2n_cf_bufin_fl";
    "s2n_cf_in"; "s2n_cf_in_fl"; "s2n_cf_out"; "s2n_cf_out_fl";
    "s2n_cf_hsio"; "s2n_cf_hsio_fl"; "s2n_cf_phin"; "s2n_cf_phin_fl";
    "s2n_cf_validator"; "s2n_cf_async"; "s2n_cf_async_free";
    "s2n_cf_chraw"; "s2n_cf_apo"; "s2n_cf_cookie"; "s2n_cf_cauth";
    "s2n_connection_size"; "s2n_prf_working_space_size";
    "s2n_handshake_hashes_size"; "s2n_crypto_parameters_size"] =
  [48; 56; 64; 72; 168; 176; 1544; 1552; 1560; 1564; 1568; 1576; 1580;
   1608; 1912; 3792; 2648; 2704; 2728; 4128; 3824; 1672; 1708; 1712; 1748;
   1752; 1788; 1872; 1908; 4160; 4196; 3592; 3648; 3672; 2752; 4040; 4064;
   4088; 4280; 560; 496; 952]);;

(* ------------------------------------------------------------------------- *)
(* The addresses of the blocks released, in the order of the calls (word 0   *)
(* for a NULL pointer or a blob, stuffer or context that owns no block):     *)
(* s2n_cf_freed1 for those released before the async operation (the keys,    *)
(* the PSKs and their array, the PRF space, the handshake hashes, the        *)
(* managed I/O contexts, the six blobs us and the five stuffers tfs, each a  *)
(* blob t and its flags byte f, alloced in bit 0), s2n_cf_freed2 for the     *)
(* raw ClientHello uch, the three blobs us2 and the two crypto parameters.   *)
(* ------------------------------------------------------------------------- *)

let s2n_cf_freed1 = new_definition
 `s2n_cf_freed1 (crl:int64) (v:num) (wkb:num list) (ad:int64) (pskc:num)
                es len (ps:int64) (hsp:int64) (fw:int32) (rctx:int64)
                (sctx:int64) (us:num list) (tfs:(num#byte)list) =
    APPEND (s2n_cwk_freed crl v wkb)
     (APPEND (MAP s2n_blobv_data (s2n_ppw_blobs pskc es len))
      (APPEND [ad; ps; hsp; (if bit 8 fw then rctx else word 0);
               (if bit 7 fw then sctx else word 0)]
       (APPEND (MAP s2n_blobv_data us)
               (MAP (\(t,f). if bit 0 f then s2n_blobv_data t else word 0)
                    tfs))))`;;

let s2n_cf_freed2 = new_definition
 `s2n_cf_freed2 (uch:num) (us2:num list) (p1:int64) (p2:int64) =
    APPEND (MAP s2n_blobv_data (CONS uch us2)) [p1; p2]`;;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn epk1 epk2 ctx ch crl v dh k1 k2 k3 k4 b1 b2 b3 b4 b5 b6 kb1 kb2 kb3
   cc ct ad asz aal ag len es ps ictx ikctx octx okctx hsp hctx fw rctx sctx
   u1 u2 u3 u4 u5 u6 u7 u8 u9 t1 t2 t3 t4 t5 f1 f2 f3 f4 f5 fp r n cr cl uch
   p1 ca1 aa1 ca2 aa2 i1 ik1 o1 ok1 i2 ik2 o2 ok2
   p2 ca3 aa3 ca4 aa4 i3 ik3 o3 ok3 i4 ik4 o4 ok4
   m h cont pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff sk tga msf mmf pkf xcf
   xpf xff dff fcf cff aff ka kl (kv:num->int64->kex_obj option) (ko:num->K)
   (xv:num->int64->x509_obj option) (xo:num->K) (dhv:num->int64->bool)
   (dho:num->K) (mdr:num->int64->num->byte list->bool) (mo:num->K)
   (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
   (cipv:num->int64->C option) (ao:num->L) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract_ib fm ea el ev sk regions heap_repr live alloc /\
     free_contract_ib ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     evp_pkey_free_contract pkf ea el ev sk ka kl kv ko /\
     x509_store_ctx_free_contract xcf ea el ev sk ka kl xv xo /\
     openssl_sk_pop_free_ex_contract xpf ea el ev sk ka kl xv xo pc xff /\
     dh_free_contract dff ea el ev sk ka kl dhv dho /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr mo /\
     evp_cipher_ctx_free_contract cff ea el ev sk ka kl aeadv blkv cipv ao /\
     evp_aead_ctx_free_contract aff ea el ev sk ka kl aeadv blkv cipv ao /\
     (~(fp = word 0)
      ==> s2n_async_offload_free_contract_gcc13_O2 fp n pc tga tlsb ea el ev
            (word_add conn (word s2n_cf_async)) cr cl r) /\
     n <= sk + 272 /\
     (!m1 m2. ko m1 = ko m2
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
     (!m1 m2. mo m1 = mo m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ao m1 = ao m2 ==> mdr m1 = mdr m2) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; cr,cl;
       word_sub stackpointer (word(sk + 352)),sk + 352]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 352)),sk + 352))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; cr,cl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl; cr,cl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       cr,cl] /\
     ALL (nonoverlapping (cr,cl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     MEM (conn,s2n_connection_size) (live h) /\
     s2n_evp_keys_freeable kv m [epk1; epk2; k1; k2; k3; k4] /\
     (ctx = word 0 \/ xv m ctx = SOME X509_store_ctx) /\
     (ch = word 0 \/ ?n. xv m ch = SOME(X509_cert_stack n)) /\
     (dh = word 0 \/ dhv m dh) /\
     (~(crl = word 0)
      ==> MEM (crl,s2n_array_size) (live h) /\
          s2n_blob_freeable (live h) v) /\
     ALL (s2n_blob_freeable (live h))
         [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct] /\
     (ad = word 0 ==> asz = word 0 /\ aal = word 0) /\
     (~(ad = word 0)
      ==> bit 0 ag /\ MEM (ad,val aal) (live h) /\ val asz <= val aal) /\
     (~(len = word 0)
      ==> ~(ad = word 0) /\ s2n_psk_size <= val es /\
          val len * val es <= val asz /\
          ALL (s2n_blob_freeable (live h))
              (s2n_ppw_blobs (cont(ad,val aal)) (val es) (val len))) /\
     (~(ps = word 0) ==> MEM (ps,s2n_prf_working_space_size) (live h)) /\
     (~(hsp = word 0)
      ==> MEM (hsp,s2n_handshake_hashes_size) (live h)) /\
     (bit 8 fw /\ ~(rctx = word 0) ==> MEM (rctx,12) (live h)) /\
     (bit 7 fw /\ ~(sctx = word 0) ==> MEM (sctx,12) (live h)) /\
     ALL (s2n_blob_freeable (live h)) [u1; u2; u3; u4; u5; u6; u7; u8; u9] /\
     ALL (\(t,f). bit 0 f ==> s2n_blob_freeable (live h) t)
         [t1,f1; t2,f2; t3,f3; t4,f4; t5,f5] /\
     s2n_blob_freeable (live h) uch /\
     (~(p1 = word 0)
      ==> MEM (p1,s2n_crypto_parameters_size) (live h) /\
          (~(ca1 = word 0) ==> ~(cipv m ca1 = NONE) /\ ~(ca1 = ca2)) /\
          (~(aa1 = word 0)
           ==> ~(aeadv m aa1 = NONE) /\ ~(blkv m aa1 = NONE) /\
               ~(aa1 = aa2)) /\
          (~(ca2 = word 0) ==> ~(cipv m ca2 = NONE)) /\
          (~(aa2 = word 0)
           ==> ~(aeadv m aa2 = NONE) /\ ~(blkv m aa2 = NONE))) /\
     (~(p2 = word 0)
      ==> MEM (p2,s2n_crypto_parameters_size) (live h) /\
          (~(ca3 = word 0) ==> ~(cipv m ca3 = NONE) /\ ~(ca3 = ca4)) /\
          (~(aa3 = word 0)
           ==> ~(aeadv m aa3 = NONE) /\ ~(blkv m aa3 = NONE) /\
               ~(aa3 = aa4)) /\
          (~(ca4 = word 0) ==> ~(cipv m ca4 = NONE)) /\
          (~(aa4 = word 0)
           ==> ~(aeadv m aa4 = NONE) /\ ~(blkv m aa4 = NONE))) /\
     PAIRWISE (\p q. p = word 0 \/ ~(p = q))
      (APPEND (s2n_cf_freed1 crl v [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3;
                                    cc; ct]
                ad (cont(ad,val aal)) (val es) (val len) ps hsp fw rctx sctx
                [u1; u2; u3; u4; u5; u6]
                [t1,f1; t2,f2; t3,f3; t4,f4; t5,f5])
       (APPEND (s2n_cf_freed2 uch [u7; u8; u9] p1 p2) [conn])) /\
     PAIRWISE (\x y. ~(x = y))
      (APPEND [ictx; ikctx; octx; okctx]
       (APPEND (s2n_handshake_hashes_ctxs_gcc13_O2 hctx)
        [i1; ik1; o1; ok1; i2; ik2; o2; ok2;
         i3; ik3; o3; ok3; i4; ik4; o4; ok4])) /\
     PAIRWISE (\p q. p = word 0 \/ ~(p = q)) [ca1; ca2; ca3; ca4] /\
     PAIRWISE (\p q. p = word 0 \/ ~(p = q)) [aa1; aa2; aa3; aa4]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_spkey))) s =
               epk1 /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_cpkey))) s =
               epk2 /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_vctx))) s =
               ctx /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_vch))) s =
               ch /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_vcrl))) s =
               crl /\
               (~(crl = word 0)
                ==> read (memory :> bytes(word_add crl (word s2n_array__mem),
                                          24)) s = v) /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_dh))) s =
               dh /\
               read (memory :> bytes64(word_add conn (word s2n_wak_sekey))) s =
               k1 /\
               read (memory :> bytes64(word_add conn (word s2n_wak_cekey))) s =
               k2 /\
               read (memory :> bytes64(word_add conn (word s2n_wak_skkey))) s =
               k3 /\
               read (memory :> bytes64(word_add conn (word s2n_wak_ckkey))) s =
               k4 /\
               read (memory :> bytes(word_add conn (word s2n_wak_spub),24)) s =
               b1 /\
               read (memory :> bytes(word_add conn (word s2n_wak_spriv),24))
                    s = b2 /\
               read (memory :> bytes(word_add conn (word s2n_wak_sss),24)) s =
               b3 /\
               read (memory :> bytes(word_add conn (word s2n_wak_cpub),24)) s =
               b4 /\
               read (memory :> bytes(word_add conn (word s2n_wak_cpriv),24))
                    s = b5 /\
               read (memory :> bytes(word_add conn (word s2n_wak_css),24)) s =
               b6 /\
               read (memory :> bytes(word_add conn (word s2n_cwk_kpub),24)) s =
               kb1 /\
               read (memory :> bytes(word_add conn (word s2n_cwk_kpriv),24))
                    s = kb2 /\
               read (memory :> bytes(word_add conn (word s2n_cwk_kss),24)) s =
               kb3 /\
               read (memory :> bytes(word_add conn (word s2n_cwk_cc),24)) s =
               cc /\
               read (memory :> bytes(word_add conn (word s2n_cwk_ct),24)) s =
               ct /\
               read (memory :> bytes64(word_add conn (word s2n_cf_psk_data)))
                    s = ad /\
               read (memory :> bytes32(word_add conn (word s2n_cf_psk_size)))
                    s = asz /\
               read (memory :> bytes32(word_add conn (word s2n_cf_psk_alloc)))
                    s = aal /\
               read (memory :> bytes8(word_add conn (word s2n_cf_psk_flags)))
                    s = ag /\
               read (memory :> bytes32(word_add conn (word s2n_cf_psk_len)))
                    s = len /\
               read (memory :> bytes32(word_add conn (word s2n_cf_psk_es))) s =
               es /\
               read (memory :> bytes64(word_add conn (word s2n_cf_prf))) s =
               ps /\
               (~(ps = word 0)
                ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m ps ictx ikctx octx okctx
                      s) /\
               read (memory :> bytes64(word_add conn (word s2n_cf_hashes))) s =
               hsp /\
               (~(hsp = word 0)
                ==> s2n_handshake_hashes_live_gcc13_O2 pc mdr m hsp hctx s) /\
               read (memory :> bytes32 conn) s = fw /\
               read (memory :> bytes64(word_add conn (word s2n_cf_rctx))) s =
               rctx /\
               read (memory :> bytes64(word_add conn (word s2n_cf_sctx))) s =
               sctx /\
               read (memory :> bytes(word_add conn (word s2n_cf_ticket),24))
                    s = u1 /\
               read (memory :> bytes(word_add conn (word s2n_cf_status),24))
                    s = u2 /\
               read (memory :> bytes(word_add conn (word s2n_cf_oqtp),24)) s =
               u3 /\
               read (memory :> bytes(word_add conn (word s2n_cf_pqtp),24)) s =
               u4 /\
               read (memory :> bytes(word_add conn (word s2n_cf_edctx),24)) s =
               u5 /\
               read (memory :> bytes(word_add conn (word s2n_cf_sess),24)) s =
               u6 /\
               read (memory :> bytes(word_add conn (word s2n_cf_apo),24)) s =
               u7 /\
               read (memory :> bytes(word_add conn (word s2n_cf_cookie),24))
                    s = u8 /\
               read (memory :> bytes(word_add conn (word s2n_cf_cauth),24)) s =
               u9 /\
               read (memory :> bytes(word_add conn (word s2n_cf_bufin),24)) s =
               t1 /\
               read (memory :> bytes8(word_add conn (word s2n_cf_bufin_fl)))
                    s = f1 /\
               read (memory :> bytes(word_add conn (word s2n_cf_in),24)) s =
               t2 /\
               read (memory :> bytes8(word_add conn (word s2n_cf_in_fl))) s =
               f2 /\
               read (memory :> bytes(word_add conn (word s2n_cf_out),24)) s =
               t3 /\
               read (memory :> bytes8(word_add conn (word s2n_cf_out_fl))) s =
               f3 /\
               read (memory :> bytes(word_add conn (word s2n_cf_hsio),24)) s =
               t4 /\
               read (memory :> bytes8(word_add conn (word s2n_cf_hsio_fl))) s =
               f4 /\
               read (memory :> bytes(word_add conn (word s2n_cf_phin),24)) s =
               t5 /\
               read (memory :> bytes8(word_add conn (word s2n_cf_phin_fl))) s =
               f5 /\
               read (memory :> bytes64(word_add conn (word s2n_cf_async_free)))
                    s = fp /\
               read (memory :> bytes(word_add conn (word s2n_cf_chraw),24)) s =
               uch /\
               read (memory :> bytes64(word_add conn (word s2n_cf_initial)))
                    s = p1 /\
               (~(p1 = word 0)
                ==> read (memory :> bytes64(word_add p1 (word 8))) s = ca1 /\
                    read (memory :> bytes64(word_add p1 (word 16))) s = aa1 /\
                    read (memory :> bytes64(word_add p1 (word 24))) s = ca2 /\
                    read (memory :> bytes64(word_add p1 (word 32))) s = aa2 /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add p1 (word 40))
                      i1 ik1 o1 ok1 s /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add p1 (word 472))
                      i2 ik2 o2 ok2 s) /\
               read (memory :> bytes64(word_add conn (word s2n_cf_secure))) s =
               p2 /\
               (~(p2 = word 0)
                ==> read (memory :> bytes64(word_add p2 (word 8))) s = ca3 /\
                    read (memory :> bytes64(word_add p2 (word 16))) s = aa3 /\
                    read (memory :> bytes64(word_add p2 (word 24))) s = ca4 /\
                    read (memory :> bytes64(word_add p2 (word 32))) s = aa4 /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add p2 (word 40))
                      i3 ik3 o3 ok3 s /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add p2 (word 472))
                      i4 ik4 o4 ok4 s) /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pkf /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_free))) s =
               xcf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_pop_free_ex)))
                    s = xpf /\
               read (memory :> bytes64(word(pc + got_globdat_X509_free))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_DH_free))) s = dff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_free))) s =
               aff /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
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
               (if ~(fp = word 0) /\ ~(r = word 0) then
                  read X0 s = word 0xffffffff /\
                  (?h'. heap_repr h' s /\
                        MEM (conn,s2n_connection_size) (live h') /\
                        FILTER (\(q,n). ~(q = conn)) (live h') =
                        FILTER (\(q,n). ~MEM q
                          (APPEND
                            (s2n_cf_freed1 crl v
                              [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct]
                              ad (cont(ad,val aal)) (val es) (val len) ps hsp
                              fw rctx sctx [u1; u2; u3; u4; u5; u6]
                              [t1,f1; t2,f2; t3,f3; t4,f4; t5,f5])
                            [conn]))
                          (live h) /\
                        ALL (\blk. read (memory :> bytes blk) s = cont blk)
                            (FILTER (\(q,n). ~(q = conn)) (live h'))) /\
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        (!q a bs.
                           ~MEM q (APPEND [ictx; ikctx; octx; okctx]
                                    (s2n_handshake_hashes_ctxs_gcc13_O2
                                      hctx)) /\
                           mdr m q a bs
                           ==> mdr m' q a bs) /\
                        aeadv m' = aeadv m /\ blkv m' = blkv m /\
                        cipv m' = cipv m)
                else
                  read X0 s = word 0 /\
                  (?h'. heap_repr h' s /\
                        live h' =
                        FILTER (\(q,n). ~MEM q
                          (APPEND
                            (s2n_cf_freed1 crl v
                              [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct]
                              ad (cont(ad,val aal)) (val es) (val len) ps hsp
                              fw rctx sctx [u1; u2; u3; u4; u5; u6]
                              [t1,f1; t2,f2; t3,f3; t4,f4; t5,f5])
                            (APPEND (s2n_cf_freed2 uch [u7; u8; u9] p1 p2)
                                    [conn])))
                          (live h) /\
                        ALL (\blk. read (memory :> bytes blk) s = cont blk)
                            (live h')) /\
                  (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                        (!q a bs.
                           ~MEM q
                            (APPEND [ictx; ikctx; octx; okctx]
                             (APPEND (s2n_handshake_hashes_ctxs_gcc13_O2 hctx)
                              [i1; ik1; o1; ok1; i2; ik2; o2; ok2;
                               i3; ik3; o3; ok3; i4; ik4; o4; ok4])) /\
                           mdr m q a bs
                           ==> mdr m' q a bs) /\
                        (!x. ~MEM x [aa1; aa2; aa3; aa4]
                             ==> aeadv m' x = aeadv m x /\
                                 blkv m' x = blkv m x) /\
                        (!x. ~MEM x [ca1; ca2; ca3; ca4]
                             ==> cipv m' x = cipv m x) /\
                        (~(p1 = word 0)
                         ==> ALL (\x. ~(x = word 0) ==> cipv m' x = NONE)
                                 [ca1; ca2] /\
                             ALL (\x. ~(x = word 0)
                                      ==> aeadv m' x = NONE /\
                                          blkv m' x = NONE)
                                 [aa1; aa2]) /\
                        (~(p2 = word 0)
                         ==> ALL (\x. ~(x = word 0) ==> cipv m' x = NONE)
                                 [ca3; ca4] /\
                             ALL (\x. ~(x = word 0)
                                      ==> aeadv m' x = NONE /\
                                          blkv m' x = NONE)
                                 [aa3; aa4]))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl); memory :> bytes(cr,cl);
                      memory :> bytes(word_sub stackpointer (word(sk + 352)),
                                      sk + 352)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_CONNECTION_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec S2N_CONNECTION_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
