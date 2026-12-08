(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The blindness hypothesis (the parameter foot of s2n_hs_send_contract_rep, *)
(* s2n_hsl_defs.ml) of the handler of the CertificateVerify message of the   *)
(* server (s2n_tls13_cert_verify_send), and the facts about the entry state  *)
(* that its committed theorem needs and the invariant of the top-level       *)
(* statement does not give (the gap). The foot is the conjunction of         *)
(*  - s2n_hsl_blind2 J W R s: the part s2n_hsl_rest of the invariant that    *)
(*    the handler does not write is blind to its footprint W: it holds at    *)
(*    every state s' that agrees with s on every byte outside W and whose    *)
(*    region of AWS-LC changed as a call of the signing group changes it (R: *)
(*    evp_sign_frame, and the state of the hash workspace afterwards), and   *)
(*    in which the live blocks of the allocator other than the six blocks    *)
(*    below have the contents that they had at s (R: the theorem of the      *)
(*    handler gives that, as the blocks that it allocates and frees are not  *)
(*    among them). W is the stack window, the thread-local block, AWS-LC's   *)
(*    region, the write cursor and the high water mark, the blob of          *)
(*    handshake.io from the write cursor, the 24 bytes of the workspace of   *)
(*    the hashes, and the regions of the allocator that are not the six      *)
(*    blocks below (s2n_hsee_carves of the blocks): the handler allocates    *)
(*    and frees two buffers there;                                           *)
(*  - the gap s2n_hsee_cv_gap.                                               *)
(*                                                                           *)
(* The six blocks of the handler (s2n_hsee_cv_blocks): the connection, the   *)
(* handshake hashes, the blob of handshake.io, the configuration, the chain  *)
(* and key and its private key (the struct s2n_pkey). The theorem of the     *)
(* handler asks them apart from the regions of the allocator, so the lift    *)
(* carves them out of the model (s2n_hsee_carve.ml).                         *)
(*                                                                           *)
(* The gap, in words (conn the connection, sch the stored signature scheme,  *)
(* cak the chain and key, pkey its private key, cert any certificate of the  *)
(* configuration at the pointer cak, as s2n_int_choice has it):              *)
(*  1. the configuration, the chain and key and the private key struct are   *)
(*     live blocks of the allocator (the invariant names only the            *)
(*     connection, the working space of the PRF, the handshake hashes and    *)
(*     the crypto parameters), and the pointers of the six blocks are        *)
(*     pairwise distinct, and also distinct from the crypto parameters sec;  *)
(*  2. the private key: its EVP_PKEY pointer is not NULL, and the struct has *)
(*     the functions of the EVP implementation in its fields size and sign;  *)
(*  3. the configuration does not verify after signing (bit 13 of its first  *)
(*     word), and the asynchronous state of the handshake is 0 (the          *)
(*     configuration has no asynchronous callback in scope);                 *)
(*  4. the stored scheme struct is a struct of the image's data, whose       *)
(*     fields agree with its IANA value as the table of the image has them:  *)
(*     the hash algorithm is that of the scheme (tls_scheme_halg, not 0),    *)
(*     the signature algorithm is not 226 (ML-DSA) and is 224 or 225 (RSA-   *)
(*     PSS) exactly for the schemes of RSASSA-PSS (tls_scheme_pss); the      *)
(*     field prf_alg (4 bytes) of the cipher suite struct of the crypto      *)
(*     parameters is apart from the stack window, the thread-local block,    *)
(*     AWS-LC's region, the blob of handshake.io and the connection (the     *)
(*     invariant places it in the image or in a block of the allocator that  *)
(*     is apart from the blocks of the connection; its value, the FIPS mode  *)
(*     and the table of the EVP algorithms are in the invariant as well);    *)
(*  5. (nothing: the callbacks of malloc and free are the ones without      *)
(*     mlock and the library is initialized, s2n_lib_init);                  *)
(*  6. (nothing: the signature that the key of a certificate of the          *)
(*     configuration can make has at most 17405 bytes, which the size of     *)
(*     handshake.io less the 4 bytes of the header of the message and the 4  *)
(*     of the algorithm and the length allows, by the last conjunct of       *)
(*     s2n_lib_prims; and the chain of the last Certificate message of the   *)
(*     trace is the chain of every certificate at cak, by the second         *)
(*     conjunct of s2n_int_choice, whose antecedent (a message of the type   *)
(*     Certificate is in the trace) the abstract machine gives when the      *)
(*     CertificateVerify may come next).                                     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_fin.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_cert_verify_send_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsee_carve.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_cert_status_should_send_spec.ml";;

let () = ignore(map layout
  ["s2n_connection__handshake__async_state";
   "s2n_connection__handshake_params__server_cert_sig_scheme";
   "s2n_connection__handshake_params__our_chain_and_key";
   "s2n_cert_chain_and_key__private_key"; "s2n_cert_chain_and_key_size";
   "s2n_config_size"; "s2n_pkey__pkey"; "s2n_pkey__size"; "s2n_pkey__sign";
   "s2n_pkey_evp_size"; "s2n_pkey_evp_sign";
   "s2n_signature_scheme__hash_alg"; "s2n_signature_scheme__sig_alg";
   "s2n_connection__handshake__hashes"; "s2n_connection__secure";
   "s2n_crypto_parameters__cipher_suite"; "s2n_cipher_suite__prf_alg";
   "s2n_handshake_hashes__hash_workspace"; "s2n_handshake_hashes_size";
   "s2n_connection__config"; "data_s2n_mem_malloc_cb";
   "data_s2n_mem_free_cb";
   "s2n_mem_malloc_no_mlock_impl"; "s2n_mem_free_no_mlock_impl";
   "libs2n_data"; "libs2n_data_size"]);;

(* the six blocks of the handler, from the state *)

let s2n_hsee_cv_blocks = new_definition
 `s2n_hsee_cv_blocks (conn:int64) (s:armstate) : (int64#num)list =
    [conn,s2n_connection_size;
     read (memory :> bytes64
       (word_add conn (word s2n_connection__handshake__hashes))) s,
     s2n_handshake_hashes_size;
     read (memory :> bytes64
       (word_add conn (word s2n_connection__handshake__io__blob__data))) s,
     val(read (memory :> bytes32
       (word_add conn (word s2n_connection__handshake__io__blob__size))) s);
     read (memory :> bytes64
       (word_add conn (word s2n_connection__config))) s,
     s2n_config_size;
     read (memory :> bytes64
       (word_add conn
         (word s2n_connection__handshake_params__our_chain_and_key))) s,
     s2n_cert_chain_and_key_size;
     read (memory :> bytes64
       (word_add (read (memory :> bytes64
         (word_add conn
           (word s2n_connection__handshake_params__our_chain_and_key))) s)
         (word s2n_cert_chain_and_key__private_key))) s,
     48]`;;

(* the gap *)

let s2n_hsee_cv_gap = new_definition
 `s2n_hsee_cv_gap (pc:num) (ksz:num->int32) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H) (tlsb:int64) (sk:num)
    (n:num) (ka:int64) (kl:num) (sp:int64) (g:tls_ghost) (s:armstate) <=>
    let hs = read (memory :> bytes64
          (word_add conn (word s2n_connection__handshake__hashes))) s in
    let bdata = read (memory :> bytes64
          (word_add conn
            (word s2n_connection__handshake__io__blob__data))) s in
    let bsize = read (memory :> bytes32
          (word_add conn
            (word s2n_connection__handshake__io__blob__size))) s in
    let wc = read (memory :> bytes32
          (word_add conn (word s2n_connection__handshake__io__write_cursor)))
          s in
    let config = read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) s in
    let cak = read (memory :> bytes64
          (word_add conn
            (word s2n_connection__handshake_params__our_chain_and_key))) s in
    let pkey = read (memory :> bytes64
          (word_add cak (word s2n_cert_chain_and_key__private_key))) s in
    let epk = read (memory :> bytes64
          (word_add pkey (word s2n_pkey__pkey))) s in
    let sec = read (memory :> bytes64
          (word_add conn (word s2n_connection__secure))) s in
    let cs = read (memory :> bytes64
          (word_add sec (word s2n_crypto_parameters__cipher_suite))) s in
    let sch = read (memory :> bytes64
          (word_add conn
            (word s2n_connection__handshake_params__server_cert_sig_scheme)))
          s in
    let sga = read (memory :> bytes32
          (word_add sch (word s2n_signature_scheme__sig_alg))) s in
    let iana = read (memory :> bytes16 sch) s in
    MEM (config,s2n_config_size) (live h) /\
    MEM (cak,s2n_cert_chain_and_key_size) (live h) /\
    MEM (pkey,48) (live h) /\
    PAIRWISE (\x y. ~(x = y)) [conn; hs; bdata; config; cak; pkey; sec] /\
    ~(epk = word 0) /\
    read (memory :> bytes64 (word_add pkey (word s2n_pkey__size))) s =
    word(pc + s2n_pkey_evp_size) /\
    read (memory :> bytes64 (word_add pkey (word s2n_pkey__sign))) s =
    word(pc + s2n_pkey_evp_sign) /\
    ~bit 13 (read (memory :> bytes32 config) s) /\
    read (memory :> bytes32
           (word_add conn (word s2n_connection__handshake__async_state))) s =
    word 0 /\
    contained (sch,24) (word(pc + libs2n_data),libs2n_data_size) /\
    val(read (memory :> bytes32
           (word_add sch (word s2n_signature_scheme__hash_alg))) s) =
    tls_scheme_halg iana /\
    ~(tls_scheme_halg iana = 0) /\
    ~(val sga = 226) /\
    ((val sga = 224 \/ val sga = 225) <=> tls_scheme_pss iana) /\
    ALL (nonoverlapping (word_add cs (word s2n_cipher_suite__prf_alg),4))
        [word_sub sp (word(sk + n)),sk + n; tlsb,libs2n_tls_size; ka,kl;
         bdata,val bsize; conn,s2n_connection_size]`;;

(* the foot *)

let s2n_hsee_cv_foot = new_definition
 `s2n_hsee_cv_foot (pc:num) (imp:string->int64) (hs12:num) (sm12:num)
    (pkv:num->int64->num option) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (recvf:int64) (sendf:int64) (rctx:int64) (sctx:int64)
    (io:int64) (iol:num) (inpf:num->byte list) (outpf:num->byte list)
    (live:H->(int64#num)list) (regions:(int64#num)list)
    (scv:num->int64->evp_sign_ctx option) (sko:num->N) (ksz:num->int32)
    (tlsb:int64) (sk:num) (n:num)
    (sp:int64) (h:H) (g:tls_ghost) (s:armstate) <=>
    let hs = read (memory :> bytes64
          (word_add conn (word s2n_connection__handshake__hashes))) s in
    let bdata = read (memory :> bytes64
          (word_add conn
            (word s2n_connection__handshake__io__blob__data))) s in
    let bsize = read (memory :> bytes32
          (word_add conn
            (word s2n_connection__handshake__io__blob__size))) s in
    let wc = read (memory :> bytes32
          (word_add conn (word s2n_connection__handshake__io__write_cursor)))
          s in
    let tctx = read (memory :> bytes64
          (word_add hs (word(s2n_handshake_hashes__hash_workspace +
            s2n_hash_state__digest__high_level__evp__ctx)))) s in
    let m = read (memory :> bytes(ka,kl)) s in
    s2n_hsl_blind2
      (\s'. s2n_hsl_rest pc imp hs12 sm12 pkv ka kl mds mdr blkv aeadv cipv
              kv P cfg conn recvf sendf rctx sctx io iol inpf outpf live h g
              s')
      (APPEND
        [word_sub sp (word(sk + n)),sk + n;
         tlsb,libs2n_tls_size;
         ka,kl;
         word_add conn (word s2n_connection__handshake__io__write_cursor),8;
         word_add bdata (word(val wc)),val bsize - val wc;
         word_add hs (word s2n_handshake_hashes__hash_workspace),24]
        (s2n_hsee_carves (s2n_hsee_cv_blocks conn s) regions))
      (\s'. evp_sign_frame pkv scv mdr sko m (word 0) tctx
              (read (memory :> bytes(ka,kl)) s') /\
            s2n_hash_state_gcc13_O2 pc mds mdr
              (read (memory :> bytes(ka,kl)) s')
              (word_add hs (word s2n_handshake_hashes__hash_workspace))
              tctx (tls_suite_prf (s2n_conn_suite conn s)) F [] s' /\
            ALL (\blk. read (memory :> bytes blk) s' =
                       read (memory :> bytes blk) s)
                (s2n_hsee_carves_live live (s2n_hsee_cv_blocks conn s) h))
      s /\
    s2n_hsee_cv_gap pc ksz cfg conn live h tlsb sk n ka kl sp g s`;;
