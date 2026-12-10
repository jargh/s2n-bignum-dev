(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)


(* ========================================================================= *)
(* THE INTERNAL PART OF THE INVARIANT of the top-level theorem: what the     *)
(* connection holds between two calls of s2n_negotiate beyond the parts of   *)
(* toplevel_mem.ml (the fields of s2n_srv_mem, the buffers, the record       *)
(* layer) and the heap part: the stuffers, the hash states, the secrets at   *)
(* their slots, the stored choices, the session keys and the key objects of  *)
(* AWS-LC, tied to the ghost state g (the shared secret ss, the trace tr,    *)
(* the events fl in flight, the records ri and ro) and to the primitives P.  *)
(* It is evaluated on the memory of the image at 828 call boundaries by the  *)
(* internal-part regression (TOPLEVEL_DESIGN.md, 1.6 (D)).                   *)
(*                                                                           *)
(* The parts, each a definition of its own over the state s and the ghost    *)
(* values that the accessors of g give (ms = the messages of the trace):     *)
(*                                                                           *)
(*  - s2n_srv_io_ccs: a change_cipher_spec record in flight (fl = [EvCcs F]) *)
(*    has its byte 1 in handshake.io, read cursor at most the write cursor 1 *)
(*    (completes s2n_srv_io_state, which has the cases fl = [] and fl = a    *)
(*    message);                                                              *)
(*  - s2n_srv_io_ro: a message in flight (fl = [EvMsg F m]) is in the       *)
(*    records written ro as far as the read cursor of handshake.io: the      *)
(*    records carry exactly the data of the messages of the trace and the    *)
(*    first rc bytes of m (the last item is cut at rc, tls_ro_ok with        *)
(*    part = F); the unread bytes of m go into the next records; a           *)
(*    change_cipher_spec in flight (fl = [EvCcs F]) is in ro exactly when    *)
(*    rc is not 0;                                                           *)
(*  - s2n_int_bufs: the six stuffers of the connection (header_in,           *)
(*    buffer_in, in, out, alert_in, handshake.io) have the cursors in order  *)
(*    (read <= write <= high water mark <= blob size) and, if the stuffer    *)
(*    owns its blob (the flag alloced), the blob is NULL or a live block of  *)
(*    the allocator of the size of the blob; the stuffer `in` is NULL or the *)
(*    view of buffer_in after the 5 bytes of the record header;              *)
(*  - s2n_int_hio: handshake.io owns its blob (the flag alloced) and is a    *)
(*    growable stuffer (bit 1 of the flags byte); until the handshake is     *)
(*    complete the blob is a live block that is not the connection, of at    *)
(*    least 17413 bytes (the size of a connection that is made), growable,  *)
(*    with room for the first message once a message is in the trace; when   *)
(*    the handshake is complete it is that or, after the driver has resized  *)
(*    it to size 0 (a NULL blob, allocated 0), that;                         *)
(*  - s2n_int_fresh: the fields of the connection that a ClientHello handler *)
(*    finds (the flags of the stored hello, the matches of the server name,  *)
(*    the chosen PSK, the asynchronous state of early data);                 *)
(*  - s2n_int_suite: the suite stored in the secure parameters and its       *)
(*    record algorithm are objects of the data of the image, with an         *)
(*    encryption limit that is not 0;                                        *)
(*  - s2n_int_map: the domain-name map of the configuration is not NULL and  *)
(*    is a hash table of the representation of the lookup of the image;      *)
(*  - s2n_int_heap (toplevel_foot.ml): the blocks that the connection owns   *)
(*    are live and pairwise disjoint, and what the invariant reads through   *)
(*    pointers outside them (the configuration and what it points to, the    *)
(*    tables of the policy, the suite, the curve and the scheme chosen) is   *)
(*    in the image or in a live block apart from them;                       *)
(*  - s2n_int_sid: the session id of the connection is that of the last      *)
(*    ClientHello of the trace (the ServerHello echoes it);                  *)
(*  - s2n_int_ch: the ClientHello that the connection keeps (the body of the *)
(*    last ClientHello of the trace with the 32 bytes of its random zeroed,  *)
(*    in a live block, and the random in a field of its own);                *)
(*  - s2n_int_misc: the counters of the bytes read and written are the       *)
(*    lengths of R and S of the ghost state, the state of early data is 0    *)
(*    until the first ClientHello is processed (in the trace, or in flight   *)
(*    as a received message) and 2 (not requested) from then on (a pre_      *)
(*    shared_key offer, a HelloRetryRequest and a TLS 1.2 hello do not       *)
(*    change it), and the pointers server and client of the connection are   *)
(*    the secure crypto parameters from the ServerHello and from the         *)
(*    server's Finished on (the initial ones before);                        *)
(*  - s2n_int_hashes: the handshake hashes of the connection are the eight   *)
(*    states of s2n_handshake_hashes_gcc13_O2 (the committed representation, *)
(*    with the decoder mdr of the digest contexts of AWS-LC and the objects  *)
(*    mds of the algorithms): once a message is in the trace or in flight    *)
(*    only the hash of the PRF of the chosen suite is required (the byte in *)
(*    required_hash_algs: the first ClientHello in flight has narrowed it)   *)
(*    and its state has absorbed the transcript of the                       *)
(*    trace (s2n_rel_hash_fl: the transcript with the HelloRetryRequest      *)
(*    rule, which while a HelloRetryRequest is in flight is that of the      *)
(*    trace and the message, without the message: s2n_absorbed); every other *)
(*    state, and the workspace, has absorbed nothing;                        *)
(*  - s2n_int_secrets: the secrets of the key schedule at their slots: the   *)
(*    traffic secrets (s2n_rel_secrets), the extract secret and its type     *)
(*    (none before the ServerHello, the Handshake Secret from it, the Master *)
(*    Secret from the server's Finished, none again once the handshake is    *)
(*    complete), the exporter master secret from the server's Finished, the  *)
(*    resumption master secret from the client's, and from the ServerHello   *)
(*    on the two Finished keys (the fields server_finished and               *)
(*    client_finished of the handshake: the HKDF-Expand-Label of the two     *)
(*    handshake traffic secrets, which the Finished handlers use);           *)
(*  - s2n_int_choice: the suite, group, signature scheme and certificate     *)
(*    that the connection stores once a message is in the trace are legal    *)
(*    for the last ClientHello (s2n_rel_choice); the certificate is the one  *)
(*    of the configuration at the stored pointer;                            *)
(*  - s2n_int_aead: the four AEAD contexts of the session keys (initial and  *)
(*    secure crypto parameters, client and server) are blocks of             *)
(*    OPENSSL_malloc of at least 584 bytes (blkv) that are AEAD contexts     *)
(*    (aeadv), the four cipher contexts exist (cipv), and the keys installed *)
(*    are those of s2n_rel_rec's IVs: the initial contexts and the unused    *)
(*    ones have no algorithm; the server's write context holds the suite's   *)
(*    algorithm and the handshake traffic key from the ServerHello and the   *)
(*    application traffic key from the server's Finished; the client's read  *)
(*    context the handshake key after the server's Finished and the          *)
(*    application key after the client's;                                    *)
(*  - s2n_int_kex: while a ServerHello (not a HelloRetryRequest) is in       *)
(*    flight, the server's key object is a key pair (g,k) of the group of    *)
(*    the message whose public value is its key share, the client's is the   *)
(*    public key of its share, and the shared secret is dh g k of them;      *)
(*    otherwise the server's pointer is NULL and so is the client's, except  *)
(*    while the last message processed is a ClientHello (its key share       *)
(*    handler has stored the client's public key: the states inside a call,  *)
(*    between the processing of the hello and the ServerHello): then the     *)
(*    client's key object is NULL exactly if the hello has no key share for  *)
(*    the group that the connection stored as its choice (the stored curve:  *)
(*    the state in which the HelloRetryRequest is sent), and otherwise it is *)
(*    the public key of that share, the curve of the client is NULL when    *)
(*    the key is (the key share handler sets both), and the key of the       *)
(*    hybrid curve of the server (conn + 760) is NULL;                       *)
(*                                                                           *)
(* s2n_srv_int_core is the conjunction of these with s2n_srv_out and         *)
(* s2n_rel_rec (the part of the invariant at a receive handler too, where    *)
(* handshake.io has the message being parsed: s2n_srv_inv_pend), and         *)
(* s2n_srv_int2 adds the state of handshake.io between calls. The decoders   *)
(* are parameters, those of the contracts of the library (s2n_srv_env_lib):  *)
(* mds and mdr (digests), blkv, aeadv and cipv (the AEAD group), kv (key     *)
(* agreement); ka and kl give the region of AWS-LC, whose contents           *)
(* m = read (memory :> bytes(ka,kl)) s they decode. No part has an           *)
(* existential: the witnesses are functions of the memory.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_mem.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_foot.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hash_alg_to_evp_md_spec.ml";;
needs "common/tls13_server_absorbed.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hmac_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_update_handshake_hashes_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_secrets_get_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_schedule_spec.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_parse_client_hello_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_map_lookup_regs_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_server_name_parse_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__handshake__hashes"; "s2n_connection__secure";
   "s2n_connection__handshake__client_hello_received";
   "s2n_connection__server_protocol_version";
   "s2n_connection__client_hello"; "s2n_connection__client_hello__sslv2";
   "s2n_connection__initial"; "s2n_connection__secrets__extract_secret_type";
   "s2n_connection__handshake__required_hash_algs";
   "s2n_connection__session_id"; "s2n_connection__session_id_len";
   "s2n_connection__client_hello__raw_message__data";
   "s2n_connection__client_hello__raw_message__size";
   "s2n_connection__client_hello__random";
   "s2n_connection__config"; "s2n_connection__early_data_state";
   "s2n_connection__wire_bytes_in"; "s2n_connection__wire_bytes_out";
   "s2n_connection__server"; "s2n_connection__client";
   "s2n_connection__header_in"; "s2n_connection__buffer_in";
   "s2n_connection__in"; "s2n_connection__out"; "s2n_connection__alert_in";
   "s2n_connection__handshake__io";
   "s2n_connection__handshake__io__blob__data";
   "s2n_connection__handshake__io__blob__size";
   "s2n_connection__handshake__io__blob__allocated";
   "s2n_connection__handshake__io__blob__growable";
   "s2n_connection__handshake__io__alloced"; "data_s2n_evp_mds";
   "s2n_connection__handshake__io__read_cursor";
   "s2n_connection__client_hello__raw_message__allocated";
   "s2n_connection__client_hello__raw_message__growable";
   "s2n_connection__client_hello__extensions__raw";
   "s2n_connection__client_hello__cipher_suites";
   "s2n_connection__client_hello__session_id";
   "s2n_connection__client_hello__compression_methods";
   "s2n_connection__client_hello__callback_invoked";
   "s2n_connection__kex_params__mutually_supported_curves";

   "s2n_connection__handshake_params__exact_sni_matches";
   "s2n_connection__handshake_params__exact_sni_match_exists";
   "s2n_connection__handshake_params__wc_sni_match_exists";
   "s2n_connection__server_name"; "s2n_connection__psk_params__chosen_psk";
   "s2n_connection__server_name_size";
   "s2n_connection__handshake_params__peer_sig_scheme_list__len";
   "s2n_connection__handshake__early_data_async_state__conn";
   "s2n_cipher_suite__record_alg"; "s2n_cipher_suite_size";
   "s2n_connection__extension_requests_received";
   "s2n_cipher_suite__prf_alg";
   "s2n_connection__kex_params__server_ecc_evp_params";
   "s2n_connection__kex_params__client_ecc_evp_params";
   "s2n_ecc_evp_params__negotiated_curve"; "s2n_ecc_evp_params__evp_pkey";
   "s2n_connection__handshake_params__our_chain_and_key";
   "s2n_connection__handshake_params__server_cert_sig_scheme";
   "s2n_crypto_parameters__cipher_suite";
   "s2n_crypto_parameters__server_key__evp_aead_ctx";
   "s2n_crypto_parameters__client_key__evp_aead_ctx";
   "s2n_crypto_parameters__server_key__evp_cipher_ctx";
   "s2n_crypto_parameters__client_key__evp_cipher_ctx";
   "s2n_cipher_suite__iana_value"; "s2n_ecc_named_curve__iana_id";
   "s2n_signature_scheme__iana_value";
   "s2n_tls13_secret_extract"; "s2n_tls13_secret_exporter";
   "s2n_tls13_secret_resumption"; "s2n_connection__handshake__server_finished";
   "s2n_connection__handshake__client_finished"];;

(* ------------------------------------------------------------------------- *)
(* A change_cipher_spec record in flight: handshake.io holds its byte.       *)
(* ------------------------------------------------------------------------- *)

let s2n_srv_io_ccs = new_definition
 `s2n_srv_io_ccs (conn:int64) (s:armstate) <=>
    s2n_srv_io_sending conn [word 1] s`;;

(* ------------------------------------------------------------------------- *)
(* A message in flight is in the records written as far as the read cursor   *)
(* rc of handshake.io: the records ro carry exactly the data of the server   *)
(* messages of the trace followed by the first rc bytes of the message m.    *)
(* (s2n_srv_io_sending only has rc at most the write cursor; the record      *)
(* layer sends the bytes from rc on, so the records produced from there must *)
(* continue those of ro exactly. With part = T the records could carry any   *)
(* prefix of the last item.) A change_cipher_spec in flight has the byte 1   *)
(* in handshake.io (write cursor 1): its record is in ro exactly when the    *)
(* read cursor is not 0 (the handler that makes it leaves rc = 0, the write  *)
(* of the record moves rc to 1).                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_srv_io_ro = new_definition
 `s2n_srv_io_ro (conn:int64) (g:tls_ghost) (s:armstate) <=>
    let rc = val(read (memory :> bytes32
               (word_add conn
                 (word s2n_connection__handshake__io__read_cursor))) s) in
    (!m. tls_g_fl g = [EvMsg F m]
         ==> tls_ro_ok F
               (tls_items T []
                 (APPEND (tls_g_tr g) [EvMsg F (SUB_LIST(0,rc) m)]))
               (tls_g_ro g)) /\
    (tls_g_fl g = [EvCcs F]
     ==> tls_ro_ok F
           (tls_items T []
             (if rc = 0 then tls_g_tr g
              else APPEND (tls_g_tr g) [EvCcs F]))
           (tls_g_ro g))`;;

(* ------------------------------------------------------------------------- *)
(* The stuffers: cursors in order, and the blob of an owning stuffer is a    *)
(* live block of the allocator (the blob of the others is a view, or inline  *)
(* in the connection, and has no block of its own). The stuffer struct is    *)
(* the blob (data at 0, size at 8), then the read and write cursors at 24    *)
(* and 28, the high water mark at 32 and the flags byte at 36.              *)
(* ------------------------------------------------------------------------- *)

let s2n_int_stuffer = new_definition
 `s2n_int_stuffer (st:int64) (live:H->(int64#num)list) (h:H)
                  (s:armstate) <=>
    let data = read (memory :> bytes64 st) s
    and size = val(read (memory :> bytes32 (word_add st (word 8))) s)
    and rc = val(read (memory :> bytes32 (word_add st (word 24))) s)
    and wc = val(read (memory :> bytes32 (word_add st (word 28))) s)
    and hwm = val(read (memory :> bytes32 (word_add st (word 32))) s)
    and fl = read (memory :> bytes8 (word_add st (word 36))) s in
    rc <= wc /\ wc <= hwm /\ hwm <= size /\
    (bit 0 fl ==> data = word 0 \/ MEM (data,size) (live h))`;;

(* D1b-xiv (a228): the last conjunct: a block of buffer_in has 16384 bytes  *)
(* (tls_rec_cap, the size that the first receive gives it with the function  *)
(* s2n_stuffer_resize_if_empty): the image grows it only for a record whose  *)
(* header and fragment do not fit, 5 + length > 16384, which is the exit     *)
(* class X11.                                                                *)

let s2n_int_bufs = new_definition
 `s2n_int_bufs (conn:int64) (live:H->(int64#num)list) (h:H)
              (s:armstate) <=>
    ALL (\off. s2n_int_stuffer (word_add conn (word off)) live h s)
        [s2n_connection__header_in; s2n_connection__buffer_in;
         s2n_connection__in; s2n_connection__out; s2n_connection__alert_in;
         s2n_connection__handshake__io] /\
    (let ind = read (memory :> bytes64
                 (word_add conn (word s2n_connection__in))) s
     and insz = val(read (memory :> bytes32
                 (word_add conn (word (s2n_connection__in + 8)))) s)
     and bd = read (memory :> bytes64
                 (word_add conn (word s2n_connection__buffer_in))) s
     and bsz = val(read (memory :> bytes32
                 (word_add conn (word (s2n_connection__buffer_in + 8)))) s)
     in (ind = word 0 \/ (ind = word_add bd (word 5) /\ insz + 5 <= bsz)) /\
        (~(bd = word 0) ==> bsz = 16384))`;;

(* ------------------------------------------------------------------------- *)
(* handshake.io, the stuffer that the handlers of the messages write: it     *)
(* owns its blob (the flag alloced, bit 0 of the flags byte, which the       *)
(* stuffer of a fresh connection has with an empty blob; s2n_connection_wipe *)
(* resizes it to 17413 bytes) and is growable (bit 1 of the flags byte: both *)
(* bits stay set when the blob is freed). Until the handshake is complete    *)
(* the blob is a live block of the allocator that is not the connection,     *)
(* growable (bit 0 of the byte at the offset 16 of the blob), of at least    *)
(* 17413 bytes, S2N_LARGE_RECORD_LENGTH, the size that s2n_connection_wipe   *)
(* gives it (a fresh connection: the proof of the wipe), and of an allocated *)
(* size that is the size or more and is a live block too (in the model the   *)
(* two blocks of the same address are one: the allocated size of the         *)
(* no-mlock allocator is the size asked for). With a message in the trace    *)
(* the blob has room for the first message (the ClientHello with its header: *)
(* the blob held it when the message was read), and the stuffer functions of *)
(* the handlers only make it larger, never smaller, before the end of the    *)
(* handshake: the 4 bytes of a header, the 300 bytes of the                  *)
(* EncryptedExtensions and the hash that the handlers write are in it. When  *)
(* the transcript has both Finished messages the state is that of the end of *)
(* the call (the driver resizes handshake.io to 0 bytes: a NULL blob, no     *)
(* allocated bytes, the growable bit of the blob clear) or still that of the *)
(* handshake, between the absorption of the message and the resize. ms are   *)
(* the messages of the trace.                                                *)
(* ------------------------------------------------------------------------- *)

let s2n_int_hio = new_definition
 `s2n_int_hio (conn:int64) (live:H->(int64#num)list) (h:H)
              (ms:(byte list)list) (s:armstate) <=>
    let hdata = read (memory :> bytes64
          (word_add conn (word s2n_connection__handshake__io__blob__data))) s
    and hsize = val(read (memory :> bytes32
          (word_add conn (word s2n_connection__handshake__io__blob__size))) s)
    and hall = val(read (memory :> bytes32
          (word_add conn
            (word s2n_connection__handshake__io__blob__allocated))) s)
    and hgrow = read (memory :> bytes8
          (word_add conn
            (word s2n_connection__handshake__io__blob__growable))) s
    and hflags = read (memory :> bytes8
          (word_add conn (word s2n_connection__handshake__io__alloced))) s in
    bit 0 hflags /\ bit 1 hflags /\
    ((~(hdata = word 0) /\ MEM (hdata,hsize) (live h) /\
      MEM (hdata,hall) (live h) /\ ~(hdata = conn) /\ 17413 <= hsize /\
      hsize <= hall /\ bit 0 hgrow /\ val hdata + hsize < 2 EXP 64 /\
      (~(ms = []) ==> LENGTH(HD ms) <= hsize)) \/
     (tls_nfin ms = 2 /\ hdata = word 0 /\ hsize = 0 /\ hall = 0))`;;

(* ------------------------------------------------------------------------- *)
(* The cipher suite stored in the connection (the 16-bit big-endian IANA     *)
(* value of the struct s2n_cipher_suite that the pointer in the secure       *)
(* crypto parameters points to; 0 for the null suite of a new connection).   *)
(* ------------------------------------------------------------------------- *)

let s2n_conn_suite = new_definition
 `s2n_conn_suite (conn:int64) (s:armstate) : int16 =
    s2n_rd_be16
      (word_add (read (memory :> bytes64
                 (word_add (read (memory :> bytes64
                             (word_add conn (word s2n_connection__secure))) s)
                           (word s2n_crypto_parameters__cipher_suite))) s)
                (word s2n_cipher_suite__iana_value)) s`;;

(* ------------------------------------------------------------------------- *)
(* The session id of the connection is that of the last ClientHello.         *)
(* ------------------------------------------------------------------------- *)

let s2n_int_sid = new_definition
 `s2n_int_sid (conn:int64) (ms:(byte list)list) (s:armstate) <=>
    ~(ms = [])
    ==> tls_opt_all
         (\ch. val(read (memory :> bytes8
                 (word_add conn (word s2n_connection__session_id_len))) s) =
               LENGTH (tls_ch_sid ch) /\
               read (memory :> bytelist
                 (word_add conn (word s2n_connection__session_id),
                  LENGTH (tls_ch_sid ch))) s = tls_ch_sid ch)
         (tls_ms_ch ms)`;;

(* ------------------------------------------------------------------------- *)
(* The ClientHello that the connection keeps (client_hello.raw_message: a    *)
(* block of the allocator, growable, its allocated size the size or more):   *)
(* the body of the last ClientHello of the trace with the 32 bytes of its    *)
(* random zeroed, and the random in a field of its own; the blobs of the     *)
(* parsed hello (the extensions, the cipher suites, the session id and the   *)
(* compression methods) are empty or inside the stored body, and so is every *)
(* blob of the table of the parsed extensions (s2n_pch_in_gcc13_O2: the     *)
(* comparison of the second hello with the first reads them). Before the     *)
(* first hello there is no stored hello (the raw message is NULL, its sizes  *)
(* are 0). The bitmap of the extensions received (3 bytes) has only bits of  *)
(* extensions that the last hello has (the server name and ALPN: the sender  *)
(* of the EncryptedExtensions reads them), and, unless a HelloRetryRequest   *)
(* is waiting for the second hello (the sender of the HelloRetryRequest      *)
(* zeroes the bitmap), the bits of supported_versions (43) and key_share     *)
(* (51), which every hello that the statement covers has. The fields of the  *)
(* stored struct (the version, the random, the blobs and the table of the    *)
(* parsed extensions, s2n_pch_view_gcc13_O2) are the view of the hello that  *)
(* the library decodes from the body of the last hello (s2n_pch_hview): the  *)
(* comparison of a second hello with the first reads that view.              *)
(* ------------------------------------------------------------------------- *)

let s2n_blob_within = new_definition
 `s2n_blob_within (conn:int64) (off:num) (b:int64#num) (s:armstate) <=>
    let bd = read (memory :> bytes64 (word_add conn (word off))) s
    and bs = val(read (memory :> bytes32 (word_add conn (word(off + 8)))) s) in
    bs = 0 \/ contained (bd,bs) b`;;

(* The view of a ClientHello that the library decoded                       *)
(* (s2n_get_client_hello_gcc13_O2), as s2n_pch_view_gcc13_O2 reads it from   *)
(* the struct after the parse: the version number, the random, the session   *)
(* id, the cipher suites and the compression methods (each its size and      *)
(* bytes), and the 21 entries of the table of extensions (each its size and  *)
(* bytes and its 16-bit type): the entry for the id k is the first supported *)
(* extension of the hello with that id, or zeros. These two definitions are  *)
(* copies of S2N_CHV2_EXTENT and S2N_CHV2_HVIEW of the statement of the      *)
(* ClientHello chain (s2n_client_hello_recv_gen_spec.ml), which this file    *)
(* does not need: the lift of the chain proves them equal.                   *)

let s2n_pch_hext = define
 `(s2n_pch_hext (NONE:tls_exts option) (k:num) =
     (((word 0:int32),([]:byte list)),(word 0:int16))) /\
  (s2n_pch_hext (SOME es) k =
     if (?j. j < LENGTH es /\ MEM (FST(EL j es))
     s2n_supported_extensions_gcc13_O2
            /\ s2n_extension_id_gcc13_O2(FST(EL j es)) = k)
     then (let j = (minimal j. j < LENGTH es /\
                  MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2 /\
                  s2n_extension_id_gcc13_O2(FST(EL j es)) = k) in
           (((word(LENGTH(SND(EL j es))):int32),SND(EL j es)),FST(EL j es)))
     else (((word 0:int32),([]:byte list)),(word 0:int16)))`;;

let s2n_pch_hview = define
 `s2n_pch_hview (ClientHello v r sid cs m e) =
    (s2n_pch_version_gcc13_O2 v,r,
     ((word(LENGTH sid):int32),sid),
     ((word(2 * LENGTH cs):int32),tls_list tls_u16 cs),
     ((word(LENGTH m):int32),m),
     (\k. if k < 21 then s2n_pch_hext e k
          else (((word 0:int32),([]:byte list)),(word 0:int16))))`;;

(* D1b-xii (a198): the last conjunct of the existential: the message m of    *)
(* the trace decodes to the repair of the stored hello (tls_msg_ch): the     *)
(* trace alone does not say it, because the decoders accept every message    *)
(* that they cannot frame.                                                   *)

let s2n_int_ch = new_definition
 `s2n_int_ch (conn:int64) (live:H->(int64#num)list) (h:H)
             (ms:(byte list)list) (s:armstate) <=>
    let chs = FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms in
    (chs = []
     ==> read (memory :> bytes64
           (word_add conn
             (word s2n_connection__client_hello__raw_message__data))) s =
         word 0 /\
         read (memory :> bytes32
           (word_add conn
             (word s2n_connection__client_hello__raw_message__size))) s =
         word 0 /\
         read (memory :> bytes32
           (word_add conn
             (word s2n_connection__client_hello__raw_message__allocated))) s =
         word 0) /\
    (~(chs = [])
     ==> (let m = LAST chs in
         let data = read (memory :> bytes64
               (word_add conn
                 (word s2n_connection__client_hello__raw_message__data))) s in
         let alc = val(read (memory :> bytes32
               (word_add conn
                 (word s2n_connection__client_hello__raw_message__allocated)))
               s) in
         val(read (memory :> bytes32
               (word_add conn
                 (word s2n_connection__client_hello__raw_message__size))) s) =
         LENGTH m - 4 /\
         MEM (data,LENGTH m - 4) (live h) /\
         MEM (data,alc) (live h) /\ LENGTH m - 4 <= alc /\
         bit 0 (read (memory :> bytes8
               (word_add conn
                 (word s2n_connection__client_hello__raw_message__growable)))
               s) /\
         s2n_blob_within conn s2n_connection__client_hello__extensions__raw
           (data,LENGTH m - 4) s /\
         s2n_blob_within conn s2n_connection__client_hello__cipher_suites
           (data,LENGTH m - 4) s /\
         s2n_blob_within conn s2n_connection__client_hello__session_id
           (data,LENGTH m - 4) s /\
         s2n_blob_within conn s2n_connection__client_hello__compression_methods
           (data,LENGTH m - 4) s /\
         s2n_pch_in_gcc13_O2
           (word_add conn (word s2n_connection__client_hello)) data
           (LENGTH m - 4) (read memory s) /\
         read (memory :> bytelist(data,LENGTH m - 4)) s =
         APPEND (SUB_LIST(4,2) m)
                (APPEND (REPLICATE 32 (word 0))
                        (SUB_LIST(38,LENGTH m - 38) m)) /\
         read (memory :> bytelist
               (word_add conn (word s2n_connection__client_hello__random),
                32)) s = SUB_LIST(6,32) m /\
         (~(tls_has_hrr ms /\ LENGTH chs = 1)
          ==> ODD(read (memory :> bytes
                    (word_add conn
                      (word s2n_connection__extension_requests_received),
                     3)) s DIV
                  2 EXP s2n_extension_id_gcc13_O2 (word 43)) /\
              ODD(read (memory :> bytes
                    (word_add conn
                      (word s2n_connection__extension_requests_received),
                     3)) s DIV
                  2 EXP s2n_extension_id_gcc13_O2 (word 51))) /\
         tls_opt_all
          (\ch. (ODD(read (memory :> bytes
                      (word_add conn
                        (word s2n_connection__extension_requests_received),
                       3)) s DIV
                    2 EXP s2n_extension_id_gcc13_O2 (word 0))
                 ==> ~(tls_ch_ext ch (word 0) = NONE)) /\
                (ODD(read (memory :> bytes
                      (word_add conn
                        (word s2n_connection__extension_requests_received),
                       3)) s DIV
                    2 EXP s2n_extension_id_gcc13_O2 (word 16))
                 ==> ~(tls_ch_ext ch (word 16) = NONE)))
          (tls_ms_ch ms) /\
         (?hello hrest.
            s2n_get_client_hello_gcc13_O2 (SUB_LIST(4,LENGTH m - 4) m) =
            SOME(hello,hrest) /\
            s2n_pch_view_gcc13_O2
              (word_add conn (word s2n_connection__client_hello))
              (read memory s) = s2n_pch_hview hello /\
            tls_msg_ch m = SOME (tls_ch_repair hello))))`;;

(* ------------------------------------------------------------------------- *)
(* The handshake hashes. The table of the digest algorithms of AWS-LC in     *)
(* the data of the image (what s2n_init leaves) holds the objects mds. The   *)
(* eight states are those of the committed representation (their contexts    *)
(* are the pointers in the states, the workspace has the algorithm and flag  *)
(* that it holds); the bytes absorbed are those of s2n_rel_hash_fl for the   *)
(* PRF of the stored suite once a message is in the trace (the transcript,   *)
(* bss the bytes of each state), and none otherwise (the other algorithms    *)
(* are not required from the processing of the ClientHello on, and the       *)
(* transcript digest leaves the workspace consistent with no bytes).         *)
(* ------------------------------------------------------------------------- *)

(* D1b-xii (a228): the last conjunct: the record MAC of the initial crypto   *)
(* parameters (432 bytes at the offset 40) is a keyed HMAC of the algorithm  *)
(* NONE, whose four digest contexts are objects of AWS-LC                    *)
(* (s2n_hmac_keyed_gcc13_O2): the record reader of the plaintext records     *)
(* keeps it.                                                                 *)
(* D1b-xiv (a205, a228): inside the existential, the four contexts are not   *)
(* among the eight contexts of the handshake hashes (ctx 0 to ctx 7: the     *)
(* forward-only frames of the digest group, s2n_hmac_frame, exclude only     *)
(* the contexts that a call updates; without this fact the keyed state is    *)
(* lost after one hash update). The four contexts are pairwise distinct and  *)
(* not NULL by s2n_hmac_ctxs_gcc13_O2, the eight by s2n_handshake_hashes_    *)
(* gcc13_O2.                                                                 *)

let s2n_int_hashes = new_definition
 `s2n_int_hashes (pc:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool) (ka:int64) (kl:num)
    (P:tls_prims) (conn:int64) (ms:(byte list)list) (fl:tls_ev list)
    (s:armstate) <=>
    let hs = read (memory :> bytes64
                (word_add conn (word s2n_connection__handshake__hashes))) s in
    let prf = tls_suite_prf (s2n_conn_suite conn s) in
    let rq = (\a. read (memory :> bytes8
                (word_add conn
                  (word (s2n_connection__handshake__required_hash_algs + a))))
                s) in
    let ctx = (\a. read (memory :> bytes64
                (word_add hs (word (if a = 0 then 440 + 32
                                    else 56 * (a - 1) + 32)))) s) in
    let bss = (\a. if a = prf /\ ~(ms = [])
                   then s2n_absorbed (tls_p_H P a) ms fl else []) in
    ~(hs = word 0) /\
    read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
    s2n_evp_mds_gcc13_O2 mds /\
    s2n_handshake_hashes_gcc13_O2 pc mds mdr
      (read (memory :> bytes(ka,kl)) s) hs ctx bss
      (val(read (memory :> bytes32 (word_add hs (word (440 + 8)))) s))
      (~(read (memory :> bytes8 (word_add hs (word (440 + 12)))) s =
         word 0)) s /\
    s2n_rel_hash_fl P (s2n_conn_suite conn s) ms fl bss /\
    (~(APPEND ms (tls_ev_msgs fl) = [])
     ==> ALL (\a. ~(rq a = word 0) <=> a = prf) [1; 2; 3; 4; 5; 6; 7]) /\
    (let ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s in
     ?ictx ikctx octx okctx mkey.
       s2n_hmac_keyed_gcc13_O2 pc mds mdr (tls_p_H P)
         (read (memory :> bytes(ka,kl)) s)
         (word_add ini (word s2n_crypto_parameters__client_record_mac))
         ictx ikctx octx okctx 0 mkey s /\
       ALL (\q. ~MEM q (s2n_handshake_hashes_ctxs_gcc13_O2 ctx))
           [ictx; ikctx; octx; okctx])`;;

(* ------------------------------------------------------------------------- *)
(* The secrets at their slots (48 bytes each in the connection; the secret   *)
(* is the first hl bytes of the slot, hl the digest length of the suite).    *)
(* ------------------------------------------------------------------------- *)

let s2n_int_secrets = new_definition
 `s2n_int_secrets (P:tls_prims) (conn:int64) (ss:byte list)
                  (ms:(byte list)list) (s:armstate) <=>
    let H = tls_p_H P and c = tls_ms_suite ms in
    let hl = tls_suite_hl c in
    let slot = (\off. read (memory :> bytelist
                  (word_add conn (word off),hl)) s) in
    let est = val(read (memory :> bytes32
                (word_add conn
                  (word s2n_connection__secrets__extract_secret_type))) s) in
    s2n_rel_secrets P ss ms
      (\ty d. slot (s2n_tls13_secret_slot_gcc13_O2 ty d)) /\
    (~(tls_sent_sh ms) ==> est = 0) /\
    (tls_sent_sh ms /\ tls_nfin ms = 0
     ==> est = 2 /\
         slot s2n_tls13_secret_extract = tls_handshake_secret H c ss) /\
    (tls_nfin ms = 1
     ==> est = 3 /\
         slot s2n_tls13_secret_extract = tls_master_secret H c ss) /\
    (tls_nfin ms = 2
     ==> est = 0 /\ slot s2n_tls13_secret_extract = tls_zeros hl) /\
    (1 <= tls_nfin ms
     ==> slot s2n_tls13_secret_exporter =
         tls_exp_master H c ss (tls_ms_to_sfin ms)) /\
    (tls_nfin ms = 2
     ==> slot s2n_tls13_secret_resumption = tls_res_master H c ss ms) /\
    (tls_sent_sh ms
     ==> slot s2n_connection__handshake__server_finished =
         tls_finished_key H c (tls_s_hs_secret H c ss (tls_sh_prefix ms)) /\
         slot s2n_connection__handshake__client_finished =
         tls_finished_key H c (tls_c_hs_secret H c ss (tls_sh_prefix ms)))`;;

(* ------------------------------------------------------------------------- *)
(* The stored choices. The certificates of the configuration at the default  *)
(* slots are those of cfg in the same order (s2n_cfg_rel, in s2n_srv_mem):   *)
(* the certificate of the stored pointer is the one of cfg at its slot. The  *)
(* struct of the stored cipher suite, which is one of the static objects of  *)
(* the image (inside the data segment: its contents are those of the loader, *)
(* s2n_lib_static), has as the algorithm of its PRF (the field prf_alg, the  *)
(* s2n-tls number of the hash) that of the suite: the entry of the byte      *)
(* required_hash_algs that s2n_int_hashes asks for. The negotiated curve of  *)
(* the server is not NULL (the events of a completed handshake read its      *)
(* name; the last conjunct). Once a message of type Certificate is among     *)
(* the messages, the last one that decodes exists and its chain is that of   *)
(* every certificate that the stored pointer selects (the                    *)
(* CertificateVerify sender reads it).                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_certs_at = define
 `(s2n_certs_at ([]:(num#int64)list) (cs:tls_cert list) (chk:int64) =
    ([]:tls_cert list)) /\
  (s2n_certs_at (CONS d ds) ([]:tls_cert list) chk = []) /\
  (s2n_certs_at (CONS d ds) (CONS c cs) chk =
     if SND d = chk then CONS c (s2n_certs_at ds cs chk)
     else s2n_certs_at ds cs chk)`;;

let s2n_int_choice = new_definition
 `s2n_int_choice (cfg:tls_cfg) (conn:int64) (ms:(byte list)list)
                 (s:armstate) <=>
    ~(ms = [])
    ==> (let cs = s2n_conn_suite conn s in
         let curve = read (memory :> bytes64
               (word_add conn (word
                 (s2n_connection__kex_params__server_ecc_evp_params +
                  s2n_ecc_evp_params__negotiated_curve)))) s
         and sch = read (memory :> bytes64
               (word_add conn (word
                 s2n_connection__handshake_params__server_cert_sig_scheme))) s
         and chk = read (memory :> bytes64
               (word_add conn
                 (word s2n_connection__handshake_params__our_chain_and_key))) s
         and config = read (memory :> bytes64
               (word_add conn (word s2n_connection__config))) s in
         EX (\cert. s2n_rel_choice cfg ms cs
                (read (memory :> bytes16 curve) s) cert
                (read (memory :> bytes16 sch) s))
            (s2n_certs_at (s2n_default_certs config s) (tls_cfg_certs cfg)
                          chk) /\
         ((?m. MEM m ms /\ ~(m = []) /\ HD m = tls_msg_certificate)
          ==> ~(tls_ms_cert ms = NONE) /\
              ALL (\cert. tls_opt_chain (tls_ms_cert ms) = tls_cert_chain cert)
                  (s2n_certs_at (s2n_default_certs config s)
                                (tls_cfg_certs cfg) chk)) /\
         read (memory :> bytes32
           (word_add (read (memory :> bytes64
                       (word_add (read (memory :> bytes64
                                   (word_add conn
                                     (word s2n_connection__secure))) s)
                                 (word s2n_crypto_parameters__cipher_suite)))
                       s)
                     (word s2n_cipher_suite__prf_alg))) s =
         word(tls_suite_prf cs) /\
         ~(curve = word 0))`;;

(* ------------------------------------------------------------------------- *)
(* The AEAD contexts of the session keys (and the cipher contexts that the   *)
(* session keys also hold). aeadv m p is SOME(a,k) for an AEAD context with  *)
(* the algorithm a of AWS-LC's object (5, 6 and 7 for the suites of TLS 1.3) *)
(* and the key k, SOME(0,[]) for a zeroed one.                               *)
(* ------------------------------------------------------------------------- *)

let s2n_opt_ge = define
 `(s2n_opt_ge (NONE:num option) (k:num) <=> F) /\
  (s2n_opt_ge (SOME n) k <=> k <= n)`;;

let s2n_int_aead = new_definition
 `s2n_int_aead (P:tls_prims) (ka:int64) (kl:num)
    (aeadv:num->int64->(num#byte list)option)
    (blkv:num->int64->num option) (cipv:num->int64->C option)
    (conn:int64) (ms:(byte list)list) (ss:byte list) (s:armstate) <=>
    let H = tls_p_H P and c = tls_ms_suite ms in
    let m = read (memory :> bytes(ka,kl)) s in
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s
    and ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s in
    let fld = (\p off. read (memory :> bytes64 (word_add p (word off))) s) in
    let sa = fld sec s2n_crypto_parameters__server_key__evp_aead_ctx
    and ca = fld sec s2n_crypto_parameters__client_key__evp_aead_ctx
    and isa = fld ini s2n_crypto_parameters__server_key__evp_aead_ctx
    and ica = fld ini s2n_crypto_parameters__client_key__evp_aead_ctx
    and sc = fld sec s2n_crypto_parameters__server_key__evp_cipher_ctx
    and cc = fld sec s2n_crypto_parameters__client_key__evp_cipher_ctx
    and isc = fld ini s2n_crypto_parameters__server_key__evp_cipher_ctx
    and icc = fld ini s2n_crypto_parameters__client_key__evp_cipher_ctx in
    ~(sec = word 0) /\ ~(ini = word 0) /\ ~(sec = ini) /\
    ALL (\p. ~(p = word 0) /\ s2n_opt_ge (blkv m p) 584 /\
             ~(aeadv m p = NONE)) [sa; ca; isa; ica] /\
    PAIRWISE (\x y. ~(x = y)) [sa; ca; isa; ica] /\
    ALL (\p. ~(p = word 0) /\ ~(cipv m p = NONE)) [sc; cc; isc; icc] /\
    PAIRWISE (\x y. ~(x = y)) [sc; cc; isc; icc] /\
    aeadv m isa = SOME(0,[]) /\ aeadv m ica = SOME(0,[]) /\
    (~(tls_sent_sh ms) ==> aeadv m sa = SOME(0,[])) /\
    (tls_sent_sh ms /\ tls_nfin ms = 0
     ==> aeadv m sa = SOME(tls_suite_aead c,
           tls_traffic_key H c
             (tls_s_hs_secret H c ss (tls_sh_prefix ms)))) /\
    (1 <= tls_nfin ms
     ==> aeadv m sa = SOME(tls_suite_aead c,
           tls_traffic_key H c
             (tls_s_ap_secret H c ss (tls_ms_to_sfin ms)))) /\
    (tls_nfin ms = 0 ==> aeadv m ca = SOME(0,[])) /\
    (tls_nfin ms = 1
     ==> aeadv m ca = SOME(tls_suite_aead c,
           tls_traffic_key H c
             (tls_c_hs_secret H c ss (tls_sh_prefix ms)))) /\
    (tls_nfin ms = 2
     ==> aeadv m ca = SOME(tls_suite_aead c,
           tls_traffic_key H c
             (tls_c_ap_secret H c ss (tls_ms_to_sfin ms))))`;;

(* ------------------------------------------------------------------------- *)
(* The counters and the pointers of the connection: the number of bytes read *)
(* and written (wire_bytes_in and wire_bytes_out) are the lengths of all the *)
(* bytes that the receive callback has delivered (the last of which may not  *)
(* be a record yet) and of those given to the send callback, modulo 2^64     *)
(* (the counters are 64-bit: nothing bounds the length of a trace); the      *)
(* state of early data is 0 (unknown) until the first ClientHello is         *)
(* processed and 2 (not requested: the handler of the missing early_data     *)
(* extension stores it while the hello is processed, so a received message   *)
(* in flight counts too) from then on, whatever else the hello offers: a     *)
(* pre_shared_key offer (the image ignores it), a TLS 1.2 hello and a        *)
(* HelloRetryRequest leave it at 2, a partly read hello at 0. An early_data  *)
(* offer is an exit class (outside the claim: with a PSK the field is 4 and  *)
(* the flight is served, without one the call fails with the field 1); the   *)
(* early traffic secret is never derived. The pointers server and client are *)
(* the crypto parameters that the record layer uses to write and to read:    *)
(* the initial ones until the ServerHello (the server's) and the server's    *)
(* Finished (the client's), then the secure ones.                            *)
(* ------------------------------------------------------------------------- *)

(* D1b-xii (a231): the last conjunct: the protocol version is established    *)
(* (the byte actual_protocol_version_established is not 0) only once a       *)
(* ServerHello is in the trace or in flight, as the handler of the           *)
(* ServerHello send sets it.                                                 *)

(* D1b-xv (a249): the records read are all plaintext while the server has   *)
(* not sent its Finished: the client's read parameters are the initial ones  *)
(* (the null cipher) until then (s2n_int_misc: client = initial), and a      *)
(* record of the type 23 with the null cipher is the failure DECRYPT of the  *)
(* record layer, never a record read. The counter of the sequence number of  *)
(* the client's handshake key (s2n_rel_rec, cseq at nfin = 1: the number of  *)
(* protected records read) starts at 0 at the server's Finished, so the      *)
(* invariant is inductive across that step only with this fact. A pure       *)
(* predicate of the ghost state (no read of the memory).                     *)

let s2n_int_noprot = new_definition
 `s2n_int_noprot (g:tls_ghost) <=>
    tls_nfin (tls_ev_msgs (tls_g_tr g)) = 0
    ==> FILTER tls_rec_prot (tls_g_ri g) = []`;;

let s2n_int_misc = new_definition
 `s2n_int_misc (conn:int64) (g:tls_ghost) (s:armstate) <=>
    let ms = tls_ev_msgs (tls_g_tr g)
    and mp = tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)) in
    let sec = read (memory :> bytes64
                (word_add conn (word s2n_connection__secure))) s
    and ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s in
    val(read (memory :> bytes32
          (word_add conn (word s2n_connection__early_data_state))) s) =
    (if mp = [] then 0 else 2) /\
    val(read (memory :> bytes64
          (word_add conn (word s2n_connection__wire_bytes_in))) s) =
    LENGTH (tls_g_R g) MOD 2 EXP 64 /\
    val(read (memory :> bytes64
          (word_add conn (word s2n_connection__wire_bytes_out))) s) =
    LENGTH (tls_g_S g) MOD 2 EXP 64 /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__server))) s =
    (if tls_sent_sh ms then sec else ini) /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__client))) s =
    (if 1 <= tls_nfin ms then sec else ini) /\
    (~(read (memory :> bytes8
          (word_add conn
            (word s2n_connection__actual_protocol_version_established))) s =
       word 0)
     ==> tls_sent_sh mp) /\
    s2n_int_noprot g`;;

(* ------------------------------------------------------------------------- *)
(* The key objects of the ephemeral key exchange: the private key of a key   *)
(* pair and the public key of a peer, as the decoder kv gives them. The      *)
(* messages that the parts s2n_int_sid, _ch, _choice and _kex see are those  *)
(* PROCESSED: the trace and the received message in flight (the handlers of  *)
(* the ClientHello store the hello, the choices and the client's key before  *)
(* the driver puts the hello in the trace).                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_kex_priv = define
 `(s2n_kex_priv (NONE:kex_obj option) = 0) /\
  (s2n_kex_priv (SOME(Kex_pkey Evp_pkey_empty)) = 0) /\
  (s2n_kex_priv (SOME(Kex_pkey(Evp_pkey_params g))) = 0) /\
  (s2n_kex_priv (SOME(Kex_pkey(Evp_pkey_pair g k))) = k) /\
  (s2n_kex_priv (SOME(Kex_pkey(Evp_pkey_public g p))) = 0) /\
  (s2n_kex_priv (SOME(Kex_ctx c)) = 0) /\
  (s2n_kex_priv (SOME(Kex_ec_key n)) = 0) /\
  (s2n_kex_priv (SOME(Kex_buffer n)) = 0)`;;

let s2n_kex_pub = define
 `(s2n_kex_pub (NONE:kex_obj option) = ([]:byte list)) /\
  (s2n_kex_pub (SOME(Kex_pkey Evp_pkey_empty)) = []) /\
  (s2n_kex_pub (SOME(Kex_pkey(Evp_pkey_params g))) = []) /\
  (s2n_kex_pub (SOME(Kex_pkey(Evp_pkey_pair g k))) = []) /\
  (s2n_kex_pub (SOME(Kex_pkey(Evp_pkey_public g p))) = p) /\
  (s2n_kex_pub (SOME(Kex_ctx c)) = []) /\
  (s2n_kex_pub (SOME(Kex_ec_key n)) = []) /\
  (s2n_kex_pub (SOME(Kex_buffer n)) = [])`;;

let s2n_int_kex = new_definition
 `s2n_int_kex (P:tls_prims) (ka:int64) (kl:num)
    (kv:num->int64->kex_obj option) (conn:int64) (ms:(byte list)list)
    (fl:tls_ev list) (ss:byte list) (s:armstate) <=>
    let own = read (memory :> bytes64
                (word_add conn (word
                  (s2n_connection__kex_params__server_ecc_evp_params +
                   s2n_ecc_evp_params__evp_pkey)))) s
    and peer = read (memory :> bytes64
                (word_add conn (word
                  (s2n_connection__kex_params__client_ecc_evp_params +
                   s2n_ecc_evp_params__evp_pkey)))) s
    and grp = read (memory :> bytes16
                (read (memory :> bytes64
                  (word_add conn (word
                    (s2n_connection__kex_params__server_ecc_evp_params +
                     s2n_ecc_evp_params__negotiated_curve)))) s)) s in
    let m = read (memory :> bytes(ka,kl)) s in
    let ko = kv m own and kp = kv m peer in
    let k = s2n_kex_priv ko and pp = s2n_kex_pub kp in
    let shm = tls_dec_typed tls_msg_server_hello tls_get_server_hello
                (s2n_fl_msg fl) in
    (tls_opt_all (\sh. ~tls_sh_is_hrr sh) shm
     ==> ~(own = word 0) /\ ~(peer = word 0) /\
         tls_opt_all
          (\sh. tls_opt_all
                 (\(grp,kx).
                    ko = SOME(Kex_pkey(Evp_pkey_pair (tls_group_nid grp) k)) /\
                    kp = SOME(Kex_pkey(Evp_pkey_public (tls_group_nid grp)
                                                       pp)) /\
                    tls_p_pub P (tls_group_nid grp) k = kx /\
                    ss = tls_p_dh P (tls_group_nid grp) k pp /\
                    tls_opt_all
                     (\ch. tls_opt_all
                            (\ks. EX (\(h,cx).
                                        h = grp /\
                                        pp = tls_p_pt P (tls_group_nid grp)
                                               cx) ks)
                            (tls_ch_shares ch))
                     (tls_ms_ch ms))
                 (tls_sh_ext_decode tls_get_key_share_server sh
                    tls_ext_key_share))
          shm) /\
    (~tls_opt_all (\sh. ~tls_sh_is_hrr sh) shm
     ==> own = word 0 /\
         ((~(ms = []) /\ ~(LAST ms = []) /\
           HD(LAST ms) = tls_msg_client_hello /\ ~tls_sent_sh ms)
          ==> (peer = word 0
               ==> read (memory :> bytes64
                     (word_add conn (word
                       (s2n_connection__kex_params__client_ecc_evp_params +
                        s2n_ecc_evp_params__negotiated_curve)))) s =
                   word 0) /\
              read (memory :> bytes64
                (word_add conn
                  (word(
        s2n_connection__kex_params__server_kem_group_params__ecc_params +
                        s2n_ecc_evp_params__evp_pkey)))) s = word 0 /\
              tls_opt_all
               (\ch. (peer = word 0 <=> ~tls_has_share ch grp) /\
                     (~(peer = word 0)
                      ==> tls_opt_all
                           (\ks. EX (\(h,cx).
                                       h = grp /\
                                       kp = SOME(Kex_pkey(Evp_pkey_public
                                              (tls_group_nid h) pp)) /\
                                       pp = tls_p_pt P (tls_group_nid h) cx)
                                    ks)
                           (tls_ch_shares ch)))
               (tls_ms_ch ms)) /\
         (~(~(ms = []) /\ ~(LAST ms = []) /\
            HD(LAST ms) = tls_msg_client_hello /\ ~tls_sent_sh ms)
          ==> peer = word 0))`;;

(* ------------------------------------------------------------------------- *)
(* What a ClientHello handler finds in the connection. The fields of the     *)
(* connection that the handler tests and does not set before it uses them:   *)
(* before the first ClientHello is processed the flags of the stored hello   *)
(* (byte 3586: callback invoked 1, asynchronous callback blocked 2, parsed   *)
(* 4, SSLv2 hello 5) are clear, the matches of the server name (the eight    *)
(* pointers and the two flags) and the server name itself are empty; once    *)
(* the HelloRetryRequest is sent and before the second ClientHello the       *)
(* parsed flag is clear again; once a hello is processed and before the      *)
(* ServerHello the actual protocol version is not 0; the chosen PSK is NULL; *)
(* the connection of the asynchronous state of early data is NULL; and every *)
(* match of the server name is NULL or a default certificate of the          *)
(* configuration (the pointer k of the exact matches, and 4 + k of the       *)
(* wildcard matches, is the default certificate of the type k MOD 4).        *)
(* Before the first ClientHello is processed the bitmap of the extensions    *)
(* received (3 bytes at the offset 83) is empty and the curves of the key    *)
(* exchange are NULL: the negotiated curve of the server, the four mutually  *)
(* supported curves and the curve of the client (the handler of the hello    *)
(* writes them) and the key object of the client; the curve and the key of   *)
(* the client are NULL again after the HelloRetryRequest (the entry state of *)
(* the key share handler of the first and of the second hello). The server   *)
(* name is a string in every state (it has a 0 byte: the callback of the     *)
(* extension copies the name with its terminator). Once a                    *)
(* hello is processed, slot j of the mutually supported curves is NULL or    *)
(* the curve j of the policy (the callback of the extension sets the slot of *)
(* the index of each curve that the client supports), and the code of that   *)
(* curve is among the groups of the last hello (the callback computes them   *)
(* again for the second hello); and                                          *)
(* the actual protocol version is TLS 1.3 (34); the server protocol version  *)
(* is 34 in every state (set_config gives it from the policy, which has a   *)
(* TLS 1.3 suite); after a hello the flags asynchronous callback blocked     *)
(* (bit 2) and SSLv2 (5) of the stored hello are clear. Before the first     *)
(* hello the 832 bytes of the stored hello that come before its version      *)
(* field (the blobs of the raw message, the cipher suites, the session id    *)
(* and the compression methods, the random, the extensions and their parsed  *)
(* table) are 0: nothing is stored before a hello is processed, and the      *)
(* representation of the stored hello has empty blobs. Before the first      *)
(* hello and after the HelloRetryRequest the flag client_hello_received (the *)
(* byte at 2056) is clear; after the HelloRetryRequest and before the second *)
(* hello the flag parsed (4) is clear again and the bitmap of the extensions *)
(* received is empty. The KEM groups of the connection are NULL in every     *)
(* state (s2n_cfg_ok). The flags that a match of the server name sets (the   *)
(* bytes exact_sni_match_exists and wc_sni_match_exists) are 0 when the      *)
(* server name is empty, and once a hello is processed a name that is not    *)
(* empty comes from the server_name extension of the last hello: its data   *)
(* decode, as the callback of the extension decodes them                     *)
(* (s2n_get_server_name_gcc13_O2), to a host name h that is not empty and    *)
(* has fewer than 256 bytes, and the first byte of the name is the first     *)
(* byte of h (the callback copies h; a name that starts with a 0 byte is the *)
(* empty name: the invariant ties the name to the hello, so that the second  *)
(* hello after a HelloRetryRequest, which has the same extension data,       *)
(* leaves the name and the flags as they are). The byte count of the        *)
(* signature schemes that the client sent (conn + 1412, a byte: 0 before the *)
(* first hello) is at most 128, and the last byte of the server name (conn + *)
(* 2383) is 0 in every state: the name is copied with fewer than 256 bytes   *)
(* into the buffer of 256 bytes, which is zero at creation (the conjunct     *)
(* that the buffer has a 0 byte does not say it after a prefix is            *)
(* overwritten).                                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_sni_ptr = new_definition
 `s2n_sni_ptr (conn:int64) (k:num) (s:armstate) : int64 =
    read (memory :> bytes64
      (word_add conn
        (word(s2n_connection__handshake_params__exact_sni_matches +
              8 * k)))) s`;;

(* D1b-xiv (a238), moved by D1b-xv (a238, a204, a258): the 72 bytes of the   *)
(* three blobs of the server's KEM parameters (conn + 680) and the 72 bytes  *)
(* of those of the client (conn + 784), and the key slots of the curves of   *)
(* the two KEM groups (conn + 760 and conn + 864), are zero (the connection  *)
(* is new or wiped, and the policy has no KEM group) while no ServerHello is *)
(* in the trace: the LAST conjunct of s2n_int_fresh, whose premise           *)
(* ~tls_sent_sh (BUTLAST ms) says that the messages of the trace and the     *)
(* flight, without the last one, have no ServerHello. The last one is the    *)
(* message in flight when there is one: a ServerHello in flight is covered   *)
(* (the secrets update that follows its sender frees these blobs), and the   *)
(* state right after it joined the trace too (the secrets update leaves the  *)
(* blobs zero). Until D1b-xiv the client's blobs were a clause of the first  *)
(* conjunct (premise: no ClientHello yet), so the second hello after a       *)
(* HelloRetryRequest could not rely on them. The callbacks of a hello keep   *)
(* the region (the relation RS2 of the callbacks has the clause that, if the *)
(* policy has no hybrid group, the blobs and the slot are unchanged,         *)
(* S2N_KT_KEMB_ALL, and the key share callback gives it for the slot). The   *)
(* ServerHello handler keeps them in its branch without a hybrid group.      *)

(* D1b-xv (a198, a210): the last conclusion of the conjunct of the entries   *)
(* of the two hellos (no ClientHello yet, or the HelloRetryRequest pending): *)
(* the key object of the curve of the server's KEM group (the slot evp_pkey  *)
(* at conn + 760) is NULL. It was a conjunct of s2n_cfg_ok (every state)     *)
(* until D1b-xiv: the hello handlers keep it and need it at the entry; the   *)
(* ServerHello handler may write it (the hybrid branch of the key share),    *)
(* which the foot of that handler could not keep; after a hello and before   *)
(* the ServerHello the pending clause of s2n_int_kex gives it, and the       *)
(* premise is false from the ServerHello on.                                 *)

let s2n_int_fresh = new_definition
 `s2n_int_fresh (conn:int64) (ms:(byte list)list) (s:armstate) <=>
    let chs = FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms in
    let fl = read (memory :> bytes8
          (word_add conn
            (word s2n_connection__client_hello__callback_invoked))) s in
    let config = read (memory :> bytes64
          (word_add conn (word s2n_connection__config))) s in
    (chs = []
     ==> ~bit 1 fl /\ ~bit 2 fl /\ ~bit 4 fl /\ ~bit 5 fl /\
         read (memory :> bytes
           (word_add conn
             (word s2n_connection__handshake_params__exact_sni_matches),64))
           s = 0 /\
         read (memory :> bytes8
           (word_add conn
             (word s2n_connection__handshake_params__exact_sni_match_exists)))
           s = word 0 /\
         read (memory :> bytes8
           (word_add conn
             (word s2n_connection__handshake_params__wc_sni_match_exists)))
           s = word 0 /\
         read (memory :> bytes8
           (word_add conn (word s2n_connection__server_name))) s = word 0 /\
         read (memory :> bytes
           (word_add conn
             (word s2n_connection__extension_requests_received),3)) s = 0 /\
         ALL (\off. read (memory :> bytes64 (word_add conn (word off))) s =
                    word 0)
             [s2n_connection__kex_params__server_ecc_evp_params;
              s2n_connection__kex_params__mutually_supported_curves;
              s2n_connection__kex_params__mutually_supported_curves + 8;
              s2n_connection__kex_params__mutually_supported_curves + 16;
              s2n_connection__kex_params__mutually_supported_curves + 24;
              s2n_connection__kex_params__client_ecc_evp_params;
              s2n_connection__kex_params__client_ecc_evp_params +
              s2n_ecc_evp_params__evp_pkey] /\
         read (memory :> bytes
           (word_add conn (word s2n_connection__client_hello),832)) s = 0 /\
         read (memory :> bytes8
           (word_add conn
             (word s2n_connection__actual_protocol_version))) s = word 0) /\
    (~(chs = []) ==> ~bit 2 fl /\ ~bit 5 fl) /\
    (tls_has_hrr ms /\ LENGTH chs = 1
     ==> ~bit 4 fl /\
         read (memory :> bytes
           (word_add conn
             (word s2n_connection__extension_requests_received),3)) s = 0 /\
         read (memory :> bytes64
           (word_add conn
             (word s2n_connection__kex_params__client_ecc_evp_params))) s =
         word 0 /\
         read (memory :> bytes64
           (word_add conn
             (word (s2n_connection__kex_params__client_ecc_evp_params +
                    s2n_ecc_evp_params__evp_pkey)))) s = word 0) /\
    ((chs = [] \/ (tls_has_hrr ms /\ LENGTH chs = 1))
     ==> ~bit 0 (read (memory :> bytes8
           (word_add conn
             (word s2n_connection__handshake__client_hello_received))) s) /\
         ~bit s2n_connection__handshake__renegotiation_bit
           (read (memory :> bytes8
             (word_add conn
               (word s2n_connection__handshake__renegotiation))) s) /\
         read (memory :> bytes64
           (word_add conn (word s2n_kem_srv_pkey))) s = word 0) /\
    (~(chs = [])
     ==> (let msc = s2n_connection__kex_params__mutually_supported_curves in
          ALL (\j. let p = read (memory :> bytes64
                             (word_add conn (word(msc + 8 * j)))) s in
                   p = word 0 \/
                   (j < LENGTH (s2n_pol_curve_list conn s) /\
                    p = EL j (s2n_pol_curve_list conn s) /\
                    tls_opt_all
                     (\ch. tls_opt_all
                           (\gs. MEM (read (memory :> bytes16 p) s) gs)
                           (tls_ch_groups ch))
                     (tls_msg_ch (LAST chs))))
              [0;1;2;3])) /\
    (~(chs = [])
     ==> read (memory :> bytes8
           (word_add conn (word s2n_connection__actual_protocol_version))) s =
         word 34) /\
    read (memory :> bytes8
      (word_add conn (word s2n_connection__server_protocol_version))) s =
    word 34 /\
    read (memory :> bytes64
      (word_add conn (word s2n_connection__psk_params__chosen_psk))) s =
    word 0 /\
    MEM (word 0:byte)
        (read (memory :> bytelist
          (word_add conn (word s2n_connection__server_name),
           s2n_connection__server_name_size)) s) /\
    read (memory :> bytes64
      (word_add conn
        (word s2n_connection__handshake__early_data_async_state__conn))) s =
    word 0 /\
    ALL (\k. s2n_sni_ptr conn k s = word 0 \/
             s2n_sni_ptr conn k s =
             read (memory :> bytes64
               (word_add config
                 (word(s2n_config__default_certs_by_type + 8 * (k MOD 4))))) s)
        [0;1;2;3;4;5;6;7] /\
    (read (memory :> bytes8
       (word_add conn (word s2n_connection__server_name))) s = word 0
     ==> read (memory :> bytes8
           (word_add conn
             (word s2n_connection__handshake_params__exact_sni_match_exists)))
           s = word 0 /\
         read (memory :> bytes8
           (word_add conn
             (word s2n_connection__handshake_params__wc_sni_match_exists)))
           s = word 0) /\
    (~(chs = [])
     ==> ~(read (memory :> bytes8
             (word_add conn (word s2n_connection__server_name))) s = word 0)
         ==> tls_opt_all
              (\ch. ?d h r. tls_ch_ext ch (word 0) = SOME d /\
                            s2n_get_server_name_gcc13_O2 d = SOME(h,r) /\
                            ~(h = []) /\ LENGTH h < 256 /\
                            read (memory :> bytes8
                              (word_add conn
                                (word s2n_connection__server_name))) s =
                            HD h)
              (tls_ms_ch ms)) /\
    val(read (memory :> bytes8
      (word_add conn
        (word s2n_connection__handshake_params__peer_sig_scheme_list__len)))
      s) <= 128 /\
    read (memory :> bytes8
      (word_add conn (word(s2n_connection__server_name + 255)))) s =
    word 0 /\
    (~tls_sent_sh (BUTLAST ms)
     ==> read (memory :> bytes
           (word_add conn
             (word (s2n_connection__kex_params__server_kem_group_params +
                    16)),72)) s = 0 /\
         read (memory :> bytes64
           (word_add conn (word s2n_kem_srv_pkey))) s = word 0 /\
         read (memory :> bytes
           (word_add conn
             (word (s2n_connection__kex_params__client_kem_group_params +
                    16)),72)) s = 0 /\
         read (memory :> bytes64
           (word_add conn
             (word (s2n_connection__kex_params__client_kem_group_params +
                    96)))) s = word 0)`;;

(* ------------------------------------------------------------------------- *)
(* The output buffer `out` and the first send. The stuffer has the flags     *)
(* byte 3 (owning, growable, never tainted) in every state. Before the       *)
(* first record is written it has no blob: size, allocated size and the      *)
(* three cursors are 0, nothing has been sent (the ghost bytes sent are      *)
(* empty), the record layer is still on the initial parameters (the pointers *)
(* to the parameters of the server and of the client are those of            *)
(* conn->initial, whose suite is the null suite and whose sequence number    *)
(* of the server is 0): the first record is written with the null cipher.    *)
(* After it the blob is a live block of its allocated size (the size that    *)
(* was asked for), growable, with room for the largest record that the      *)
(* connection writes (MIN (fragment length, 16384) + 22): the buffer is      *)
(* allocated once by the first record and never grows or shrinks during the *)
(* handshake (accept_mfl, dynamic buffers and the other setters are out of   *)
(* the scope: s2n_cfg_ok). The fragment length is not 0. Established by the *)
(* wipe (the blob is empty) and by the allocation of the first record; kept  *)
(* by the handlers, which do not write out.                                  *)
(* ------------------------------------------------------------------------- *)

(* D15 (a207): the last conjunct: the initial parameters have the null      *)
(* suite whatever the buffer out holds (the change_cipher_spec record and    *)
(* the plain ServerHello after a HelloRetryRequest are written with data of  *)
(* out that is not NULL: the implication above, for the empty out, is not    *)
(* enough). It is also the last conjunct of s2n_int_suite (D1b-xii).         *)

let s2n_int_out = new_definition
 `s2n_int_out (pc:num) (conn:int64) (live:H->(int64#num)list) (h:H)
              (g:tls_ghost) (s:armstate) <=>
    let out = word_add conn (word s2n_connection__out) in
    let odata = read (memory :> bytes64 out) s
    and osize = val(read (memory :> bytes32 (word_add out (word 8))) s)
    and oalc = val(read (memory :> bytes32 (word_add out (word 12))) s)
    and orc = val(read (memory :> bytes32 (word_add out (word 24))) s)
    and owc = val(read (memory :> bytes32 (word_add out (word 28))) s)
    and ohwm = val(read (memory :> bytes32 (word_add out (word 32))) s)
    and ofl = read (memory :> bytes8 (word_add out (word 36))) s
    and mfl = val(read (memory :> bytes16
                  (word_add conn
                    (word s2n_connection__max_outgoing_fragment_length))) s)
    and ini = read (memory :> bytes64
                (word_add conn (word s2n_connection__initial))) s in
    ofl = word 3 /\
    ~(mfl = 0) /\
    (odata = word 0
     ==> osize = 0 /\ oalc = 0 /\ orc = 0 /\ owc = 0 /\ ohwm = 0 /\
         tls_g_S g = [] /\
         read (memory :> bytes64
           (word_add conn (word s2n_connection__server))) s = ini /\
         read (memory :> bytes64
           (word_add conn (word s2n_connection__client))) s = ini /\
         read (memory :> bytes64
           (word_add ini (word s2n_crypto_parameters__cipher_suite))) s =
         word(pc + data_s2n_null_cipher_suite) /\
         read (memory :> bytes64
           (word_add ini
             (word s2n_crypto_parameters__server_sequence_number))) s =
         word 0) /\
    (~(odata = word 0)
     ==> oalc = osize /\ MEM (odata,oalc) (live h) /\
         bit 0 (read (memory :> bytes8 (word_add out (word 16))) s) /\
         MIN mfl 16384 + 22 <= osize) /\
    read (memory :> bytes64
      (word_add ini (word s2n_crypto_parameters__cipher_suite))) s =
    word(pc + data_s2n_null_cipher_suite)`;;

(* The suite stored in the secure parameters and its record algorithm are    *)
(* static objects of the data of the image (the null suite of a new          *)
(* connection or one of the TLS 1.3 suites), and the encryption limit of the *)
(* record algorithm (a 64-bit field at the offset 16 of its 24 bytes) is     *)
(* not 0. The curves that the server negotiated and that the client sent    *)
(* are NULL or curves of the policy. The suite is one of the static suite    *)
(* structs of the image (s2n_static_suites_gcc13_O2: the null suite or a     *)
(* suite of the policy): what the events of a completed handshake read       *)
(* through it (its key exchange struct) is then in the tables of the image   *)
(* (the last conjunct).                                                      *)

(* D1b-xii (a228): the last conjunct: the initial crypto parameters (the     *)
(* pointer conn->initial) have the null suite of the image.                  *)

let s2n_int_suite = new_definition
 `s2n_int_suite (pc:num) (conn:int64) (s:armstate) <=>
    let su = read (memory :> bytes64
                (word_add (read (memory :> bytes64
                            (word_add conn (word s2n_connection__secure))) s)
                          (word s2n_crypto_parameters__cipher_suite))) s in
    let ra = read (memory :> bytes64
                (word_add su (word s2n_cipher_suite__record_alg))) s in
    contained (su,s2n_cipher_suite_size)
              (word(pc + libs2n_data),libs2n_data_size) /\
    contained (ra,s2n_record_algorithm_size)
              (word(pc + libs2n_data),libs2n_data_size) /\
    ~(read (memory :> bytes64
        (word_add ra (word s2n_record_algorithm__encryption_limit))) s =
      word 0) /\
    ALL (\off. let p = read (memory :> bytes64
                         (word_add conn (word off))) s in
                p = word 0 \/ MEM p (s2n_pol_curve_list conn s))
        [s2n_connection__kex_params__server_ecc_evp_params;
         s2n_connection__kex_params__client_ecc_evp_params] /\
    EX (\t. su = word(pc + FST t)) s2n_static_suites_gcc13_O2 /\
    read (memory :> bytes64
      (word_add (read (memory :> bytes64
                  (word_add conn (word s2n_connection__initial))) s)
                (word s2n_crypto_parameters__cipher_suite))) s =
    word(pc + data_s2n_null_cipher_suite)`;;

(* The signature scheme stored for the certificate (conn + 1416): the null  *)
(* scheme of a new connection until a ClientHello is processed, and then one *)
(* of the static scheme structs of the image (s2n_static_tables.ml), not the *)
(* null one, with a hash algorithm that is not 0 (EdDSA is not among them)   *)
(* and a signature algorithm that is not 226 (ML-DSA: the configuration has  *)
(* no certificate of that type).                                             *)

let s2n_int_scheme = new_definition
 `s2n_int_scheme (pc:num) (conn:int64) (ms:(byte list)list)
                 (s:armstate) <=>
    let sch = read (memory :> bytes64
                (word_add conn
                  (word
                   s2n_connection__handshake_params__server_cert_sig_scheme)))
                s in
    (FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = []
     ==> sch = word(pc + data_s2n_null_sig_scheme)) /\
    (~(FILTER (\m. ~(m = []) /\ HD m = tls_msg_client_hello) ms = [])
     ==> EX (\(a,iana,hash,sigalg,minv,maxv,nid).
               sch = word(pc + a) /\ ~(a = data_s2n_null_sig_scheme) /\
               ~(hash = 0) /\ ~(sigalg = 226))
            s2n_static_schemes_gcc13_O2)`;;

(* The domain-name map of the configuration (the table that the ClientHello *)
(* chain looks the server name up in, filled by the certificate setters of  *)
(* the application with s2n_map_add and completed before the connection is  *)
(* used) is a hash table in the representation that the lookup of the image *)
(* is stated for (s2n_map_regs_gcc13_O2): the map is not NULL, its capacity  *)
(* is from 1 to 2^32 - 1, the entries are probed linearly from the slot of   *)
(* the SHA-256 digest of the key (the hash H of the primitives P: the keys  *)
(* are distinct and each is stored at or after its slot, with no free entry *)
(* between), and the pieces of the map (the struct, the table, the bytes of *)
(* each key and the block of each value) have the contents that the table    *)
(* facts of the representation read. The value of an entry is a block of 32  *)
(* bytes (the four pointers to the default certificates). The witnesses are  *)
(* functions of the memory (the table, the keys and the pointers of the      *)
(* entries). The pieces are in the foreign footprint of s2n_int_heap         *)
(* (s2n_fp_cfg_ok), so that a handler that writes only the blocks of the    *)
(* connection and the stack keeps this part. Established by the application *)
(* (the map is built by the library: s2n_map_new, s2n_map_add, which keeps   *)
(* the invariant of probing, and the embiggening of the table re-inserts     *)
(* every entry); no code of the handshake writes it.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_int_map = new_definition
 `s2n_int_map (P:tls_prims) (conn:int64) (s:armstate) <=>
    let config = read (memory :> bytes64
                  (word_add conn (word s2n_connection__config))) s in
    let map = read (memory :> bytes64
                (word_add config (word s2n_config__domain_name_to_cert_map)))
                s in
    ~(map = word 0) /\
    ?cap tbl keys kp mfound mdata mval mvr.
       s2n_map_regs_gcc13_O2 (tls_p_H P) map cap tbl keys kp mfound mdata
         mval mvr /\
       s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\
       (!k. mfound k ==> LENGTH (mval k) = 32)`;;

(* ------------------------------------------------------------------------- *)
(* THE INTERNAL PART. s2n_srv_int_core is what holds between calls and at a  *)
(* receive handler; s2n_srv_int2 adds the state of handshake.io between      *)
(* calls (the incomplete tail of the data read, the message in flight, or    *)
(* the byte of the change_cipher_spec record in flight) and the position of  *)
(* an event in flight in the tables (s2n_srv_fl_pos).                        *)
(* ------------------------------------------------------------------------- *)

let s2n_srv_int_core = new_definition
 `s2n_srv_int_core (pc:num) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate) <=>
    s2n_srv_out conn (tls_g_out P g) s /\
    s2n_rel_rec P conn (tls_g_tr g) (tls_g_ri g) (tls_g_ro g) (tls_g_ss g)
      s /\
    s2n_int_bufs conn live h s /\
    s2n_int_sid conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_ch conn live h (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_misc conn g s /\
    s2n_int_hashes pc mds mdr ka kl P conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_fl g) s /\
    s2n_int_secrets P conn (tls_g_ss g) (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_choice cfg conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_aead P ka kl aeadv blkv cipv conn (tls_ev_msgs (tls_g_tr g))
      (tls_g_ss g) s /\
    s2n_int_kex P ka kl kv conn
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) (tls_g_fl g)
      (tls_g_ss g) s /\
    s2n_int_hio conn live h (tls_ev_msgs (tls_g_tr g)) s /\
    s2n_int_heap pc cfg conn live h
      (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_fresh conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g))) s /\
    s2n_int_suite pc conn s /\
    s2n_int_scheme pc conn (tls_ev_msgs (APPEND (tls_g_tr g) (tls_g_fl g)))
      s /\
    s2n_int_out pc conn live h g s /\
    s2n_int_map P conn s`;;

let s2n_srv_int2 = new_definition
 `s2n_srv_int2 (pc:num) (ka:int64) (kl:num) (mds:num->int64)
    (mdr:num->int64->num->byte list->bool)
    (blkv:num->int64->num option)
    (aeadv:num->int64->(num#byte list)option) (cipv:num->int64->C option)
    (kv:num->int64->kex_obj option) (P:tls_prims) (cfg:tls_cfg)
    (conn:int64) (live:H->(int64#num)list) (h:H) (g:tls_ghost)
    (s:armstate) <=>
    s2n_srv_io_state conn (tls_g_fl g) (tls_g_hb g) s /\
    (tls_g_fl g = [EvCcs F] ==> s2n_srv_io_ccs conn s) /\
    s2n_srv_fl_pos conn (tls_g_tr g) (tls_g_fl g) s /\
    s2n_srv_int_core pc ka kl mds mdr blkv aeadv cipv kv P cfg conn live h g
      s /\
    s2n_srv_io_ro conn g s`;;
