(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The syntax of TLS 1.3 messages (RFC 8446). The specification of each kind *)
(* of message is a function giving its bytes from its contents, together     *)
(* with the conditions on the contents (such as the bounds on the lengths of *)
(* vectors) for it to be well-formed. Decoders of messages, which an         *)
(* implementation's parser can be compared with, are defined separately and  *)
(* proved to be the inverses of the encodings of well-formed contents. The   *)
(* contents are as in the RFC's structures (and RFC 6066's for the           *)
(* server_name extension), and the conditions are those of the syntax only,  *)
(* not the requirements on the values (such as a legacy_version of 0x0303).  *)
(* Known-answer tests are in common/tls13_kats.ml.                           *)
(* ========================================================================= *)

needs "common/words2.ml";;
needs "common/misc.ml";;

(* ------------------------------------------------------------------------- *)
(* Numbers (RFC 8446, 3.3): tls_uint k n is the k bytes of n (modulo         *)
(* 256 EXP k) in network byte order, the most significant first, and        *)
(* tls_num l is the number whose bytes are l in this order.                  *)
(* ------------------------------------------------------------------------- *)

let tls_uint = new_definition
 `tls_uint k n:byte list = REVERSE(bytelist_of_num k n)`;;

let tls_num = new_definition
 `tls_num (l:byte list) = num_of_bytelist(REVERSE l)`;;

let tls_u16 = new_definition
 `tls_u16 (w:int16) = tls_uint 2 (val w)`;;

let tls_u32 = new_definition
 `tls_u32 (w:int32) = tls_uint 4 (val w)`;;

let LENGTH_TLS_UINT = prove
 (`!k n. LENGTH(tls_uint k n) = k`,
  REWRITE_TAC[tls_uint; LENGTH_REVERSE; LENGTH_BYTELIST_OF_NUM]);;

let LENGTH_TLS_U16 = prove
 (`!w. LENGTH(tls_u16 w) = 2`,
  REWRITE_TAC[tls_u16; LENGTH_TLS_UINT]);;

let LENGTH_TLS_U32 = prove
 (`!w. LENGTH(tls_u32 w) = 4`,
  REWRITE_TAC[tls_u32; LENGTH_TLS_UINT]);;

let TLS_NUM_TLS_UINT = prove
 (`!k n. tls_num(tls_uint k n) = n MOD 256 EXP k`,
  REWRITE_TAC[tls_num; tls_uint; REVERSE_REVERSE; NUM_OF_BYTELIST_OF_NUM]);;

let TLS_UINT_TLS_NUM = prove
 (`!l. tls_uint (LENGTH l) (tls_num l) = l`,
  GEN_TAC THEN REWRITE_TAC[tls_num; tls_uint] THEN
  ONCE_REWRITE_TAC[GSYM LENGTH_REVERSE] THEN
  REWRITE_TAC[BYTELIST_OF_NUM_OF_BYTELIST; REVERSE_REVERSE]);;

let TLS_NUM_BOUND = prove
 (`!l. tls_num l < 256 EXP LENGTH l`,
  MESON_TAC[tls_num; NUM_OF_BYTELIST_BOUND; LENGTH_REVERSE]);;

let TLS_UINT_EQ = prove
 (`!k m n. m < 256 EXP k /\ n < 256 EXP k
           ==> (tls_uint k m = tls_uint k n <=> m = n)`,
  MESON_TAC[TLS_NUM_TLS_UINT; MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* Variable-length vectors (RFC 8446, 3.4): tls_vector k l is the bytes l    *)
(* after their number in k bytes. Each vector in the RFC has a floor lo and *)
(* a ceiling hi on its length in bytes, with hi < 256 EXP k. A vector of     *)
(* values with the encoding e contains tls_list e xs, the concatenation of   *)
(* their encodings.                                                          *)
(* ------------------------------------------------------------------------- *)

let tls_vector = new_definition
 `tls_vector k (l:byte list) = APPEND (tls_uint k (LENGTH l)) l`;;

let tls_bounded = new_definition
 `tls_bounded lo hi (l:byte list) <=> lo <= LENGTH l /\ LENGTH l <= hi`;;

let tls_list = new_definition
 `tls_list (e:A->byte list) xs = ITLIST APPEND (MAP e xs) []`;;

let LENGTH_TLS_VECTOR = prove
 (`!k l. LENGTH(tls_vector k l) = k + LENGTH l`,
  REWRITE_TAC[tls_vector; LENGTH_APPEND; LENGTH_TLS_UINT]);;

let TLS_LIST_CLAUSES = prove
 (`(!e. tls_list (e:A->byte list) [] = []) /\
   (!e x xs. tls_list (e:A->byte list) (CONS x xs) =
             APPEND (e x) (tls_list e xs))`,
  REWRITE_TAC[tls_list; MAP; ITLIST]);;

(* ------------------------------------------------------------------------- *)
(* Optional parts of messages, absent (NONE) or present (SOME x), with the   *)
(* encoding f and the condition w for x.                                     *)
(* ------------------------------------------------------------------------- *)

let tls_option = define
 `tls_option (f:A->byte list) NONE = [] /\
  tls_option f (SOME x) = f x`;;

let tls_option_wf = define
 `tls_option_wf (w:A->bool) NONE = T /\
  tls_option_wf w (SOME x) = w x`;;

(* ------------------------------------------------------------------------- *)
(* The types of handshake messages (RFC 8446, 4) and of extensions (4.2).    *)
(* ------------------------------------------------------------------------- *)

let tls_msg_client_hello = new_definition
 `tls_msg_client_hello:byte = word 1`;;
let tls_msg_server_hello = new_definition
 `tls_msg_server_hello:byte = word 2`;;
let tls_msg_new_session_ticket = new_definition
 `tls_msg_new_session_ticket:byte = word 4`;;
let tls_msg_end_of_early_data = new_definition
 `tls_msg_end_of_early_data:byte = word 5`;;
let tls_msg_encrypted_extensions = new_definition
 `tls_msg_encrypted_extensions:byte = word 8`;;
let tls_msg_certificate = new_definition
 `tls_msg_certificate:byte = word 11`;;
let tls_msg_certificate_request = new_definition
 `tls_msg_certificate_request:byte = word 13`;;
let tls_msg_certificate_verify = new_definition
 `tls_msg_certificate_verify:byte = word 15`;;
let tls_msg_finished = new_definition
 `tls_msg_finished:byte = word 20`;;
let tls_msg_key_update = new_definition
 `tls_msg_key_update:byte = word 24`;;
let tls_msg_message_hash = new_definition
 `tls_msg_message_hash:byte = word 254`;;

let tls_ext_server_name = new_definition
 `tls_ext_server_name:int16 = word 0`;;
let tls_ext_max_fragment_length = new_definition
 `tls_ext_max_fragment_length:int16 = word 1`;;
let tls_ext_status_request = new_definition
 `tls_ext_status_request:int16 = word 5`;;
let tls_ext_supported_groups = new_definition
 `tls_ext_supported_groups:int16 = word 10`;;
let tls_ext_signature_algorithms = new_definition
 `tls_ext_signature_algorithms:int16 = word 13`;;
let tls_ext_use_srtp = new_definition
 `tls_ext_use_srtp:int16 = word 14`;;
let tls_ext_heartbeat = new_definition
 `tls_ext_heartbeat:int16 = word 15`;;
let tls_ext_application_layer_protocol_negotiation = new_definition
 `tls_ext_application_layer_protocol_negotiation:int16 = word 16`;;
let tls_ext_signed_certificate_timestamp = new_definition
 `tls_ext_signed_certificate_timestamp:int16 = word 18`;;
let tls_ext_client_certificate_type = new_definition
 `tls_ext_client_certificate_type:int16 = word 19`;;
let tls_ext_server_certificate_type = new_definition
 `tls_ext_server_certificate_type:int16 = word 20`;;
let tls_ext_padding = new_definition
 `tls_ext_padding:int16 = word 21`;;
let tls_ext_pre_shared_key = new_definition
 `tls_ext_pre_shared_key:int16 = word 41`;;
let tls_ext_early_data = new_definition
 `tls_ext_early_data:int16 = word 42`;;
let tls_ext_supported_versions = new_definition
 `tls_ext_supported_versions:int16 = word 43`;;
let tls_ext_cookie = new_definition
 `tls_ext_cookie:int16 = word 44`;;
let tls_ext_psk_key_exchange_modes = new_definition
 `tls_ext_psk_key_exchange_modes:int16 = word 45`;;
let tls_ext_certificate_authorities = new_definition
 `tls_ext_certificate_authorities:int16 = word 47`;;
let tls_ext_oid_filters = new_definition
 `tls_ext_oid_filters:int16 = word 48`;;
let tls_ext_post_handshake_auth = new_definition
 `tls_ext_post_handshake_auth:int16 = word 49`;;
let tls_ext_signature_algorithms_cert = new_definition
 `tls_ext_signature_algorithms_cert:int16 = word 50`;;
let tls_ext_key_share = new_definition
 `tls_ext_key_share:int16 = word 51`;;

(* ------------------------------------------------------------------------- *)
(* Handshake messages (RFC 8446, 4): the type of the message in one byte,   *)
(* then the body as a vector with a length of three bytes.                   *)
(* ------------------------------------------------------------------------- *)

let tls_handshake = define
 `tls_handshake (t:byte,body:byte list) = CONS t (tls_vector 3 body)`;;

let tls_handshake_wf = define
 `tls_handshake_wf (t:byte,body:byte list) <=>
    tls_bounded 0 (2 EXP 24 - 1) body`;;

(* ------------------------------------------------------------------------- *)
(* Extensions (RFC 8446, 4.2): an extension is the pair of its type and its  *)
(* data, and the extensions of a message are a vector of them, whose floor   *)
(* lo and ceiling hi depend on the message. (The abbreviation tls_exts is   *)
(* for the arguments of define_type, which allow one type operator only.)   *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("tls_ext",`:int16#byte list`);;

new_type_abbrev("tls_exts",`:(int16#byte list)list`);;

let tls_extension = define
 `tls_extension (t:int16,d:byte list) = APPEND (tls_u16 t) (tls_vector 2 d)`;;

let tls_extension_wf = define
 `tls_extension_wf (t:int16,d:byte list) <=> tls_bounded 0 (2 EXP 16 - 1) d`;;

let tls_extensions = new_definition
 `tls_extensions (es:tls_exts) = tls_vector 2 (tls_list tls_extension es)`;;

let tls_extensions_wf = new_definition
 `tls_extensions_wf lo hi (es:tls_exts) <=>
    ALL tls_extension_wf es /\ tls_bounded lo hi (tls_list tls_extension es)`;;

(* ------------------------------------------------------------------------- *)
(* ClientHello (RFC 8446, 4.1.2), with the legacy_version, the random, the   *)
(* legacy_session_id, the cipher_suites, the legacy_compression_methods and  *)
(* the extensions, which are absent (NONE) in the ClientHellos of versions   *)
(* of TLS from before extensions, where nothing follows the compression      *)
(* methods.                                                                  *)
(* ------------------------------------------------------------------------- *)

let tls_client_hello_INDUCT,tls_client_hello_RECURSION = define_type
 "tls_client_hello =
    ClientHello int16 (byte list) (byte list) (int16 list) (byte list)
                (tls_exts option)";;

let tls_client_hello = define
 `tls_client_hello (ClientHello v r s c m e) =
    ITLIST APPEND
     [tls_u16 v; r; tls_vector 1 s; tls_vector 2 (tls_list tls_u16 c);
      tls_vector 1 m; tls_option tls_extensions e] []`;;

let tls_client_hello_wf = define
 `tls_client_hello_wf (ClientHello v r s c m e) <=>
    LENGTH r = 32 /\
    tls_bounded 0 32 s /\
    tls_bounded 2 (2 EXP 16 - 2) (tls_list tls_u16 c) /\
    tls_bounded 1 (2 EXP 8 - 1) m /\
    tls_option_wf (tls_extensions_wf 8 (2 EXP 16 - 1)) e`;;

(* ------------------------------------------------------------------------- *)
(* ServerHello (RFC 8446, 4.1.3), with the legacy_version, the random, the   *)
(* legacy_session_id_echo, the cipher_suite, the legacy_compression_method  *)
(* and the extensions, absent (NONE) as for the ClientHello. A               *)
(* HelloRetryRequest is a ServerHello with a special random.                 *)
(* ------------------------------------------------------------------------- *)

let tls_server_hello_INDUCT,tls_server_hello_RECURSION = define_type
 "tls_server_hello =
    ServerHello int16 (byte list) (byte list) int16 byte (tls_exts option)";;

let tls_server_hello = define
 `tls_server_hello (ServerHello v r s c m e) =
    ITLIST APPEND
     [tls_u16 v; r; tls_vector 1 s; tls_u16 c; [m];
      tls_option tls_extensions e] []`;;

let tls_server_hello_wf = define
 `tls_server_hello_wf (ServerHello v r s c m e) <=>
    LENGTH r = 32 /\
    tls_bounded 0 32 s /\
    tls_option_wf (tls_extensions_wf 6 (2 EXP 16 - 1)) e`;;

let tls_hello_retry_request_random = new_definition
 `tls_hello_retry_request_random:byte list =
   [word 0xcf; word 0x21; word 0xad; word 0x74; word 0xe5; word 0x9a;
    word 0x61; word 0x11; word 0xbe; word 0x1d; word 0x8c; word 0x02;
    word 0x1e; word 0x65; word 0xb8; word 0x91; word 0xc2; word 0xa2;
    word 0x11; word 0x16; word 0x7a; word 0xbb; word 0x8c; word 0x5e;
    word 0x07; word 0x9e; word 0x09; word 0xe2; word 0xc8; word 0xa8;
    word 0x33; word 0x9c]`;;

(* ------------------------------------------------------------------------- *)
(* EncryptedExtensions (RFC 8446, 4.3.1): the extensions.                   *)
(* CertificateRequest (4.3.2): the certificate_request_context and the       *)
(* extensions.                                                               *)
(* ------------------------------------------------------------------------- *)

let tls_encrypted_extensions = new_definition
 `tls_encrypted_extensions (es:tls_exts) = tls_extensions es`;;

let tls_encrypted_extensions_wf = new_definition
 `tls_encrypted_extensions_wf (es:tls_exts) <=>
    tls_extensions_wf 0 (2 EXP 16 - 1) es`;;

let tls_certificate_request = define
 `tls_certificate_request (c:byte list,es:tls_exts) =
    APPEND (tls_vector 1 c) (tls_extensions es)`;;

let tls_certificate_request_wf = define
 `tls_certificate_request_wf (c:byte list,es:tls_exts) <=>
    tls_bounded 0 (2 EXP 8 - 1) c /\ tls_extensions_wf 2 (2 EXP 16 - 1) es`;;

(* ------------------------------------------------------------------------- *)
(* Certificate (RFC 8446, 4.4.2): the certificate_request_context and the    *)
(* certificate_list, whose entries are the data of a certificate (or a raw   *)
(* public key) and its extensions.                                           *)
(* ------------------------------------------------------------------------- *)

let tls_certificate_entry = define
 `tls_certificate_entry (d:byte list,es:tls_exts) =
    APPEND (tls_vector 3 d) (tls_extensions es)`;;

let tls_certificate_entry_wf = define
 `tls_certificate_entry_wf (d:byte list,es:tls_exts) <=>
    tls_bounded 1 (2 EXP 24 - 1) d /\ tls_extensions_wf 0 (2 EXP 16 - 1) es`;;

let tls_certificate = define
 `tls_certificate (c:byte list,cs:(byte list#tls_exts)list) =
    APPEND (tls_vector 1 c)
           (tls_vector 3 (tls_list tls_certificate_entry cs))`;;

let tls_certificate_wf = define
 `tls_certificate_wf (c:byte list,cs:(byte list#tls_exts)list) <=>
    tls_bounded 0 (2 EXP 8 - 1) c /\
    ALL tls_certificate_entry_wf cs /\
    tls_bounded 0 (2 EXP 24 - 1) (tls_list tls_certificate_entry cs)`;;

(* ------------------------------------------------------------------------- *)
(* CertificateVerify (RFC 8446, 4.4.3): the signature algorithm and the      *)
(* signature. Finished (4.4.4): the verify_data, whose length hlen is that  *)
(* of the output of the hash function of the cipher suite.                   *)
(* ------------------------------------------------------------------------- *)

let tls_certificate_verify = define
 `tls_certificate_verify (a:int16,s:byte list) =
    APPEND (tls_u16 a) (tls_vector 2 s)`;;

let tls_certificate_verify_wf = define
 `tls_certificate_verify_wf (a:int16,s:byte list) <=>
    tls_bounded 0 (2 EXP 16 - 1) s`;;

let tls_finished = new_definition
 `tls_finished (d:byte list) = d`;;

let tls_finished_wf = new_definition
 `tls_finished_wf hlen (d:byte list) <=> LENGTH d = hlen`;;

(* ------------------------------------------------------------------------- *)
(* NewSessionTicket (RFC 8446, 4.6.1): the ticket_lifetime, the              *)
(* ticket_age_add, the ticket_nonce, the ticket and the extensions.          *)
(* EndOfEarlyData (4.5) has an empty body, and KeyUpdate (4.6.3) one byte.   *)
(* ------------------------------------------------------------------------- *)

let tls_new_session_ticket_INDUCT,tls_new_session_ticket_RECURSION =
 define_type
 "tls_new_session_ticket =
    NewSessionTicket int32 int32 (byte list) (byte list) tls_exts";;

let tls_new_session_ticket = define
 `tls_new_session_ticket (NewSessionTicket l a n t es) =
    ITLIST APPEND
     [tls_u32 l; tls_u32 a; tls_vector 1 n; tls_vector 2 t;
      tls_extensions es] []`;;

let tls_new_session_ticket_wf = define
 `tls_new_session_ticket_wf (NewSessionTicket l a n t es) <=>
    tls_bounded 0 255 n /\
    tls_bounded 1 (2 EXP 16 - 1) t /\
    tls_extensions_wf 0 (2 EXP 16 - 2) es`;;

let tls_end_of_early_data = new_definition
 `tls_end_of_early_data:byte list = []`;;

let tls_key_update = new_definition
 `tls_key_update (u:byte) = [u]`;;

(* ------------------------------------------------------------------------- *)
(* The data of extensions (RFC 8446, 4.2.1 to 4.2.11). supported_versions:   *)
(* a vector of versions in a ClientHello, the selected version in a          *)
(* ServerHello. cookie: a vector. signature_algorithms(_cert) and            *)
(* supported_groups: vectors of 16-bit codes. key_share: in a ClientHello,   *)
(* a vector of entries (a group and a key_exchange); in a HelloRetryRequest  *)
(* the selected group; in a ServerHello one entry. psk_key_exchange_modes:   *)
(* a vector of bytes. early_data: empty, except for the max_early_data_size  *)
(* in a NewSessionTicket. pre_shared_key: in a ClientHello the identities    *)
(* (each an identity and an obfuscated_ticket_age) and the binders; in a     *)
(* ServerHello the selected_identity.                                        *)
(* ------------------------------------------------------------------------- *)

let tls_supported_versions_client = new_definition
 `tls_supported_versions_client (vs:int16 list) =
    tls_vector 1 (tls_list tls_u16 vs)`;;

let tls_supported_versions_client_wf = new_definition
 `tls_supported_versions_client_wf (vs:int16 list) <=>
    tls_bounded 2 254 (tls_list tls_u16 vs)`;;

let tls_supported_versions_server = new_definition
 `tls_supported_versions_server (v:int16) = tls_u16 v`;;

let tls_cookie = new_definition
 `tls_cookie (c:byte list) = tls_vector 2 c`;;

let tls_cookie_wf = new_definition
 `tls_cookie_wf (c:byte list) <=> tls_bounded 1 (2 EXP 16 - 1) c`;;

let tls_signature_scheme_list = new_definition
 `tls_signature_scheme_list (ss:int16 list) =
    tls_vector 2 (tls_list tls_u16 ss)`;;

let tls_signature_scheme_list_wf = new_definition
 `tls_signature_scheme_list_wf (ss:int16 list) <=>
    tls_bounded 2 (2 EXP 16 - 2) (tls_list tls_u16 ss)`;;

let tls_named_group_list = new_definition
 `tls_named_group_list (gs:int16 list) = tls_vector 2 (tls_list tls_u16 gs)`;;

let tls_named_group_list_wf = new_definition
 `tls_named_group_list_wf (gs:int16 list) <=>
    tls_bounded 2 (2 EXP 16 - 1) (tls_list tls_u16 gs)`;;

let tls_key_share_entry = define
 `tls_key_share_entry (g:int16,k:byte list) =
    APPEND (tls_u16 g) (tls_vector 2 k)`;;

let tls_key_share_entry_wf = define
 `tls_key_share_entry_wf (g:int16,k:byte list) <=>
    tls_bounded 1 (2 EXP 16 - 1) k`;;

let tls_key_share_client = new_definition
 `tls_key_share_client (ks:(int16#byte list)list) =
    tls_vector 2 (tls_list tls_key_share_entry ks)`;;

let tls_key_share_client_wf = new_definition
 `tls_key_share_client_wf (ks:(int16#byte list)list) <=>
    ALL tls_key_share_entry_wf ks /\
    tls_bounded 0 (2 EXP 16 - 1) (tls_list tls_key_share_entry ks)`;;

let tls_key_share_hello_retry_request = new_definition
 `tls_key_share_hello_retry_request (g:int16) = tls_u16 g`;;

let tls_key_share_server = new_definition
 `tls_key_share_server (k:int16#byte list) = tls_key_share_entry k`;;

let tls_key_share_server_wf = new_definition
 `tls_key_share_server_wf (k:int16#byte list) <=> tls_key_share_entry_wf k`;;

let tls_psk_key_exchange_modes = new_definition
 `tls_psk_key_exchange_modes (ms:byte list) = tls_vector 1 ms`;;

let tls_psk_key_exchange_modes_wf = new_definition
 `tls_psk_key_exchange_modes_wf (ms:byte list) <=>
    tls_bounded 1 (2 EXP 8 - 1) ms`;;

let tls_early_data_indication = new_definition
 `tls_early_data_indication (n:int32) = tls_u32 n`;;

let tls_psk_identity = define
 `tls_psk_identity (i:byte list,a:int32) =
    APPEND (tls_vector 2 i) (tls_u32 a)`;;

let tls_psk_identity_wf = define
 `tls_psk_identity_wf (i:byte list,a:int32) <=>
    tls_bounded 1 (2 EXP 16 - 1) i`;;

let tls_offered_psks = define
 `tls_offered_psks (is:(byte list#int32)list,bs:(byte list)list) =
    APPEND (tls_vector 2 (tls_list tls_psk_identity is))
           (tls_vector 2 (tls_list (tls_vector 1) bs))`;;

let tls_offered_psks_wf = define
 `tls_offered_psks_wf (is:(byte list#int32)list,bs:(byte list)list) <=>
    ALL tls_psk_identity_wf is /\
    tls_bounded 7 (2 EXP 16 - 1) (tls_list tls_psk_identity is) /\
    ALL (tls_bounded 32 255) bs /\
    tls_bounded 33 (2 EXP 16 - 1) (tls_list (tls_vector 1) bs)`;;

let tls_pre_shared_key_server = new_definition
 `tls_pre_shared_key_server (i:int16) = tls_u16 i`;;

(* ------------------------------------------------------------------------- *)
(* The data of the server_name extension of a ClientHello (RFC 6066, 3): a   *)
(* vector of names, each its type (0 for host_name, the only one defined)    *)
(* and, for a host name, a vector of its bytes. Names of other types, whose  *)
(* syntax is not defined, are not covered.                                   *)
(* ------------------------------------------------------------------------- *)

let tls_host_name = new_definition
 `tls_host_name (h:byte list) = CONS (word 0) (tls_vector 2 h)`;;

let tls_host_name_wf = new_definition
 `tls_host_name_wf (h:byte list) <=> tls_bounded 1 (2 EXP 16 - 1) h`;;

let tls_server_name_list = new_definition
 `tls_server_name_list (hs:(byte list)list) =
    tls_vector 2 (tls_list tls_host_name hs)`;;

let tls_server_name_list_wf = new_definition
 `tls_server_name_list_wf (hs:(byte list)list) <=>
    ALL tls_host_name_wf hs /\
    tls_bounded 1 (2 EXP 16 - 1) (tls_list tls_host_name hs)`;;

(* ------------------------------------------------------------------------- *)
(* Records (RFC 8446, 5.1 and 5.2): the content type, the                    *)
(* legacy_record_version and the fragment (for a protected record, the       *)
(* encrypted_record), as a vector with a 2-byte length of at most 2^14 bytes *)
(* for a TLSPlaintext and 2^14 + 256 for a TLSCiphertext. The plaintext of a *)
(* protected record (TLSInnerPlaintext) is its content, then its content     *)
(* type, which is not 0, then zeros of padding, with at most 2^14 + 1 bytes  *)
(* in all.                                                                   *)
(* ------------------------------------------------------------------------- *)

let tls_content_invalid = new_definition
 `tls_content_invalid:byte = word 0`;;
let tls_content_change_cipher_spec = new_definition
 `tls_content_change_cipher_spec:byte = word 20`;;
let tls_content_alert = new_definition
 `tls_content_alert:byte = word 21`;;
let tls_content_handshake = new_definition
 `tls_content_handshake:byte = word 22`;;
let tls_content_application_data = new_definition
 `tls_content_application_data:byte = word 23`;;

let tls_record = define
 `tls_record (t:byte,v:int16,f:byte list) =
    CONS t (APPEND (tls_u16 v) (tls_vector 2 f))`;;

let tls_plaintext_wf = define
 `tls_plaintext_wf (t:byte,v:int16,f:byte list) <=>
    tls_bounded 0 (2 EXP 14) f`;;

let tls_ciphertext_wf = define
 `tls_ciphertext_wf (t:byte,v:int16,f:byte list) <=>
    tls_bounded 0 (2 EXP 14 + 256) f`;;

let tls_inner_plaintext = define
 `tls_inner_plaintext (c:byte list,t:byte,n:num) =
    APPEND c (CONS t (REPLICATE n (word 0)))`;;

let tls_inner_plaintext_wf = define
 `tls_inner_plaintext_wf (c:byte list,t:byte,n:num) <=>
    ~(t = word 0) /\ LENGTH c + 1 + n <= 2 EXP 14 + 1`;;

(* ------------------------------------------------------------------------- *)
(* Alerts (RFC 8446, 6): the level and the description, one byte each.       *)
(* ------------------------------------------------------------------------- *)

let tls_alert = define
 `tls_alert (lv:byte,d:byte) = [lv; d]`;;

let tls_alert_warning = new_definition
 `tls_alert_warning:byte = word 1`;;
let tls_alert_fatal = new_definition
 `tls_alert_fatal:byte = word 2`;;

let tls_alert_close_notify = new_definition
 `tls_alert_close_notify:byte = word 0`;;
let tls_alert_unexpected_message = new_definition
 `tls_alert_unexpected_message:byte = word 10`;;
let tls_alert_bad_record_mac = new_definition
 `tls_alert_bad_record_mac:byte = word 20`;;
let tls_alert_record_overflow = new_definition
 `tls_alert_record_overflow:byte = word 22`;;
let tls_alert_handshake_failure = new_definition
 `tls_alert_handshake_failure:byte = word 40`;;
let tls_alert_bad_certificate = new_definition
 `tls_alert_bad_certificate:byte = word 42`;;
let tls_alert_unsupported_certificate = new_definition
 `tls_alert_unsupported_certificate:byte = word 43`;;
let tls_alert_certificate_revoked = new_definition
 `tls_alert_certificate_revoked:byte = word 44`;;
let tls_alert_certificate_expired = new_definition
 `tls_alert_certificate_expired:byte = word 45`;;
let tls_alert_certificate_unknown = new_definition
 `tls_alert_certificate_unknown:byte = word 46`;;
let tls_alert_illegal_parameter = new_definition
 `tls_alert_illegal_parameter:byte = word 47`;;
let tls_alert_unknown_ca = new_definition
 `tls_alert_unknown_ca:byte = word 48`;;
let tls_alert_access_denied = new_definition
 `tls_alert_access_denied:byte = word 49`;;
let tls_alert_decode_error = new_definition
 `tls_alert_decode_error:byte = word 50`;;
let tls_alert_decrypt_error = new_definition
 `tls_alert_decrypt_error:byte = word 51`;;
let tls_alert_protocol_version = new_definition
 `tls_alert_protocol_version:byte = word 70`;;
let tls_alert_insufficient_security = new_definition
 `tls_alert_insufficient_security:byte = word 71`;;
let tls_alert_internal_error = new_definition
 `tls_alert_internal_error:byte = word 80`;;
let tls_alert_inappropriate_fallback = new_definition
 `tls_alert_inappropriate_fallback:byte = word 86`;;
let tls_alert_user_canceled = new_definition
 `tls_alert_user_canceled:byte = word 90`;;
let tls_alert_missing_extension = new_definition
 `tls_alert_missing_extension:byte = word 109`;;
let tls_alert_unsupported_extension = new_definition
 `tls_alert_unsupported_extension:byte = word 110`;;
let tls_alert_unrecognized_name = new_definition
 `tls_alert_unrecognized_name:byte = word 112`;;
let tls_alert_bad_certificate_status_response = new_definition
 `tls_alert_bad_certificate_status_response:byte = word 113`;;
let tls_alert_unknown_psk_identity = new_definition
 `tls_alert_unknown_psk_identity:byte = word 115`;;
let tls_alert_certificate_required = new_definition
 `tls_alert_certificate_required:byte = word 116`;;
let tls_alert_no_application_protocol = new_definition
 `tls_alert_no_application_protocol:byte = word 120`;;

(* ========================================================================= *)
(* Decoders. A decoder p of some kind of value, applied to a byte list l,    *)
(* gives SOME(x,r) if l starts with the encoding of a value x, followed by   *)
(* the rest r, and NONE if l does not start with an encoding. tls_bind       *)
(* sequences decoders, and tls_decode p l gives x only if nothing is left.   *)
(* tls_decodes p e w states that p decodes exactly the encodings e x of the  *)
(* values x that satisfy w; a theorem of this form for each decoder shows    *)
(* that it is the inverse of an encoding in the RFC.                         *)
(* ========================================================================= *)

let tls_bind = define
 `tls_bind (NONE:(A#byte list)option) (f:A->byte list->(B#byte list)option) =
    NONE /\
  tls_bind (SOME(x,r)) f = f x r`;;

let tls_complete = define
 `tls_complete (NONE:(A#byte list)option) = NONE /\
  tls_complete (SOME(x,r)) = if r = [] then SOME x else NONE`;;

let tls_decode = new_definition
 `tls_decode (p:byte list->(A#byte list)option) l = tls_complete (p l)`;;

let tls_decodes = new_definition
 `tls_decodes (p:byte list->(A#byte list)option) e w <=>
    !l x r. p l = SOME(x,r) <=> w x /\ l = APPEND (e x) r`;;

let TLS_BIND_EQ_SOME = prove
 (`!m f (y:B) r.
        tls_bind (m:(A#byte list)option) f = SOME(y,r) <=>
        ?x r0. m = SOME(x,r0) /\ f x r0 = SOME(y,r)`,
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_bind] THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let TLS_DECODE_EQ_SOME = prove
 (`!p l (x:A). tls_decode p l = SOME x <=> p l = SOME(x,[])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_decode] THEN
  SPEC_TAC(`(p:byte list->(A#byte list)option) l`,`m:(A#byte list)option`) THEN
  REWRITE_TAC[FORALL_OPTION_THM; FORALL_PAIR_THM; tls_complete] THEN
  REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ] THEN MESON_TAC[]);;

let TLS_DECODES = prove
 (`!p e w. tls_decodes p e w
           ==> !x:A r. w x ==> p (APPEND (e x) r) = SOME(x,r)`,
  SIMP_TAC[tls_decodes]);;

let TLS_DECODE_DECODES = prove
 (`!p e w l (x:A).
        tls_decodes p e w ==> (tls_decode p l = SOME x <=> w x /\ l = e x)`,
  SIMP_TAC[tls_decodes; TLS_DECODE_EQ_SOME; APPEND_NIL]);;

(* ------------------------------------------------------------------------- *)
(* Decoders of fixed numbers of bytes, numbers, vectors, and sequences of    *)
(* values up to the end of a list (with a bound n on their number, which is *)
(* enough if n is the length of the list and no encoding is empty).          *)
(* ------------------------------------------------------------------------- *)

let APPEND_EQ_SUB_LIST = prove
 (`!l x (r:A list) k.
        LENGTH x = k /\ l = APPEND x r <=>
        k <= LENGTH l /\ x = SUB_LIST(0,k) l /\
        r = SUB_LIST(k,LENGTH l - k) l`,
  let lemma = prove
   (`!x (r:A list) n. SUB_LIST(LENGTH x,n) (APPEND x r) = SUB_LIST(0,n) r`,
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; APPEND; SUB_LIST_CLAUSES]) in
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) SUBST1_TAC) THEN
    REWRITE_TAC[LENGTH_APPEND; LE_ADD; ADD_SUB2; lemma; SUB_LIST_LENGTH] THEN
    SIMP_TAC[SUB_LIST_APPEND_LEFT; LE_REFL; SUB_LIST_LENGTH];
    STRIP_TAC THEN ASM_REWRITE_TAC[SUB_LIST_TOPSPLIT; LENGTH_SUB_LIST] THEN
    ASM_ARITH_TAC]);;

let tls_get_bytes = new_definition
 `tls_get_bytes k (l:byte list) =
    if k <= LENGTH l then SOME(SUB_LIST(0,k) l,SUB_LIST(k,LENGTH l - k) l)
    else NONE`;;

let tls_get_u8 = new_definition
 `tls_get_u8 (l:byte list) = if l = [] then NONE else SOME(HD l,TL l)`;;

let tls_get_uint = new_definition
 `tls_get_uint k l = tls_bind (tls_get_bytes k l) (\b r. SOME(tls_num b,r))`;;

let tls_get_u16 = new_definition
 `tls_get_u16 l =
    tls_bind (tls_get_bytes 2 l) (\b r. SOME(word(tls_num b):int16,r))`;;

let tls_get_u32 = new_definition
 `tls_get_u32 l =
    tls_bind (tls_get_bytes 4 l) (\b r. SOME(word(tls_num b):int32,r))`;;

let tls_get_vector = new_definition
 `tls_get_vector k lo hi l =
    tls_bind (tls_get_uint k l)
     (\n r. if lo <= n /\ n <= hi then tls_get_bytes n r else NONE)`;;

let tls_get_list = new_recursive_definition num_RECURSION
 `(tls_get_list 0 (p:byte list->(A#byte list)option) l =
     if l = [] then SOME([],l) else NONE) /\
  (tls_get_list (SUC n) p l =
     if l = [] then SOME([],l)
     else tls_bind (p l)
           (\x r. tls_bind (tls_get_list n p r) (\xs r. SOME(CONS x xs,r))))`;;

let tls_get_vector_of = new_definition
 `tls_get_vector_of k lo hi (p:byte list->(A#byte list)option) l =
    tls_bind (tls_get_vector k lo hi l)
     (\b r. tls_bind (tls_get_list (LENGTH b) p b) (\xs r'. SOME(xs,r)))`;;

let TLS_DECODES_GET_BYTES = prove
 (`!k. tls_decodes (tls_get_bytes k) I (\x. LENGTH x = k)`,
  REWRITE_TAC[tls_decodes; I_THM; APPEND_EQ_SUB_LIST] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_get_bytes] THEN
  COND_CASES_TAC THEN
  ASM_REWRITE_TAC[option_DISTINCT; option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let TLS_DECODES_GET_U8 = prove
 (`tls_decodes tls_get_u8 (\b. [b]) (\b. T)`,
  REWRITE_TAC[tls_decodes; tls_get_u8; APPEND] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[NOT_CONS_NIL; option_DISTINCT; option_INJ; PAIR_EQ; HD; TL;
              CONS_11] THEN
  MESON_TAC[]);;

let TLS_DECODES_GET_UINT = prove
 (`!k. tls_decodes (tls_get_uint k) (tls_uint k) (\n. n < 256 EXP k)`,
  REWRITE_TAC[tls_decodes; tls_get_uint; TLS_BIND_EQ_SOME] THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes; I_THM] TLS_DECODES_GET_BYTES] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ] THEN
  MESON_TAC[TLS_UINT_TLS_NUM; TLS_NUM_BOUND; LENGTH_TLS_UINT;
            TLS_NUM_TLS_UINT; MOD_LT]);;

let TLS_DECODES_GET_U16 = prove
 (`tls_decodes tls_get_u16 tls_u16 (\w. T)`,
  REWRITE_TAC[tls_decodes; tls_get_u16; TLS_BIND_EQ_SOME] THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes; I_THM] TLS_DECODES_GET_BYTES] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ; tls_u16] THEN REPEAT GEN_TAC THEN
  MP_TAC(REWRITE_RULE[DIMINDEX_16] (ISPEC `x:int16` VAL_BOUND)) THEN
  DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b:byte list` (X_CHOOSE_THEN `r0:byte list`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `val(x:int16) = tls_num b` SUBST1_TAC THENL
     [EXPAND_TAC "x" THEN REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN
      MATCH_MP_TAC MOD_LT THEN
      MP_TAC(SPEC `b:byte list` TLS_NUM_BOUND) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      UNDISCH_TAC `LENGTH(b:byte list) = 2` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[TLS_UINT_TLS_NUM]];
    DISCH_TAC THEN MAP_EVERY EXISTS_TAC
     [`tls_uint 2 (val(x:int16))`; `r:byte list`] THEN
    ASM_SIMP_TAC[LENGTH_TLS_UINT; TLS_NUM_TLS_UINT; MOD_LT; WORD_VAL;
                 ARITH_RULE `256 EXP 2 = 2 EXP 16`]]);;

let TLS_DECODES_GET_U32 = prove
 (`tls_decodes tls_get_u32 tls_u32 (\w. T)`,
  REWRITE_TAC[tls_decodes; tls_get_u32; TLS_BIND_EQ_SOME] THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes; I_THM] TLS_DECODES_GET_BYTES] THEN
  REWRITE_TAC[option_INJ; PAIR_EQ; tls_u32] THEN REPEAT GEN_TAC THEN
  MP_TAC(REWRITE_RULE[DIMINDEX_32] (ISPEC `x:int32` VAL_BOUND)) THEN
  DISCH_TAC THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `b:byte list` (X_CHOOSE_THEN `r0:byte list`
      STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `val(x:int32) = tls_num b` SUBST1_TAC THENL
     [EXPAND_TAC "x" THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
      MATCH_MP_TAC MOD_LT THEN
      MP_TAC(SPEC `b:byte list` TLS_NUM_BOUND) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      UNDISCH_TAC `LENGTH(b:byte list) = 4` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      ASM_REWRITE_TAC[TLS_UINT_TLS_NUM]];
    DISCH_TAC THEN MAP_EVERY EXISTS_TAC
     [`tls_uint 4 (val(x:int32))`; `r:byte list`] THEN
    ASM_SIMP_TAC[LENGTH_TLS_UINT; TLS_NUM_TLS_UINT; MOD_LT; WORD_VAL;
                 ARITH_RULE `256 EXP 4 = 2 EXP 32`]]);;

let TLS_DECODES_GET_VECTOR = prove
 (`!k lo hi. hi < 256 EXP k
             ==> tls_decodes (tls_get_vector k lo hi) (tls_vector k)
                             (tls_bounded lo hi)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_decodes; tls_get_vector; TLS_BIND_EQ_SOME] THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes] TLS_DECODES_GET_UINT] THEN
  REWRITE_TAC[COND_RAND; COND_RATOR; option_DISTINCT] THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes; I_THM] TLS_DECODES_GET_BYTES] THEN
  REWRITE_TAC[TAUT `(if p then q else F) <=> p /\ q`] THEN
  REWRITE_TAC[tls_vector; tls_bounded; GSYM APPEND_ASSOC] THEN
  REPEAT GEN_TAC THEN EQ_TAC THEN STRIP_TAC THENL
   [REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`LENGTH(x:byte list)`; `APPEND x (r:byte list)`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let TLS_GET_LIST = prove
 (`!p e w.
        tls_decodes p e w /\ (!x:A. w x ==> ~(e x = []))
        ==> !n l xs r.
                LENGTH l <= n
                ==> (tls_get_list n p l = SOME(xs,r) <=>
                     ALL w xs /\ l = tls_list e xs /\ r = [])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_decodes] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!xs. ALL (w:A->bool) xs
         ==> (tls_list (e:A->byte list) xs = [] <=> xs = [])`
  ASSUME_TAC THENL
   [LIST_INDUCT_TAC THEN
    REWRITE_TAC[ALL; TLS_LIST_CLAUSES; APPEND_EQ_NIL; NOT_CONS_NIL] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!xs r. SOME([]:A list,[]:byte list) = SOME(xs,r) <=>
           ALL (w:A->bool) xs /\
           [] = tls_list (e:A->byte list) xs /\ r = []`
  ASSUME_TAC THENL
   [REWRITE_TAC[option_INJ; PAIR_EQ] THEN ASM_MESON_TAC[ALL];
    ALL_TAC] THEN
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[tls_get_list] THENL
   [UNDISCH_TAC `LENGTH(l:byte list) <= 0` THEN
    REWRITE_TAC[LE; LENGTH_EQ_NIL] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[TLS_BIND_EQ_SOME; option_INJ; PAIR_EQ] THEN
  ASM_REWRITE_TAC[] THEN
  STRUCT_CASES_TAC(ISPEC `xs:A list` list_CASES) THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL; TLS_LIST_CLAUSES; ALL; CONS_11] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `r0:byte list` MP_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `xs':A list`
     (X_CHOOSE_THEN `r1:byte list` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `LENGTH(r0:byte list) <= n` ASSUME_TAC THENL
     [SUBGOAL_THEN `~(LENGTH((e:A->byte list) x) = 0)` MP_TAC THENL
       [ASM_MESON_TAC[LENGTH_EQ_NIL]; ALL_TAC] THEN
      UNDISCH_TAC `LENGTH(l:byte list) <= SUC n` THEN
      ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`r0:byte list`; `xs':A list`; `r1:byte list`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o rhs o concl))) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC
     [`h:A`; `tls_list (e:A->byte list) t`] THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`t:A list`; `[]:byte list`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `LENGTH(tls_list (e:A->byte list) t) <= n`
    MP_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    SUBGOAL_THEN `~(LENGTH((e:A->byte list) h) = 0)` MP_TAC THENL
     [ASM_MESON_TAC[LENGTH_EQ_NIL]; ALL_TAC] THEN
    UNDISCH_TAC `LENGTH(l:byte list) <= SUC n` THEN
    ASM_REWRITE_TAC[LENGTH_APPEND] THEN ARITH_TAC]);;

let TLS_DECODES_GET_VECTOR_OF = prove
 (`!k lo hi p e w.
        hi < 256 EXP k /\ tls_decodes p e w /\ (!x:A. w x ==> ~(e x = []))
        ==> tls_decodes (tls_get_vector_of k lo hi p)
             (\xs. tls_vector k (tls_list e xs))
             (\xs. ALL w xs /\ tls_bounded lo hi (tls_list e xs))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TLS_DECODES_GET_VECTOR) THEN
  DISCH_THEN(MP_TAC o SPEC `lo:num`) THEN
  MP_TAC(ISPECL [`p:byte list->(A#byte list)option`;
                 `e:A->byte list`; `w:A->bool`] TLS_GET_LIST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(GEN `l:byte list` (REWRITE_RULE[LE_REFL]
   (SPECL [`LENGTH(l:byte list)`; `l:byte list`] th)))) THEN
  DISCH_TAC THEN
  REWRITE_TAC[tls_decodes; tls_get_vector_of; TLS_BIND_EQ_SOME] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[REWRITE_RULE[tls_decodes] th]) THEN
  ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[]);;

let TLS_DECODES_GET_U16_LIST = prove
 (`!k lo hi.
        hi < 256 EXP k
        ==> tls_decodes (tls_get_vector_of k lo hi tls_get_u16)
             (\xs. tls_vector k (tls_list tls_u16 xs))
             (\xs. tls_bounded lo hi (tls_list tls_u16 xs))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `lo:num`; `hi:num`; `tls_get_u16`;
                 `tls_u16`; `\w:int16. T`] TLS_DECODES_GET_VECTOR_OF) THEN
  ASM_REWRITE_TAC[TLS_DECODES_GET_U16; ALL_T] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[GSYM LENGTH_EQ_NIL; LENGTH_TLS_U16; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for the decoders of structures, built by tls_bind from decoders   *)
(* of the parts, with the theorems dths about the parts. TLS_DECODES_TAC     *)
(* proves tls_decodes p e w where the values are tuples or values of a type *)
(* with one constructor (with splits, a theorem to split the quantifier over *)
(* the values, and injs, the injectivity of the constructor), and defs are   *)
(* the definitions of p, e and w.                                            *)
(* ------------------------------------------------------------------------- *)

let TLS_DECODES_PARTS dths =
  let pre = [I_THM; ALL_T; APPEND] in
  let dths = map SPEC_ALL dths in
  map (REWRITE_RULE(tls_decodes::pre)) dths,
  map (REWRITE_RULE pre o BETA_RULE o MATCH_MP TLS_DECODES) dths;;

let TLS_DECODES_TAC (splits,injs) defs dths =
  let sths,cths = TLS_DECODES_PARTS dths in
  REWRITE_TAC(tls_decodes::FORALL_PAIR_THM::splits) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC defs THEN
  REWRITE_TAC[ITLIST; APPEND; APPEND_NIL; GSYM APPEND_ASSOC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[TLS_BIND_EQ_SOME] THEN REWRITE_TAC sths THEN
    REWRITE_TAC(option_INJ::PAIR_EQ::injs) THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> is_var(lhs(concl th))))) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> is_var(rhs(concl th))))) THEN
    ASM_REWRITE_TAC[];
    STRIP_TAC THEN ASM_SIMP_TAC(tls_bind::cths)];;

(* ------------------------------------------------------------------------- *)
(* Decoders of handshake messages, extensions and the bodies of handshake    *)
(* messages.                                                                 *)
(* ------------------------------------------------------------------------- *)

let tls_get_handshake = new_definition
 `tls_get_handshake l =
    tls_bind (tls_get_u8 l)
     (\t r. tls_bind (tls_get_vector 3 0 (2 EXP 24 - 1) r)
             (\b r. SOME((t,b),r)))`;;

let TLS_DECODES_GET_HANDSHAKE = prove
 (`tls_decodes tls_get_handshake tls_handshake tls_handshake_wf`,
  TLS_DECODES_TAC ([],[])
   [tls_get_handshake; tls_handshake; tls_handshake_wf]
   [TLS_DECODES_GET_U8;
    MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 24 - 1 < 256 EXP 3`)]);;

let tls_get_extension = new_definition
 `tls_get_extension l =
    tls_bind (tls_get_u16 l)
     (\t r. tls_bind (tls_get_vector 2 0 (2 EXP 16 - 1) r)
             (\d r. SOME((t,d):tls_ext,r)))`;;

let TLS_DECODES_GET_EXTENSION = prove
 (`tls_decodes tls_get_extension tls_extension tls_extension_wf`,
  TLS_DECODES_TAC ([],[])
   [tls_get_extension; tls_extension; tls_extension_wf]
   [TLS_DECODES_GET_U16;
    MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)]);;

let tls_get_extensions = new_definition
 `tls_get_extensions lo hi l =
    tls_get_vector_of 2 lo hi tls_get_extension l`;;

let TLS_DECODES_GET_EXTENSIONS = prove
 (`!lo hi. hi < 256 EXP 2
           ==> tls_decodes (tls_get_extensions lo hi) tls_extensions
                           (tls_extensions_wf lo hi)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`2`; `lo:num`; `hi:num`; `tls_get_extension`;
                 `tls_extension`; `tls_extension_wf`]
         TLS_DECODES_GET_VECTOR_OF) THEN
  ASM_REWRITE_TAC[TLS_DECODES_GET_EXTENSION; FORALL_PAIR_THM] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[tls_extension; GSYM LENGTH_EQ_NIL; LENGTH_APPEND;
                LENGTH_TLS_U16] THEN ARITH_TAC;
    REWRITE_TAC[tls_decodes; tls_get_extensions; tls_extensions;
                tls_extensions_wf; ETA_AX]]);;

(* ------------------------------------------------------------------------- *)
(* ClientHello and ServerHello, which end with optional extensions: the      *)
(* tactic TLS_DECODE_HELLO_TAC proves the theorem about tls_decode, where    *)
(* vars are the fields, the last being the extensions.                       *)
(* ------------------------------------------------------------------------- *)

let TLS_DECODE_HELLO_TAC induct vars (dec,enc,wf) dths =
  let sths,cths = TLS_DECODES_PARTS dths in
  let ev = last vars in
  let cnil = prove
   (`!es. ~(tls_extensions es = [])`,
    REWRITE_TAC[tls_extensions; tls_vector; GSYM LENGTH_EQ_NIL;
                LENGTH_APPEND; LENGTH_TLS_UINT] THEN ARITH_TAC)
  and eth = prove
   (`!lo hi es.
        hi < 256 EXP 2 /\ tls_extensions_wf lo hi es
        ==> tls_get_extensions lo hi (tls_extensions es) = SOME(es,[])`,
    MESON_TAC[REWRITE_RULE[tls_decodes] TLS_DECODES_GET_EXTENSIONS;
              APPEND_NIL]) in
  REPEAT GEN_TAC THEN REWRITE_TAC[TLS_DECODE_EQ_SOME] THEN EQ_TAC THENL
   [REWRITE_TAC[dec; TLS_BIND_EQ_SOME] THEN REWRITE_TAC sths THEN
    REWRITE_TAC[COND_RAND; COND_RATOR; TLS_BIND_EQ_SOME; option_INJ; PAIR_EQ;
                TAUT `(if p then q else r) <=> p /\ q \/ ~p /\ r`] THEN
    REWRITE_TAC sths THEN
    STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> is_var(lhs(concl th))))) THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o
      check (fun th -> is_var(rhs(concl th))))) THEN
    ASM_REWRITE_TAC[enc; wf; ITLIST; APPEND; APPEND_NIL; GSYM APPEND_ASSOC;
                    tls_option; tls_option_wf];
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
    W(fun (_,w) -> let v = rand(lhand w) in SPEC_TAC(v,v)) THEN
    MATCH_MP_TAC induct THEN MAP_EVERY X_GEN_TAC vars THEN
    REWRITE_TAC[enc; wf; ITLIST; APPEND; APPEND_NIL] THEN
    STRIP_TAC THEN REWRITE_TAC[dec] THEN
    ASM_SIMP_TAC(tls_bind::cths) THEN
    FIRST_X_ASSUM(MP_TAC o check (free_in ev o concl)) THEN
    STRUCT_CASES_TAC(ISPEC ev (cases "option")) THEN
    REWRITE_TAC[tls_option_wf; tls_bind; tls_option; cnil] THEN
    SIMP_TAC[eth; ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`;
             tls_bind; tls_option]];;

let tls_get_client_hello = new_definition
 `tls_get_client_hello l0 =
    tls_bind (tls_get_u16 l0) (\v l1.
    tls_bind (tls_get_bytes 32 l1) (\r l2.
    tls_bind (tls_get_vector 1 0 32 l2) (\s l3.
    tls_bind (tls_get_vector_of 2 2 (2 EXP 16 - 2) tls_get_u16 l3) (\c l4.
    tls_bind (tls_get_vector 1 1 (2 EXP 8 - 1) l4) (\m l5.
    if l5 = [] then SOME(ClientHello v r s c m NONE,l5)
    else tls_bind (tls_get_extensions 8 (2 EXP 16 - 1) l5) (\es l6.
         SOME(ClientHello v r s c m (SOME es),l6)))))))`;;

let TLS_DECODE_CLIENT_HELLO = prove
 (`!l ch. tls_decode tls_get_client_hello l = SOME ch <=>
          tls_client_hello_wf ch /\ l = tls_client_hello ch`,
  TLS_DECODE_HELLO_TAC tls_client_hello_INDUCT
   [`v:int16`; `r:byte list`; `s:byte list`; `c:int16 list`;
    `m:byte list`; `e:tls_exts option`]
   (tls_get_client_hello,tls_client_hello,tls_client_hello_wf)
   [TLS_DECODES_GET_U16; TLS_DECODES_GET_BYTES;
    MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `32 < 256 EXP 1`);
    MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 8 - 1 < 256 EXP 1`);
    MATCH_MP TLS_DECODES_GET_U16_LIST
     (ARITH_RULE `2 EXP 16 - 2 < 256 EXP 2`);
    MATCH_MP TLS_DECODES_GET_EXTENSIONS
     (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)]);;

let tls_get_server_hello = new_definition
 `tls_get_server_hello l0 =
    tls_bind (tls_get_u16 l0) (\v l1.
    tls_bind (tls_get_bytes 32 l1) (\r l2.
    tls_bind (tls_get_vector 1 0 32 l2) (\s l3.
    tls_bind (tls_get_u16 l3) (\c l4.
    tls_bind (tls_get_u8 l4) (\m l5.
    if l5 = [] then SOME(ServerHello v r s c m NONE,l5)
    else tls_bind (tls_get_extensions 6 (2 EXP 16 - 1) l5) (\es l6.
         SOME(ServerHello v r s c m (SOME es),l6)))))))`;;

let TLS_DECODE_SERVER_HELLO = prove
 (`!l sh. tls_decode tls_get_server_hello l = SOME sh <=>
          tls_server_hello_wf sh /\ l = tls_server_hello sh`,
  TLS_DECODE_HELLO_TAC tls_server_hello_INDUCT
   [`v:int16`; `r:byte list`; `s:byte list`; `c:int16`;
    `m:byte`; `e:tls_exts option`]
   (tls_get_server_hello,tls_server_hello,tls_server_hello_wf)
   [TLS_DECODES_GET_U16; TLS_DECODES_GET_BYTES; TLS_DECODES_GET_U8;
    MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `32 < 256 EXP 1`);
    MATCH_MP TLS_DECODES_GET_EXTENSIONS
     (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)]);;

(* ------------------------------------------------------------------------- *)
(* The other handshake messages, and the data of extensions. The decoders    *)
(* that are instances of the general ones are defined as such, and their     *)
(* theorems are proved by TLS_DECODES_ALIAS_TAC from the general theorem th. *)
(* ------------------------------------------------------------------------- *)

let TLS_DECODES_ALIAS_TAC defs th =
  REWRITE_TAC[tls_decodes] THEN REWRITE_TAC defs THEN
  REWRITE_TAC[BETA_RULE(REWRITE_RULE[tls_decodes; I_THM] th)];;

let tls_get_encrypted_extensions = new_definition
 `tls_get_encrypted_extensions = tls_get_extensions 0 (2 EXP 16 - 1)`;;

let TLS_DECODES_GET_ENCRYPTED_EXTENSIONS = prove
 (`tls_decodes tls_get_encrypted_extensions tls_encrypted_extensions
               tls_encrypted_extensions_wf`,
  TLS_DECODES_ALIAS_TAC
   [tls_get_encrypted_extensions; tls_encrypted_extensions;
    tls_encrypted_extensions_wf]
   (MATCH_MP TLS_DECODES_GET_EXTENSIONS
     (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)));;

let tls_get_certificate_request = new_definition
 `tls_get_certificate_request l =
    tls_bind (tls_get_vector 1 0 (2 EXP 8 - 1) l)
     (\c r. tls_bind (tls_get_extensions 2 (2 EXP 16 - 1) r)
             (\es r. SOME((c,es),r)))`;;

let TLS_DECODES_GET_CERTIFICATE_REQUEST = prove
 (`tls_decodes tls_get_certificate_request tls_certificate_request
               tls_certificate_request_wf`,
  TLS_DECODES_TAC ([],[])
   [tls_get_certificate_request; tls_certificate_request;
    tls_certificate_request_wf]
   [MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 8 - 1 < 256 EXP 1`);
    MATCH_MP TLS_DECODES_GET_EXTENSIONS
     (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)]);;

let tls_get_certificate_entry = new_definition
 `tls_get_certificate_entry l =
    tls_bind (tls_get_vector 3 1 (2 EXP 24 - 1) l)
     (\d r. tls_bind (tls_get_extensions 0 (2 EXP 16 - 1) r)
             (\es r. SOME((d,es),r)))`;;

let TLS_DECODES_GET_CERTIFICATE_ENTRY = prove
 (`tls_decodes tls_get_certificate_entry tls_certificate_entry
               tls_certificate_entry_wf`,
  TLS_DECODES_TAC ([],[])
   [tls_get_certificate_entry; tls_certificate_entry;
    tls_certificate_entry_wf]
   [MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 24 - 1 < 256 EXP 3`);
    MATCH_MP TLS_DECODES_GET_EXTENSIONS
     (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)]);;

let tls_get_certificate = new_definition
 `tls_get_certificate l =
    tls_bind (tls_get_vector 1 0 (2 EXP 8 - 1) l)
     (\c r. tls_bind (tls_get_vector_of 3 0 (2 EXP 24 - 1)
                       tls_get_certificate_entry r)
             (\cs r. SOME((c,cs),r)))`;;

let TLS_DECODES_GET_CERTIFICATE = prove
 (`tls_decodes tls_get_certificate tls_certificate tls_certificate_wf`,
  let lth = prove
   (`tls_decodes
      (tls_get_vector_of 3 0 (2 EXP 24 - 1) tls_get_certificate_entry)
      (\cs. tls_vector 3 (tls_list tls_certificate_entry cs))
      (\cs. ALL tls_certificate_entry_wf cs /\
            tls_bounded 0 (2 EXP 24 - 1) (tls_list tls_certificate_entry cs))`,
    MATCH_MP_TAC TLS_DECODES_GET_VECTOR_OF THEN
    REWRITE_TAC[TLS_DECODES_GET_CERTIFICATE_ENTRY; FORALL_PAIR_THM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[tls_certificate_entry; GSYM LENGTH_EQ_NIL; LENGTH_APPEND;
                LENGTH_TLS_VECTOR] THEN
    ARITH_TAC) in
  TLS_DECODES_TAC ([],[])
   [tls_get_certificate; tls_certificate; tls_certificate_wf]
   [MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 8 - 1 < 256 EXP 1`);
    lth]);;

let tls_get_certificate_verify = new_definition
 `tls_get_certificate_verify l =
    tls_bind (tls_get_u16 l)
     (\a r. tls_bind (tls_get_vector 2 0 (2 EXP 16 - 1) r)
             (\s r. SOME((a,s),r)))`;;

let TLS_DECODES_GET_CERTIFICATE_VERIFY = prove
 (`tls_decodes tls_get_certificate_verify tls_certificate_verify
               tls_certificate_verify_wf`,
  TLS_DECODES_TAC ([],[])
   [tls_get_certificate_verify; tls_certificate_verify;
    tls_certificate_verify_wf]
   [TLS_DECODES_GET_U16;
    MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)]);;

let tls_get_finished = new_definition
 `tls_get_finished hlen = tls_get_bytes hlen`;;

let TLS_DECODES_GET_FINISHED = prove
 (`!hlen. tls_decodes (tls_get_finished hlen) tls_finished
                      (tls_finished_wf hlen)`,
  GEN_TAC THEN
  TLS_DECODES_ALIAS_TAC [tls_get_finished; tls_finished; tls_finished_wf]
   (SPEC `hlen:num` TLS_DECODES_GET_BYTES));;

let FORALL_TLS_NEW_SESSION_TICKET_THM = prove
 (`!P. (!x. P x) <=> (!l a n t es. P(NewSessionTicket l a n t es))`,
  MESON_TAC[cases "tls_new_session_ticket"]);;

let tls_get_new_session_ticket = new_definition
 `tls_get_new_session_ticket l0 =
    tls_bind (tls_get_u32 l0) (\lt l1.
    tls_bind (tls_get_u32 l1) (\a l2.
    tls_bind (tls_get_vector 1 0 255 l2) (\n l3.
    tls_bind (tls_get_vector 2 1 (2 EXP 16 - 1) l3) (\t l4.
    tls_bind (tls_get_extensions 0 (2 EXP 16 - 2) l4) (\es l5.
    SOME(NewSessionTicket lt a n t es,l5))))))`;;

let TLS_DECODES_GET_NEW_SESSION_TICKET = prove
 (`tls_decodes tls_get_new_session_ticket tls_new_session_ticket
               tls_new_session_ticket_wf`,
  TLS_DECODES_TAC
   ([FORALL_TLS_NEW_SESSION_TICKET_THM],
    [injectivity "tls_new_session_ticket"])
   [tls_get_new_session_ticket; tls_new_session_ticket;
    tls_new_session_ticket_wf]
   [TLS_DECODES_GET_U32;
    MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `255 < 256 EXP 1`);
    MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`);
    MATCH_MP TLS_DECODES_GET_EXTENSIONS
     (ARITH_RULE `2 EXP 16 - 2 < 256 EXP 2`)]);;

let tls_get_key_update = new_definition
 `tls_get_key_update = tls_get_u8`;;

let TLS_DECODES_GET_KEY_UPDATE = prove
 (`tls_decodes tls_get_key_update tls_key_update (\u. T)`,
  TLS_DECODES_ALIAS_TAC [tls_get_key_update; tls_key_update]
   TLS_DECODES_GET_U8);;

let tls_get_supported_versions_client = new_definition
 `tls_get_supported_versions_client = tls_get_vector_of 1 2 254 tls_get_u16`;;

let TLS_DECODES_GET_SUPPORTED_VERSIONS_CLIENT = prove
 (`tls_decodes tls_get_supported_versions_client
    tls_supported_versions_client tls_supported_versions_client_wf`,
  TLS_DECODES_ALIAS_TAC
   [tls_get_supported_versions_client; tls_supported_versions_client;
    tls_supported_versions_client_wf]
   (MATCH_MP TLS_DECODES_GET_U16_LIST (ARITH_RULE `254 < 256 EXP 1`)));;

let tls_get_supported_versions_server = new_definition
 `tls_get_supported_versions_server = tls_get_u16`;;

let TLS_DECODES_GET_SUPPORTED_VERSIONS_SERVER = prove
 (`tls_decodes tls_get_supported_versions_server
    tls_supported_versions_server (\v. T)`,
  TLS_DECODES_ALIAS_TAC
   [tls_get_supported_versions_server; tls_supported_versions_server]
   TLS_DECODES_GET_U16);;

let tls_get_cookie = new_definition
 `tls_get_cookie = tls_get_vector 2 1 (2 EXP 16 - 1)`;;

let TLS_DECODES_GET_COOKIE = prove
 (`tls_decodes tls_get_cookie tls_cookie tls_cookie_wf`,
  TLS_DECODES_ALIAS_TAC [tls_get_cookie; tls_cookie; tls_cookie_wf]
   (MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)));;

let tls_get_signature_scheme_list = new_definition
 `tls_get_signature_scheme_list =
    tls_get_vector_of 2 2 (2 EXP 16 - 2) tls_get_u16`;;

let TLS_DECODES_GET_SIGNATURE_SCHEME_LIST = prove
 (`tls_decodes tls_get_signature_scheme_list tls_signature_scheme_list
               tls_signature_scheme_list_wf`,
  TLS_DECODES_ALIAS_TAC
   [tls_get_signature_scheme_list; tls_signature_scheme_list;
    tls_signature_scheme_list_wf]
   (MATCH_MP TLS_DECODES_GET_U16_LIST
     (ARITH_RULE `2 EXP 16 - 2 < 256 EXP 2`)));;

let tls_get_named_group_list = new_definition
 `tls_get_named_group_list =
    tls_get_vector_of 2 2 (2 EXP 16 - 1) tls_get_u16`;;

let TLS_DECODES_GET_NAMED_GROUP_LIST = prove
 (`tls_decodes tls_get_named_group_list tls_named_group_list
               tls_named_group_list_wf`,
  TLS_DECODES_ALIAS_TAC
   [tls_get_named_group_list; tls_named_group_list; tls_named_group_list_wf]
   (MATCH_MP TLS_DECODES_GET_U16_LIST
     (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)));;

let tls_get_key_share_entry = new_definition
 `tls_get_key_share_entry l =
    tls_bind (tls_get_u16 l)
     (\g r. tls_bind (tls_get_vector 2 1 (2 EXP 16 - 1) r)
             (\k r. SOME((g,k),r)))`;;

let TLS_DECODES_GET_KEY_SHARE_ENTRY = prove
 (`tls_decodes tls_get_key_share_entry tls_key_share_entry
               tls_key_share_entry_wf`,
  TLS_DECODES_TAC ([],[])
   [tls_get_key_share_entry; tls_key_share_entry; tls_key_share_entry_wf]
   [TLS_DECODES_GET_U16;
    MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)]);;

let tls_get_key_share_client = new_definition
 `tls_get_key_share_client =
    tls_get_vector_of 2 0 (2 EXP 16 - 1) tls_get_key_share_entry`;;

let TLS_DECODES_GET_KEY_SHARE_CLIENT = prove
 (`tls_decodes tls_get_key_share_client tls_key_share_client
               tls_key_share_client_wf`,
  MP_TAC(ISPECL [`2`; `0`; `2 EXP 16 - 1`; `tls_get_key_share_entry`;
                 `tls_key_share_entry`; `tls_key_share_entry_wf`]
         TLS_DECODES_GET_VECTOR_OF) THEN
  REWRITE_TAC[TLS_DECODES_GET_KEY_SHARE_ENTRY; FORALL_PAIR_THM] THEN
  ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[tls_key_share_entry; GSYM LENGTH_EQ_NIL; LENGTH_APPEND;
                LENGTH_TLS_U16] THEN ARITH_TAC;
    DISCH_THEN(TLS_DECODES_ALIAS_TAC
     [tls_get_key_share_client; tls_key_share_client;
      tls_key_share_client_wf])]);;

let tls_get_key_share_hello_retry_request = new_definition
 `tls_get_key_share_hello_retry_request = tls_get_u16`;;

let TLS_DECODES_GET_KEY_SHARE_HELLO_RETRY_REQUEST = prove
 (`tls_decodes tls_get_key_share_hello_retry_request
    tls_key_share_hello_retry_request (\g. T)`,
  TLS_DECODES_ALIAS_TAC
   [tls_get_key_share_hello_retry_request; tls_key_share_hello_retry_request]
   TLS_DECODES_GET_U16);;

let tls_get_key_share_server = new_definition
 `tls_get_key_share_server = tls_get_key_share_entry`;;

let TLS_DECODES_GET_KEY_SHARE_SERVER = prove
 (`tls_decodes tls_get_key_share_server tls_key_share_server
               tls_key_share_server_wf`,
  TLS_DECODES_ALIAS_TAC
   [tls_get_key_share_server; tls_key_share_server; tls_key_share_server_wf]
   TLS_DECODES_GET_KEY_SHARE_ENTRY);;

let tls_get_psk_key_exchange_modes = new_definition
 `tls_get_psk_key_exchange_modes = tls_get_vector 1 1 (2 EXP 8 - 1)`;;

let TLS_DECODES_GET_PSK_KEY_EXCHANGE_MODES = prove
 (`tls_decodes tls_get_psk_key_exchange_modes tls_psk_key_exchange_modes
               tls_psk_key_exchange_modes_wf`,
  TLS_DECODES_ALIAS_TAC
   [tls_get_psk_key_exchange_modes; tls_psk_key_exchange_modes;
    tls_psk_key_exchange_modes_wf]
   (MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 8 - 1 < 256 EXP 1`)));;

let tls_get_early_data_indication = new_definition
 `tls_get_early_data_indication = tls_get_u32`;;

let TLS_DECODES_GET_EARLY_DATA_INDICATION = prove
 (`tls_decodes tls_get_early_data_indication tls_early_data_indication
               (\n. T)`,
  TLS_DECODES_ALIAS_TAC
   [tls_get_early_data_indication; tls_early_data_indication]
   TLS_DECODES_GET_U32);;

let tls_get_psk_identity = new_definition
 `tls_get_psk_identity l =
    tls_bind (tls_get_vector 2 1 (2 EXP 16 - 1) l)
     (\i r. tls_bind (tls_get_u32 r) (\a r. SOME((i,a),r)))`;;

let TLS_DECODES_GET_PSK_IDENTITY = prove
 (`tls_decodes tls_get_psk_identity tls_psk_identity tls_psk_identity_wf`,
  TLS_DECODES_TAC ([],[])
   [tls_get_psk_identity; tls_psk_identity; tls_psk_identity_wf]
   [TLS_DECODES_GET_U32;
    MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)]);;

let tls_get_offered_psks = new_definition
 `tls_get_offered_psks l =
    tls_bind (tls_get_vector_of 2 7 (2 EXP 16 - 1) tls_get_psk_identity l)
     (\is r. tls_bind (tls_get_vector_of 2 33 (2 EXP 16 - 1)
                        (tls_get_vector 1 32 255) r)
             (\bs r. SOME((is,bs),r)))`;;

let TLS_DECODES_GET_OFFERED_PSKS = prove
 (`tls_decodes tls_get_offered_psks tls_offered_psks tls_offered_psks_wf`,
  let ith = prove
   (`tls_decodes
      (tls_get_vector_of 2 7 (2 EXP 16 - 1) tls_get_psk_identity)
      (\is. tls_vector 2 (tls_list tls_psk_identity is))
      (\is. ALL tls_psk_identity_wf is /\
            tls_bounded 7 (2 EXP 16 - 1) (tls_list tls_psk_identity is))`,
    MATCH_MP_TAC TLS_DECODES_GET_VECTOR_OF THEN
    REWRITE_TAC[TLS_DECODES_GET_PSK_IDENTITY; FORALL_PAIR_THM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[tls_psk_identity; GSYM LENGTH_EQ_NIL; LENGTH_APPEND;
                LENGTH_TLS_VECTOR] THEN
    ARITH_TAC)
  and bth = prove
   (`tls_decodes
      (tls_get_vector_of 2 33 (2 EXP 16 - 1) (tls_get_vector 1 32 255))
      (\bs. tls_vector 2 (tls_list (tls_vector 1) bs))
      (\bs. ALL (tls_bounded 32 255) bs /\
            tls_bounded 33 (2 EXP 16 - 1) (tls_list (tls_vector 1) bs))`,
    MATCH_MP_TAC TLS_DECODES_GET_VECTOR_OF THEN
    SIMP_TAC[TLS_DECODES_GET_VECTOR; ARITH_RULE `255 < 256 EXP 1`] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[GSYM LENGTH_EQ_NIL; LENGTH_TLS_VECTOR] THEN
    ARITH_TAC) in
  TLS_DECODES_TAC ([],[])
   [tls_get_offered_psks; tls_offered_psks; tls_offered_psks_wf] [ith; bth]);;

let tls_get_pre_shared_key_server = new_definition
 `tls_get_pre_shared_key_server = tls_get_u16`;;

let TLS_DECODES_GET_PRE_SHARED_KEY_SERVER = prove
 (`tls_decodes tls_get_pre_shared_key_server tls_pre_shared_key_server
               (\i. T)`,
  TLS_DECODES_ALIAS_TAC
   [tls_get_pre_shared_key_server; tls_pre_shared_key_server]
   TLS_DECODES_GET_U16);;

let tls_get_host_name = new_definition
 `tls_get_host_name l =
    tls_bind (tls_get_u8 l)
     (\t r. if t = word 0 then tls_get_vector 2 1 (2 EXP 16 - 1) r
            else NONE)`;;

let TLS_DECODES_GET_HOST_NAME = prove
 (`tls_decodes tls_get_host_name tls_host_name tls_host_name_wf`,
  REWRITE_TAC[tls_decodes; tls_get_host_name; tls_host_name;
              tls_host_name_wf; TLS_BIND_EQ_SOME] THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes; APPEND] TLS_DECODES_GET_U8] THEN
  REWRITE_TAC[COND_RAND; COND_RATOR; option_DISTINCT] THEN
  REWRITE_TAC[REWRITE_RULE[tls_decodes] (MATCH_MP TLS_DECODES_GET_VECTOR
   (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`))] THEN
  REWRITE_TAC[TAUT `(if p then q else F) <=> p /\ q`; APPEND] THEN
  MESON_TAC[]);;

let tls_get_server_name_list = new_definition
 `tls_get_server_name_list =
    tls_get_vector_of 2 1 (2 EXP 16 - 1) tls_get_host_name`;;

let TLS_DECODES_GET_SERVER_NAME_LIST = prove
 (`tls_decodes tls_get_server_name_list tls_server_name_list
               tls_server_name_list_wf`,
  MP_TAC(ISPECL [`2`; `1`; `2 EXP 16 - 1`; `tls_get_host_name`;
                 `tls_host_name`; `tls_host_name_wf`]
         TLS_DECODES_GET_VECTOR_OF) THEN
  REWRITE_TAC[TLS_DECODES_GET_HOST_NAME] THEN
  ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[tls_host_name; NOT_CONS_NIL];
    DISCH_THEN(TLS_DECODES_ALIAS_TAC
     [tls_get_server_name_list; tls_server_name_list;
      tls_server_name_list_wf])]);;

(* ------------------------------------------------------------------------- *)
(* Decoders of records (with the bound on the length of the fragment of a    *)
(* TLSPlaintext or a TLSCiphertext), of alerts, and of the plaintext of a    *)
(* protected record, whose content type is its last byte that is not 0.      *)
(* ------------------------------------------------------------------------- *)

let tls_get_record = new_definition
 `tls_get_record hi l =
    tls_bind (tls_get_u8 l) (\t r.
    tls_bind (tls_get_u16 r) (\v r.
    tls_bind (tls_get_vector 2 0 hi r) (\f r. SOME((t,v,f),r))))`;;

let tls_get_plaintext = new_definition
 `tls_get_plaintext = tls_get_record (2 EXP 14)`;;

let tls_get_ciphertext = new_definition
 `tls_get_ciphertext = tls_get_record (2 EXP 14 + 256)`;;

let TLS_DECODES_GET_PLAINTEXT = prove
 (`tls_decodes tls_get_plaintext tls_record tls_plaintext_wf`,
  TLS_DECODES_TAC ([],[])
   [tls_get_plaintext; tls_get_record; tls_record; tls_plaintext_wf]
   [TLS_DECODES_GET_U8; TLS_DECODES_GET_U16;
    MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 14 < 256 EXP 2`)]);;

let TLS_DECODES_GET_CIPHERTEXT = prove
 (`tls_decodes tls_get_ciphertext tls_record tls_ciphertext_wf`,
  TLS_DECODES_TAC ([],[])
   [tls_get_ciphertext; tls_get_record; tls_record; tls_ciphertext_wf]
   [TLS_DECODES_GET_U8; TLS_DECODES_GET_U16;
    MATCH_MP TLS_DECODES_GET_VECTOR
     (ARITH_RULE `2 EXP 14 + 256 < 256 EXP 2`)]);;

let tls_get_alert = new_definition
 `tls_get_alert l =
    tls_bind (tls_get_u8 l)
     (\lv r. tls_bind (tls_get_u8 r) (\d r. SOME((lv,d),r)))`;;

let TLS_DECODES_GET_ALERT = prove
 (`tls_decodes tls_get_alert tls_alert (\a. T)`,
  TLS_DECODES_TAC ([],[]) [tls_get_alert; tls_alert]
   [TLS_DECODES_GET_U8]);;

let tls_unpad = define
 `tls_unpad n ([]:byte list) = NONE /\
  tls_unpad n (CONS h t) =
    if h = word 0 then tls_unpad (n + 1) t else SOME(REVERSE t,h,n)`;;

let TLS_UNPAD = prove
 (`!r m c t n.
        tls_unpad m r = SOME(c,t,n) <=>
        m <= n /\ ~(t = word 0) /\
        r = APPEND (REPLICATE (n - m) (word 0)) (CONS t (REVERSE c))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[tls_unpad; option_DISTINCT] THENL
   [REPEAT GEN_TAC THEN
    MATCH_MP_TAC(TAUT `~r ==> ~(p /\ q /\ r)`) THEN
    DISCH_THEN(MP_TAC o AP_TERM `LENGTH:byte list->num`) THEN
    REWRITE_TAC[LENGTH; LENGTH_APPEND] THEN ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC
   [`m:num`; `c:byte list`; `u:byte`; `n:num`] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `m + 1 <= n` THENL
     [SUBGOAL_THEN `n - m = SUC(n - (m + 1))` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REPLICATE; APPEND; CONS_11] THEN
      ASM_SIMP_TAC[ARITH_RULE `m + 1 <= n ==> m <= n`];
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `n:num = m` THENL
       [ASM_REWRITE_TAC[SUB_REFL; REPLICATE; APPEND; CONS_11] THEN
        MESON_TAC[];
        ASM_ARITH_TAC]];
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN
    ASM_CASES_TAC `n:num = m` THENL
     [ASM_REWRITE_TAC[SUB_REFL; REPLICATE; APPEND; CONS_11; LE_REFL] THEN
      ASM_MESON_TAC[REVERSE_REVERSE];
      ASM_CASES_TAC `m <= n` THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `n - m = SUC(n - (m + 1))` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REPLICATE; APPEND; CONS_11] THEN ASM_MESON_TAC[]]]);;

let tls_decode_inner_plaintext = new_definition
 `tls_decode_inner_plaintext (l:byte list) =
    if LENGTH l <= 2 EXP 14 + 1 then tls_unpad 0 (REVERSE l) else NONE`;;

let REVERSE_REPLICATE = prove
 (`!n x:A. REVERSE(REPLICATE n x) = REPLICATE n x`,
  let lemma = prove
   (`!n x:A. APPEND (REPLICATE n x) [x] = CONS x (REPLICATE n x)`,
    INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; APPEND]) in
  INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; REVERSE; lemma]);;

let TLS_DECODE_INNER_PLAINTEXT = prove
 (`!l x. tls_decode_inner_plaintext l = SOME x <=>
         tls_inner_plaintext_wf x /\ l = tls_inner_plaintext x`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:byte list`; `t:byte`; `n:num`] THEN
  REWRITE_TAC[tls_decode_inner_plaintext; tls_inner_plaintext_wf;
              tls_inner_plaintext] THEN
  REWRITE_TAC[COND_RAND; COND_RATOR; option_DISTINCT; TLS_UNPAD;
              SUB_0; LE_0; TAUT `(if p then q else F) <=> p /\ q`] THEN
  REWRITE_TAC[MESON[REVERSE_REVERSE]
   `REVERSE l = x <=> l = REVERSE x`] THEN
  REWRITE_TAC[REVERSE_APPEND; REVERSE; REVERSE_REPLICATE; REVERSE_REVERSE;
              GSYM APPEND_ASSOC; APPEND] THEN
  ASM_CASES_TAC `l:byte list = APPEND c (CONS t (REPLICATE n (word 0)))` THEN
  ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH; LENGTH_REPLICATE] THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Evaluation of the encodings and of the conditions of well-formedness for  *)
(* explicit contents, with explicit lists and numerals, by call-by-value     *)
(* evaluation (compute.ml).                                                  *)
(* ------------------------------------------------------------------------- *)

let TLS_MSG_TYPES =
 [tls_msg_client_hello; tls_msg_server_hello; tls_msg_new_session_ticket;
  tls_msg_end_of_early_data; tls_msg_encrypted_extensions;
  tls_msg_certificate; tls_msg_certificate_request;
  tls_msg_certificate_verify; tls_msg_finished; tls_msg_key_update;
  tls_msg_message_hash];;

let TLS_EXT_TYPES =
 [tls_ext_server_name; tls_ext_max_fragment_length; tls_ext_status_request;
  tls_ext_supported_groups; tls_ext_signature_algorithms; tls_ext_use_srtp;
  tls_ext_heartbeat; tls_ext_application_layer_protocol_negotiation;
  tls_ext_signed_certificate_timestamp; tls_ext_client_certificate_type;
  tls_ext_server_certificate_type; tls_ext_padding; tls_ext_pre_shared_key;
  tls_ext_early_data; tls_ext_supported_versions; tls_ext_cookie;
  tls_ext_psk_key_exchange_modes; tls_ext_certificate_authorities;
  tls_ext_oid_filters; tls_ext_post_handshake_auth;
  tls_ext_signature_algorithms_cert; tls_ext_key_share];;

let TLS_CONTENT_TYPES =
 [tls_content_invalid; tls_content_change_cipher_spec; tls_content_alert;
  tls_content_handshake; tls_content_application_data];;

let TLS_ALERTS =
 [tls_alert_warning; tls_alert_fatal; tls_alert_close_notify;
  tls_alert_unexpected_message; tls_alert_bad_record_mac;
  tls_alert_record_overflow; tls_alert_handshake_failure;
  tls_alert_bad_certificate; tls_alert_unsupported_certificate;
  tls_alert_certificate_revoked; tls_alert_certificate_expired;
  tls_alert_certificate_unknown; tls_alert_illegal_parameter;
  tls_alert_unknown_ca; tls_alert_access_denied; tls_alert_decode_error;
  tls_alert_decrypt_error; tls_alert_protocol_version;
  tls_alert_insufficient_security; tls_alert_internal_error;
  tls_alert_inappropriate_fallback; tls_alert_user_canceled;
  tls_alert_missing_extension; tls_alert_unsupported_extension;
  tls_alert_unrecognized_name; tls_alert_bad_certificate_status_response;
  tls_alert_unknown_psk_identity; tls_alert_certificate_required;
  tls_alert_no_application_protocol];;

let TLS_ENCODINGS =
 [tls_handshake; tls_handshake_wf; tls_extension; tls_extension_wf;
  tls_extensions; tls_extensions_wf; tls_client_hello; tls_client_hello_wf;
  tls_server_hello; tls_server_hello_wf; tls_encrypted_extensions;
  tls_encrypted_extensions_wf; tls_certificate_request;
  tls_certificate_request_wf; tls_certificate_entry;
  tls_certificate_entry_wf; tls_certificate; tls_certificate_wf;
  tls_certificate_verify; tls_certificate_verify_wf; tls_finished;
  tls_finished_wf; tls_new_session_ticket; tls_new_session_ticket_wf;
  tls_end_of_early_data; tls_key_update; tls_supported_versions_client;
  tls_supported_versions_client_wf; tls_supported_versions_server;
  tls_cookie; tls_cookie_wf; tls_signature_scheme_list;
  tls_signature_scheme_list_wf; tls_named_group_list;
  tls_named_group_list_wf; tls_key_share_entry; tls_key_share_entry_wf;
  tls_key_share_client; tls_key_share_client_wf;
  tls_key_share_hello_retry_request; tls_key_share_server;
  tls_key_share_server_wf; tls_psk_key_exchange_modes;
  tls_psk_key_exchange_modes_wf; tls_early_data_indication;
  tls_psk_identity; tls_psk_identity_wf; tls_offered_psks;
  tls_offered_psks_wf; tls_pre_shared_key_server; tls_host_name;
  tls_host_name_wf; tls_server_name_list; tls_server_name_list_wf;
  tls_record; tls_plaintext_wf; tls_ciphertext_wf; tls_inner_plaintext;
  tls_inner_plaintext_wf; tls_alert; tls_option;
  tls_option_wf; tls_list; tls_vector; tls_bounded; tls_u16; tls_u32;
  tls_uint];;

let BYTELIST_OF_NUM_CONV =
  let cth0,cth1 = CONJ_PAIR bytelist_of_num in
  let rec conv tm =
    (GEN_REWRITE_CONV I [cth0] ORELSEC
     (LAND_CONV num_CONV THENC GEN_REWRITE_CONV I [cth1] THENC
      LAND_CONV(RAND_CONV NUM_REDUCE_CONV) THENC
      RAND_CONV(RAND_CONV NUM_REDUCE_CONV THENC conv))) tm in
  fun tm ->
    match tm with
      Comb(Comb(Const("bytelist_of_num",_),k),n)
        when is_numeral k && is_numeral n -> conv tm
    | _ -> failwith "BYTELIST_OF_NUM_CONV";;

let TLS_EVAL_CONV =
  let cs = Compute.bool_compset() in
  Compute.add_thms (TLS_ENCODINGS @ TLS_MSG_TYPES @ TLS_EXT_TYPES @
                    TLS_CONTENT_TYPES @ TLS_ALERTS @
                    [MAP; ITLIST; ALL; APPEND; REPLICATE]) cs;
  List.iter (fun t -> Compute.add_conv (t,1,LENGTH_CONV) cs)
   [`LENGTH:byte list->num`; `LENGTH:(byte list)list->num`];
  List.iter (fun t -> Compute.add_conv (t,1,WORD_RED_CONV) cs)
   [`val:byte->num`; `val:int16->num`; `val:int32->num`];
  List.iter (fun t -> Compute.add_conv (t,2,WORD_RED_CONV) cs)
   [`(=):byte->byte->bool`; `(=):int16->int16->bool`;
    `(=):int32->int32->bool`];
  List.iter (fun t -> Compute.add_conv (t,2,NUM_RED_CONV) cs)
   [`(+):num->num->num`; `(-):num->num->num`; `( * ):num->num->num`;
    `(EXP):num->num->num`; `(DIV):num->num->num`; `(MOD):num->num->num`;
    `(<=):num->num->bool`; `(<):num->num->bool`; `(=):num->num->bool`];
  Compute.add_conv (`bytelist_of_num`,2,BYTELIST_OF_NUM_CONV) cs;
  Compute.add_conv (`REVERSE:byte list->byte list`,1,REVERSE_CONV) cs;
  Compute.CBV_CONV cs THENC REWRITE_CONV[];;
