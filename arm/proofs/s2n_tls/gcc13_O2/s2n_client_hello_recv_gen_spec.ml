(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_hello_recv(conn) in the image, generalized (TO BE PROVED: the  *)
(* statement is assumed; the plan of its proof is in the report of its       *)
(* author). In words, from the disassembly: if bit 2 of the flags byte at    *)
(* offset 3586 (callback blocked asynchronously) is set it reports an error; *)
(* if bit 4 (parsed) is clear it calls s2n_parse_client_hello (a negative    *)
(* result is returned as -1) and sets bit 4; if bit 1 (callback invoked) is  *)
(* clear and the handshake is not a HelloRetryRequest handshake              *)
(* (s2n_handshake_type_check_tls13_flag) it sets bit 1, and then calls the   *)
(* callback of the configuration for the ClientHello if there is one         *)
(* (outside the statement: the configuration has none; a NULL configuration  *)
(* is an error); finally it calls s2n_process_client_hello. The result is 0  *)
(* or -1. It uses 32 bytes of stack for its frame.                           *)
(*                                                                           *)
(* WHAT THE STATEMENT SAYS (changes from s2n_client_hello_recv_spec.ml, the  *)
(* committed statement of the same function for a hello that was parsed at   *)
(* the entry). (B3) The hello is NOT parsed at the entry: the call of the    *)
(* heap-aware parse (s2n_parse_client_hello_keep_spec.ml, the parse with the *)
(* contents of the block of the message) is part of the statement: the       *)
(* message in handshake.io is the unread part of the stuffer, the block of   *)
(* the raw message is new (alloc h n = (p,h1)), the first hello of a         *)
(* connection (the raw message empty) and the second after a                 *)
(* HelloRetryRequest (the first hello's block cdata is freed, and the two    *)
(* hellos are compared: S2N_CHV2_HVIEW and retry_ok); the connection after   *)
(* the parse is the number c0 of S2N_CHV2_PARSED (the bytes of the entry but *)
(* the session id and the client version, the read cursor of handshake.io    *)
(* and the struct client_hello, whose fields are those of the decoded hello, *)
(* inside the block). The block is carved out of the allocator's model       *)
(* (alloc_ib_carve: regions2) for the call of                                *)
(* s2n_process_client_hello_gen_spec.ml, whose facts about the extensions,   *)
(* the keeps and the posts (the K/T block) are those of that statement. The  *)
(* frame of this function (32 bytes, above the 64 bytes of the frame of      *)
(* s2n_process_client_hello: 96 bytes in all) is apart from the image, the   *)
(* regions and the connection, the window of the parse is the one below the  *)
(* stack pointer after the prologue (64 bytes above that of                  *)
(* s2n_process_client_hello), and the block of the crypto parameters is not  *)
(* the stored first hello that the parse frees (~(sec = cdata)); the decoded *)
(* hello has an extensions block (~(hes = NONE): in scope it offers          *)
(* supported_versions), so that the list of the cipher suites and the two    *)
(* bytes after it, which s2n_set_cipher_as_server asks to be apart, lie      *)
(* inside the message block even when the compression methods are empty.     *)
(* (B4, B8) The post is that of the callee on the parsed connection, with    *)
(* the heap h1 of the model without the block, the contents of the block     *)
(* (S2N_CHV2_ERASED l) and the parse errors. (B9) The decoder kv of the key  *)
(* objects of AWS-LC, as in s2n_process_client_hello_gen_spec.ml (g): the    *)
(* contract of the lookup of the domain-name map is the committed one for    *)
(* the pair (ko,kv) and the post gives kv m1 = kv m' in the success branch.  *)
(* (B10) The facts about the entries of the parsed table that the extension  *)
(* callbacks need (the entries and the pointers apart from the image, the    *)
(* stack and the regions) are stated for the block of the message that was   *)
(* allocated: they are guarded by ~(p = word 0), because a failed allocation *)
(* makes the parse fail (the callbacks are not called) and the entries would *)
(* then lie in (word 0, n), where the image may be.                          *)
(*                                                                           *)
(* WHERE THE INVARIANT GIVES EACH GROUP OF THE ANTECEDENT (as in             *)
(* s2n_establish_session_gen_spec.ml; the groups of                          *)
(* s2n_process_client_hello_gen_spec.ml are those of this statement without  *)
(* B-04 (parse), B-17 (flags), B-18, B-19, B-26):                            *)
(*   B-01 policy pointers: s2n_cfg_rel. B-02 image, stack numbers: ENV,      *)
(*       LIFT.                                                               *)
(*   B-03 library contracts, GOT slots: ENV (s2n_srv_env_lib).               *)
(*   B-04 allocator, carving, the stack bound sk: ENV, LIFT (carving of conn *)
(*       and the configuration with s2n_hsee_carve.ml; the contracts of the  *)
(*       key share callback at the window 3072: s2n_lib_small, H-SK).        *)
(*   B-05 the allocator callbacks are the no_mlock ones: s2n_lib_init.       *)
(*   B-06 apartness windows: ENV, LIFT. B-07 heap membership of conn, sec    *)
(*       and the blocks, and their contents: s2n_srv_heap, s2n_int_heap,     *)
(*       LIFT.                                                               *)
(*   B-08 the regions read through pointers (S2N_CHV2_READSET, FOREIGN):     *)
(*       PARTIAL: GAP-EXT (whole structures), the map pieces (GAP-MAP).      *)
(*   B-09 the domain-name map and the lookup contract: GAP-MAP (not NULL,    *)
(*       the pieces, the probing invariant, the values of 32 bytes),         *)
(*       CALLEES.                                                            *)
(*   B-10 NULL-ness and scalars: s2n_cfg_rel, s2n_cfg_ok, LIFT.              *)
(*   B-11 the policy and its objects are static (S2N_CHV2_STATIC, and in the *)
(*       writable data: S2N_CHV2_STATICD): GAP-STATIC.                       *)
(*   B-12 the policy selection table: PARTIAL (the terminator, ntab <= 216). *)
(*   B-13 the extension list 0 (20 types, their iana, is_response, minimum   *)
(*       version): GAP-G1 (s2n_lib_static_ch).                               *)
(*   B-14 the decoded hello ghosts: LIFT (S2N_CHB_MSG_CH, the lenient        *)
(*       decode).                                                            *)
(*   B-15 the callbacks of the extensions (gcontract): CALLEES (C1 of the    *)
(*       plan: the narrow lemmas on (xa,xl); xa = the configuration,         *)
(*       carved).                                                            *)
(*   B-16 reachable-state facts (keeps, av0 = 34, ...): CALLEES (C2).        *)
(*   B-17 the flags byte, the versions, the handshake type: GAP-FLAGS, GAP-  *)
(*       VERS.                                                               *)
(*   B-18 the message in handshake.io: s2n_srv_io_body, s2n_hsl_hio_ok,      *)
(*       LIFT.                                                               *)
(*   B-19 the stored first hello (second hello): GAP-G5.                     *)
(*   B-20 the SNI slots and the server name: GAP-SNI, GAP-SNAME.             *)
(*   B-21 the chosen PSK: GAP-PSK. B-22 the cipher suite pointer: GAP-OCS.   *)
(*   B-23 the ghost reads of the configuration and the policy: LIFT.         *)
(*   B-24 the relocated data facts: ENV. B-25 the data segment, the          *)
(*       ClientHello callback NULL: s2n_cfg_ok. B-26 registers: LIFT.        *)
(* ========================================================================= *)

needs "common/tls13_server_policy.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_parse_client_hello_keep_spec.ml";;
needs
"arm/proofs/s2n_tls/gcc13_O2/s2n_extension_is_missing_gcontract_spec.ml";;
needs "arm/proofs/utils/alloc_inblock.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["S2N_ERR_CIPHER_NOT_SUPPORTED"; "S2N_ERR_FALLBACK_DETECTED";
   "S2N_ERR_INVALID_SUPPORTED_GROUP_STATE"; "S2N_ERR_NULL";
   "S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED"; "S2N_ERR_SAFETY";
   "data_extension_lists"; "data_initialized";
   "data_s2n_chacha20_poly1305"; "data_s2n_ecc_curve_secp256r1";
   "data_s2n_ecdsa_sha1"; "data_s2n_evp_hash"; "data_s2n_evp_mds";
   "data_s2n_extension_ianas_to_ids"; "data_s2n_in_integ_test_value";
   "data_s2n_in_unit_test_value"; "data_s2n_mem_free_cb";
   "data_s2n_mem_malloc_cb"; "data_s2n_null_sig_scheme"; "data_s2n_rsa";
   "data_s2n_rsa_pkcs1_md5_sha1"; "data_s2n_rsa_pkcs1_sha1";
   "data_s_s2n_stack_traces_enabled"; "data_security_policy_selection";
   "got_EVP_DigestFinalXOF"; "got_EVP_DigestFinal_ex";
   "got_EVP_DigestInit_ex"; "got_EVP_DigestUpdate";
   "got_EVP_MD_CTX_free"; "got_EVP_MD_CTX_md"; "got_EVP_MD_CTX_new";
   "got_EVP_MD_CTX_size"; "got_ctype_tolower_loc"; "got_free";
   "got_malloc"; "got_memcmp"; "got_memcpy"; "got_memmove"; "got_memset";
   "got_s2n_chacha20_poly1305"; "got_s2n_ecc_curve_secp256r1";
   "got_s2n_ecdsa_sha1"; "got_s2n_null_sig_scheme"; "got_s2n_rsa";
   "got_s2n_rsa_pkcs1_md5_sha1"; "got_s2n_rsa_pkcs1_sha1"; "got_strlen";
   "got_tls_get_addr"; "libs2n_data"; "libs2n_data_size"; "libs2n_size";
   "libs2n_tls_size"; "s2n_client_hello_recv";
   "s2n_config__client_hello_cb"; "s2n_config_size";
   "s2n_connection__actual_protocol_version";
   "s2n_connection__client_hello";
   "s2n_connection__client_hello__extensions";
   "s2n_connection__client_hello__sslv2";
   "s2n_connection__client_protocol_version";
   "s2n_connection__extension_requests_sent";
   "s2n_connection__handshake__handshake_type";
   "s2n_connection__handshake__io"; "s2n_connection__mode";
   "s2n_connection__server_protocol_version";
   "s2n_connection__session_id"; "s2n_connection__session_id_len";
   "s2n_connection_size"; "s2n_crypto_parameters_size";
   "s2n_evp_hash_digest"; "s2n_evp_hash_free"; "s2n_evp_hash_init";
   "s2n_evp_hash_update"; "s2n_mem_free_no_mlock_impl";
   "s2n_mem_malloc_no_mlock_impl"; "s2n_parsed_extensions_list_size";
   "tls_s2n_errno"];;

(* ------------------------------------------------------------------------- *)
(* The contents of the connection (as a number: the bytes of the struct,     *)
(* s2n_elp_bytes_gcc13_O2 c k l the l bytes at the offset k) after the parse *)
(* of the ClientHello h from the message at md: the numeric form of the      *)
(* postcondition of s2n_parse_client_hello_spec.ml (s2n_client_hello_fields, *)
(* s2n_parsed_extensions_list, s2n_pch_conn, s2n_pch_in), where the contents *)
(* c are those of the connection after the call, the struct ch of the hello  *)
(* is at the offset ch (s2n_connection__client_hello) and the bytes of the   *)
(* struct that the call does not describe (the padding of the entries of the *)
(* table) are not constrained.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_BLOB = new_definition
 `S2N_CHV2_BLOB (c:num) (off:num) (data:int64) (n:num) <=>
    word(s2n_elp_bytes_gcc13_O2 c off 8):int64 = data /\
    word(s2n_elp_bytes_gcc13_O2 c (off + 8) 4):int32 = word n /\
    s2n_elp_bytes_gcc13_O2 c (off + 12) 4 = 0 /\
    ~bit 0 (word(s2n_elp_bytes_gcc13_O2 c (off + 16) 1):byte)`;;

let S2N_CHV2_PEXT = define
 `S2N_CHV2_PEXT (c:num) (off:num) (data:int64) (t:int16,d:byte list) (w:num)
 <=>
    word(s2n_elp_bytes_gcc13_O2 c off 8):int64 = data /\
    word(s2n_elp_bytes_gcc13_O2 c (off + 8) 4):int32 = word(LENGTH d) /\
    s2n_elp_bytes_gcc13_O2 c (off + 12) 4 = 0 /\
    ~bit 0 (word(s2n_elp_bytes_gcc13_O2 c (off + 16) 1):byte) /\
    word(s2n_elp_bytes_gcc13_O2 c (off + 24) 2):int16 = t /\
    word(s2n_elp_bytes_gcc13_O2 c (off + 26) 2):int16 = word w /\
    s2n_elp_bytes_gcc13_O2 c (off + 28) 1 = 0`;;

let S2N_CHV2_PEL = new_definition
 `S2N_CHV2_PEL (c:num) (toff:num) (base:int64) (es:tls_exts) <=>
    (!j. j < LENGTH es /\ MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2
         ==> S2N_CHV2_PEXT c
              (toff + 32 * s2n_extension_id_gcc13_O2(FST(EL j es)))
              (word_add base
                (word(LENGTH(tls_list tls_extension (SUB_LIST(0,j) es)) +
                      4)))
              (EL j es)
              (LENGTH(FILTER
                (\e. MEM (FST e) s2n_supported_extensions_gcc13_O2)
                (SUB_LIST(0,j) es)))) /\
    (!k. k < 21 /\
         (!j. j < LENGTH es
              ==> ~(s2n_extension_id_gcc13_O2(FST(EL j es)) = k))
         ==> s2n_elp_bytes_gcc13_O2 c (toff + 32 * k) 32 = 0) /\
    word(s2n_elp_bytes_gcc13_O2 c (toff + 672) 8):int64 = base /\
    word(s2n_elp_bytes_gcc13_O2 c (toff + 680) 4):int32 =
    word(LENGTH(tls_list tls_extension es)) /\
    s2n_elp_bytes_gcc13_O2 c (toff + 684) 4 = 0 /\
    ~bit 0 (word(s2n_elp_bytes_gcc13_O2 c (toff + 688) 1):byte) /\
    word(s2n_elp_bytes_gcc13_O2 c (toff + 696) 2):int16 =
    word(LENGTH(FILTER (\e. MEM (FST e) s2n_supported_extensions_gcc13_O2)
                       es))`;;

let S2N_CHV2_FIELDS = define
 `S2N_CHV2_FIELDS (c:num) (ch:num) (md:int64)
    (ClientHello v r sid cs m e) <=>
    word(s2n_elp_bytes_gcc13_O2 c (ch + 832) 1):byte =
    word(10 * (val v DIV 256) + val v MOD 256) /\
    s2n_elp_bytes_gcc13_O2 c (ch + 24) 32 = num_of_bytelist r /\
    S2N_CHV2_BLOB c (ch + 784) (word_add md (word 35)) (LENGTH sid) /\
    S2N_CHV2_BLOB c (ch + 760) (word_add md (word(37 + LENGTH sid)))
     (2 * LENGTH cs) /\
    S2N_CHV2_BLOB c (ch + 808)
     (word_add md (word(38 + LENGTH sid + 2 * LENGTH cs))) (LENGTH m) /\
    (e = NONE
     ==> S2N_CHV2_PEL c (ch + 56)
          (word_add md (word(38 + LENGTH sid + 2 * LENGTH cs + LENGTH m)))
          []) /\
    (!es. e = SOME es
          ==> S2N_CHV2_PEL c (ch + 56)
               (word_add md
                 (word(40 + LENGTH sid + 2 * LENGTH cs + LENGTH m))) es)`;;

(* every blob of the struct with a nonzero size lies in the block (md,n)     *)

let S2N_CHV2_BLOB_IN = new_definition
 `S2N_CHV2_BLOB_IN (c:num) (off:num) (md:int64) (n:num) <=>
    ~(s2n_elp_bytes_gcc13_O2 c (off + 8) 4 = 0)
    ==> contained (word(s2n_elp_bytes_gcc13_O2 c off 8):int64,
                   s2n_elp_bytes_gcc13_O2 c (off + 8) 4) (md,n)`;;

let S2N_CHV2_IN = new_definition
 `S2N_CHV2_IN (c:num) (ch:num) (md:int64) (n:num) <=>
    S2N_CHV2_BLOB_IN c (ch + 784) md n /\
    S2N_CHV2_BLOB_IN c (ch + 760) md n /\
    S2N_CHV2_BLOB_IN c (ch + 808) md n /\
    (!k. k < 21 ==> S2N_CHV2_BLOB_IN c (ch + 56 + 32 * k) md n)`;;

(* The pieces of the connection that the parse leaves as they are: all but   *)
(* the session id with its length and the client protocol version (the 34    *)
(* bytes at 128), the read cursor of handshake.io (4 bytes at 1896) and the  *)
(* struct client_hello (840 bytes at 2752).                                  *)

let S2N_CHV2_PARSE_KEEP = new_definition
 `S2N_CHV2_PARSE_KEEP = [(0,128); (162,1734); (1900,852); (3592,688)]`;;

(* The entry of the table of extensions for the id k, as the comparison of   *)
(* the two ClientHellos of a retry sees it (its size with its bytes, and its *)
(* type): the first supported extension of the hello with that id, or zeros. *)

let S2N_CHV2_EXTENT = define
 `(S2N_CHV2_EXTENT (NONE:tls_exts option) (k:num) =
     (((word 0:int32),([]:byte list)),(word 0:int16))) /\
  (S2N_CHV2_EXTENT (SOME es) k =
     if (?j. j < LENGTH es /\ MEM (FST(EL j es))
     s2n_supported_extensions_gcc13_O2
            /\ s2n_extension_id_gcc13_O2(FST(EL j es)) = k)
     then (let j = (minimal j. j < LENGTH es /\
                  MEM (FST(EL j es)) s2n_supported_extensions_gcc13_O2 /\
                  s2n_extension_id_gcc13_O2(FST(EL j es)) = k) in
           (((word(LENGTH(SND(EL j es))):int32),SND(EL j es)),FST(EL j es)))
     else (((word 0:int32),([]:byte list)),(word 0:int16)))`;;

(* The view of a decoded ClientHello (as s2n_pch_view_gcc13_O2 of s2n_parse_ *)
(* client_hello_spec.ml reads it from the struct after the parse): the       *)
(* version number, the random, the session id, the cipher suites and the     *)
(* compression methods (each its size and bytes), the 21 entries.            *)

let S2N_CHV2_HVIEW = define
 `S2N_CHV2_HVIEW (ClientHello v r sid cs m e) =
    (s2n_pch_version_gcc13_O2 v,r,
     ((word(LENGTH sid):int32),sid),
     ((word(2 * LENGTH cs):int32),tls_list tls_u16 cs),
     ((word(LENGTH m):int32),m),
     (\k. if k < 21 then S2N_CHV2_EXTENT e k
          else (((word 0:int32),([]:byte list)),(word 0:int16))))`;;

(* The contents c0 of the connection after the parse of the message at md    *)
(* (a block of the allocator holding the wc - rc bytes l), from the contents *)
(* c0e before it: the fields of the hello h that the call stores (the state  *)
(* of the stuffer: the read cursor becomes the write cursor wc), the raw     *)
(* message (the growable blob at md of the size wc - rc), the session id and *)
(* the client protocol version, the flags byte fl of the hello (bit 4:       *)
(* parsed) as it is when s2n_process_client_hello is called, and every blob  *)
(* of the hello inside the block.                                            *)

let S2N_CHV2_PARSED = define
 `S2N_CHV2_PARSED (c0e:num) (c0:num) (md:int64) (n:num) (wc:int32)
    (fl:byte) (ClientHello v r sid cs m e) <=>
    ALL (\(k,l). s2n_elp_bytes_gcc13_O2 c0 k l =
                 s2n_elp_bytes_gcc13_O2 c0e k l) S2N_CHV2_PARSE_KEEP /\
    word(s2n_elp_bytes_gcc13_O2 c0 (s2n_connection__handshake__io + 24) 4):
     int32 = wc /\
    word(s2n_elp_bytes_gcc13_O2 c0 s2n_connection__session_id_len 1):byte =
    word(LENGTH sid) /\
    word(s2n_elp_bytes_gcc13_O2 c0 s2n_connection__client_protocol_version 1):
     byte =
    (if val(s2n_pch_version_gcc13_O2 v) <= 33
     then s2n_pch_version_gcc13_O2 v else word 33) /\
    s2n_elp_bytes_gcc13_O2 c0 s2n_connection__session_id (LENGTH sid) =
    num_of_bytelist sid /\
    S2N_CHV2_FIELDS c0 s2n_connection__client_hello md
     (ClientHello v r sid cs m e) /\
    word(s2n_elp_bytes_gcc13_O2 c0 s2n_connection__client_hello__sslv2 1):
     byte = fl /\
    word(s2n_elp_bytes_gcc13_O2 c0 s2n_connection__client_hello 8):int64 =
    md /\
    word(s2n_elp_bytes_gcc13_O2 c0 (s2n_connection__client_hello + 8) 4):
     int32 = word n /\
    word(s2n_elp_bytes_gcc13_O2 c0 (s2n_connection__client_hello + 12) 4):
     int32 = word n /\
    bit 0 (word(s2n_elp_bytes_gcc13_O2 c0
                 (s2n_connection__client_hello + 16) 1):byte) /\
    S2N_CHV2_IN c0 s2n_connection__client_hello md n /\
    ~(md = word 0)`;;

(* the data of the extension of type t in the extensions es of the hello     *)
(* (the first one of that type), empty if there is none                      *)

let S2N_CHV2_EXTD = define
 `(S2N_CHV2_EXTD (NONE:tls_exts option) (t:int16) = ([]:byte list)) /\
  (S2N_CHV2_EXTD (SOME es) t =
     if tls_find_ext t es = NONE then []
     else @d. tls_find_ext t es = SOME d)`;;

let S2N_CLIENT_HELLO_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!(conn:int64) (sec:int64) (mode:int32) (config:int64) (override:int64)
    (cpolicy:int64) (a_prefs:int64) (a_count:num) (a_sarr:int64)
    (a_sch:num->int64) (a_iana:num->int16) (a_hash:num->int32)
    (a_alg:num->int32) (a_minv:num->byte) (a_maxv:num->byte)
    (a_lnid:num->int16) (a_curve:num->int64) (a_cnid:num->int32) (fflags:byte)
    (fex:byte) (fwc:byte) (fem:num->int64) (fwm:num->int64) (dc:num->int64)
    (a_pk:num->int64) (a_ch:num->int64) (a_hd:num->int64) (a_hpt:num->int32)
    (a_hnid:num->int32) (pc:num) (returnaddress:int64) (stackpointer:int64)
    (tga:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num) (x29_init:int64)
    (x19_init:int64) (x20_init:int64) (psk:int64) (mn:int32) (la:(byte)list)
    (wire:int64) (cp:int64) (ncs:int16) (suites:int64) (boost:byte) (v:int16)
    (e:num->int16) (cs:num->int64) (csv:num->num) (svv:num->num)
    (fs:num->int64) (fc:num->int64) (ciph:num->int64) (rafn:num->int64)
    (cifn:num->int64) (hm:int32) (xa:int64) (xv:num) (mcf:int64) (fl8:byte)
    (csz:int32) (eph:num->byte) (mmf:int64) (ocs:int64) (map:int64) (slf:int64)
    (tlf:int64) (tl:int64) (tt:int64) (cap:num) (tbl:int64) (keys:num->byte
    list) (kp:num->int64) (mvr:int64#num->num)
    (mfound:(byte)list->bool) (mdata:(byte)list->int64)
    (mval:(byte)list->(byte)list) (nwf:int64) (dif:int64) (mdf:int64)
    (duf:int64) (szf:int64) (fnf:int64) (xff:int64) (fcf:int64)
    (mds:num->int64) (H:num->(byte)list->(byte)list) (ka:int64) (kl:num)
    (mdr:num->int64->num->(byte)list->bool) (ko:num->K)
    (kv:num->int64->kex_obj option) (m:num) (minb:byte)
    (gp:int64) (cnt:byte) (ids:int64) (idv:num) (n:num) (arr:int64)
    (tys:num->int64) (iana:num->int16) (resp:num->byte) (minv:num->int16)
    (recvf:num->int64) (mfn:num->int64) (wo:num->num) (wl:num->num) (msf:int64)
    (eccp:int64) (ecnt:byte) (ecurves:int64) (ecv:num->int64) (eids:num->int16)
    (sv0:byte) (ntab:num) (ver:num->int64) (ptab:num->int64) (ftab:num->byte)
    (mrv:num->byte) (pol:int64) (blocks:(int64#num)list) (cont:int64#num->num)
    (xl:num) (dv:num) (d:num->(byte)list) (R:num->num->num->num->num->bool)
    (E:num->num->num->num->num->bool) (mb:num->num->bool) (mw':num->num->num)
    (merr:num->num->num) (align:num) (alloc:H->num->int64#H) (free:H->int64->H)
    (fle:byte) (c0e:num) (actual0:byte) (cv0:byte) (htype0:int32) (cdata:int64)
    (csize:int32) (calloc:int32) (cg:byte) (bdata:int64) (bsize:int32)
    (rc:int32) (wc:int32) (l:(byte)list) (uint:byte) (vint:byte) (lv0:byte)
    (r0:(byte)list) (sid0:int32#(byte)list) (cs0:int32#(byte)list)
    (cm0:int32#(byte)list) (e0:num->(int32#(byte)list)#int16) (h:H) (h1:H)
    (h2:H) (p:int64) (fm:int64) (ff:int64) (mcpf:int64) (sk:num)
    (regions:(int64#num)list) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) (regions2:(int64#num)list)
    (heap_repr2:H->armstate->bool) (live2:H->(int64#num)list).
     pol = (if override = word 0 then cpolicy else override) /\
     aligned 4096 (word pc:int64) /\
     pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     memset_contract msf ea el ev /\
     65760 <= val stackpointer /\
     val stackpointer + 96 <= 2 EXP 64 /\
     ~(conn = word 0) /\
     val conn + s2n_connection_size <= 2 EXP 64 /\
     ALLPAIRS nonoverlapping [word 0, 4096; word pc, libs2n_size; word(pc +
     libs2n_data), libs2n_data_size; ea, el; xa, xl; tlsb, libs2n_tls_size; ka,
     kl; word_sub stackpointer (word 65760), 65760; conn, s2n_connection_size]
     regions /\
     ALL (nonoverlapping (word_sub stackpointer (word 65760), 65760)) [word 0,
     4096; word pc, libs2n_size; word(pc + libs2n_data), libs2n_data_size; ea,
     el; xa, xl; tlsb, libs2n_tls_size; ka, kl; conn, s2n_connection_size] /\
     ALL (nonoverlapping (tlsb, libs2n_tls_size)) [word 0, 4096; word pc,
     libs2n_size; word(pc + libs2n_data), libs2n_data_size; ea, el; xa, xl; ka,
     kl; conn, s2n_connection_size] /\
     ALL (nonoverlapping (ka, kl)) [word 0, 4096; word pc, libs2n_size; word(pc
     + libs2n_data), libs2n_data_size; ea, el; xa, xl; conn,
     s2n_connection_size] /\
     ALL (nonoverlapping (conn, s2n_connection_size)) [word 0, 4096; word pc,
     libs2n_size; word(pc + libs2n_data), libs2n_data_size; ea, el; xa, xl] /\
     S2N_CHV2_STATICD pc (arr, 8 * n) /\
     (forall j. j < n ==> S2N_CHV2_STATICD pc (tys j, 40)) /\
     ALL (nonoverlapping (stackpointer, 64)) [word 0, 4096; word pc,
     libs2n_size; word(pc + libs2n_data), libs2n_data_size; ea, el; xa, xl;
     tlsb, libs2n_tls_size; ka, kl; conn, s2n_connection_size] /\
     ALLPAIRS nonoverlapping [stackpointer, 64] regions /\
     (~(sec = word 0) ==> MEM (sec, s2n_crypto_parameters_size) (live h)) /\
     (~(sec = word 0) ==> MEM (sec, s2n_crypto_parameters_size) blocks) /\
     ~(word_add ocs (word 24) = word 0) /\
     contained (config, s2n_config_size) (xa, xl) /\
     ALL (S2N_CHV2_FOREIGN pc blocks sec) (S2N_CHV2_READSET override cpolicy
     pol a_prefs a_count a_sarr a_sch a_curve dc a_ch a_hd psk ocs
     (s2n_map_pieces_gcc13_O2 map cap tbl keys kp mdata mval) gp cnt
     ids) /\
     (forall k. mfound k ==> S2N_CHV2_FOREIGN pc blocks sec (mdata k, 32)) /\
     s2n_cipher_suite_from_iana_memcmp_contract mcf ea el ev /\
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
     (~((word_subword csz (1, 16):int16) = word 0) ==> ~(wire = word 0)) /\
     (~(wire = word 0) ==> val wire + (val ((word_subword csz (1, 16):int16)) +
     1) * 2 <= 2 EXP 64) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> ~(config = word 0) /\ ~(override
     = word 0 /\ cpolicy = word 0) /\ ~(cp = word 0)) /\
     ~(sec = word 0) /\
     ~bit 5 fl8 /\
     a_count < 256 /\
     ~(config = word 0) /\
     ~(mode = word 1) /\
     LENGTH la = 2 /\
     s2n_alpns_strlen_contract slf ea el ev /\
     s2n_bctl_tolower_loc_contract tlf ea el ev tl tt /\
     s2n_fcm_lookup_regs_contract_gcc13_O2 pc 4096 tga mcf nwf dif mdf duf
     szf fnf xff fcf mds H ka kl mdr (\m. (ko m,kv m)) tlsb ea el ev /\
     s2n_map_regs_gcc13_O2 H map cap tbl keys kp mfound mdata mval mvr /\
     (forall k. mfound k ==> LENGTH (mval k) = 32 /\ nonoverlapping (mdata k,
     32) (word_add conn (word 1440), 64)) /\
     ~(override = word 0 /\ cpolicy = word 0) /\
     (~(eccp = word 0) ==> S2N_CHV2_STATIC pc (eccp, 16) /\ S2N_CHV2_STATIC pc
     (ecurves, 8 * val ecnt) /\ (forall i. i < val ecnt ==> S2N_CHV2_STATIC pc
     (ecv i, 2))) /\
     ~(ocs = word 0) /\
     ver ntab = word 0 /\
     (forall i. i < ntab ==> ~(ver i = word 0)) /\
     ntab <= 216 /\
     ~(pol = word 0) /\
     (~(conn = word 0) /\ ~(sec = word 0) ==> S2N_CHV2_STATICD pc (word_add pol
     (word 8), 8) /\ S2N_CHV2_STATICD pc (cp, 24) /\ S2N_CHV2_STATICD pc
     (suites, 8 * val ncs) /\ (forall i. i < val ncs ==>
     ~(cs i = word 0) /\ ~(s2n_sca_eff_gcc13_O2 (word 0:byte) cs csv i = word
     0) /\ S2N_CHV2_STATICD pc (cs i, 104) /\
     S2N_CHV2_STATICD pc (s2n_sca_eff_gcc13_O2 (word 0:byte) cs csv i, 104) /\
     (~(s2n_sca_kex_gcc13_O2
     (s2n_sca_effv_gcc13_O2 (word 0:byte) csv svv i) = word 0) ==>
     S2N_CHV2_STATICD pc (word_add (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
     (word 0:byte) csv svv i)) (word 24), 16)) /\
     (~(s2n_sca_ra_gcc13_O2 (s2n_sca_effv_gcc13_O2 (word 0:byte) csv svv i) =
     word 0) ==> S2N_CHV2_STATICD pc (s2n_sca_ra_gcc13_O2
     (s2n_sca_effv_gcc13_O2 (word 0:byte) csv svv i), 8))) /\
     (forall i. i < 36 /\ ~(rafn i = word 0) ==> S2N_CHV2_STATICD pc (rafn i,
     8))) /\
     (forall i. i < val ncs ==> ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
     (word 0:byte) csv svv i) = word (pc + data_s2n_rsa))) /\
     (forall i. i < val ncs /\ ~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2
     (word 0:byte) csv svv i) = word 0) ==> S2N_CHV2_STATIC pc
     (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 (word 0:byte) csv svv i), 1))
     /\
     (forall i. i < val ncs ==> val (s2n_sca_eff_gcc13_O2 (word 0:byte) cs csv
     i) + 104 <= 2 EXP 64) /\
     (forall t. t < 4 ==> (fem t = word 0 \/ fem t = dc t) /\ (fwm t = word 0
     \/ fwm t = dc t)) /\
     (forall k t. mfound k /\ t < 4 ==> S2N_CHV2_MAPPTR (mval k) t = word 0 \/
     S2N_CHV2_MAPPTR (mval k) t = dc t) /\
     ALL (nonoverlapping (word_add stackpointer (word 64), 32)) [word 0, 4096;
     word pc, libs2n_size; word(pc + libs2n_data), libs2n_data_size; ea, el;
     xa, xl; tlsb, libs2n_tls_size; ka, kl; conn, s2n_connection_size] /\
     ALLPAIRS nonoverlapping [word_add stackpointer (word 64), 32] regions /\
     sk + 1296 <= 65824 /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     memcpy_contract mcpf ea el ev /\
     alloc h (val(word_sub wc rc)) = (p, h1) /\
     h2 = (if cdata = word 0 then (if wc = rc then h else h1) else free (if wc
     = rc then h else h1) cdata) /\
     ALL (\(a, n). val a + n < 2 EXP 64) regions /\
     ALLPAIRS nonoverlapping [word 0, 1; word pc, libs2n_size; word(pc +
     libs2n_data), libs2n_data_size; ea, el; tlsb, libs2n_tls_size; word_add
     (word_sub stackpointer (word(sk + 1296))) (word 64), sk + 1296] regions /\
     ALL (nonoverlapping (word_add (word_sub stackpointer (word(sk + 1296)))
     (word 64), sk + 1296)) [word 0, 1; word pc, libs2n_size; word(pc +
     libs2n_data), libs2n_data_size; ea, el; tlsb, libs2n_tls_size] /\
     (~(conn = word 0) ==> ~(mode = word 1) /\ val conn + s2n_connection_size
     <= 2 EXP 64 /\ ALL (nonoverlapping (conn, s2n_connection_size)) regions /\
     ALL (nonoverlapping (conn, s2n_connection_size)) [word 0, 1; word pc,
     libs2n_size; word(pc + libs2n_data), libs2n_data_size; ea, el; tlsb,
     libs2n_tls_size; word_add (word_sub stackpointer (word(sk + 1296))) (word
     64), sk + 1296] /\ (~s2n_pch_hrr_gcc13_O2 actual0 mode cv0 sv0 htype0 ==>
     ~bit 5 fle) /\ (cdata = word 0 ==> csize = word 0 /\ calloc = word 0) /\
     (~(cdata = word 0) ==> s2n_pch_hrr_gcc13_O2 actual0 mode cv0 sv0 htype0 /\
     bit 0 cg /\ MEM (cdata, val calloc) (live h) /\ val csize <= val calloc)
     /\ (~(wc = rc) ==> val rc <= val wc /\ val wc <= val bsize /\ val bdata +
     val bsize <= 2 EXP 64 /\ EX (contained (bdata, val bsize)) (live h))) /\
     ~(sec = cdata) /\
     ~bit 2 fle /\ ~bit 4 fle /\ ~bit 5 fle /\
     (!b. MEM b blocks ==> MEM b (live h) /\ ~(FST b = cdata)) /\
     regions2 = alloc_ib_carve p (val(word_sub wc rc)) regions /\ heap_repr2 =
     alloc_ib_repr heap_repr live p (val(word_sub wc rc)) /\ live2 =
     alloc_ib_live live p /\
     fl8 = word_or (word_or (if s2n_pch_hrr_gcc13_O2 actual0 mode cv0 sv0
     htype0 then word 0 else fle) (word 16)) (if s2n_pch_hrr_gcc13_O2 actual0
     mode cv0 sv0 htype0 \/ bit 1 fle then word 0 else word 2) /\
     (!hv hr hsid hcs hcm hes hrest. s2n_get_client_hello_gcc13_O2 l =
     SOME((ClientHello hv hr hsid hcs hcm hes), hrest) ==> ~(hes = NONE) /\
     (!k. k < LENGTH hcs ==> e k = EL k hcs) /\ v = EL 0 hcs /\ (!j. j < n ==>
     d j = S2N_CHV2_EXTD hes (iana j)) /\ (!c0. S2N_CHV2_PARSED c0e c0 p
     (val(word_sub wc rc)) wc fl8 (ClientHello hv hr hsid hcs hcm hes) ==>
     (!cci ccx pt. cci = (if s2n_sps_supports_tls13_gcc13_O2 pol ntab ptab ftab
     cp ncs mrv then c0 else s2n_prch_splice_gcc13_O2 c0 0 4280 [162, 2, (if
     val sv0 <= 33 then val sv0 else 33) + 256 * (if val sv0 <= 33 then val sv0
     else 33)]) /\ ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600, 8, val (if
     ecnt = word 0 then word 0 else if exists i. i < val ecnt /\ eids i = word
     23 then word (pc + data_s2n_ecc_curve_secp256r1) else ecv 0)] /\ pt =
     s2n_elp_bytes_gcc13_O2 ccx 2808 704 ==> (!i mm cx. i < n /\
     s2n_elg_reach_gcc13_O2 T iana resp minv wo wl mw' mb R pt ccx m i mm cx
     ==> (~(s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt i)
     (s2n_extension_id_gcc13_O2(iana i)) = word 0) ==>
     s2n_extension_recv_recv_gcontract_gcc13_O2 (recvf i) 65536 pc tga mmf msf
     tlsb ea el ev xa xl xv dv ka kl ko regions2 heap_repr2 live2 conn cx (d i)
     (R i cx) (E i cx)) /\ (s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana
     pt i) (s2n_extension_id_gcc13_O2(iana i)) = word 0 ==>
     s2n_extension_is_missing_if_missing_gcontract_gcc13_O2 (mfn i) 256 pc
     tga mmf msf tlsb ea el ev xa xl xv dv conn cx
     (word_add conn (word(wo i))) (wl i)
     (s2n_elp_bytes_gcc13_O2 cx (wo i) (wl i)) (mb i cx) (mw' i cx) (merr i
     cx))) /\ (~((word_add conn (word
     s2n_connection__client_hello__extensions)) = word 0) ==>
     ~(p = word 0) ==> val (word_add
     conn (word s2n_connection__client_hello__extensions)) +
     s2n_parsed_extensions_list_size <= 2 EXP 64 /\ ALL (nonoverlapping
     ((word_add conn (word s2n_connection__client_hello__extensions)),
     s2n_parsed_extensions_list_size)) regions2 /\ ALL (nonoverlapping
     ((word_add conn (word s2n_connection__client_hello__extensions)),
     s2n_parsed_extensions_list_size)) [word 0, 4096; word pc, libs2n_size;
     word(pc + libs2n_data), libs2n_data_size; word_sub stackpointer (word
     65760), 65760; stackpointer, 64; tlsb, libs2n_tls_size; ea, el; xa, xl;
     ka, kl] /\ ALL (nonoverlapping (arr, 8 * n)) [word_sub stackpointer (word
     65760), 65760; stackpointer, 64; tlsb, libs2n_tls_size; ka, kl; conn,
     s2n_connection_size; (word_add conn (word
     s2n_connection__client_hello__extensions)),
     s2n_parsed_extensions_list_size] /\ ALL (nonoverlapping (arr, 8 * n))
     regions2 /\ (!j. j < n ==> ~(tys j = word 0) /\ ~(recvf j = word 0) /\
     ~(mfn j = word 0) /\ MEM (iana j) s2n_supported_extensions_gcc13_O2 /\ ALL
     (nonoverlapping (tys j, 40)) [word_sub stackpointer (word 65760), 65760;
     stackpointer, 64; tlsb, libs2n_tls_size; ka, kl; conn,
     s2n_connection_size; (word_add conn (word
     s2n_connection__client_hello__extensions)),
     s2n_parsed_extensions_list_size] /\ ALL (nonoverlapping (tys j, 40))
     regions2 /\ wo j + wl j <= s2n_connection_size /\ (wo j + wl j <=
     s2n_connection__extension_requests_sent \/
     s2n_connection__extension_requests_sent + 9 <= wo j) /\ (wo j + wl j <=
     s2n_connection__client_hello__extensions \/
     s2n_connection__client_hello__extensions + s2n_parsed_extensions_list_size
     <= wo j) /\ (s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2(iana j))
     = word 0 ==> val(s2n_elp_psize_gcc13_O2 pt (s2n_extension_id_gcc13_O2(iana
     j))) = 0) /\ val(s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2(iana
     j))) + val(s2n_elp_psize_gcc13_O2 pt (s2n_extension_id_gcc13_O2(iana j)))
     < 2 EXP 64 /\ ALL (nonoverlapping (s2n_elp_pdata_gcc13_O2 pt
     (s2n_extension_id_gcc13_O2(iana j)), val(s2n_elp_psize_gcc13_O2 pt
     (s2n_extension_id_gcc13_O2(iana j))))) [word pc, libs2n_size; word(pc +
     libs2n_data), libs2n_data_size; word_sub stackpointer (word 65760), 65760;
     stackpointer, 64; tlsb, libs2n_tls_size; ea, el; xa, xl; ka, kl; conn,
     s2n_connection_size; (word_add conn (word
     s2n_connection__client_hello__extensions)),
     s2n_parsed_extensions_list_size; tys j, 40] /\ ALL (nonoverlapping
     (s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2(iana j)),
     val(s2n_elp_psize_gcc13_O2 pt (s2n_extension_id_gcc13_O2(iana j)))))
     regions2)) /\ word (s2n_elp_bytes_gcc13_O2 c0 1504 1) = fex /\ word
     (s2n_elp_bytes_gcc13_O2 c0 1505 1) = fwc /\ word (s2n_elp_bytes_gcc13_O2
     c0 8 8) = config /\ word (s2n_elp_bytes_gcc13_O2 c0 176 8) = sec /\ word
     (s2n_elp_bytes_gcc13_O2 c0 3586 1) = fl8 /\ word (s2n_elp_bytes_gcc13_O2
     c0 3512 8) = wire /\ word (s2n_elp_bytes_gcc13_O2 c0 3520 4) = csz /\ word
     (s2n_elp_bytes_gcc13_O2 c0 16 8) = override /\ word
     (s2n_elp_bytes_gcc13_O2 c0 1592 8) = psk /\ word (s2n_elp_bytes_gcc13_O2
     c0 92 4) = mode /\ word (s2n_elp_bytes_gcc13_O2 c0 2032 4) = mn /\ (forall
     t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 c0 (1440 + 8 * t) 8) = fem t) /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 c0 (1472 + 8 * t) 8) =
     fwm t) /\ (~(eccp = word 0) ==> (forall m' ccp. s2n_elg_reach_gcc13_O2 T
     iana resp minv wo wl mw' mb R pt ccx m n m' ccp ==> s2n_erg_keeps_gcc13_O2
     S2N_CHV2_KEEPS_LIST ccx ccp /\ word_and (word (s2n_elp_bytes_gcc13_O2 ccp
     0 4):int32) (word S2N_CHV2_WORD_KEEP) = word_and (word
     (s2n_elp_bytes_gcc13_O2 ccx 0 4):int32) (word S2N_CHV2_WORD_KEEP) /\
     mdr m' = mdr m /\
     (forall (sn:(byte)list) (flg:int32) (cv1:byte) (sv1:byte) (rf:byte)
     (htype2:int32) (a_cur:int64) (a_ptype:int32) (av0:byte) (sm:int32)
     (eds:int32) (sc:int64) (skg:int64) (skm:int64) (scv:int64) (cc:int64)
     (ckg:int64) (ckm:int64) (ckc:int64) (p0:int64) (p1:int64) (p2:int64)
     (p3:int64) (a_ss:(int16)list) (c1:num) (c2:num) (vmin:byte) (vact:byte)
     (d0:int16) (d1:int16) (d2:int16) (d3:int16) (cid:int16) (kd:num)
     (x2:int64). (LENGTH sn = 256 /\ num_of_bytelist sn =
     s2n_elp_bytes_gcc13_O2 ccp 2128 256) /\ word (s2n_elp_bytes_gcc13_O2 ccp 0
     4) = flg /\ word (s2n_elp_bytes_gcc13_O2 ccp 161 1) = cv1 /\ word
     (s2n_elp_bytes_gcc13_O2 ccp 162 1) = sv1 /\ word (s2n_elp_bytes_gcc13_O2
     ccp 2056 1) = rf /\ s2n_elp_bytes_gcc13_O2 ccp 912 3368 = c2 /\ word
     (s2n_elp_bytes_gcc13_O2 ccp 2028 4) = htype2 /\ word
     (s2n_elp_bytes_gcc13_O2 ccp 1416 8) = a_cur /\ word
     (s2n_elp_bytes_gcc13_O2 ccp 1152 4) = a_ptype /\ word
     (s2n_elp_bytes_gcc13_O2 ccp 163 1) = av0 /\ s2n_elp_bytes_gcc13_O2 ccp 4
     900 = c1 /\ word (s2n_elp_bytes_gcc13_O2 ccp 2060 4) = sm /\ word
     (s2n_elp_bytes_gcc13_O2 ccp 4120 4) = eds /\ word (s2n_elp_bytes_gcc13_O2
     ccp 600 8) = sc /\ word (s2n_elp_bytes_gcc13_O2 ccp 664 8) = skg /\ word
     (s2n_elp_bytes_gcc13_O2 ccp 672 8) = skm /\ word (s2n_elp_bytes_gcc13_O2
     ccp 752 8) = scv /\ word (s2n_elp_bytes_gcc13_O2 ccp 648 8) = cc /\ word
     (s2n_elp_bytes_gcc13_O2 ccp 768 8) = ckg /\ word (s2n_elp_bytes_gcc13_O2
     ccp 776 8) = ckm /\ word (s2n_elp_bytes_gcc13_O2 ccp 856 8) = ckc /\ word
     (s2n_elp_bytes_gcc13_O2 ccp 616 8) = p0 /\ word (s2n_elp_bytes_gcc13_O2
     ccp (616 + 8) 8) = p1 /\ word (s2n_elp_bytes_gcc13_O2 ccp (616 + 16) 8) =
     p2 /\ word (s2n_elp_bytes_gcc13_O2 ccp (616 + 24) 8) = p3 /\
     s2n_elp_bytes_gcc13_O2 ccp 1412 1 = LENGTH a_ss /\ (forall i. i < LENGTH
     a_ss ==> word (s2n_elp_bytes_gcc13_O2 ccp (1156 + 2 * i) 2) = EL i a_ss)
     /\ vmin = (if val sv1 <= val cv1 then sv1 else cv1) /\ vact = (if val av0
     <= 33 then vmin else av0) /\ d0 = S2N_CHV2_CURID ecnt ecv eids p0 /\ d1 =
     S2N_CHV2_CURID ecnt ecv eids p1 /\ d2 = S2N_CHV2_CURID ecnt ecv eids p2 /\
     d3 = S2N_CHV2_CURID ecnt ecv eids p3 /\ cid = S2N_CHV2_CURID ecnt ecv eids
     cc /\ (s2n_sks_kind_gcc13_O2 ((sc = word 0 <=> skg = word 0) \/ config =
     word 0 \/ override = word 0 /\ cpolicy = word 0) ckg ckm skg (~(gp = word
     0) /\ s2n_sks_index_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt) < val
     cnt) cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val
     cnt)) = kd) /\ (s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3
     (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt)) = x2) ==>
     LENGTH a_ss <= 128 /\ (exists i. i < 256 /\ EL i sn = word 0) /\ (exists
     i. i < 256 /\ (s2n_elp_bytes_gcc13_O2 ccp 2384 256 DIV 2 EXP (8 * i)) MOD
     256 = 0) /\ val av0 = 34 /\ ALL (\p. p = word 0 \/ (exists i. i < val ecnt
     /\ p = ecv i)) [p0; p1; p2; p3; cc] /\ (exists r b cr. (~(conn = word 0)
     /\ ~(sec = word 0) ==> (forall i. i < val ncs ==> (~(s2n_sca_kex_gcc13_O2
     (s2n_sca_effv_gcc13_O2 vact csv svv i) = word 0) /\ ~(fs i = word 0) ==>
     s2n_kex_supported_callback_contract_gcc13_O2 (fs i) 512 pc tga tlsb ea el
     ev (s2n_sca_eff_gcc13_O2 vact cs csv i) (s2n_sca_effv_gcc13_O2 vact csv
     svv i) conn (if val av0 <= 33 then s2n_prch_splice_gcc13_O2 c1 0 900 [159,
     1, val vmin] else s2n_prch_splice_gcc13_O2 c1 0 900 [596, 8, val (if kd =
     1 \/ kd = 2 then word 0 else if kd = 3 then cc else if kd = 4 then x2 else
     sc); 660, 16, val (if kd = 1 then ckg else if kd = 3 \/ kd = 4 then word 0
     else skg) + 2 EXP 64 * val (if kd = 1 then ckm else if kd = 3 then word 0
     else skm); 748, 8, val (if kd = 1 then ckc else if kd = 3 then word 0 else
     scv)]) (s2n_prch_splice_gcc13_O2 (if val av0 <= 33 then c2 else
     s2n_prch_splice_gcc13_O2 c2 0 3368 [1116, 4, val (if ~(kd = 0 \/ kd = 1 \/
     kd = 3) then word_or htype2 (word 16) else htype2); 1148, 4, val (if ~(kd
     = 0 \/ kd = 1 \/ kd = 3) then word 2 else sm); 3208, 4, val (if ~(kd = 0
     \/ kd = 1 \/ kd = 3) then if eds = word 1 then word 4 else eds else eds)])
     0 3368 [528, 66, S2N_CHV2_FNMC_WIN sn mfound mval (s2n_elp_bytes_gcc13_O2
     ccp 1440 66)]) xa 0 0 (r i) (b i)) /\
     (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 vact csv svv i) = word 0)
     /\ ~(fc i = word 0) ==> s2n_kex_configure_callback_contract_gcc13_O2 (fc
     i) 512 pc tga tlsb ea el ev (s2n_sca_eff_gcc13_O2 vact cs csv i)
     (s2n_sca_effv_gcc13_O2 vact csv svv i) conn (if val av0 <= 33 then
     s2n_prch_splice_gcc13_O2 c1 0 900 [159, 1, val vmin] else
     s2n_prch_splice_gcc13_O2 c1 0 900 [596, 8, val (if kd = 1 \/ kd = 2 then
     word 0 else if kd = 3 then cc else if kd = 4 then x2 else sc); 660, 16,
     val (if kd = 1 then ckg else if kd = 3 \/ kd = 4 then word 0 else skg) + 2
     EXP 64 * val (if kd = 1 then ckm else if kd = 3 then word 0 else skm);
     748, 8, val (if kd = 1 then ckc else if kd = 3 then word 0 else scv)])
     (s2n_prch_splice_gcc13_O2 (if val av0 <= 33 then c2 else
     s2n_prch_splice_gcc13_O2 c2 0 3368 [1116, 4, val (if ~(kd = 0 \/ kd = 1 \/
     kd = 3) then word_or htype2 (word 16) else htype2); 1148, 4, val (if ~(kd
     = 0 \/ kd = 1 \/ kd = 3) then word 2 else sm); 3208, 4, val (if ~(kd = 0
     \/ kd = 1 \/ kd = 3) then if eds = word 1 then word 4 else eds else eds)])
     0 3368 [528, 66, S2N_CHV2_FNMC_WIN sn mfound mval (s2n_elp_bytes_gcc13_O2
     ccp 1440 66)]) xa 0 0 (cr i)))))))))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_hello_recv) /\
               read X30 s = returnaddress /\
               read SP s = word_add stackpointer (word 96) /\
               read X0 s = conn /\
               read X19 s = x19_init /\
               read X20 s = x20_init /\
               read X29 s = x29_init /\
               read (memory :> bytes (conn, s2n_connection_size)) s = c0e /\
               (~(conn = word 0) ==> read (memory :> bytes8(word_add conn (word
               s2n_connection__actual_protocol_version))) s = actual0 /\ read
               (memory :> bytes32(word_add conn (word s2n_connection__mode))) s
               = mode /\ read (memory :> bytes8(word_add conn (word
               s2n_connection__client_protocol_version))) s = cv0 /\ read
               (memory :> bytes8(word_add conn (word
               s2n_connection__server_protocol_version))) s = sv0 /\ read
               (memory :> bytes32(word_add conn (word
               s2n_connection__handshake__handshake_type))) s = htype0 /\ read
               (memory :> bytes8(word_add conn (word
               s2n_connection__client_hello__sslv2))) s = fle /\ read (memory
               :> bytes64(word_add conn (word s2n_connection__client_hello))) s
               = cdata /\ read (memory :> bytes32(word_add conn
               (word(s2n_connection__client_hello + 8)))) s = csize /\ read
               (memory :> bytes32(word_add conn
               (word(s2n_connection__client_hello + 12)))) s = calloc /\ read
               (memory :> bytes8(word_add conn
               (word(s2n_connection__client_hello + 16)))) s = cg /\ read
               (memory :> bytes64(word_add conn (word
               s2n_connection__handshake__io))) s = bdata /\ read (memory :>
               bytes32(word_add conn (word(s2n_connection__handshake__io +
               8)))) s = bsize /\ read (memory :> bytes32(word_add conn
               (word(s2n_connection__handshake__io + 24)))) s = rc /\ read
               (memory :> bytes32(word_add conn
               (word(s2n_connection__handshake__io + 28)))) s = wc /\ read
               (memory :> bytelist(word_add bdata (word(val rc)), val(word_sub
               wc rc))) s = l /\ (s2n_pch_hrr_gcc13_O2 actual0 mode cv0 sv0
               htype0 ==> s2n_pch_view_gcc13_O2 (word_add conn (word
               s2n_connection__client_hello)) (read memory s) = (lv0, r0, sid0,
               cs0, cm0, e0) /\ s2n_pch_in_gcc13_O2 (word_add conn (word
               s2n_connection__client_hello)) cdata (val csize) (read memory
               s))) /\
               read (memory :> bytes8 (word(pc + data_s2n_in_unit_test_value)))
               s = uint /\
               read (memory :> bytes8 (word(pc +
               data_s2n_in_integ_test_value))) s = vint /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcpf /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s = word 1
               /\
               (read (memory :> bytes64 (word (pc + data_extension_lists))) s =
               arr /\ read (memory :> bytes8 (word (pc + 1048896))) s = word n)
               /\
               (forall j. j < n ==> read (memory :> bytes64 (word_add arr (word
               (8 * j)))) s = tys j /\ read (memory :> bytes16 (tys j)) s =
               iana j /\ read (memory :> bytes8 (word_add (tys j) (word 2))) s
               = resp j /\ read (memory :> bytes16 (word_add (tys j) (word 4)))
               s = minv j /\ read (memory :> bytes64 (word_add (tys j) (word
               16))) s = recvf j /\ read (memory :> bytes64 (word_add (tys j)
               (word 32))) s = mfn j) /\
               (forall i. i < 60 ==> read (memory :> bytes8 (word (pc +
               data_s2n_extension_ianas_to_ids + i))) s = word
               (s2n_extension_id_gcc13_O2 (word i))) /\
               read (memory :> bytes64 (word (pc + got_tls_get_addr))) s = tga
               /\
               read (memory :> bytes64 (word (pc + got_memmove))) s = mmf /\
               read (memory :> bytes64 (word (pc + got_memset))) s = msf /\
               read (memory :> bytes8 (word (pc +
               data_s_s2n_stack_traces_enabled))) s = word 0 /\
               read (memory :> bytes (ea, el)) s = ev /\
               read (memory :> bytes8 pol) s = minb /\
               read (memory :> bytes64 (word_add config (word 16))) s = map /\
               s2n_map_in_gcc13_O2 map cap tbl keys kp mdata mval mvr s /\
               read (memory :> bytes64 (word (pc + got_strlen))) s = slf /\
               read (memory :> bytes64 (word (pc + got_ctype_tolower_loc))) s =
               tlf /\
               read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 8))) s =
               word (pc + s2n_evp_hash_init) /\
               read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 16))) s
               = word (pc + s2n_evp_hash_update) /\
               read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 24))) s
               = word (pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64 (word (pc + data_s2n_evp_hash + 48))) s
               = word (pc + s2n_evp_hash_free) /\
               read (memory :> bytes (word (pc + data_s2n_evp_mds), 72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes64 (word (pc + got_memcmp))) s = mcf /\
               read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64 (word (pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_md))) s = mdf
               /\
               read (memory :> bytes64 (word (pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64 (word (pc + got_EVP_DigestFinal_ex))) s
               = fnf /\
               read (memory :> bytes64 (word (pc + got_EVP_DigestFinalXOF))) s
               = xff /\
               read (memory :> bytes64 (word (pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes (ka, kl)) s = m /\
               read (memory :> bytes64 sec) s = ocs /\
               read (memory :> bytelist (word_add ocs (word 24), 2)) s = la /\
               read (memory :> bytes64 (word (pc + got_s2n_chacha20_poly1305)))
               s = word (pc + data_s2n_chacha20_poly1305) /\
               read (memory :> bytes64 (word_add config (word 96))) s = cpolicy
               /\
               read (memory :> bytes64 (word_add pol (word 8))) s = cp /\
               read (memory :> bytes16 cp) s = ncs /\
               read (memory :> bytes64 (word_add cp (word 8))) s = suites /\
               read (memory :> bytes8 (word_add cp (word 16))) s = boost /\
               (~(psk = word 0) ==> read (memory :> bytes32 (word_add psk (word
               56))) s = hm) /\
               read (memory :> bytes (xa, xl)) s = xv /\
               (forall t. t < 3 ==> read (memory :> bytes64 (word_add config
               (word (24 + 8 * t)))) s = dc t) /\
               s2n_sca_data_gcc13_O2 pc (val ncs) suites (word 0:byte) cs csv
               svv fs fc ciph rafn cifn s /\
               read (memory :> bytes8 config) s = fflags /\
               (forall t. t < 4 ==> read (memory :> bytes64 (word_add config
               (word (24 + 8 * t)))) s = dc t) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> read (memory :>
               bytes64 (word_add pol (word 24))) s = a_prefs) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
               0) ==> read (memory :> bytes8 a_prefs) s = word a_count) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
               0) ==> read (memory :> bytes64 (word_add a_prefs (word 8))) s =
               a_sarr) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
               0) ==> (forall i. i < a_count ==> read (memory :> bytes64
               (word_add a_sarr (word (8 * i)))) s = a_sch i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
               0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
               (memory :> bytes16 (a_sch i)) s = a_iana i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
               0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
               (memory :> bytes32 (word_add (a_sch i) (word 16))) s = a_hash
               i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
               0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
               (memory :> bytes32 (word_add (a_sch i) (word 20))) s = a_alg i))
               /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
               0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
               (memory :> bytes8 (word_add (a_sch i) (word 24))) s = a_minv i))
               /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
               0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
               (memory :> bytes8 (word_add (a_sch i) (word 25))) s = a_maxv i))
               /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
               0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
               (memory :> bytes16 (word_add (a_sch i) (word 26))) s = a_lnid
               i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
               0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
               (memory :> bytes64 (word_add (a_sch i) (word 32))) s = a_curve
               i)) /\
               (~(override = word 0 /\ cpolicy = word 0) ==> ~(a_prefs = word
               0) ==> (forall i. i < a_count ==> ~(a_sch i = word 0) ==> read
               (memory :> bytes32 (word_add (a_curve i) (word 4))) s = a_cnid
               i)) /\
               (forall t. t < 4 /\ ~(dc t = word 0) ==> read (memory :> bytes64
               (dc t)) s = a_ch t) /\
               (forall t. t < 4 /\ ~(dc t = word 0) ==> read (memory :> bytes64
               (word_add (dc t) (word 8))) s = a_pk t) /\
               (forall t. t < 4 /\ ~(dc t = word 0) ==> ~(a_ch t = word 0) ==>
               read (memory :> bytes64 (word_add (a_ch t) (word 8))) s = a_hd
               t) /\
               (forall t. t < 4 /\ ~(dc t = word 0) ==> ~(a_ch t = word 0) ==>
               ~(a_hd t = word 0) ==> read (memory :> bytes32 (a_hd t)) s =
               a_hpt t) /\
               (forall t. t < 4 /\ ~(dc t = word 0) ==> ~(a_ch t = word 0) ==>
               ~(a_hd t = word 0) ==> read (memory :> bytes32 (word_add (a_hd
               t) (word 64))) s = a_hnid t) /\
               read (memory :> bytes64 (word (pc + got_s2n_rsa))) s = word (pc
               + data_s2n_rsa) /\
               read (memory :> bytes64 (word (pc + got_s2n_null_sig_scheme))) s
               = word (pc + data_s2n_null_sig_scheme) /\
               read (memory :> bytes64 (word (pc +
               got_s2n_rsa_pkcs1_md5_sha1))) s = word (pc +
               data_s2n_rsa_pkcs1_md5_sha1) /\
               read (memory :> bytes64 (word (pc + got_s2n_ecdsa_sha1))) s =
               word (pc + data_s2n_ecdsa_sha1) /\
               read (memory :> bytes64 (word (pc + got_s2n_rsa_pkcs1_sha1))) s
               = word (pc + data_s2n_rsa_pkcs1_sha1) /\
               (forall j. j < val ncs ==> read (memory :> bytes
               (s2n_sca_eff_gcc13_O2 (word 0:byte) cs csv j, 104)) s =
               s2n_sca_effv_gcc13_O2 (word 0:byte) csv svv j) /\
               (forall j. j < val ncs /\ ~(s2n_sca_kex_gcc13_O2
               (s2n_sca_effv_gcc13_O2 (word 0:byte) csv svv j) = word 0) ==>
               read (memory :> bytes8 (s2n_sca_kex_gcc13_O2
               (s2n_sca_effv_gcc13_O2 (word 0:byte) csv svv j))) s = eph j) /\
               (read (memory :> bytes64 (word_add pol (word 48))) s = gp) /\
               (~(gp = word 0) ==> read (memory :> bytes8 gp) s = cnt) /\
               (~(gp = word 0) ==> read (memory :> bytes64 (word_add gp (word
               8))) s = ids) /\
               (~(gp = word 0) ==> read (memory :> bytes (ids, 2 * val cnt)) s
               = idv) /\
               (~(eccp = word 0) ==> read (memory :> bytes8 eccp) s = ecnt /\
               read (memory :> bytes64 (word_add eccp (word 8))) s = ecurves /\
               (forall i. i < val ecnt ==> read (memory :> bytes64 (word_add
               ecurves (word (8 * i)))) s = ecv i /\ read (memory :> bytes16
               (ecv i)) s = eids i)) /\
               read (memory :> bytes64 (word (pc +
               got_s2n_ecc_curve_secp256r1))) s = word (pc +
               data_s2n_ecc_curve_secp256r1) /\
               read (memory :> bytes64 (word_add pol (word 40))) s = eccp /\
               (forall i. i <= ntab ==> read (memory :> bytes64 (word (pc +
               data_security_policy_selection + 24 * i))) s = ver i) /\
               (forall i. i < ntab ==> read (memory :> bytes64 (word (pc +
               data_security_policy_selection + 24 * i + 8))) s = ptab i /\
               read (memory :> bytes8 (word (pc +
               data_security_policy_selection + 24 * i + 16))) s = ftab i) /\
               (forall j. j < val ncs ==> read (memory :> bytes64 (word_add
               suites (word (8 * j)))) s = cs j /\ read (memory :> bytes8
               (word_add (cs j) (word 100))) s = mrv j) /\
               read (memory :> bytes64 (word_add conn (word 8))) s = config /\
               read (memory :> bytes64 (word_add conn (word 16))) s = override
               /\
               read (memory :> bytes64 (word_add conn (word 176))) s = sec /\
               read (memory :> bytes8 (word_add conn (word 162))) s = sv0 /\
               read (memory :> bytes(word(pc + libs2n_data), libs2n_data_size))
               s = dv /\
               read (memory :> bytes64 (word_add config (word
               s2n_config__client_hello_cb))) s = word 0 /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. (exists m1. read (memory :> bytes(ka, kl)) s = m1 /\ ko m1 = ko
          m) /\ ((read PC s = returnaddress /\ read SP s = word_add
          stackpointer (word 96) /\ read X30 s = returnaddress /\ read X19 s =
          x19_init /\ read X20 s = x20_init /\ read X29 s = x29_init /\ read X0
          s = word 0xffffffff /\ (exists h3. heap_repr h3 s /\ (forall b. MEM b
          blocks ==> MEM b (live h3))) /\ S2N_CHV2_KEPT blocks cont sec s) \/
          (exists (hv:int16) (hr:(byte)list) (hsid:(byte)list)
          (hcs:(int16)list) (hcm:(byte)list) (hes:tls_exts option)
          (hrest:(byte)list) c0 cci ccx pt. s2n_get_client_hello_gcc13_O2 l =
          SOME((ClientHello hv hr hsid hcs hcm hes), hrest) /\ S2N_CHV2_PARSED
          c0e c0 p (val(word_sub wc rc)) wc fl8 (ClientHello hv hr hsid hcs hcm
          hes) /\ read (memory :> bytelist(p, val(word_sub wc rc))) s =
          S2N_CHV2_ERASED l /\ (s2n_pch_hrr_gcc13_O2 actual0 mode cv0 sv0
          htype0 ==> s2n_pch_retry_ok_gcc13_O2 (bit 0 uint \/ bit 0 vint) (lv0,
          r0, sid0, cs0, cm0, e0) (S2N_CHV2_HVIEW (ClientHello hv hr hsid hcs
          hcm hes))) /\ cci = (if s2n_sps_supports_tls13_gcc13_O2 pol ntab ptab
          ftab cp ncs mrv then c0 else s2n_prch_splice_gcc13_O2 c0 0 4280 [162,
          2, (if val sv0 <= 33 then val sv0 else 33) + 256 * (if val sv0 <= 33
          then val sv0 else 33)]) /\ ccx = s2n_prch_splice_gcc13_O2 cci 0 4280
          [600, 8, val (if ecnt = word 0 then word 0 else if exists i. i < val
          ecnt /\ eids i = word 23 then word (pc +
          data_s2n_ecc_curve_secp256r1) else ecv 0)] /\ pt =
          s2n_elp_bytes_gcc13_O2 ccx 2808 704 /\ (exists h1. heap_repr2 h1 s /\
          (forall b. MEM b blocks ==> MEM b (live2 h1))) /\ S2N_CHV2_KEPT
          blocks cont sec s /\ (if eccp = word 0 then read PC s = returnaddress
          /\ read SP s = word_add stackpointer (word 96) /\ read X30 s =
          returnaddress /\ read X19 s = x19_init /\ read X20 s = x20_init /\
          read X29 s = x29_init /\ read X0 s = word 4294967295 /\ read (memory
          :> bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
          S2N_ERR_NULL else ((read PC s = returnaddress /\ read SP s = word_add
          stackpointer (word 96) /\ read X30 s = returnaddress /\ read X19 s =
          x19_init /\ read X20 s = x20_init /\ read X29 s = x29_init /\ read X0
          s = word 0xffffffff /\ (exists i mm cx e. i < n /\
          s2n_elg_reach_gcc13_O2 T iana resp minv wo wl mw' mb R pt ccx m i mm
          cx /\ read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s
          = word e /\ (exists m1. read (memory :> bytes(ka, kl)) s = m1 /\
          s2n_elg_error_gcc13_O2 iana resp minv merr mb E pt i mm cx m1 e))) \/
          (exists m' ccp. s2n_elg_reach_gcc13_O2 T iana resp minv wo wl mw' mb
          R pt ccx m n m' ccp /\ (exists m1.
          read (memory :> bytes(ka, kl)) s = m1 /\ kv m1 = kv m' /\
          (forall q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m1 q a bs))
          /\ (exists
          (sn:(byte)list) (flg:int32) (cv1:byte)
          (sv1:byte) (rf:byte) (htype2:int32) (a_cur:int64) (a_ptype:int32)
          (av0:byte) (sm:int32) (eds:int32) (sc:int64) (skg:int64) (skm:int64)
          (scv:int64) (cc:int64) (ckg:int64) (ckm:int64) (ckc:int64) (p0:int64)
          (p1:int64) (p2:int64) (p3:int64) (a_ss:(int16)list) (c1:num) (c2:num)
          (vmin:byte) (vact:byte) (d0:int16) (d1:int16) (d2:int16) (d3:int16)
          (cid:int16) (kd:num) (x2:int64) (win2:num) (fex6:byte) (fwc6:byte)
          (fem6:num->int64) (fwm6:num->int64) (flg6:int32) (flg1:int32)
          (res_a:num#int64) (res_v:num#int64) (r:num->int32) (b:num->byte)
          (cr:num->int32). (LENGTH sn = 256 /\ num_of_bytelist sn =
          s2n_elp_bytes_gcc13_O2 ccp 2128 256) /\ word (s2n_elp_bytes_gcc13_O2
          ccp 0 4) = flg /\ word (s2n_elp_bytes_gcc13_O2 ccp 161 1) = cv1 /\
          word (s2n_elp_bytes_gcc13_O2 ccp 162 1) = sv1 /\ word
          (s2n_elp_bytes_gcc13_O2 ccp 2056 1) = rf /\ s2n_elp_bytes_gcc13_O2
          ccp 912 3368 = c2 /\ word (s2n_elp_bytes_gcc13_O2 ccp 2028 4) =
          htype2 /\ word (s2n_elp_bytes_gcc13_O2 ccp 1416 8) = a_cur /\ word
          (s2n_elp_bytes_gcc13_O2 ccp 1152 4) = a_ptype /\ word
          (s2n_elp_bytes_gcc13_O2 ccp 163 1) = av0 /\ s2n_elp_bytes_gcc13_O2
          ccp 4 900 = c1 /\ word (s2n_elp_bytes_gcc13_O2 ccp 2060 4) = sm /\
          word (s2n_elp_bytes_gcc13_O2 ccp 4120 4) = eds /\ word
          (s2n_elp_bytes_gcc13_O2 ccp 600 8) = sc /\ word
          (s2n_elp_bytes_gcc13_O2 ccp 664 8) = skg /\ word
          (s2n_elp_bytes_gcc13_O2 ccp 672 8) = skm /\ word
          (s2n_elp_bytes_gcc13_O2 ccp 752 8) = scv /\ word
          (s2n_elp_bytes_gcc13_O2 ccp 648 8) = cc /\ word
          (s2n_elp_bytes_gcc13_O2 ccp 768 8) = ckg /\ word
          (s2n_elp_bytes_gcc13_O2 ccp 776 8) = ckm /\ word
          (s2n_elp_bytes_gcc13_O2 ccp 856 8) = ckc /\ word
          (s2n_elp_bytes_gcc13_O2 ccp 616 8) = p0 /\ word
          (s2n_elp_bytes_gcc13_O2 ccp (616 + 8) 8) = p1 /\ word
          (s2n_elp_bytes_gcc13_O2 ccp (616 + 16) 8) = p2 /\ word
          (s2n_elp_bytes_gcc13_O2 ccp (616 + 24) 8) = p3 /\
          s2n_elp_bytes_gcc13_O2 ccp 1412 1 = LENGTH a_ss /\ (forall i. i <
          LENGTH a_ss ==> word (s2n_elp_bytes_gcc13_O2 ccp (1156 + 2 * i) 2) =
          EL i a_ss) /\ vmin = (if val sv1 <= val cv1 then sv1 else cv1) /\
          vact = (if val av0 <= 33 then vmin else av0) /\ d0 = S2N_CHV2_CURID
          ecnt ecv eids p0 /\ d1 = S2N_CHV2_CURID ecnt ecv eids p1 /\ d2 =
          S2N_CHV2_CURID ecnt ecv eids p2 /\ d3 = S2N_CHV2_CURID ecnt ecv eids
          p3 /\ cid = S2N_CHV2_CURID ecnt ecv eids cc /\ (s2n_sks_kind_gcc13_O2
          ((sc = word 0 <=> skg = word 0) \/ config = word 0 \/ override = word
          0 /\ cpolicy = word 0) ckg ckm skg (~(gp = word 0) /\
          s2n_sks_index_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt) < val
          cnt) cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv
          (val cnt)) = kd) /\ (s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3
          (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt)) = x2)
          /\ win2 = S2N_CHV2_FNMC_WIN sn mfound mval (s2n_elp_bytes_gcc13_O2
          ccp 1440 66) /\ word (s2n_elp_bytes_gcc13_O2 win2 64 1) = fex6 /\
          word (s2n_elp_bytes_gcc13_O2 win2 65 1) = fwc6 /\ (forall t. t < 4
          ==> word (s2n_elp_bytes_gcc13_O2 win2 (8 * t) 8) = fem6 t) /\ (forall
          t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 win2 (32 + 8 * t) 8) = fwm6
          t) /\ flg6 = S2N_CHV2_FNMC_W0 sn mfound flg (s2n_elp_bytes_gcc13_O2
          ccp 1440 66) /\ flg1 = (if s2n_sca_listed_gcc13_O2 e (val
          ((word_subword csz (1, 16):int16))) (word 255) then word_or flg6
          (word 8) else flg6) /\ res_a = s2n_prch_res_gcc13_O2 pc wire
          ((word_subword csz (1, 16):int16)) ncs av0 psk hm fex6 fwc6 fem6 fwm6
          dc cs csv svv r b cr fs fc ciph boost v rafn cifn e /\ res_v =
          s2n_prch_res_gcc13_O2 pc wire ((word_subword csz (1, 16):int16)) ncs
          vmin psk hm fex6 fwc6 fem6 fwm6 dc cs csv svv r b cr fs fc ciph boost
          v rafn cifn e /\ (~(conn = word 0) /\ ~(sec = word 0) ==> (forall i.
          i < val ncs ==> (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 vact
          csv svv i) = word 0) /\ ~(fs i = word 0) ==>
          s2n_kex_supported_callback_contract_gcc13_O2 (fs i) 512 pc tga tlsb
          ea el ev (s2n_sca_eff_gcc13_O2 vact cs csv i) (s2n_sca_effv_gcc13_O2
          vact csv svv i) conn (if val av0 <= 33 then s2n_prch_splice_gcc13_O2
          c1 0 900 [159, 1, val vmin] else s2n_prch_splice_gcc13_O2 c1 0 900
          [596, 8, val (if kd = 1 \/ kd = 2 then word 0 else if kd = 3 then cc
          else if kd = 4 then x2 else sc); 660, 16, val (if kd = 1 then ckg
          else if kd = 3 \/ kd = 4 then word 0 else skg) + 2 EXP 64 * val (if
          kd = 1 then ckm else if kd = 3 then word 0 else skm); 748, 8, val (if
          kd = 1 then ckc else if kd = 3 then word 0 else scv)])
          (s2n_prch_splice_gcc13_O2 (if val av0 <= 33 then c2 else
          s2n_prch_splice_gcc13_O2 c2 0 3368 [1116, 4, val (if ~(kd = 0 \/ kd =
          1 \/ kd = 3) then word_or htype2 (word 16) else htype2); 1148, 4, val
          (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word 2 else sm); 3208, 4, val
          (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then if eds = word 1 then word 4
          else eds else eds)]) 0 3368 [528, 66, S2N_CHV2_FNMC_WIN sn mfound
          mval (s2n_elp_bytes_gcc13_O2 ccp 1440 66)]) xa 0 0 (r i) (b i)) /\
          (~(s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 vact csv svv i) = word
          0) /\ ~(fc i = word 0) ==>
          s2n_kex_configure_callback_contract_gcc13_O2 (fc i) 512 pc tga tlsb
          ea el ev (s2n_sca_eff_gcc13_O2 vact cs csv i) (s2n_sca_effv_gcc13_O2
          vact csv svv i) conn (if val av0 <= 33 then s2n_prch_splice_gcc13_O2
          c1 0 900 [159, 1, val vmin] else s2n_prch_splice_gcc13_O2 c1 0 900
          [596, 8, val (if kd = 1 \/ kd = 2 then word 0 else if kd = 3 then cc
          else if kd = 4 then x2 else sc); 660, 16, val (if kd = 1 then ckg
          else if kd = 3 \/ kd = 4 then word 0 else skg) + 2 EXP 64 * val (if
          kd = 1 then ckm else if kd = 3 then word 0 else skm); 748, 8, val (if
          kd = 1 then ckc else if kd = 3 then word 0 else scv)])
          (s2n_prch_splice_gcc13_O2 (if val av0 <= 33 then c2 else
          s2n_prch_splice_gcc13_O2 c2 0 3368 [1116, 4, val (if ~(kd = 0 \/ kd =
          1 \/ kd = 3) then word_or htype2 (word 16) else htype2); 1148, 4, val
          (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word 2 else sm); 3208, 4, val
          (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then if eds = word 1 then word 4
          else eds else eds)]) 0 3368 [528, 66, S2N_CHV2_FNMC_WIN sn mfound
          mval (s2n_elp_bytes_gcc13_O2 ccp 1440 66)]) xa 0 0 (cr i)))) /\ (if
          s2n_prch_sel_ok_gcc13_O2 sc skg kd sm then if val cv1 < val minb then
          read PC s = returnaddress /\ read SP s = word_add stackpointer (word
          96) /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
          X20 s = x20_init /\ read X29 s = x29_init /\ read X0 s = word
          4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
          tls_s2n_errno))) s = word S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED else
          if s2n_prch_quic_gcc13_O2 flg config fflags /\ val av0 <= 33 then
          read PC s = returnaddress /\ read SP s = word_add stackpointer (word
          96) /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
          X20 s = x20_init /\ read X29 s = x29_init /\ read X0 s = word
          4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
          tls_s2n_errno))) s = word S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED else
          (read PC s = returnaddress /\ read SP s = word_add stackpointer (word
          96) /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
          X20 s = x20_init /\ read X29 s = x29_init) /\ S2N_CHV2_PIECES conn
          (s2n_prch_splice_gcc13_O2 c1 0 900 [596, 8, val (if kd = 1 \/ kd = 2
          then word 0 else if kd = 3 then cc else if kd = 4 then x2 else sc);
          660, 16, val (if kd = 1 then ckg else if kd = 3 \/ kd = 4 then word 0
          else skg) + 2 EXP 64 * val (if kd = 1 then ckm else if kd = 3 then
          word 0 else skm); 748, 8, val (if kd = 1 then ckc else if kd = 3 then
          word 0 else scv)]) (s2n_prch_splice_gcc13_O2 c2 0 3368 [1116, 4, val
          (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word_or htype2 (word 16) else
          htype2); 1148, 4, val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word 2
          else sm); 3208, 4, val (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then if eds
          = word 1 then word 4 else eds else eds)]) s /\ ((~(HD sn = word 0) /\
          read X0 s = word 0xffffffff) \/ read (memory :> bytes(word_add conn
          (word 1440), 66)) s = win2 /\ (if val cv1 < val sv1 /\
          s2n_sca_listed_gcc13_O2 e (val ((word_subword csz (1, 16):int16)))
          (word 22016) then read X0 s = word 4294967295 /\ read (memory :>
          bytes32 (word_add tlsb (word tls_s2n_errno))) s = word
          S2N_ERR_FALLBACK_DETECTED else if s2n_sca_listed_gcc13_O2 e (val
          ((word_subword csz (1, 16):int16))) (word 255) /\ bit 3 rf then read
          X0 s = word 4294967295 /\ read (memory :> bytes32 (word_add tlsb
          (word tls_s2n_errno))) s = word S2N_ERR_BAD_MESSAGE else if FST res_a
          = 1 then read X0 s = word 4294967295 /\ read (memory :> bytes32
          (word_add tlsb (word tls_s2n_errno))) s = word S2N_ERR_NULL else if
          FST res_a = 2 then read X0 s = word 4294967295 else if FST res_a = 0
          then exists j. j < val ncs /\ SND res_a = s2n_sca_eff_gcc13_O2 av0 cs
          csv j /\ read (memory :> bytes64 sec) s = SND res_a /\ read (memory
          :> bytes32 conn) s = flg1 /\ (if (33 < val
          (s2n_connection_protocol_version_gcc13_O2 av0 mode cv1 sv1) /\ bit 4
          (if ~(kd = 0 \/ kd = 1 \/ kd = 3) then word_or htype2 (word 16) else
          htype2)) /\ (0 < val mn /\ val mn < 2 EXP 31) /\ ~(la = tls_u16
          (s2n_sca_iana_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j))) then
          read X0 s = word 4294967295 /\ read (memory :> bytes32 (word_add tlsb
          (word tls_s2n_errno))) s = word S2N_ERR_BAD_MESSAGE else if ~(psk =
          word 0) then read X0 s = word 0 else if ~(s2n_prch_sa_err_gcc13_O2 pc
          av0 mode a_ptype config override cpolicy a_prefs a_count a_iana (\i.
          s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2 ((word_subword flg1 (0,
          8):byte)) \/ ~(config = word 0) /\ bit 1 fflags) mode (word
          (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j) 40 4))
          (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j)) (eph j)
          (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6 t) (fwm6 t) (dc t))
          a_pk a_ch a_hd a_hpt a_hnid (a_sch i) (a_minv i) (a_maxv i) (a_hash
          i) (a_alg i) (a_lnid i) (a_cnid i)) a_ss = NONE) then read X0 s =
          word 4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
          tls_s2n_errno))) s = word (s2n_prch_code_gcc13_O2
          (s2n_prch_sa_err_gcc13_O2 pc av0 mode a_ptype config override cpolicy
          a_prefs a_count a_iana (\i. s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2
          ((word_subword flg1 (0, 8):byte)) \/ ~(config = word 0) /\ bit 1
          fflags) mode (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0
          csv svv j) 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0
          csv svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6
          t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch i) (a_minv i)
          (a_maxv i) (a_hash i) (a_alg i) (a_lnid i) (a_cnid i)) a_ss)) else
          s2n_prch_sa_stored_gcc13_O2 pc av0 (word (s2n_sca_field_gcc13_O2
          (s2n_sca_effv_gcc13_O2 av0 csv svv j) 40 4)) mode a_ptype a_count
          a_sch a_iana (\i. s2n_sig_scheme_ok_gcc13_O2 av0 (bit 2
          ((word_subword flg1 (0, 8):byte)) \/ ~(config = word 0) /\ bit 1
          fflags) mode (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0
          csv svv j) 40 4)) (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0
          csv svv j)) (eph j) (\t. s2n_compatible_cert_gcc13_O2 fex6 fwc6 (fem6
          t) (fwm6 t) (dc t)) a_pk a_ch a_hd a_hpt a_hnid (a_sch i) (a_minv i)
          (a_maxv i) (a_hash i) (a_alg i) (a_lnid i) (a_cnid i)) a_ss (read
          (memory :> bytes64 (word_add conn (word 1416))) s) /\
          s2n_prch_sc_post_gcc13_O2 pc conn (read (memory :> bytes64 (word_add
          conn (word 1416))) s) (read (memory :> bytes32 (word_add (read
          (memory :> bytes64 (word_add conn (word 1416))) s) (word 20))) s)
          fex6 fwc6 fem6 fwm6 dc tlsb s) else read X0 s = word 4294967295 /\
          read (memory :> bytes32 (word_add tlsb (word tls_s2n_errno))) s =
          word S2N_ERR_CIPHER_NOT_SUPPORTED)) else read PC s = returnaddress /\
          read SP s = word_add stackpointer (word 96) /\ read X30 s =
          returnaddress /\ read X19 s = x19_init /\ read X20 s = x20_init /\
          read X29 s = x29_init /\ read X0 s = word 4294967295 /\ (if sc = word
          0 <=> skg = word 0 then read (memory :> bytes32 (word_add tlsb (word
          tls_s2n_errno))) s = word S2N_ERR_INVALID_SUPPORTED_GROUP_STATE else
          if kd = 0 then read (memory :> bytes32 (word_add tlsb (word
          tls_s2n_errno))) s = word S2N_ERR_NULL else read (memory :> bytes32
          (word_add tlsb (word tls_s2n_errno))) s = word
          S2N_ERR_SAFETY)))))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X19;
          X20; X29; X30; SP] ,, MAYCHANGE [memory :> bytes(word_sub
          stackpointer (word 65760), 65856); memory :> bytes(conn,
          s2n_connection_size); memory :> bytes(sec, 8); memory :> bytes(tlsb,
          libs2n_tls_size); memory :> bytes(ka, kl)] ,, MAYCHANGE (MAP (\r.
          memory :> bytes r) regions))`;;

let S2N_CLIENT_HELLO_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_HELLO_RECV_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
