(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_process_client_hello(conn) in the image for the generalized chain of  *)
(* the extensions (TO BE PROVED: the statement is assumed, as the others of  *)
(* this directory; the plan of its proof is in the report of its author).    *)
(* The function is that of s2n_process_client_hello_spec.ml, to which this   *)
(* statement adds what the handler of the ClientHello needs and the          *)
(* committed statement does not give. In order: 1. the server and actual     *)
(* protocol versions are those of the server if the policy does not support  *)
(* TLS 1.3; 2. the negotiated curve becomes NULL, secp256r1 or the first     *)
(* curve of the ECC preferences (S2N_ERR_NULL if the preferences are NULL);  *)
(* 3. the extensions of the ClientHello are processed                        *)
(* (s2n_extension_list_process: the receive callbacks of the types that the  *)
(* client sent, in the order of the library's table, and the checks of those *)
(* that are missing); 4. for a TLS 1.3 handshake the key exchange group is   *)
(* chosen (s2n_extensions_server_key_share_select) and otherwise the actual  *)
(* version becomes the lower of the server's and the client's; 5. the        *)
(* minimum version of the policy and QUIC are checked; 6. the server name of *)
(* the connection is matched against the certificates of the configuration   *)
(* (s2n_conn_find_name_matching_certs: for an empty name nothing happens,    *)
(* for another one the domain-name map is looked up and the 66 bytes of the  *)
(* matches and bit 5 of the first word are written), and the IANA value of   *)
(* the current cipher suite is kept; 7. the cipher suite is chosen; 8. for   *)
(* the second ClientHello it must be that of the first; 9. unless a PSK was  *)
(* chosen, the signature scheme and the certificate are chosen. The result   *)
(* is 0, or -1 with the error of the place where the function ended. It uses *)
(* 64 bytes of stack for its frame and 65760 below them for its callees.     *)
(*                                                                           *)
(* WHAT THE STATEMENT SAYS (changes from the committed one). (a) The         *)
(* callbacks of the extensions are those of the generalized contract         *)
(* (s2n_extension_recv_gen_spec.ml: they allocate, call AWS-LC, use 65536    *)
(* bytes of stack and may fail): the post of step 3 is a relation, some      *)
(* (m',ccp) reachable (s2n_elg_reach_gcc13_O2), and the ghosts of the tail   *)
(* (sn, flg, cv1, ..., kd, x2) are bound inside that quantifier: universally *)
(* in the antecedent, with the facts that the callbacks keep the complement  *)
(* of their writes (S2N_CHV2_KEEPS_LIST and the bits of the first word       *)
(* S2N_CHV2_WORD_KEEP: 3221 bytes in scope, for a configuration that does    *)
(* not accept the maximum fragment length extension: GAP-MFL of the          *)
(* invariant) and the facts that follow for the hello of the scope (val av0  *)
(* = 34, the curve pointers, the callbacks of the key exchange of the        *)
(* suites); existentially in the post. (b) A non-empty server name (B4):     *)
(* step 6 calls the keep statement of s2n_conn_find_name_matching_certs:     *)
(* S2N_CHV2_FNMC_WIN and _W0 give the window and the first word, the window  *)
(* kept where the name is not in the map. (c) The heap: the model (regions,  *)
(* align, heap_repr, live, alloc, free) has the connection, the block of the *)
(* message and the configuration (xa,xl) apart from the regions; the blocks  *)
(* that are passed keep their contents but the 8 bytes at sec                *)
(* (S2N_CHV2_KEPT) and AWS-LC's region keeps the decoder ko. (d) What is     *)
(* read through pointers is a list of regions (S2N_CHV2_READSET: the policy, *)
(* the preferences, the schemes, the default certificates, the PSK, the      *)
(* pieces of the domain-name map), each in the image or in a block of the    *)
(* passed list and apart from the 8 bytes written (S2N_CHV2_FOREIGN); the    *)
(* configuration is inside the region (xa,xl) of the callbacks, which is     *)
(* apart from the regions (the lift carves the block of the configuration    *)
(* out of the model); the structures of the static policy are in the image   *)
(* (S2N_CHV2_STATIC: code, read-only data or writable data), but those that  *)
(* s2n_set_cipher_as_tls_server reads (the pointer to the cipher             *)
(* preferences, the preferences, the suites, the key exchange and record     *)
(* algorithm structures) are in the writable data (S2N_CHV2_STATICD), as are *)
(* the array of the extension types and the types (arr, tys j). (e) The post *)
(* gives the pieces of the connection that are left (S2N_CHV2_PIECES)        *)
(* besides the choices and the errors of the committed one. (f) The          *)
(* apartness facts cover every region that a store or a call of the function *)
(* can write: its frame (stackpointer,64), the stack window of 65760 bytes   *)
(* below it, the thread-local block, AWS-LC's region and the connection,     *)
(* each apart from the image, the first page, the regions of the allocator   *)
(* and (for the table of the extensions, the types and the data of the       *)
(* entries) the lists of the callee. (g) The decoder kv of the key objects   *)
(* of AWS-LC (crypto_kex_contracts.ml): the contract of the call of          *)
(* s2n_map_lookup is the committed one                                       *)
(* (s2n_fcm_lookup_regs_contract_gcc13_O2) for the decoder that is the pair  *)
(* of ko and kv, so that the callee s2n_conn_find_name_matching_certs, which *)
(* is generic in the decoder, keeps both, and the post says that the         *)
(* contents m1 of AWS-LC's region at the end have the decoder kv of the      *)
(* contents m' at the end of the extensions: the key that the key share      *)
(* callback stores for the client is not changed by the calls after the      *)
(* extensions (the invariant s2n_int_kex reads it).                          *)
(*                                                                           *)
(* WHERE THE INVARIANT GIVES EACH GROUP: as in                               *)
(* s2n_client_hello_recv_gen_spec.ml (the groups B-01 to B-03, B-05 to B-16, *)
(* B-20 to B-25 are those of this statement); the facts about the connection *)
(* at the entry are those of the state of s2n_client_hello_recv after its    *)
(* parse: the lift derives them there from the parse's post.                 *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_spec.ml";;
needs
"arm/proofs/s2n_tls/gcc13_O2/s2n_conn_find_name_matching_certs_keep_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_list_process_gen_spec.ml";;
needs
"arm/proofs/s2n_tls/gcc13_O2/s2n_extension_is_missing_gcontract_spec.ml";;
needs "arm/proofs/utils/alloc_contract.ml";;
needs "arm/proofs/s2n_tls/crypto_kex_contracts.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["S2N_ERR_CIPHER_NOT_SUPPORTED"; "S2N_ERR_FALLBACK_DETECTED";
   "S2N_ERR_INVALID_SUPPORTED_GROUP_STATE"; "S2N_ERR_NULL";
   "S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED"; "S2N_ERR_SAFETY";
   "data_extension_lists"; "data_s2n_chacha20_poly1305";
   "data_s2n_ecc_curve_secp256r1"; "data_s2n_ecdsa_sha1";
   "data_s2n_evp_hash"; "data_s2n_evp_mds";
   "data_s2n_extension_ianas_to_ids"; "data_s2n_null_sig_scheme";
   "data_s2n_rsa"; "data_s2n_rsa_pkcs1_md5_sha1";
   "data_s2n_rsa_pkcs1_sha1"; "data_s_s2n_stack_traces_enabled";
   "data_security_policy_selection"; "got_EVP_DigestFinalXOF";
   "got_EVP_DigestFinal_ex"; "got_EVP_DigestInit_ex";
   "got_EVP_DigestUpdate"; "got_EVP_MD_CTX_free"; "got_EVP_MD_CTX_md";
   "got_EVP_MD_CTX_new"; "got_EVP_MD_CTX_size"; "got_ctype_tolower_loc";
   "got_memcmp"; "got_memmove"; "got_memset";
   "got_s2n_chacha20_poly1305"; "got_s2n_ecc_curve_secp256r1";
   "got_s2n_ecdsa_sha1"; "got_s2n_null_sig_scheme"; "got_s2n_rsa";
   "got_s2n_rsa_pkcs1_md5_sha1"; "got_s2n_rsa_pkcs1_sha1"; "got_strlen";
   "got_tls_get_addr"; "libs2n_data"; "libs2n_data_size"; "libs2n_size";
   "libs2n_tls_size"; "s2n_config_size";
   "s2n_connection__client_hello__extensions";
   "s2n_connection__extension_requests_sent"; "s2n_connection_size";
   "s2n_crypto_parameters_size"; "s2n_evp_hash_digest";
   "s2n_evp_hash_free"; "s2n_evp_hash_init"; "s2n_evp_hash_update";
   "s2n_parsed_extensions_list_size"; "s2n_process_client_hello";
   "tls_s2n_errno"];;

(* ------------------------------------------------------------------------- *)
(* The helper definitions of the statement.                                  *)
(* ------------------------------------------------------------------------- *)

(* The bytes of the connection that the receive callbacks of the extensions  *)
(* and the functions for the missing extensions (the 20 types of the         *)
(* ClientHello list) leave as they were, as (offset,length) pieces, for a    *)
(* configuration without tickets, QUIC, selection callback for PSKs (s2n_   *)
(* cfg_ok) and without the maximum fragment length extension (accept_mfl     *)
(* clear: a scope condition of the design that s2n_cfg_ok does not read yet; *)
(* the callback of that extension would otherwise reallocate the buffer out  *)
(* at 1752, in a second ClientHello) and a connection with no PSK and no     *)
(* QUIC: the complement of the bytes that they write (their statements and   *)
(* their disassembly give the writes: the versions at 161 and 163, the curve *)
(* slots at 600 to 663 and 664 to 679, 752, 768 to 871 and 872 to 903, the   *)
(* extension of the PQ kem 1008, the signature schemes 1156 to 1412, the     *)
(* mode of the PSKs 1600, the alert 1857, the handshake type, the state      *)
(* machine and the fragment length 2028 to 2071, the fragment code 2088, the *)
(* name 2128, the protocol 2384, 2640, 2672 and the early data state 4120;   *)
(* the first word is kept but for its bits 3, 4, 12 and 16, S2N_CHV2_WORD_   *)
(* KEEP), plus the chosen PSK 1592, which the callback of the PSKs stores    *)
(* as NULL when the list of PSKs is empty and it was NULL, and minus the     *)
(* bytes that the loop around the callbacks writes: the bitmaps of the       *)
(* requests and responses received (83 to 88) and the byte of each of the 21 *)
(* entries of the table of parsed extensions that says that it is processed  *)
(* (2836 + 32 * id). 3221 bytes.                                             *)

let S2N_CHV2_KEEPS_LIST = new_definition
 `S2N_CHV2_KEEPS_LIST =
    [(3,80); (89,72); (162,1); (164,436); (608,8); (680,72); (760,8);
     (904,104); (1020,136); (1413,173); (1588,12); (1604,253); (1858,170);
     (2032,28); (2066,22); (2089,39); (2644,28); (2676,160); (2837,31);
     (2869,31); (2901,31); (2933,31); (2965,31); (2997,31); (3029,31);
     (3061,31); (3093,31); (3125,31); (3157,31); (3189,31); (3221,31);
     (3253,31); (3285,31); (3317,31); (3349,31); (3381,31); (3413,31);
     (3445,31); (3477,643); (4124,156)]`;;

(* the bits of the first word of the connection that the callbacks keep:     *)
(* all but the bits 3 (secure renegotiation), 4 (EC point formats), 12      *)
(* (extended master secret) and 16 (next protocol negotiation)              *)

let S2N_CHV2_WORD_KEEP = new_definition
 `S2N_CHV2_WORD_KEEP = 4294897639`;;

(* the region (p,n), empty if p is NULL *)

let S2N_CHV2_BLK = new_definition
 `S2N_CHV2_BLK (p:int64) (n:num) : int64#num =
    (p, if p = word 0 then 0 else n)`;;

(* the 16-bit code that the curve at x has in the ECC preferences *)

let S2N_CHV2_CURID = new_definition
 `S2N_CHV2_CURID (ecnt:byte) (ecv:num->int64) (eids:num->int16) (x:int64) :
    int16 =
    eids (@i. i < val ecnt /\ ecv i = x)`;;

(* the pointer t of the value of a key of the domain-name map *)

let S2N_CHV2_MAPPTR = new_definition
 `S2N_CHV2_MAPPTR (v:byte list) (t:num) : int64 =
    word(num_of_bytelist (SUB_LIST(8 * t,8) v))`;;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection that the function leaves as they are after    *)
(* the extensions (as s2n_prch_pieces_gcc13_O2 of s2n_process_client_hello_  *)
(* spec.ml, whose third piece, 1440 to 1856, has lost the 66 bytes of the    *)
(* matches of the server name, written by step 6): the bytes 4 to 903 (the   *)
(* number c1), and 912 to 1415, 1506 to 1856 and 1858 to 4279, which are     *)
(* those of the number c2 (the bytes 912 to 4279).                           *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_PIECES = new_definition
 `S2N_CHV2_PIECES (conn:int64) (c1:num) (c2:num) (s:armstate) <=>
    read (memory :> bytes(word_add conn (word 4),900)) s = c1 /\
    read (memory :> bytes(word_add conn (word 912),504)) s =
    s2n_elp_bytes_gcc13_O2 c2 0 504 /\
    read (memory :> bytes(word_add conn (word 1506),351)) s =
    s2n_elp_bytes_gcc13_O2 c2 594 351 /\
    read (memory :> bytes(word_add conn (word 1858),2422)) s =
    s2n_elp_bytes_gcc13_O2 c2 946 2422`;;

(* ------------------------------------------------------------------------- *)
(* The live blocks that the caller passes keep their contents, but for the   *)
(* 8 bytes at sec (the cipher suite of the crypto parameters, which the      *)
(* function writes) of the block (sec,k) that holds them.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_KEPT = new_definition
 `S2N_CHV2_KEPT (blocks:(int64#num)list) (cont:int64#num->num) (sec:int64)
    (s:armstate) <=>
    ALL (\b. ~(FST b = sec) ==> read (memory :> bytes b) s = cont b) blocks /\
    (!k. MEM (sec,k) blocks
         ==> read (memory :> bytes(word_add sec (word 8),k - 8)) s =
             cont (sec,k) DIV 2 EXP 64)`;;

(* ------------------------------------------------------------------------- *)
(* A region of the image: of the code and the read-only data, or of the      *)
(* writable data (the structures that the static security policies lead to:  *)
(* the preferences of the elliptic curves of a policy without curves are in  *)
(* the read-only data).                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_STATIC = new_definition
 `S2N_CHV2_STATIC (pc:num) (r:int64#num) <=>
    EX (contained r) [word pc,libs2n_size;
                      word(pc + libs2n_data),libs2n_data_size]`;;

(* ------------------------------------------------------------------------- *)
(* A region of the writable data of the image (the segment that the loader   *)
(* relocates: the structures with pointers, the policies, the cipher suites  *)
(* and the types of the extensions). s2n_set_cipher_as_tls_server requires   *)
(* the structures that it reads to be in this segment.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_STATICD = new_definition
 `S2N_CHV2_STATICD (pc:num) (r:int64#num) <=>
    contained r (word(pc + libs2n_data),libs2n_data_size)`;;

(* ------------------------------------------------------------------------- *)
(* A region that the function only reads through pointers: in the image or  *)
(* in the first page, or in one of the live blocks of the application that   *)
(* the caller passes (blocks: the live blocks other than those that the      *)
(* connection owns, whose contents the callees keep) and apart from the 8    *)
(* bytes that the function writes (the same disjunction as s2n_int_heap of   *)
(* toplevel_foot.ml has for the regions that the invariant reads). The       *)
(* regions are those of S2N_CHV2_READSET.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_FOREIGN = new_definition
 `S2N_CHV2_FOREIGN (pc:num) (blocks:(int64#num)list) (sec:int64)
    (r:int64#num) <=>
    EX (contained r) [word 0,4096; word pc,libs2n_size;
                      word(pc + libs2n_data),libs2n_data_size] \/
    (EX (contained r) blocks /\ nonoverlapping r (sec,8))`;;

let S2N_CHV2_READSET = new_definition
 `S2N_CHV2_READSET (override:int64) (cpolicy:int64)
    (pol:int64) (a_prefs:int64) (a_count:num) (a_sarr:int64)
    (a_sch:num->int64) (a_curve:num->int64) (dc:num->int64)
    (a_ch:num->int64) (a_hd:num->int64) (psk:int64) (ocs:int64)
    (mp:(int64#num)list) (gp:int64) (cnt:byte) (ids:int64) :
    (int64#num)list =
    APPEND mp (APPEND
     [S2N_CHV2_BLK pol 72;
      (if psk = word 0 then (word 0:int64,0) else (word_add psk (word 56),4));
      (word_add ocs (word 24),2);
      (if gp = word 0 then (word 0:int64,0) else (gp,16));
      (if gp = word 0 then (word 0:int64,0) else (ids,2 * val cnt))]
     (APPEND
       (if override = word 0 /\ cpolicy = word 0 \/ a_prefs = word 0 then []
        else APPEND [a_prefs,16; a_sarr,8 * a_count]
              (APPEND (list_of_seq (\i. S2N_CHV2_BLK (a_sch i) 56) a_count)
                (list_of_seq (\i. if a_sch i = word 0 then (word 0:int64,0)
                              else (word_add (a_curve i) (word 4),4))
                         a_count)))
       (APPEND (list_of_seq (\t. S2N_CHV2_BLK (dc t) 16) 4)
         (APPEND (list_of_seq (\t. if dc t = word 0 \/ a_ch t = word 0
                               then (word 0:int64,0)
                               else (word_add (a_ch t) (word 8),8)) 4)
                 (list_of_seq (\t. if dc t = word 0 \/ a_ch t = word 0 \/
                               a_hd t = word 0
                               then (word 0:int64,0) else (a_hd t,68))
                               4)))))`;;

(* a region of the message (the bytes that the ClientHello occupies in its   *)
(* block, outside the allocator's regions) is apart from the stack window,   *)
(* the thread-local block, the image, the connection, AWS-LC's region and    *)
(* the regions of the allocator                                              *)

let S2N_CHV2_MSGAPART = new_definition
 `S2N_CHV2_MSGAPART (pc:num) (stackpointer:int64) (tlsb:int64) (ea:int64)
    (el:num) (xa:int64) (xl:num) (ka:int64) (kl:num) (conn:int64)
    (regions:(int64#num)list) (r:int64#num) <=>
    ALL (nonoverlapping r)
     [word 0,4096; word pc,libs2n_size; word(pc +
     libs2n_data),libs2n_data_size;
      word_sub stackpointer (word 65760),65824; tlsb,libs2n_tls_size; ea,el;
      xa,xl; ka,kl; conn,s2n_connection_size] /\
    ALL (nonoverlapping r) regions`;;

let S2N_PROCESS_CLIENT_HELLO_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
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
    (gp:int64) (cnt:byte) (ids:int64) (idv:num) (cci:num) (n:num) (arr:int64)
    (tys:num->int64) (iana:num->int16) (resp:num->byte) (minv:num->int16)
    (recvf:num->int64) (mfn:num->int64) (wo:num->num) (wl:num->num) (msf:int64)
    (eccp:int64) (ecnt:byte) (ecurves:int64) (ecv:num->int64) (eids:num->int16)
    (c0:num) (sv0:byte) (ntab:num) (ver:num->int64) (ptab:num->int64)
    (ftab:num->byte) (mrv:num->byte) (pol:int64) (ccx:num) (pt:num) (h:H)
    (blocks:(int64#num)list) (cont:int64#num->num) (xl:num) (dv:num)
    (d:num->(byte)list) (R:num->num->num->num->num->bool)
    (E:num->num->num->num->num->bool) (mb:num->num->bool) (mw':num->num->num)
    (merr:num->num->num) (regions:(int64#num)list) (align:num)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list)
    (alloc:H->num->int64#H) (free:H->int64->H).
     pol = (if override = word 0 then cpolicy else override) /\
     cci = (if s2n_sps_supports_tls13_gcc13_O2 pol ntab ptab ftab cp ncs mrv
     then c0 else s2n_prch_splice_gcc13_O2 c0 0 4280 [162, 2, (if val sv0 <= 33
     then val sv0 else 33) + 256 * (if val sv0 <= 33 then val sv0 else 33)]) /\
     ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600, 8, val (if ecnt = word 0
     then word 0 else if exists i. i < val ecnt /\ eids i = word 23 then word
     (pc + data_s2n_ecc_curve_secp256r1) else ecv 0)] /\
     pt = s2n_elp_bytes_gcc13_O2 ccx 2808 704 /\
     aligned 4096 (word pc:int64) /\
     pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     n < 256 /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     memset_contract msf ea el ev /\
     65760 <= val stackpointer /\
     val stackpointer + 64 <= 2 EXP 64 /\
     allocator_model regions align heap_repr live alloc free /\
     (!b. MEM b blocks ==> MEM b (live h)) /\
     (!i mm cx. i < n /\ s2n_elg_reach_gcc13_O2 T iana resp minv wo wl mw' mb R
     pt ccx m i mm cx ==> (~(s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2
     iana pt i) (s2n_extension_id_gcc13_O2(iana i)) = word 0) ==>
     s2n_extension_recv_recv_gcontract_gcc13_O2 (recvf i) 65536 pc tga mmf msf
     tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr live conn cx (d i) (R
     i cx) (E i cx)) /\ (s2n_elp_pdata_gcc13_O2 (s2n_elp_table_gcc13_O2 iana pt
     i) (s2n_extension_id_gcc13_O2(iana i)) = word 0 ==>
     s2n_extension_is_missing_if_missing_gcontract_gcc13_O2 (mfn i) 256 pc
     tga mmf msf tlsb ea el ev xa xl xv dv conn cx
     (word_add conn (word(wo i))) (wl i)
     (s2n_elp_bytes_gcc13_O2 cx (wo i) (wl i)) (mb i cx) (mw' i cx) (merr i
     cx))) /\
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
     (~((word_add conn (word s2n_connection__client_hello__extensions)) = word
     0) ==> val (word_add conn (word s2n_connection__client_hello__extensions))
     + s2n_parsed_extensions_list_size <= 2 EXP 64 /\ ALL (nonoverlapping
     ((word_add conn (word s2n_connection__client_hello__extensions)),
     s2n_parsed_extensions_list_size)) regions /\ ALL (nonoverlapping
     ((word_add conn (word s2n_connection__client_hello__extensions)),
     s2n_parsed_extensions_list_size)) [word 0, 4096; word pc, libs2n_size;
     word(pc + libs2n_data), libs2n_data_size; word_sub stackpointer (word
     65760), 65760; stackpointer, 64; tlsb, libs2n_tls_size; ea, el; xa, xl;
     ka, kl] /\ ALL (nonoverlapping (arr, 8 * n)) [word_sub stackpointer (word
     65760), 65760; stackpointer, 64; tlsb, libs2n_tls_size; ka, kl; conn,
     s2n_connection_size; (word_add conn (word
     s2n_connection__client_hello__extensions)),
     s2n_parsed_extensions_list_size] /\ ALL (nonoverlapping (arr, 8 * n))
     regions /\ (!j. j < n ==> ~(tys j = word 0) /\ ~(recvf j = word 0) /\
     ~(mfn j = word 0) /\ MEM (iana j) s2n_supported_extensions_gcc13_O2 /\ ALL
     (nonoverlapping (tys j, 40)) [word_sub stackpointer (word 65760), 65760;
     stackpointer, 64; tlsb, libs2n_tls_size; ka, kl; conn,
     s2n_connection_size; (word_add conn (word
     s2n_connection__client_hello__extensions)),
     s2n_parsed_extensions_list_size] /\ ALL (nonoverlapping (tys j, 40))
     regions /\ wo j + wl j <= s2n_connection_size /\ (wo j + wl j <=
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
     regions)) /\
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
     (~(wire = word 0) ==> S2N_CHV2_MSGAPART pc stackpointer tlsb ea el xa xl
     ka kl conn regions (wire, (val ((word_subword csz (1, 16):int16)) + 1) *
     2)) /\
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
     word (s2n_elp_bytes_gcc13_O2 c0 1504 1) = fex /\
     word (s2n_elp_bytes_gcc13_O2 c0 1505 1) = fwc /\
     word (s2n_elp_bytes_gcc13_O2 c0 8 8) = config /\
     word (s2n_elp_bytes_gcc13_O2 c0 176 8) = sec /\
     word (s2n_elp_bytes_gcc13_O2 c0 3586 1) = fl8 /\
     word (s2n_elp_bytes_gcc13_O2 c0 3512 8) = wire /\
     word (s2n_elp_bytes_gcc13_O2 c0 3520 4) = csz /\
     word (s2n_elp_bytes_gcc13_O2 c0 16 8) = override /\
     word (s2n_elp_bytes_gcc13_O2 c0 1592 8) = psk /\
     word (s2n_elp_bytes_gcc13_O2 c0 92 4) = mode /\
     word (s2n_elp_bytes_gcc13_O2 c0 2032 4) = mn /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 c0 (1440 + 8 * t) 8) =
     fem t) /\
     (forall t. t < 4 ==> word (s2n_elp_bytes_gcc13_O2 c0 (1472 + 8 * t) 8) =
     fwm t) /\
     (forall t. t < 4 ==> (fem t = word 0 \/ fem t = dc t) /\ (fwm t = word 0
     \/ fwm t = dc t)) /\
     (forall k t. mfound k /\ t < 4 ==> S2N_CHV2_MAPPTR (mval k) t = word 0 \/
     S2N_CHV2_MAPPTR (mval k) t = dc t) /\
     (~(eccp = word 0) ==> (forall m' ccp. s2n_elg_reach_gcc13_O2 T iana resp
     minv wo wl mw' mb R pt ccx m n m' ccp ==> s2n_erg_keeps_gcc13_O2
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
     ccp 1440 66)]) xa 0 0 (cr i))))))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word (pc + s2n_process_client_hello) /\
               read SP s = word_add stackpointer (word 64) /\
               read X30 s = returnaddress /\
               read X0 s = conn /\
               read X19 s = x19_init /\
               read X20 s = x20_init /\
               read X29 s = x29_init /\
               read (memory :> bytes (conn, s2n_connection_size)) s = c0 /\
               (read (memory :> bytes64 (word (pc + data_extension_lists))) s =
               arr /\ read (memory :> bytes8 (word (pc + 1048896))) s = word n)
               /\
               (forall j. j < n ==> read (memory :> bytes64 (word_add arr (word
               (8 * j)))) s = tys j /\ read (memory :> bytes16 (tys j)) s =
               iana j /\ read (memory :> bytes8 (word_add (tys j) (word 2))) s
               = resp j /\ read (memory :> bytes16 (word_add (tys j) (word 4)))
               s = minv j /\ read (memory :> bytes64 (word_add (tys j) (word
               16))) s = recvf j /\ read (memory :> bytes64 (word_add (tys j)
               (word 32))) s = mfn j /\ read (memory :> bytelist
               (s2n_elp_pdata_gcc13_O2 pt (s2n_extension_id_gcc13_O2 (iana j)),
               val (s2n_elp_psize_gcc13_O2 pt (s2n_extension_id_gcc13_O2 (iana
               j))))) s = d j) /\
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
               s2n_sca_wire_gcc13_O2 wire (word_zx ((word_subword csz (1,
               16):int16))) (word 2) e s /\
               (~(wire = word 0) ==> read (memory :> bytelist (wire, 2)) s =
               tls_u16 v) /\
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
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) blocks)
          (\s. (exists h1. heap_repr h1 s /\ (forall b. MEM b blocks ==> MEM b
          (live h1))) /\ S2N_CHV2_KEPT blocks cont sec s /\ (exists m1. read
          (memory :> bytes(ka, kl)) s = m1 /\ ko m1 = ko m) /\ (if eccp = word
          0 then read PC s = returnaddress /\ read SP s = word_add stackpointer
          (word 64) /\ read X30 s = returnaddress /\ read X19 s = x19_init /\
          read X20 s = x20_init /\ read X29 s = x29_init /\ read X0 s = word
          4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
          tls_s2n_errno))) s = word S2N_ERR_NULL else ((read PC s =
          returnaddress /\ read SP s = word_add stackpointer (word 64) /\ read
          X30 s = returnaddress /\ read X19 s = x19_init /\ read X20 s =
          x20_init /\ read X29 s = x29_init /\ read X0 s = word 0xffffffff /\
          (exists i mm cx e. i < n /\ s2n_elg_reach_gcc13_O2 T iana resp minv
          wo wl mw' mb R pt ccx m i mm cx /\ read (memory :> bytes32 (word_add
          tlsb (word tls_s2n_errno))) s = word e /\ (exists m1. read (memory :>
          bytes(ka, kl)) s = m1 /\ s2n_elg_error_gcc13_O2 iana resp minv merr
          mb E pt i mm cx m1 e))) \/ (exists m' ccp. s2n_elg_reach_gcc13_O2 T
          iana resp minv wo wl mw' mb R pt ccx m n m' ccp /\ (exists m1.
          read (memory :> bytes(ka, kl)) s = m1 /\ kv m1 = kv m' /\
          (forall q a bs. ~(q = word 0) /\ mdr m q a bs ==> mdr m1 q a bs))
          /\ (exists
          (sn:(byte)list) (flg:int32) (cv1:byte) (sv1:byte) (rf:byte)
          (htype2:int32) (a_cur:int64) (a_ptype:int32) (av0:byte) (sm:int32)
          (eds:int32) (sc:int64) (skg:int64) (skm:int64) (scv:int64) (cc:int64)
          (ckg:int64) (ckm:int64) (ckc:int64) (p0:int64) (p1:int64) (p2:int64)
          (p3:int64) (a_ss:(int16)list) (c1:num) (c2:num) (vmin:byte)
          (vact:byte) (d0:int16) (d1:int16) (d2:int16) (d3:int16) (cid:int16)
          (kd:num) (x2:int64) (win2:num) (fex6:byte) (fwc6:byte)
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
          64) /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
          X20 s = x20_init /\ read X29 s = x29_init /\ read X0 s = word
          4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
          tls_s2n_errno))) s = word S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED else
          if s2n_prch_quic_gcc13_O2 flg config fflags /\ val av0 <= 33 then
          read PC s = returnaddress /\ read SP s = word_add stackpointer (word
          64) /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
          X20 s = x20_init /\ read X29 s = x29_init /\ read X0 s = word
          4294967295 /\ read (memory :> bytes32 (word_add tlsb (word
          tls_s2n_errno))) s = word S2N_ERR_PROTOCOL_VERSION_UNSUPPORTED else
          (read PC s = returnaddress /\ read SP s = word_add stackpointer (word
          64) /\ read X30 s = returnaddress /\ read X19 s = x19_init /\ read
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
          read SP s = word_add stackpointer (word 64) /\ read X30 s =
          returnaddress /\ read X19 s = x19_init /\ read X20 s = x20_init /\
          read X29 s = x29_init /\ read X0 s = word 4294967295 /\ (if sc = word
          0 <=> skg = word 0 then read (memory :> bytes32 (word_add tlsb (word
          tls_s2n_errno))) s = word S2N_ERR_INVALID_SUPPORTED_GROUP_STATE else
          if kd = 0 then read (memory :> bytes32 (word_add tlsb (word
          tls_s2n_errno))) s = word S2N_ERR_NULL else read (memory :> bytes32
          (word_add tlsb (word tls_s2n_errno))) s = word S2N_ERR_SAFETY)))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18; X19;
          X20; X29; X30; SP] ,, MAYCHANGE [memory :> bytes(word_sub
          stackpointer (word 65760), 65760); memory :> bytes(stackpointer, 64);
          memory :> bytes(conn, s2n_connection_size); memory :> bytes(sec, 8);
          memory :> bytes(tlsb, libs2n_tls_size); memory :> bytes(ka, kl)] ,,
          MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_PROCESS_CLIENT_HELLO_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_PROCESS_CLIENT_HELLO_GEN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
