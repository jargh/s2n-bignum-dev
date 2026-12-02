(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_client_key_share_recv(conn, extension) in the image: the receipt by a *)
(* server of the key_share extension of a ClientHello (RFC 8446, 4.2.8: the  *)
(* KeyShareClientHello, a vector with a length of 2 bytes of entries, each a *)
(* 16-bit group and a key_exchange with a length of 2 bytes), whose data are *)
(* in the struct s2n_stuffer at extension (as in s2n_stuffer_read_bytes_     *)
(* spec.ml), for the struct s2n_connection at conn: the shares that the      *)
(* client sent for the groups that the server records (in the two arrays of  *)
(* mutually supported groups, filled by s2n_client_supported_groups_recv)    *)
(* are parsed, and the client's share of the most preferred such group is    *)
(* kept, one for the curves and one for the hybrid groups.                   *)
(*                                                                           *)
(* For a NULL conn or extension, S2N_ERR_NULL is reported. With l the bytes  *)
(* between the read and write cursors, the function reads the length of the  *)
(* vector (S2N_ERR_STUFFER_OUT_OF_DATA if fewer than 2 bytes are left) and   *)
(* requires it to be the number of bytes left (S2N_ERR_BAD_MESSAGE           *)
(* otherwise); then it reads the entries one by one while bytes are left,    *)
(* the group and the length with s2n_stuffer_read_uint16 (S2N_ERR_STUFFER_   *)
(* OUT_OF_DATA if fewer than 2 bytes are left) and the key_exchange with     *)
(* s2n_stuffer_raw_read (S2N_ERR_BAD_MESSAGE if it is longer than the bytes  *)
(* left), into a stuffer of its frame over those bytes (s2n_blob_init,       *)
(* s2n_stuffer_init, s2n_stuffer_skip_write). So the bytes accepted are the  *)
(* KeyShareClientHello of s2n_get_key_shares_gcc13_O2 below, which is the    *)
(* RFC's tls_get_key_share_client of common/tls13.ml without its floor of 1  *)
(* on the length of a key_exchange (the lemmas after it), with nothing after *)
(* it; s2n_key_shares_out_of_data_gcc13_O2 says which error a malformed      *)
(* vector gives. As s2n_client_supported_groups_recv, the function finds the *)
(* server's ECC preferences (the nc curves cp j, with the codes cid j, the   *)
(* libcrypto nids cnid j and the share sizes csz j) and KEM preferences (the *)
(* nk hybrid groups kg k, with the codes kid k, curves kcv k, KEMs kkm k,    *)
(* the KEMs' identifiers knid k and public key lengths kpk k, the nids kcnid *)
(* k and share sizes kcs k of the curves and the flags kfirst k, whose bit 0 *)
(* says that the KEM's share comes first), for each entry, through the       *)
(* security policy of the connection; these lookups fail (at the first       *)
(* entry) with S2N_ERR_NULL for a NULL configuration or ECC preferences and  *)
(* S2N_ERR_INVALID_ECC_PREFERENCES if neither policy is set.                 *)
(*                                                                           *)
(* For each entry (g,k), in order: the curves are searched in the server's   *)
(* order, up to the curve cc already kept (from an earlier entry or before   *)
(* the call: the negotiated_curve of the client's ECC parameters), for the   *)
(* first one recorded as mutually supported (a slot cslot j not NULL) with   *)
(* the code g; if it has the share size LENGTH k, its share is parsed with   *)
(* s2n_client_key_share_parse_ecc into new parameters and, if AWS-LC accepts *)
(* the point (at that call: the outcome is nondeterministic), the client's   *)
(* ECC parameters are freed (s2n_ecc_evp_params_free) and replaced by the    *)
(* new ones, whose key holds the client's public key. Then the hybrid groups *)
(* that are available (as for s2n_kem_group_is_available; post-quantum key   *)
(* exchange is enabled in this build) are searched in the same way, up to    *)
(* the group ck already kept, for the first recorded one (a slot kslot j not *)
(* NULL) with the code g; if LENGTH k is the sum of the share sizes of its   *)
(* curve and KEM, the shares are parsed (with s2n_kem_recv_public_key, which *)
(* copies the KEM's public key into a new block of the allocator, and        *)
(* s2n_client_key_share_recv_hybrid_partial_ecc, in the order of kfirst, or  *)
(* the KEM's share only for the curve s2n_ecc_curve_none) into new           *)
(* parameters, and if both are accepted (the allocation succeeds and AWS-LC  *)
(* accepts the point) the client's KEM group parameters are freed            *)
(* (s2n_kem_group_free) and replaced by the new ones: their group, KEM and   *)
(* curve (NULL for the curve none) are those of the group. New parameters    *)
(* that are not kept are freed. Shares that are not accepted, or for groups  *)
(* that are not recorded, are ignored (no error). The library's verdicts are *)
(* the booleans vc (curves) and vk (hybrid groups) of the statement, one per *)
(* entry, existentially: s2n_key_share_curve_gcc13_O2 and                    *)
(* s2n_key_share_kem_gcc13_O2 below give the result for the entries with     *)
(* their verdicts (s2n_key_share_zip_gcc13_O2), and the lemmas after them    *)
(* its relation with RFC 8446, 4.2.8, for a new connection: the curve kept   *)
(* is the most preferred curve of the server that is recorded (and the first *)
(* recorded one with its code) for which the client sent a share that was    *)
(* accepted; likewise for the available hybrid groups. The server's order    *)
(* decides; the client's order of its shares does not matter.                *)
(*                                                                           *)
(* Then, if the handshake is a retried one (s2n_is_hello_retry_handshake)    *)
(* and the client did not send exactly one share, S2N_ERR_BAD_MESSAGE is     *)
(* reported (RFC 8446, 4.2.8: after a HelloRetryRequest the client sends a   *)
(* single share). Otherwise the result is 0 if a curve or a hybrid group is  *)
(* kept, and if neither is, the server asks for a HelloRetryRequest with     *)
(* s2n_set_hello_retry_required (see its statement), whose result (0 or -1)  *)
(* is the result.                                                            *)
(*                                                                           *)
(* In every outcome after the NULL tests the resources stay usable: the      *)
(* allocator is in some state h' (heap_repr), the live blocks bl of the      *)
(* caller keep their contents and stay live, the three blobs of the client's *)
(* KEM parameters (at s2n_ks_client_kem_pub, _priv and _ss) can be freed     *)
(* (s2n_ks_recv_heap_gcc13_O2, as s2n_kem_group_free requires), and the      *)
(* client's two keys (of its ECC parameters, s2n_ks_client_key, and of the   *)
(* ECC parameters of its KEM group parameters, s2n_ks_client_kem_key) are    *)
(* NULL or distinct keys of AWS-LC, while the other objects of AWS-LC keep   *)
(* their values (s2n_ks_recv_kex_gcc13_O2).                                  *)
(*                                                                           *)
(* The callees that use AWS-LC or the allocator are given by the contracts   *)
(* of s2n_client_key_share_callees_spec.ml, hypotheses of the statement,     *)
(* with the stacks that their theorems need for 2000 bytes of stack of       *)
(* AWS-LC and of the allocator (2048, 2032, 2224 and 2112 bytes);            *)
(* s2n_client_key_share_recv_proof.ml also derives the version               *)
(* (..._RECV_CALLEES_...) whose hypotheses are those of the theorems of the  *)
(* callees. The statement assumes that the policy's KEM preferences are set  *)
(* (without them, the function fails with S2N_ERR_NULL), that the counts nc  *)
(* and nk are at most 4 (the size of the arrays of mutually supported        *)
(* groups) and the pointers of the preferences not NULL (the code reports    *)
(* S2N_ERR_NULL for a NULL one), that the share sizes of a hybrid group add  *)
(* up to less than 2 EXP 16, that no curve has the code of a hybrid group    *)
(* (the IANA codes are distinct; the shares of both are read from the same   *)
(* stuffer), the invariants of a valid stuffer, that the data of its blob    *)
(* are not NULL, that the connection, the stuffer and the tables do not      *)
(* overlap the stack, the TLS block, AWS-LC's region, the allocator's        *)
(* regions or what the function writes (s2n_ks_recv_apart_gcc13_O2), that    *)
(* the client's keys and blobs are as above at the start, and that the stack *)
(* and the connection do not wrap around the end of the address space, which *)
(* the data of the stuffer end before (so that the data of a share are not   *)
(* NULL, even for an empty one). It uses 304 bytes of stack for its frame    *)
(* and 2224 more for its callees.                                            *)
(* ========================================================================= *)

needs "common/tls13.ml";;
needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_read_uint16_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_raw_read_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_blob_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_init_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_skip_write_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_ecc_preferences_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_kem_preferences_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_pq_is_enabled_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_group_is_available_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_hello_retry_handshake_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_set_hello_retry_required_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_callees_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_parse_ecc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_hybrid_partial_ecc_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Shorter names for the fields of s2n_connection__kex_params that the       *)
(* function reads or writes: the arrays of the mutually supported curves and *)
(* hybrid groups, the client's ECC parameters (curve and key) and KEM group  *)
(* parameters (104 bytes at s2n_ks_client_kem_group: the group, the KEM at 8 *)
(* (and its three blobs), and the curve and key of the ECC parameters at 88  *)
(* and 96).                                                                  *)
(* ------------------------------------------------------------------------- *)

install_layout
 (let kgp = layout "s2n_connection__kex_params__client_kem_group_params" in
  ["s2n_ks_curves",
   layout "s2n_connection__kex_params__mutually_supported_curves";
   "s2n_ks_kem_groups",
   layout "s2n_connection__kex_params__mutually_supported_kem_groups";
   "s2n_ks_client_curve",
   layout("s2n_connection__kex_params__client_ecc_evp_params__" ^
          "negotiated_curve");
   "s2n_ks_client_key",
   layout("s2n_connection__kex_params__client_ecc_evp_params__" ^
          "evp_pkey");
   "s2n_ks_client_kem_group",
   layout("s2n_connection__kex_params__client_kem_group_params__" ^
          "kem_group");
   "s2n_ks_client_kem",
   layout("s2n_connection__kex_params__client_kem_group_params__" ^
          "kem_params__kem");
   "s2n_ks_client_kem_pub", kgp + layout "s2n_kgp_pub";
   "s2n_ks_client_kem_priv", kgp + layout "s2n_kgp_priv";
   "s2n_ks_client_kem_ss", kgp + layout "s2n_kgp_ss";
   "s2n_ks_client_kem_curve",
   layout("s2n_connection__kex_params__client_kem_group_params__" ^
          "ecc_params__negotiated_curve");
   "s2n_ks_client_kem_key", kgp + layout "s2n_kgp_pkey"]);;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_key_share_recv"; "s2n_kem_recv_public_key";
   "s2n_kem_group_free"; "got_s2n_ecc_curve_none"; "data_s2n_ecc_curve_none";
   "got_s2n_ecc_curve_x25519"; "data_s2n_ecc_curve_x25519";
   "s2n_kem_group__send_kem_first"; "s2n_kem__public_key_length";
   "got_malloc"; "got_free"; "got_memset"; "got_memmove";
   "data_s2n_mem_malloc_cb"; "data_s2n_mem_free_cb"; "data_initialized";
   "s2n_mem_malloc_no_mlock_impl"; "s2n_mem_free_no_mlock_impl";
   "S2N_ERR_STUFFER_OUT_OF_DATA"; "S2N_ERR_BAD_MESSAGE"];;

let () = assert
  (layout "s2n_ks_client_key" = layout "s2n_ks_client_curve" + 8 &&
   layout "s2n_ks_client_kem_pub" = layout "s2n_ks_client_kem_group" + 16 &&
   layout "s2n_ks_client_kem_priv" = layout "s2n_ks_client_kem_group" + 40 &&
   layout "s2n_ks_client_kem_ss" = layout "s2n_ks_client_kem_group" + 64 &&
   layout "s2n_ks_client_kem_key" = layout "s2n_ks_client_kem_group" + 96 &&
   layout "s2n_ks_client_kem_curve" = layout "s2n_ks_client_kem_group" + 88);;

(* ------------------------------------------------------------------------- *)
(* What the function accepts, as decoders in the style of common/tls13.ml:   *)
(* an entry is a 16-bit group and a key_exchange with a length of 2 bytes    *)
(* and no floor on it (the RFC's tls_get_key_share_entry has a floor of 1),  *)
(* and the extension a vector of entries with a length of 2 bytes.           *)
(* s2n_key_shares_out_of_data_gcc13_O2 l: the vector, of the right length,   *)
(* has well-formed entries followed by 1 to 3 bytes (the error is then that  *)
(* of s2n_stuffer_read_uint16; for a key_exchange longer than the bytes      *)
(* left, it is S2N_ERR_BAD_MESSAGE).                                         *)
(* ------------------------------------------------------------------------- *)

let s2n_get_key_share_gcc13_O2 = new_definition
 `s2n_get_key_share_gcc13_O2 l =
    tls_bind (tls_get_u16 l)
     (\g r. tls_bind (tls_get_vector 2 0 (2 EXP 16 - 1) r)
             (\k r. SOME((g,k):int16#byte list,r)))`;;

let s2n_key_share_wf_gcc13_O2 = define
 `s2n_key_share_wf_gcc13_O2 (g:int16,k:byte list) <=>
    tls_bounded 0 (2 EXP 16 - 1) k`;;

let s2n_get_key_shares_gcc13_O2 = new_definition
 `s2n_get_key_shares_gcc13_O2 =
    tls_get_vector_of 2 0 (2 EXP 16 - 1) s2n_get_key_share_gcc13_O2`;;

let s2n_key_shares_first_gcc13_O2 = new_definition
 `s2n_key_shares_first_gcc13_O2 (l:byte list) <=>
    ~(s2n_get_key_share_gcc13_O2 (SUB_LIST(2,LENGTH l - 2) l) = NONE)`;;

let s2n_key_shares_out_of_data_gcc13_O2 = new_definition
 `s2n_key_shares_out_of_data_gcc13_O2 (l:byte list) <=>
    ?ks t. SUB_LIST(2,LENGTH l - 2) l =
           APPEND (tls_list tls_key_share_entry ks) t /\
           ALL s2n_key_share_wf_gcc13_O2 ks /\ ~(t = []) /\ LENGTH t < 4`;;

(* ------------------------------------------------------------------------- *)
(* The relation with the decoder of RFC 8446. DECODES: the decoders are the  *)
(* inverses of the RFC's encodings tls_key_share_entry and                   *)
(* tls_key_share_client, for all key_exchange values and vectors that fit.   *)
(* RFC: what the RFC's decoder accepts, the function accepts. NONEMPTY: the  *)
(* RFC's decoder accepts the function's vectors whose key_exchange values    *)
(* are not empty. REJECTED: what the function rejects, the RFC's decoder     *)
(* rejects.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The relation with the decoder of RFC 8446. DECODES: the decoders are the  *)
(* inverses of the RFC's encodings tls_key_share_entry and                   *)
(* tls_key_share_client, for all key_exchange values and vectors that fit.   *)
(* RFC: what the RFC's decoder accepts, the function accepts. NONEMPTY: the  *)
(* RFC's decoder accepts the function's vectors whose key_exchange values    *)
(* are not empty. REJECTED: what the function rejects, the RFC's decoder     *)
(* rejects.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_GET_KEY_SHARE_GCC13_O2_DECODES = prove
 (`tls_decodes s2n_get_key_share_gcc13_O2 tls_key_share_entry
               s2n_key_share_wf_gcc13_O2`,
  TLS_DECODES_TAC ([],[])
   [s2n_get_key_share_gcc13_O2; tls_key_share_entry;
    s2n_key_share_wf_gcc13_O2]
   [TLS_DECODES_GET_U16;
    MATCH_MP TLS_DECODES_GET_VECTOR (ARITH_RULE `2 EXP 16 - 1 < 256 EXP 2`)]);;

let S2N_GET_KEY_SHARES_GCC13_O2_DECODES = prove
 (`tls_decodes s2n_get_key_shares_gcc13_O2 tls_key_share_client
    (\ks. ALL s2n_key_share_wf_gcc13_O2 ks /\
          tls_bounded 0 (2 EXP 16 - 1) (tls_list tls_key_share_entry ks))`,
  MP_TAC(ISPECL [`2`; `0`; `2 EXP 16 - 1`; `s2n_get_key_share_gcc13_O2`;
                 `tls_key_share_entry`; `s2n_key_share_wf_gcc13_O2`]
         TLS_DECODES_GET_VECTOR_OF) THEN
  REWRITE_TAC[S2N_GET_KEY_SHARE_GCC13_O2_DECODES; FORALL_PAIR_THM] THEN
  ANTS_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[tls_key_share_entry; GSYM LENGTH_EQ_NIL; LENGTH_APPEND;
                LENGTH_TLS_U16] THEN ARITH_TAC;
    REWRITE_TAC[tls_decodes; GSYM s2n_get_key_shares_gcc13_O2] THEN
    REWRITE_TAC[tls_key_share_client; ETA_AX]]);;

let S2N_GET_KEY_SHARES_GCC13_O2_RFC = prove
 (`!l ks r. tls_get_key_share_client l = SOME(ks,r)
            ==> s2n_get_key_shares_gcc13_O2 l = SOME(ks,r)`,
  REWRITE_TAC[REWRITE_RULE[tls_decodes] TLS_DECODES_GET_KEY_SHARE_CLIENT;
              REWRITE_RULE[tls_decodes] S2N_GET_KEY_SHARES_GCC13_O2_DECODES;
              tls_key_share_client_wf] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ALL tls_key_share_entry_wf (ks:(int16#byte list)list)` THEN
  MATCH_MP_TAC MONO_ALL THEN
  REWRITE_TAC[FORALL_PAIR_THM; tls_key_share_entry_wf;
              s2n_key_share_wf_gcc13_O2; tls_bounded] THEN
  ARITH_TAC);;

let S2N_GET_KEY_SHARES_GCC13_O2_NONEMPTY = prove
 (`!l ks r. s2n_get_key_shares_gcc13_O2 l = SOME(ks,r) /\
            ALL (\(g:int16,k:byte list). ~(k = [])) ks
            ==> tls_get_key_share_client l = SOME(ks,r)`,
  REWRITE_TAC[REWRITE_RULE[tls_decodes] TLS_DECODES_GET_KEY_SHARE_CLIENT;
              REWRITE_RULE[tls_decodes] S2N_GET_KEY_SHARES_GCC13_O2_DECODES;
              tls_key_share_client_wf] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ALL (\(g:int16,k:byte list). ~(k = [])) ks` THEN
  UNDISCH_TAC `ALL s2n_key_share_wf_gcc13_O2 (ks:(int16#byte list)list)` THEN
  REWRITE_TAC[IMP_IMP; AND_ALL] THEN MATCH_MP_TAC MONO_ALL THEN
  REWRITE_TAC[FORALL_PAIR_THM; tls_key_share_entry_wf;
              s2n_key_share_wf_gcc13_O2; tls_bounded;
              GSYM LENGTH_EQ_NIL] THEN
  ARITH_TAC);;

let S2N_GET_KEY_SHARES_GCC13_O2_REJECTED = prove
 (`!l. s2n_get_key_shares_gcc13_O2 l = NONE
       ==> tls_get_key_share_client l = NONE`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `tls_get_key_share_client l` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_GET_KEY_SHARES_GCC13_O2_RFC) THEN
  ASM_REWRITE_TAC[option_DISTINCT]);;

(* ------------------------------------------------------------------------- *)
(* The shares kept. The library's verdict on each share is a boolean of its *)
(* own (AWS-LC may reject a point or fail, and an allocation may fail, at    *)
(* each call, nondeterministically): s2n_key_share_zip_gcc13_O2 ks vs pairs  *)
(* the entries ks with the verdicts vs, as triples (g,k,b).                  *)
(* s2n_key_share_first_gcc13_O2 n P: the first index below n with P, or n if *)
(* there is none. For the curves (j < nc: pointers cp j, codes cid j, share  *)
(* sizes csz j, slots cslot j of the mutually supported curves) and the      *)
(* curve cc kept so far, the step for an entry (g,k,b): the search stops at  *)
(* the first j that is cc or a recorded curve with the code g, and the curve *)
(* is kept if it is not cc, has the share size LENGTH k and the share was    *)
(* accepted (b). For the hybrid groups (k < nk, with kav k their             *)
(* availability) the same, among the available groups, for the triple       *)
(* (group, KEM, curve) kept: a group is kept if LENGTH k is the sum kcs +    *)
(* kpk of the share sizes of its curve and its KEM and its shares were       *)
(* accepted (b: the copy of the KEM's public key into a new block of the     *)
(* allocator and, unless the curve is s2n_ecc_curve_none, the parse of the   *)
(* curve's point, in the order of kfirst). The results are the steps over    *)
(* the entries in order.                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_key_share_zip_gcc13_O2 = define
 `(s2n_key_share_zip_gcc13_O2 [] (vs:bool list) = []) /\
  (s2n_key_share_zip_gcc13_O2 (CONS (e:int16#byte list) es) vs =
     CONS (FST e,SND e,HD vs) (s2n_key_share_zip_gcc13_O2 es (TL vs)))`;;

let s2n_key_share_first_gcc13_O2 = new_definition
 `s2n_key_share_first_gcc13_O2 n (P:num->bool) =
    if ?i. i < n /\ P i then minimal i. i < n /\ P i else n`;;

let s2n_key_share_curve_step_gcc13_O2 = define
 `s2n_key_share_curve_step_gcc13_O2 nc (cp:num->int64) (cid:num->int16)
     (csz:num->byte) (cslot:num->int64) (cc:int64)
     (g:int16,k:byte list,b:bool) =
    let j = s2n_key_share_first_gcc13_O2 nc
              (\j. cp j = cc \/ ~(cslot j = word 0) /\ cid j = g) in
    if j < nc /\ ~(cp j = cc) /\ LENGTH k = val(csz j) /\ b
    then cp j else cc`;;

let s2n_key_share_curve_gcc13_O2 = define
 `(s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot cc [] = cc) /\
  (s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot cc (CONS e es) =
     s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot
      (s2n_key_share_curve_step_gcc13_O2 nc cp cid csz cslot cc e) es)`;;

let s2n_key_share_kem_step_gcc13_O2 = define
 `s2n_key_share_kem_step_gcc13_O2 none nk (kg:num->int64) (kav:num->bool)
     (kid:num->int16) (kcv:num->int64) (kkm:num->int64) (kcs:num->byte)
     (kpk:num->int16) (kslot:num->int64) (ck:int64,ckm:int64,ckc:int64)
     (g:int16,k:byte list,b:bool) =
    let j = s2n_key_share_first_gcc13_O2 nk
              (\j. kav j /\ (kg j = ck \/ ~(kslot j = word 0) /\ kid j = g)) in
    if j < nk /\ ~(kg j = ck) /\ LENGTH k = val(kcs j) + val(kpk j) /\ b
    then kg j,kkm j,(if kcv j = none then word 0 else kcv j)
    else ck,ckm,ckc`;;

let s2n_key_share_kem_gcc13_O2 = define
 `(s2n_key_share_kem_gcc13_O2 none nk kg kav kid kcv kkm kcs kpk kslot st [] =
   st) /\
  (s2n_key_share_kem_gcc13_O2 none nk kg kav kid kcv kkm kcs kpk kslot st
     (CONS e es) =
     s2n_key_share_kem_gcc13_O2 none nk kg kav kid kcv kkm kcs kpk kslot
      (s2n_key_share_kem_step_gcc13_O2 none nk kg kav kid kcv kkm kcs kpk
        kslot st e) es)`;;

(* ------------------------------------------------------------------------- *)
(* The relation with RFC 8446, 4.2.8. Both folds are instances of one        *)
(* (s2n_key_share_gfold_gcc13_O2), whose step searches the candidates j < n  *)
(* in the server's order for the first available one that is the one kept    *)
(* (keyeq) or is recorded (recd) with the code of the entry, and keeps it if *)
(* it is not the one kept and the share is accepted. For a connection that   *)
(* has kept nothing yet, with the candidates distinct and not NULL, the one  *)
(* kept after the client's entries ks (with the library's verdicts) is given *)
(* by s2n_key_share_chosen_gcc13_O2: the most preferred candidate of the     *)
(* server (the least index) that is available and recorded as mutually       *)
(* supported, is the first such one with its code, and for which the client  *)
(* sent a share that is accepted (of the right size, and accepted by the     *)
(* library at its call). The client's order of the shares, repeated shares   *)
(* and shares for other groups do not matter (S2N_KEY_SHARE_CURVE_GCC13_O2_  *)
(* RFC and S2N_KEY_SHARE_KEM_GCC13_O2_RFC).                                  *)
(* ------------------------------------------------------------------------- *)

let s2n_key_share_chosen_gcc13_O2 = new_definition
 `s2n_key_share_chosen_gcc13_O2 n (recd:num->bool) (code:num->int16)
    (acc:num->B->bool) (ks:(int16#B)list) =
    s2n_key_share_first_gcc13_O2 n
     (\j. recd j /\ (!j'. j' < j /\ recd j' ==> ~(code j' = code j)) /\
          ?e. MEM e ks /\ FST e = code j /\ acc j (SND e))`;;

let s2n_key_share_gstep_gcc13_O2 = define
 `s2n_key_share_gstep_gcc13_O2 n (av:num->bool) (keyeq:num->A->bool)
     (recd:num->bool) (code:num->int16) (acc:num->B->bool)
     (key:num->A) (st:A) (g:int16,k:B) =
    let j = s2n_key_share_first_gcc13_O2 n
              (\j. av j /\ (keyeq j st \/ recd j /\ code j = g)) in
    if j < n /\ ~keyeq j st /\ acc j k then key j else st`;;

let s2n_key_share_gfold_gcc13_O2 = define
 `(s2n_key_share_gfold_gcc13_O2 n av keyeq recd code acc key (st:A)
     ([]:(int16#B)list) = st) /\
  (s2n_key_share_gfold_gcc13_O2 n av keyeq recd code acc key st (CONS e es) =
     s2n_key_share_gfold_gcc13_O2 n av keyeq recd code acc key
      (s2n_key_share_gstep_gcc13_O2 n av keyeq recd code acc key st e) es)`;;

let s2n_key_share_gval_gcc13_O2 = new_definition
 `s2n_key_share_gval_gcc13_O2 n (av:num->bool) (recd:num->bool) code
     (acc:num->B->bool) (key:num->A) (none:A) ks =
    let j = s2n_key_share_chosen_gcc13_O2 n (\j. av j /\ recd j) code acc ks
    in if j < n then key j else none`;;

let S2N_KEY_SHARE_FIRST_GCC13_O2_PROPS = prove
 (`!n P. s2n_key_share_first_gcc13_O2 n P <= n /\
         (!j. j < s2n_key_share_first_gcc13_O2 n P ==> ~P j) /\
         (s2n_key_share_first_gcc13_O2 n P < n
          ==> P(s2n_key_share_first_gcc13_O2 n P))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_key_share_first_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o ONCE_REWRITE_RULE[MINIMAL]) THEN
    MESON_TAC[LT_IMP_LE; LT_TRANS];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[NOT_EXISTS_THM]) THEN
    MESON_TAC[LE_REFL; LT_REFL]]);;

let S2N_KEY_SHARE_FIRST_GCC13_O2_UNIQUE = prove
 (`!n P m. m <= n /\ (!j. j < m ==> ~P j) /\ (m < n ==> P m)
           ==> s2n_key_share_first_gcc13_O2 n P = m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `P:num->bool`] S2N_KEY_SHARE_FIRST_GCC13_O2_PROPS)
  THEN
  ABBREV_TAC `q = s2n_key_share_first_gcc13_O2 n P` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM LE_ANTISYM; GSYM NOT_LT] THEN CONJ_TAC THEN
  DISCH_TAC THEN ASM_MESON_TAC[LTE_TRANS]);;

let S2N_KEY_SHARE_GSEARCH_GCC13_O2 = prove
 (`!n av keyeq recd (code:num->int16) key (none:A) i jg (g:int16).
     (!i j. i < n /\ j < n /\ av i /\ av j ==> (keyeq j (key i) <=> j = i)) /\
     (!j. j < n /\ av j ==> ~keyeq j none) /\
     i <= n /\ (i < n ==> av i) /\
     jg <= n /\ (!j. j < jg ==> ~((av j /\ recd j) /\ code j = g)) /\
     (jg < n ==> (av jg /\ recd jg) /\ code jg = g)
     ==> s2n_key_share_first_gcc13_O2 n
           (\j. av j /\ (keyeq j (if i < n then key i else none) \/
                         recd j /\ code j = g)) = MIN i jg`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_KEY_SHARE_FIRST_GCC13_O2_UNIQUE THEN BETA_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN REWRITE_TAC[MIN] THEN DISCH_TAC THEN
    SUBGOAL_THEN `j < i /\ j < jg /\ j < n` STRIP_ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN
      MAP_EVERY UNDISCH_TAC [`i <= n`; `jg <= n`] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `(av:num->bool) j` THEN ASM_REWRITE_TAC[DE_MORGAN_THM] THEN
    CONJ_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `(keyeq:num->A->bool) j (key i) <=> j = i` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
        UNDISCH_TAC `j < i` THEN ARITH_TAC];
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        is_forall(concl th) && free_in `jg:num` (concl th))) THEN
      ASM_REWRITE_TAC[DE_MORGAN_THM]];
    REWRITE_TAC[MIN] THEN COND_CASES_TAC THEN DISCH_TAC THENL
     [ASM_SIMP_TAC[] THEN DISJ1_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `i:num`] o check (fun th ->
        is_forall(concl th) && free_in `key:num->A` (concl th))) THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]]]);;
let S2N_KEY_SHARE_GCHOSEN_APPEND_GCC13_O2 = prove
 (`!n recd (code:num->int16) (acc:num->B->bool)
    (pre:(int16#B)list) (g:int16) (k:B).
     s2n_key_share_chosen_gcc13_O2 n recd code acc (APPEND pre [g,k]) =
     (let i = s2n_key_share_chosen_gcc13_O2 n recd code acc pre
      and jg = s2n_key_share_first_gcc13_O2 n (\j. recd j /\ code j = g) in
      if jg < i /\ acc jg k then jg else i)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[s2n_key_share_chosen_gcc13_O2] THEN
  ABBREV_TAC `i = s2n_key_share_first_gcc13_O2 n
    (\j. (recd:num->bool) j /\
         (!j'. j' < j /\ recd j' ==> ~((code:num->int16) j' = code j)) /\
         (?e. MEM e (pre:(int16#B)list) /\ FST e = code j /\
              (acc:num->B->bool) j (SND e)))` THEN
  ABBREV_TAC `jg = s2n_key_share_first_gcc13_O2 n
    (\j. (recd:num->bool) j /\ (code:num->int16) j = g)` THEN
  MP_TAC(ISPECL [`n:num`;
    `\j. (recd:num->bool) j /\
         (!j'. j' < j /\ recd j' ==> ~((code:num->int16) j' = code j)) /\
         (?e. MEM e (pre:(int16#B)list) /\ FST e = code j /\
              (acc:num->B->bool) j (SND e))`]
    S2N_KEY_SHARE_FIRST_GCC13_O2_PROPS) THEN
  MP_TAC(ISPECL [`n:num`; `\j. (recd:num->bool) j /\ (code:num->int16) j = g`]
    S2N_KEY_SHARE_FIRST_GCC13_O2_PROPS) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "jgmin")
    ASSUME_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "imin")
    ASSUME_TAC)) THEN
  MATCH_MP_TAC S2N_KEY_SHARE_FIRST_GCC13_O2_UNIQUE THEN BETA_TAC THEN
  REWRITE_TAC[MEM_APPEND; MEM] THEN
  REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `j < i /\ j < n` STRIP_ASSUME_TAC THENL
     [POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THENL
     [USE_THEN "imin" (fun th -> MP_TAC(MP (SPEC `j:num` th)
        (ASSUME `j < i`))) THEN
      REWRITE_TAC[] THEN TRY(MATCH_MP_TAC(TAUT `p ==> ~p ==> F`)) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      EXISTS_TAC `e:int16#B` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `e:int16#B`)) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
      SUBGOAL_THEN `j:num = jg` SUBST_ALL_TAC THENL
       [REWRITE_TAC[GSYM LE_ANTISYM; GSYM NOT_LT] THEN CONJ_TAC THEN
        DISCH_TAC THENL
         [SUBGOAL_THEN `jg < n` ASSUME_TAC THENL
           [ASM_ARITH_TAC; ALL_TAC] THEN
          FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
            lhand(concl th) = `jg < n`)) THEN
          ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
          FIRST_X_ASSUM(MP_TAC o SPEC `jg:num` o check (fun th ->
            is_forall(concl th) && free_in `j:num` (concl th))) THEN
          ASM_REWRITE_TAC[];
          FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
            is_forall(concl th) && free_in `jg:num` (concl th) &&
            not(free_in `pre:(int16#B)list` (concl th)))) THEN
          ASM_REWRITE_TAC[]];
        UNDISCH_TAC `jg < (if jg < i /\ (acc:num->B->bool) jg k
                           then jg else i)` THEN
        COND_CASES_TAC THEN ASM_REWRITE_TAC[LT_REFL] THEN
        FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th) &&
          is_conj(dest_neg(concl th)))) THEN
        ASM_REWRITE_TAC[]]];
    COND_CASES_TAC THEN DISCH_TAC THENL
     [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
      SUBGOAL_THEN `jg < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `jg < n`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [X_GEN_TAC `j':num` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `j':num` o check (fun th ->
          is_forall(concl th) && free_in `jg:num` (concl th) &&
          not(free_in `pre:(int16#B)list` (concl th)))) THEN
        ASM_REWRITE_TAC[];
        EXISTS_TAC `(g:int16,k:B)` THEN REWRITE_TAC[FST; SND] THEN
        ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `i < n`)) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;
let S2N_KEY_SHARE_GSTEP_GCC13_O2_RFC = prove
 (`!n av keyeq recd (code:num->int16) (acc:num->B->bool) (key:num->A)
    none (pre:(int16#B)list) (g:int16) (k:B).
     (!i j. i < n /\ j < n /\ av i /\ av j ==> (keyeq j (key i) <=> j = i)) /\
     (!j. j < n /\ av j ==> ~keyeq j none)
     ==> s2n_key_share_gstep_gcc13_O2 n av keyeq recd code acc key
           (s2n_key_share_gval_gcc13_O2 n av recd code acc key none pre)
           (g,k) =
         s2n_key_share_gval_gcc13_O2 n av recd code acc key none
           (APPEND pre [g,k])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_key_share_gval_gcc13_O2;
              S2N_KEY_SHARE_GCHOSEN_APPEND_GCC13_O2] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  ABBREV_TAC `i = s2n_key_share_chosen_gcc13_O2 n
    (\j. (av:num->bool) j /\ recd j) code (acc:num->B->bool)
    (pre:(int16#B)list)` THEN
  ABBREV_TAC `jg = s2n_key_share_first_gcc13_O2 n
    (\j. ((av:num->bool) j /\ recd j) /\ (code:num->int16) j = g)` THEN
  SUBGOAL_THEN `i <= n /\ (i < n ==> (av:num->bool) i)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN REWRITE_TAC[s2n_key_share_chosen_gcc13_O2] THEN
    MP_TAC(ISPECL [`n:num`;
      `\j. ((av:num->bool) j /\ recd j) /\
           (!j'. j' < j /\ av j' /\ recd j'
                 ==> ~((code:num->int16) j' = code j)) /\
           (?e. MEM e (pre:(int16#B)list) /\ FST e = code j /\
                (acc:num->B->bool) j (SND e))`]
      S2N_KEY_SHARE_FIRST_GCC13_O2_PROPS) THEN
    BETA_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `\j. ((av:num->bool) j /\ recd j) /\
                               (code:num->int16) j = g`]
    S2N_KEY_SHARE_FIRST_GCC13_O2_PROPS) THEN
  ASM_REWRITE_TAC[] THEN BETA_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_key_share_gstep_gcc13_O2] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL [`n:num`; `av:num->bool`; `keyeq:num->A->bool`;
                 `recd:num->bool`; `code:num->int16`; `key:num->A`;
                 `none:A`; `i:num`; `jg:num`; `g:int16`]
    S2N_KEY_SHARE_GSEARCH_GCC13_O2) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_CASES_TAC `jg < i` THENL
   [SUBGOAL_THEN `MIN i jg = jg /\ jg < n` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(keyeq (jg:num) (if i < n then (key:num->A) i else none))`
    (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `jg < n`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      COND_CASES_TAC THENL
       [SUBGOAL_THEN `(keyeq:num->A->bool) jg (key i) <=> jg = i`
        SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
          UNDISCH_TAC `jg < i` THEN ARITH_TAC];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      COND_CASES_TAC THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `MIN i jg = i` SUBST1_TAC THENL
     [REWRITE_TAC[MIN] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `i:num`] o check (fun th ->
      is_forall(concl th) && free_in `key:num->A` (concl th))) THEN
    ASM_SIMP_TAC[]]);;
let S2N_KEY_SHARE_GFOLD_GCC13_O2_RFC = prove
 (`!n av keyeq recd (code:num->int16) (acc:num->B->bool) (key:num->A)
    none ks.
     (!i j. i < n /\ j < n /\ av i /\ av j ==> (keyeq j (key i) <=> j = i)) /\
     (!j. j < n /\ av j ==> ~keyeq j none)
     ==> s2n_key_share_gfold_gcc13_O2 n av keyeq recd code acc key none ks =
         s2n_key_share_gval_gcc13_O2 n av recd code acc key none ks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!ks pre. s2n_key_share_gfold_gcc13_O2 n av keyeq recd code
               (acc:num->B->bool) key
               (s2n_key_share_gval_gcc13_O2 n av recd code acc key none pre)
               (ks:(int16#B)list) =
             s2n_key_share_gval_gcc13_O2 n av recd code acc (key:num->A) none
               (APPEND pre ks)`
  (MP_TAC o SPECL [`ks:(int16#B)list`; `[]:(int16#B)list`])
  THENL
   [LIST_INDUCT_TAC THEN
    REWRITE_TAC[s2n_key_share_gfold_gcc13_O2; APPEND_NIL] THEN
    X_GEN_TAC `pre:(int16#B)list` THEN
    SUBST1_TAC(ISPEC `h:int16#B` (GSYM PAIR)) THEN
    MP_TAC(ISPECL [`n:num`; `av:num->bool`; `keyeq:num->A->bool`;
                   `recd:num->bool`; `code:num->int16`;
                   `acc:num->B->bool`; `key:num->A`; `none:A`;
                   `pre:(int16#B)list`; `FST(h:int16#B)`;
                   `SND(h:int16#B)`]
      S2N_KEY_SHARE_GSTEP_GCC13_O2_RFC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND];
    REWRITE_TAC[APPEND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[s2n_key_share_gval_gcc13_O2; s2n_key_share_chosen_gcc13_O2;
                MEM] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    SUBGOAL_THEN `s2n_key_share_first_gcc13_O2 n (\j:num. F) = n`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_KEY_SHARE_FIRST_GCC13_O2_UNIQUE THEN
      REWRITE_TAC[LE_REFL; LT_REFL];
      ASM_REWRITE_TAC[LT_REFL]]]);;


let S2N_KEY_SHARE_KEM_STEP_GCC13_O2_EQ = prove
 (`!none nk kg kav kid kcv kkm kcs kpk kslot (st:int64#int64#int64) g k b.
     s2n_key_share_kem_step_gcc13_O2 none nk kg kav kid kcv kkm kcs kpk kslot
       st (g,k,b) =
     (let j = s2n_key_share_first_gcc13_O2 nk
                (\j. kav j /\ (kg j = FST st \/ ~(kslot j = word 0) /\
                              kid j = g)) in
      if j < nk /\ ~(kg j = FST st) /\ LENGTH k = val(kcs j) + val(kpk j) /\ b
      then kg j,kkm j,(if kcv j = none then word 0 else kcv j)
      else st)`,
  REPLICATE_TAC 10 GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[s2n_key_share_kem_step_gcc13_O2; FST; SND]);;

let S2N_KEY_SHARE_CURVE_GCC13_O2_GFOLD = prove
 (`!nc cp cid csz cslot cc (ks:(int16#byte list#bool)list).
     s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot cc ks =
     s2n_key_share_gfold_gcc13_O2 nc (\j. T) (\j st. cp j = st)
       (\j. ~(cslot j = word 0)) cid
       (\j x. LENGTH(FST x) = val(csz j) /\ SND x) cp cc ks`,
  REPLICATE_TAC 5 GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_key_share_curve_gcc13_O2; s2n_key_share_gfold_gcc13_O2] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBST1_TAC(ISPEC `h:int16#byte list#bool` (GSYM PAIR)) THEN
  SUBST1_TAC(ISPEC `SND(h:int16#byte list#bool)` (GSYM PAIR)) THEN
  REWRITE_TAC[s2n_key_share_curve_step_gcc13_O2;
              s2n_key_share_gstep_gcc13_O2; FST; SND]);;

let S2N_KEY_SHARE_KEM_GCC13_O2_GFOLD = prove
 (`!none nk kg kav kid kcv kkm kcs kpk kslot st
    (ks:(int16#byte list#bool)list).
     s2n_key_share_kem_gcc13_O2 none nk kg kav kid kcv kkm kcs kpk kslot st
       ks =
     s2n_key_share_gfold_gcc13_O2 nk kav
       (\j (st:int64#int64#int64). kg j = FST st)
       (\j. ~(kslot j = word 0)) kid
       (\j x. LENGTH(FST x) = val(kcs j) + val(kpk j) /\ SND x)
       (\j. kg j,kkm j,(if kcv j = none then word 0 else kcv j)) st ks`,
  REPLICATE_TAC 10 GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_key_share_kem_gcc13_O2; s2n_key_share_gfold_gcc13_O2] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBST1_TAC(ISPEC `h:int16#byte list#bool` (GSYM PAIR)) THEN
  SUBST1_TAC(ISPEC `SND(h:int16#byte list#bool)` (GSYM PAIR)) THEN
  REWRITE_TAC[S2N_KEY_SHARE_KEM_STEP_GCC13_O2_EQ;
              s2n_key_share_gstep_gcc13_O2; FST; SND]);;

let S2N_KEY_SHARE_CURVE_GCC13_O2_RFC = prove
 (`!nc cp cid csz cslot (ks:(int16#byte list#bool)list).
     (!j. j < nc ==> ~(cp j = word 0)) /\
     (!i j. i < nc /\ j < nc /\ cp i = cp j ==> i = j)
     ==> s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot (word 0) ks =
         (let j = s2n_key_share_chosen_gcc13_O2 nc (\j. ~(cslot j = word 0))
                    cid (\j x. LENGTH(FST x) = val(csz j) /\ SND x) ks in
          if j < nc then cp j else word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[S2N_KEY_SHARE_CURVE_GCC13_O2_GFOLD] THEN
  W(fun (_,w) ->
    let f = lhs w in
    let args = snd(strip_comb f) in
    MP_TAC(ISPECL (butlast(butlast args) @ [last(butlast args); last args])
      S2N_KEY_SHARE_GFOLD_GCC13_O2_RFC)) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN EQ_TAC THENL
       [DISCH_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[s2n_key_share_gval_gcc13_O2] THEN BETA_TAC THEN
  REWRITE_TAC[]);;

let S2N_KEY_SHARE_KEM_GCC13_O2_RFC = prove
 (`!none nk kg kav kid kcv kkm kcs kpk kslot (ks:(int16#byte list#bool)list).
     (!j. j < nk /\ kav j ==> ~(kg j = word 0)) /\
     (!i j. i < nk /\ j < nk /\ kav i /\ kav j /\ kg i = kg j ==> i = j)
     ==> s2n_key_share_kem_gcc13_O2 none nk kg kav kid kcv kkm kcs kpk kslot
           (word 0,word 0,word 0) ks =
         (let j = s2n_key_share_chosen_gcc13_O2 nk
                    (\j. kav j /\ ~(kslot j = word 0)) kid
                    (\j x. LENGTH(FST x) = val(kcs j) + val(kpk j) /\ SND x)
                    ks in
          if j < nk then kg j,kkm j,(if kcv j = none then word 0 else kcv j)
          else word 0,word 0,word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[S2N_KEY_SHARE_KEM_GCC13_O2_GFOLD] THEN
  W(fun (_,w) ->
    let f = lhs w in
    let args = snd(strip_comb f) in
    MP_TAC(ISPECL args S2N_KEY_SHARE_GFOLD_GCC13_O2_RFC)) THEN
  ANTS_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[FST] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN EQ_TAC THENL
       [DISCH_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
      ASM_SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[s2n_key_share_gval_gcc13_O2]);;

(* ------------------------------------------------------------------------- *)
(* The resources. s2n_ks_recv_heap_gcc13_O2 live h bl cb1 cb2 cb3: in the    *)
(* state h of the allocator, the caller's blocks bl are live, the blobs cb1, *)
(* cb2 and cb3 (the numbers of their 24 bytes) can be freed and own          *)
(* different blocks (as s2n_kem_group_free requires), and the blocks of bl   *)
(* are not theirs. s2n_ks_recv_kex_gcc13_O2 kv ko m ce0 kce0 m' ce kce: from *)
(* AWS-LC's region m at the start, with the client's keys ce0 and kce0, to   *)
(* m' with the keys ce and kce: these are NULL or distinct keys, a key that  *)
(* is new was no object of AWS-LC at the start (unless at the address of an  *)
(* old key), and all other objects keep their values (as evp_kex_frame of    *)
(* crypto_kex_contracts.ml, for the four keys).                              *)
(* ------------------------------------------------------------------------- *)

let s2n_ks_recv_heap_gcc13_O2 = new_definition
 `s2n_ks_recv_heap_gcc13_O2 (live:H->(int64#num)list) (h:H)
    (bl:(int64#num)list) cb1 cb2 cb3 <=>
    (!x. MEM x bl ==> MEM x (live h)) /\
    ALL (s2n_blob_freeable (live h)) [cb1; cb2; cb3] /\
    s2n_blobs_distinct [cb1; cb2; cb3] /\
    ALL (\x. ~MEM (FST x) (MAP s2n_blobv_data [cb1; cb2; cb3])) bl`;;

let s2n_ks_recv_kex_gcc13_O2 = new_definition
 `s2n_ks_recv_kex_gcc13_O2 (kv:num->int64->kex_obj option) (ko:num->K)
    m ce0 kce0 m' ce kce <=>
    (ce = word 0 \/ ?v. kv m' ce = SOME(Kex_pkey v)) /\
    (kce = word 0 \/ ?v. kv m' kce = SOME(Kex_pkey v)) /\
    (~(ce = word 0) /\ ~(kce = word 0) ==> ~(ce = kce)) /\
    (~(ce = word 0) /\ ~(ce = ce0) /\ ~(ce = kce0) ==> kv m ce = NONE) /\
    (~(kce = word 0) /\ ~(kce = ce0) /\ ~(kce = kce0) ==> kv m kce = NONE) /\
    (!q. ~(q = word 0) /\ ~(q = ce0) /\ ~(q = kce0) /\ ~(q = ce) /\
         ~(q = kce) ==> kv m' q = kv m q) /\
    ko m' = ko m`;;

(* ------------------------------------------------------------------------- *)
(* The memory that the tables (and the policy) must be apart from: the       *)
(* connection, the stack, the TLS block, the stuffer, AWS-LC's region and    *)
(* the allocator's regions; and the GOT slots and data of the library that   *)
(* the function and its callees read, in a state.                            *)
(* ------------------------------------------------------------------------- *)

let s2n_ks_recv_apart_gcc13_O2 = new_definition
 `s2n_ks_recv_apart_gcc13_O2 (conn:int64) (stackpointer:int64) (tlsb:int64)
    (extension:int64) (ka:int64) (kl:num) (regions:(int64#num)list)
    (r:int64#num) <=>
    ALL (nonoverlapping r)
     [conn,s2n_connection_size; word_sub stackpointer (word 2528),2528;
      tlsb,libs2n_tls_size; extension,40; ka,kl] /\
    ALL (nonoverlapping r) regions`;;

let s2n_ks_recv_gots_gcc13_O2 = new_definition
 `s2n_ks_recv_gots_gcc13_O2 pc (tga:int64) (mmf:int64) (msf:int64)
    (fm:int64) (ff:int64) (pnf:int64) (stf:int64) (s1f:int64) (cnf:int64)
    (pif:int64) (scf:int64) (pgf:int64) (cff:int64) (pff:int64)
    (s:armstate) <=>
    read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
    read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
    read (memory :> bytes64(word(pc + got_memset))) s = msf /\
    read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
    read (memory :> bytes64(word(pc + got_free))) s = ff /\
    read (memory :> bytes64(word(pc + got_EVP_PKEY_new))) s = pnf /\
    read (memory :> bytes64(word(pc + got_EVP_PKEY_set_type))) s = stf /\
    read (memory :> bytes64
           (word(pc + got_EVP_PKEY_set1_tls_encodedpoint))) s = s1f /\
    read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_new_id))) s = cnf /\
    read (memory :> bytes64(word(pc + got_EVP_PKEY_paramgen_init))) s = pif /\
    read (memory :> bytes64
           (word(pc + got_EVP_PKEY_CTX_set_ec_paramgen_curve_nid))) s = scf /\
    read (memory :> bytes64(word(pc + got_EVP_PKEY_paramgen))) s = pgf /\
    read (memory :> bytes64(word(pc + got_EVP_PKEY_CTX_free))) s = cff /\
    read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s = pff /\
    read (memory :> bytes64(word(pc + got_s2n_ecc_curve_x25519))) s =
    word(pc + data_s2n_ecc_curve_x25519) /\
    read (memory :> bytes64(word(pc + got_s2n_ecc_curve_none))) s =
    word(pc + data_s2n_ecc_curve_none) /\
    read (memory :> bytes8(word(pc + data_s_s2n_stack_traces_enabled))) s =
    word 0 /\
    read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
    word(pc + s2n_mem_malloc_no_mlock_impl) /\
    read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
    word(pc + s2n_mem_free_no_mlock_impl) /\
    read (memory :> bytes8(word(pc + data_initialized))) s = word 1`;;

(* ------------------------------------------------------------------------- *)
(* The statement. The regions that the function writes, which the tables     *)
(* must not overlap, are those of the connection, the stack, the TLS block,  *)
(* the stuffer, AWS-LC's region (ka,kl) and the allocator's regions.         *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn extension config override cpolicy ep kp nc carr cp cid csz cnid cslot
   nk garr kg kid kcv kkm knid kfirst kcs kcnid kpk kslot cc0 ce0 ck0 ckm0
   ckc0 kb1 kb2 kb3 kce0 actual mode cv sv htype sm eds bdata bsize rc wc l
   m h bl cont pc returnaddress stackpointer tga mmf msf fm ff pnf stf s1f
   cnf pif scf pgf cff pff tlsb ea el ev ka kl
   (kv:num->int64->kex_obj option) (ko:num->K) pt regions align
   (heap_repr:H->armstate->bool) live alloc free.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 2528 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     s2n_ks_read_point_contract_gcc13_O2 pc tga tlsb ea el ev /\
     s2n_ks_parse_point_contract_gcc13_O2 pc 2048 tga pnf stf s1f cnf pif
      scf pgf cff tlsb ea el ev ka kl kv ko pt /\
     s2n_ks_params_free_contract_gcc13_O2 pc 2032 pff ea el ev ka kl kv ko /\
     s2n_ks_kem_recv_contract_gcc13_O2 pc 2224 regions heap_repr live alloc
      fm ff tga msf mmf tlsb ea el ev /\
     s2n_ks_kem_free_contract_gcc13_O2 pc 2112 regions heap_repr live ff tga
      msf pff tlsb ea el ev ka kl kv ko /\
     allocator_model regions align heap_repr live alloc free /\
     ALL (nonoverlapping (word_sub stackpointer (word 2528),2528))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word 2528),2528; ka,kl]
      regions /\
     (!x. MEM x bl ==> MEM x (live h)) /\
     (~(conn = word 0) /\ ~(extension = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 2528),2528; tlsb,libs2n_tls_size;
            ea,el; ka,kl; extension,40; bdata,val bsize] /\
          ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
          ~(bdata = word 0) /\
          val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize < 2 EXP 64 /\
          ALL (nonoverlapping (extension,40))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 2528),2528; tlsb,libs2n_tls_size;
            ea,el; ka,kl; bdata,val bsize] /\
          ALL (nonoverlapping (extension,40)) regions /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 2528),2528; tlsb,libs2n_tls_size;
            ka,kl] /\
          ALL (nonoverlapping (bdata,val bsize)) regions /\
          (ce0 = word 0 \/ ?v. kv m ce0 = SOME(Kex_pkey v)) /\
          (kce0 = word 0 \/ ?v. kv m kce0 = SOME(Kex_pkey v)) /\
          (~(ce0 = word 0) /\ ~(kce0 = word 0) ==> ~(ce0 = kce0)) /\
          s2n_ks_recv_heap_gcc13_O2 live h bl kb1 kb2 kb3 /\
          (~(config = word 0)
           ==> ALL (nonoverlapping (config,s2n_config_size))
                [conn,s2n_connection_size;
                 word_sub stackpointer (word 2528),2528;
                 tlsb,libs2n_tls_size; extension,40; ka,kl] /\
               ALL (nonoverlapping (config,s2n_config_size)) regions /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> ~(kp = word 0) /\
                    s2n_ks_recv_apart_gcc13_O2 conn stackpointer tlsb
                     extension ka kl regions
                     ((if override = word 0 then cpolicy else override),
                      s2n_security_policy_size) /\
                    s2n_ks_recv_apart_gcc13_O2 conn stackpointer tlsb
                     extension ka kl regions (kp,s2n_kem_preferences_size) /\
                    nk <= 4 /\
                    (!j. j < nk
                         ==> ~(kg j = word 0) /\
                             s2n_ks_recv_apart_gcc13_O2 conn stackpointer tlsb
                              extension ka kl regions
                              (word_add garr (word(8 * j)),8) /\
                             s2n_ks_recv_apart_gcc13_O2 conn stackpointer tlsb
                              extension ka kl regions
                              (kg j,s2n_kem_group_size) /\
                             (~(kcv j = word 0) /\ ~(kkm j = word 0)
                              ==> val(kcs j) + val(kpk j) < 2 EXP 16 /\
                                  s2n_ks_recv_apart_gcc13_O2 conn stackpointer
                                   tlsb extension ka kl regions
                                   (word_add (kkm j)
                                     (word s2n_kem__kem_nid),8) /\
                                  s2n_ks_recv_apart_gcc13_O2 conn stackpointer
                                   tlsb extension ka kl regions
                                   (kcv j,32))) /\
                    (~(ep = word 0)
                     ==> s2n_ks_recv_apart_gcc13_O2 conn stackpointer tlsb
                          extension ka kl regions
                          (ep,s2n_ecc_preferences_size) /\
                         nc <= 4 /\
                         (!j. j < nc
                              ==> ~(cp j = word 0) /\
                                  s2n_ks_recv_apart_gcc13_O2 conn stackpointer
                                   tlsb extension ka kl regions
                                   (word_add carr (word(8 * j)),8) /\
                                  s2n_ks_recv_apart_gcc13_O2 conn stackpointer
                                   tlsb extension ka kl regions
                                   (cp j,32)) /\
                         (!j j'. j < nc /\ j' < nk ==> ~(cid j = kid j'))))))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_key_share_recv) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = extension /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__security_policy_override)))
                         s = override /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    actual /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__client_protocol_version))) s =
                    cv /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__server_protocol_version))) s =
                    sv /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__handshake_type)))
                         s = htype /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__handshake__state_machine)))
                         s = sm /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__early_data_state))) s = eds /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ks_client_curve))) s = cc0 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ks_client_key))) s = ce0 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ks_client_kem_group))) s = ck0 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ks_client_kem))) s = ckm0 /\
                    read (memory :> bytes(word_add conn
                           (word s2n_ks_client_kem_pub),24)) s = kb1 /\
                    read (memory :> bytes(word_add conn
                           (word s2n_ks_client_kem_priv),24)) s = kb2 /\
                    read (memory :> bytes(word_add conn
                           (word s2n_ks_client_kem_ss),24)) s = kb3 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ks_client_kem_curve))) s = ckc0 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ks_client_kem_key))) s = kce0 /\
                    (!j. j < 4
                         ==> read (memory :> bytes64(word_add conn
                                    (word(s2n_ks_curves + 8 * j)))) s =
                             cslot j) /\
                    (!j. j < 4
                         ==> read (memory :> bytes64(word_add conn
                                    (word(s2n_ks_kem_groups + 8 * j)))) s =
                             kslot j)) /\
               (~(config = word 0)
                ==> read (memory :> bytes64(word_add config
                           (word s2n_config__security_policy))) s = cpolicy /\
                    (~(override = word 0 /\ cpolicy = word 0)
                     ==> read (memory :> bytes64(word_add
                                (if override = word 0 then cpolicy
                                 else override)
                                (word s2n_security_policy__ecc_preferences)))
                              s = ep /\
                         read (memory :> bytes64(word_add
                                (if override = word 0 then cpolicy
                                 else override)
                                (word s2n_security_policy__kem_preferences)))
                              s = kp)) /\
               (~(ep = word 0)
                ==> read (memory :> bytes8
                           (word_add ep (word s2n_ecc_preferences__count))) s =
                    word nc /\
                    read (memory :> bytes64(word_add ep
                           (word s2n_ecc_preferences__ecc_curves))) s = carr /\
                    (!j. j < nc
                         ==> read (memory :> bytes64
                                    (word_add carr (word(8 * j)))) s = cp j /\
                             read (memory :> bytes16(cp j)) s = cid j /\
                             read (memory :> bytes32(word_add (cp j) (word 4)))
                                  s = cnid j /\
                             read (memory :> bytes8(word_add (cp j) (word 16)))
                                  s = csz j)) /\
               (~(kp = word 0)
                ==> read (memory :> bytes8(word_add kp
                           (word s2n_kem_preferences__tls13_kem_group_count)))
                         s = word nk /\
                    read (memory :> bytes64(word_add kp
                           (word s2n_kem_preferences__tls13_kem_groups))) s =
                    garr /\
                    (!j. j < nk
                         ==> read (memory :> bytes64
                                    (word_add garr (word(8 * j)))) s = kg j /\
                             read (memory :> bytes16(word_add (kg j)
                                    (word s2n_kem_group__iana_id))) s =
                             kid j /\
                             read (memory :> bytes64(word_add (kg j)
                                    (word s2n_kem_group__curve))) s = kcv j /\
                             read (memory :> bytes64(word_add (kg j)
                                    (word s2n_kem_group__kem))) s = kkm j /\
                             read (memory :> bytes8(word_add (kg j)
                                    (word s2n_kem_group__send_kem_first))) s =
                             kfirst j /\
                             (~(kcv j = word 0) /\ ~(kkm j = word 0)
                              ==> read (memory :> bytes32(word_add (kkm j)
                                         (word s2n_kem__kem_nid))) s =
                                  knid j /\
                                  read (memory :> bytes16(word_add (kkm j)
                                         (word s2n_kem__public_key_length)))
                                       s = kpk j /\
                                  read (memory :> bytes32(word_add (kcv j)
                                         (word 4))) s = kcnid j /\
                                  read (memory :> bytes8(word_add (kcv j)
                                         (word 16))) s = kcs j))) /\
               read (memory :> bytes64 extension) s = bdata /\
               read (memory :> bytes32(word_add extension (word 8))) s =
               bsize /\
               read (memory :> bytes32(word_add extension (word 24))) s = rc /\
               read (memory :> bytes32(word_add extension (word 28))) s = wc /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               s2n_ks_recv_gots_gcc13_O2 pc tga mmf msf fm ff pnf stf s1f cnf
                pif scf pgf cff pff s /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ extension = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL /\
                  read (memory :> bytes(ka,kl)) s = m /\
                  heap_repr h s /\
                  ALL (\blk. read (memory :> bytes blk) s = cont blk) bl
                else
                (?h' m' cb1 cb2 cb3 ce kce.
                   heap_repr h' s /\
                   ALL (\blk. read (memory :> bytes blk) s = cont blk) bl /\
                   read (memory :> bytes(ka,kl)) s = m' /\
                   read (memory :> bytes(word_add conn
                          (word s2n_ks_client_kem_pub),24)) s = cb1 /\
                   read (memory :> bytes(word_add conn
                          (word s2n_ks_client_kem_priv),24)) s = cb2 /\
                   read (memory :> bytes(word_add conn
                          (word s2n_ks_client_kem_ss),24)) s = cb3 /\
                   read (memory :> bytes64(word_add conn
                          (word s2n_ks_client_key))) s = ce /\
                   read (memory :> bytes64(word_add conn
                          (word s2n_ks_client_kem_key))) s = kce /\
                   s2n_ks_recv_heap_gcc13_O2 live h' bl cb1 cb2 cb3 /\
                   s2n_ks_recv_kex_gcc13_O2 kv ko m ce0 kce0 m' ce kce) /\
                (if LENGTH l < 2 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_STUFFER_OUT_OF_DATA
                else if ~(tls_num(SUB_LIST(0,2) l) = LENGTH l - 2) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_BAD_MESSAGE
                else if s2n_key_shares_first_gcc13_O2 l /\
                        (config = word 0 \/
                         ~(override = word 0 /\ cpolicy = word 0) /\
                         ep = word 0) then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if s2n_key_shares_first_gcc13_O2 l /\
                        override = word 0 /\ cpolicy = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_INVALID_ECC_PREFERENCES
                else if s2n_get_key_shares_gcc13_O2 l = NONE then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word(if s2n_key_shares_out_of_data_gcc13_O2 l
                       then S2N_ERR_STUFFER_OUT_OF_DATA
                       else S2N_ERR_BAD_MESSAGE)
                else
                  !ks r.
                    s2n_get_key_shares_gcc13_O2 l = SOME(ks,r)
                    ==> ?vc vk.
                        LENGTH vc = LENGTH ks /\ LENGTH vk = LENGTH ks /\
                        let kav = \j. ~(kg j = word 0) /\ ~(kcv j = word 0) /\
                                     ~(kkm j = word 0) /\ ~(knid j = word 0)
                        in
                        let cc = s2n_key_share_curve_gcc13_O2 nc cp cid csz
                                   cslot cc0 (s2n_key_share_zip_gcc13_O2 ks vc)
                        and kst = s2n_key_share_kem_gcc13_O2
                                    (word(pc + data_s2n_ecc_curve_none)) nk kg
                                    kav kid kcv kkm kcs kpk kslot
                                    (ck0,ckm0,ckc0)
                                    (s2n_key_share_zip_gcc13_O2 ks vk) in
                        r = [] /\
                        read (memory :> bytes32(word_add extension (word 24)))
                             s = wc /\
                        read (memory :> bytes64(word_add conn
                               (word s2n_ks_client_curve))) s = cc /\
                        read (memory :> bytes64(word_add conn
                               (word s2n_ks_client_kem_group))) s = FST kst /\
                        read (memory :> bytes64(word_add conn
                               (word s2n_ks_client_kem))) s = FST(SND kst) /\
                        read (memory :> bytes64(word_add conn
                               (word s2n_ks_client_kem_curve))) s =
                        SND(SND kst) /\
                        (if 33 < val(s2n_connection_protocol_version_gcc13_O2
                                      actual mode cv sv) /\
                            bit 4 htype /\ ~(LENGTH ks = 1) then
                           read X0 s = word 0xffffffff /\
                           read (memory :> bytes32
                                  (word_add tlsb (word tls_s2n_errno))) s =
                           word S2N_ERR_BAD_MESSAGE
                         else if ~(FST kst = word 0) \/ ~(cc = word 0) then
                           read X0 s = word 0
                         else if val actual <= 33 then
                           read X0 s = word 0xffffffff /\
                           read (memory :> bytes32
                                  (word_add tlsb (word tls_s2n_errno))) s =
                           word S2N_ERR_INVALID_HELLO_RETRY
                         else
                         read (memory :> bytes32(word_add conn
                               (word
                                s2n_connection__handshake__handshake_type)))
                              s = word_or htype (word 16) /\
                         (if sm = word 1 then
                            read X0 s = word 0xffffffff /\
                            read (memory :> bytes32(word_add tlsb
                                   (word tls_s2n_errno))) s =
                            word S2N_ERR_SAFETY
                          else
                            read X0 s = word 0 /\
                            read (memory :> bytes32(word_add conn
                                   (word
                                    s2n_connection__handshake__state_machine)))
                                 s = word 2 /\
                            read (memory :> bytes32(word_add conn
                                   (word s2n_connection__early_data_state)))
                                 s =
                            (if eds = word 1 then word 4 else eds))))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           (if conn = word 0 \/ extension = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word 2528),2528)]
            else MAYCHANGE [memory :> bytes(word_add extension (word 24),4);
                            memory :> bytes(word_add extension (word 36),1);
                            memory :> bytes(word_add conn
                                             (word s2n_ks_client_curve),16);
                            memory :> bytes(word_add conn
                                             (word s2n_ks_client_kem_group),
                                            104);
                            memory :> bytes(word_add conn
                              (word s2n_connection__handshake__handshake_type),
                              4);
                            memory :> bytes(word_add conn
                              (word s2n_connection__handshake__state_machine),
                              4);
                            memory :> bytes(word_add conn
                              (word s2n_connection__early_data_state),4);
                            memory :> bytes(ka,kl);
                            memory :> bytes(tlsb,libs2n_tls_size);
                            memory :> bytes(word_sub stackpointer
                                             (word 2528),2528)]) ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

let S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

(* ------------------------------------------------------------------------- *)
(* The version on the theorems of the callees: the five contracts replaced   *)
(* by the hypotheses of the lemmas of s2n_client_key_share_callees_proof.ml  *)
(* that give them (with s2n_cks_replace_hyps of                              *)
(* s2n_client_key_share_parse_ecc_spec.ml): the contracts of the AWS-LC      *)
(* functions, malloc and free with 2000 bytes of stack, and memset.          *)
(* ------------------------------------------------------------------------- *)

let s2n_cks_recv_alloc_hyps =
  [`malloc_contract fm ea el ev 2000 regions (heap_repr:H->armstate->bool)
     live alloc`;
   `free_contract ff ea el ev 2000 regions (heap_repr:H->armstate->bool)
     live free`;
   `memset_contract msf ea el ev`];;

let s2n_cks_recv_contracts =
  s2n_cks_parse_ecc_contracts @
  [`s2n_ks_kem_recv_contract_gcc13_O2 pc 2224 regions
     (heap_repr:H->armstate->bool) live alloc fm ff tga msf mmf tlsb ea el
     ev`,s2n_cks_recv_alloc_hyps;
   `s2n_ks_kem_free_contract_gcc13_O2 pc 2112 regions
     (heap_repr:H->armstate->bool) live ff tga msf pff tlsb ea el ev ka kl
     (kv:num->int64->kex_obj option) (ko:num->K)`,
   tl s2n_cks_recv_alloc_hyps @ s2n_cks_evp_free_hyps];;

let S2N_CLIENT_KEY_SHARE_RECV_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
  s2n_cks_replace_hyps
   S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT
   s2n_cks_recv_contracts;;

let () = assert
  (s2n_cks_nhyps
    S2N_CLIENT_KEY_SHARE_RECV_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
   s2n_cks_nhyps
    S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT + 7);;

let S2N_CLIENT_KEY_SHARE_RECV_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_KEY_SHARE_RECV_CALLEES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
