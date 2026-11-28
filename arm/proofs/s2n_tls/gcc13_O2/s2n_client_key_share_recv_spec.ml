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
(* server's ECC preferences (the nc curves cp j, with the codes cid j and    *)
(* the share sizes csz j) and KEM preferences (the nk hybrid groups kg k,    *)
(* with the codes kid k, curves kcv k, KEMs kkm k, the KEMs' identifiers     *)
(* knid k and public key lengths kpk k, the share sizes kcs k of the curves  *)
(* and the flags kfirst k, whose bit 0 says that the KEM's share comes       *)
(* first), for each entry, through the security policy of the connection;    *)
(* these lookups fail (at the first entry) with S2N_ERR_NULL for a NULL      *)
(* configuration or ECC preferences and S2N_ERR_INVALID_ECC_PREFERENCES if   *)
(* neither policy is set.                                                    *)
(*                                                                           *)
(* For each entry (g,k), in order: the curves are searched in the server's   *)
(* order, up to the curve cc already kept (from an earlier entry or before   *)
(* the call: the negotiated_curve of the client's ECC parameters), for the   *)
(* first one recorded as mutually supported (a slot cslot j not NULL) with   *)
(* the code g; if it has the share size LENGTH k, its share is parsed with   *)
(* s2n_client_key_share_parse_ecc into new parameters and, if the library    *)
(* accepts the point (pv), the client's ECC parameters are freed and         *)
(* replaced by the new ones (their key is not described). Then the hybrid    *)
(* groups that are available (as for s2n_kem_group_is_available; post-       *)
(* quantum key exchange is enabled in this build) are searched in the same   *)
(* way, up to the group ck already kept, for the first recorded one (a slot  *)
(* kslot j not NULL) with the code g; if LENGTH k is the sum of the share    *)
(* sizes of its curve and KEM, the shares are parsed (with                   *)
(* s2n_kem_recv_public_key and s2n_client_key_share_recv_hybrid_partial_ecc, *)
(* in the order of kfirst, or the KEM's share only for the curve             *)
(* s2n_ecc_curve_none) into new parameters, and if both are accepted (pv and *)
(* kv) the client's KEM group parameters are freed and replaced by the new   *)
(* ones: their group, KEM and curve (NULL for the curve none) are those of   *)
(* the group. Shares that are not accepted, or for groups that are not       *)
(* recorded, are ignored (no error). s2n_key_share_curve_gcc13_O2 and        *)
(* s2n_key_share_kem_gcc13_O2 below give the result, and the lemmas after    *)
(* them its relation with RFC 8446, 4.2.8, for a new connection: the curve   *)
(* kept is the most preferred curve of the server that is recorded (and the  *)
(* first recorded one with its code) for which the client sent a share that  *)
(* is accepted; likewise for the available hybrid groups. The server's order *)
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
(* The callees that use the cryptographic library are not proved: their      *)
(* behaviour is given by the contracts of s2n_client_key_share_parse_ecc_    *)
(* spec.ml (the points, with the library's verdict pv) and the two below     *)
(* (the KEM's public key, with the verdict kv, and the freeing of KEM group  *)
(* parameters), with the region (lr,ll) of the library and 2048 bytes of     *)
(* stack for it. The statement assumes that the policy's KEM preferences are *)
(* set (without them, the function fails with S2N_ERR_NULL), that the counts *)
(* nc and nk are at most 4 (the size of the arrays of mutually supported     *)
(* groups) and the pointers of the preferences not NULL (the code reports    *)
(* S2N_ERR_NULL for a NULL one), that the share sizes of a hybrid group add  *)
(* up to less than 2 EXP 16, that no curve has the code of a hybrid group    *)
(* (the IANA codes are distinct; the shares of both are read from the same   *)
(* stuffer), the invariants of a valid stuffer, that the data of its blob    *)
(* are not NULL, that the connection, the stuffer and the tables do not      *)
(* overlap the stack, the TLS block, the library's region or what the        *)
(* function writes, and that the stack and the connection do not wrap around *)
(* the end of the address space, which the data of the stuffer end before    *)
(* (so that the data of a share are not NULL, even for an empty one). It     *)
(* uses 304 bytes of stack for its frame and 2160 more for its callees.      *)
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
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_parse_ecc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_hybrid_partial_ecc_spec.ml";;

(* ------------------------------------------------------------------------- *)
(* Shorter names for the fields of s2n_connection__kex_params that the       *)
(* function reads or writes: the arrays of the mutually supported curves and *)
(* hybrid groups, and the client's ECC parameters (curve and key) and KEM    *)
(* group parameters (104 bytes: the group, the KEM at 8 and the curve at     *)
(* 88).                                                                      *)
(* ------------------------------------------------------------------------- *)

install_layout
 ["s2n_ks_curves",
  layout "s2n_connection__kex_params__mutually_supported_curves";
  "s2n_ks_kem_groups",
  layout "s2n_connection__kex_params__mutually_supported_kem_groups";
  "s2n_ks_client_curve",
  layout("s2n_connection__kex_params__client_ecc_evp_params__" ^
         "negotiated_curve");
  "s2n_ks_client_kem_group",
  layout("s2n_connection__kex_params__client_kem_group_params__" ^
         "kem_group");
  "s2n_ks_client_kem",
  layout("s2n_connection__kex_params__client_kem_group_params__" ^
         "kem_params__kem");
  "s2n_ks_client_kem_curve",
  layout("s2n_connection__kex_params__client_kem_group_params__" ^
         "ecc_params__negotiated_curve")];;

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_client_key_share_recv"; "s2n_kem_recv_public_key";
   "s2n_kem_group_free"; "got_s2n_ecc_curve_none"; "data_s2n_ecc_curve_none";
   "got_s2n_ecc_curve_x25519"; "data_s2n_ecc_curve_x25519";
   "s2n_kem_group__send_kem_first"; "s2n_kem__public_key_length";
   "S2N_ERR_STUFFER_OUT_OF_DATA"; "S2N_ERR_BAD_MESSAGE"];;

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
(* The shares kept. s2n_key_share_first_gcc13_O2 n P: the first index below  *)
(* n with P, or n if there is none. For the curves (j < nc: pointers cp j,   *)
(* codes cid j, share sizes csz j, slots cslot j of the mutually supported   *)
(* curves) and the curve cc kept so far, the step for an entry (g,k): the    *)
(* search stops at the first j that is cc or a recorded curve with the code  *)
(* g, and the curve is kept if it is not cc, has the share size LENGTH k and *)
(* the library accepts the share (pv). For the hybrid groups (k < nk, with   *)
(* ka k their availability) the same, among the available groups, for the    *)
(* triple (group, KEM, curve) kept: a group is kept if LENGTH k is the sum   *)
(* kcs + kpk of the share sizes of its curve and its KEM and the library     *)
(* accepts the KEM's share (kv) and the curve's (pv), which come in the      *)
(* order of kfirst (the KEM's alone for the curve none). The results are the *)
(* steps over the entries in order.                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_key_share_first_gcc13_O2 = new_definition
 `s2n_key_share_first_gcc13_O2 n (P:num->bool) =
    if ?i. i < n /\ P i then minimal i. i < n /\ P i else n`;;

let s2n_key_share_curve_step_gcc13_O2 = define
 `s2n_key_share_curve_step_gcc13_O2 nc (cp:num->int64) (cid:num->int16)
     (csz:num->byte) (cslot:num->int64) (pv:int64->byte list->bool)
     (cc:int64) (g:int16,k:byte list) =
    let j = s2n_key_share_first_gcc13_O2 nc
              (\j. cp j = cc \/ ~(cslot j = word 0) /\ cid j = g) in
    if j < nc /\ ~(cp j = cc) /\ LENGTH k = val(csz j) /\ pv (cp j) k
    then cp j else cc`;;

let s2n_key_share_curve_gcc13_O2 = define
 `(s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot pv cc [] = cc) /\
  (s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot pv cc (CONS e es) =
     s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot pv
      (s2n_key_share_curve_step_gcc13_O2 nc cp cid csz cslot pv cc e) es)`;;

let s2n_key_share_kem_accept_gcc13_O2 = new_definition
 `s2n_key_share_kem_accept_gcc13_O2 (none:int64) (curve:int64) (kem:int64)
     (first:bool) cs pk (pv:int64->byte list->bool)
     (kv:int64->byte list->bool) (k:byte list) <=>
    if curve = none then kv kem (SUB_LIST(0,pk) k)
    else if first
    then kv kem (SUB_LIST(0,pk) k) /\ pv curve (SUB_LIST(pk,cs) k)
    else pv curve (SUB_LIST(0,cs) k) /\ kv kem (SUB_LIST(cs,pk) k)`;;

let s2n_key_share_kem_step_gcc13_O2 = define
 `s2n_key_share_kem_step_gcc13_O2 none nk (kg:num->int64) (ka:num->bool)
     (kid:num->int16) (kcv:num->int64) (kkm:num->int64) (kfirst:num->byte)
     (kcs:num->byte) (kpk:num->int16) (kslot:num->int64) pv kv
     (ck:int64,ckm:int64,ckc:int64) (g:int16,k:byte list) =
    let j = s2n_key_share_first_gcc13_O2 nk
              (\j. ka j /\ (kg j = ck \/ ~(kslot j = word 0) /\ kid j = g)) in
    if j < nk /\ ~(kg j = ck) /\ LENGTH k = val(kcs j) + val(kpk j) /\
       s2n_key_share_kem_accept_gcc13_O2 none (kcv j) (kkm j)
        (bit 0 (kfirst j)) (val(kcs j)) (val(kpk j)) pv kv k
    then kg j,kkm j,(if kcv j = none then word 0 else kcv j)
    else ck,ckm,ckc`;;

let s2n_key_share_kem_gcc13_O2 = define
 `(s2n_key_share_kem_gcc13_O2 none nk kg ka kid kcv kkm kfirst kcs kpk kslot
     pv kv st [] = st) /\
  (s2n_key_share_kem_gcc13_O2 none nk kg ka kid kcv kkm kfirst kcs kpk kslot
     pv kv st (CONS e es) =
     s2n_key_share_kem_gcc13_O2 none nk kg ka kid kcv kkm kfirst kcs kpk
      kslot pv kv
      (s2n_key_share_kem_step_gcc13_O2 none nk kg ka kid kcv kkm kfirst kcs
        kpk kslot pv kv st e) es)`;;

(* ------------------------------------------------------------------------- *)
(* The relation with RFC 8446, 4.2.8. Both folds are instances of one        *)
(* (s2n_key_share_gfold_gcc13_O2), whose step searches the candidates j < n  *)
(* in the server's order for the first available one that is the one kept    *)
(* (keyeq) or is recorded (recd) with the code of the entry, and keeps it if *)
(* it is not the one kept and the share is accepted. For a connection that   *)
(* has kept nothing yet, with the candidates distinct and not NULL, the one  *)
(* kept after the client's entries ks is given by                            *)
(* s2n_key_share_chosen_gcc13_O2: the most preferred candidate of the server *)
(* (the least index) that is available and recorded as mutually supported,   *)
(* is the first such one with its code, and for which the client sent a      *)
(* share that is accepted (of the right size, and accepted by the library).  *)
(* The client's order of the shares, repeated shares and shares for other    *)
(* groups do not matter (S2N_KEY_SHARE_CURVE_GCC13_O2_RFC and                *)
(* S2N_KEY_SHARE_KEM_GCC13_O2_RFC).                                          *)
(* ------------------------------------------------------------------------- *)

let s2n_key_share_chosen_gcc13_O2 = new_definition
 `s2n_key_share_chosen_gcc13_O2 n (recd:num->bool) (code:num->int16)
    (acc:num->byte list->bool) (ks:(int16#byte list)list) =
    s2n_key_share_first_gcc13_O2 n
     (\j. recd j /\ (!j'. j' < j /\ recd j' ==> ~(code j' = code j)) /\
          ?e. MEM e ks /\ FST e = code j /\ acc j (SND e))`;;

let s2n_key_share_gstep_gcc13_O2 = define
 `s2n_key_share_gstep_gcc13_O2 n (av:num->bool) (keyeq:num->A->bool)
     (recd:num->bool) (code:num->int16) (acc:num->byte list->bool)
     (key:num->A) (st:A) (g:int16,k:byte list) =
    let j = s2n_key_share_first_gcc13_O2 n
              (\j. av j /\ (keyeq j st \/ recd j /\ code j = g)) in
    if j < n /\ ~keyeq j st /\ acc j k then key j else st`;;

let s2n_key_share_gfold_gcc13_O2 = define
 `(s2n_key_share_gfold_gcc13_O2 n av keyeq recd code acc key (st:A) [] =
   st) /\
  (s2n_key_share_gfold_gcc13_O2 n av keyeq recd code acc key st (CONS e es) =
     s2n_key_share_gfold_gcc13_O2 n av keyeq recd code acc key
      (s2n_key_share_gstep_gcc13_O2 n av keyeq recd code acc key st e) es)`;;

let s2n_key_share_gval_gcc13_O2 = new_definition
 `s2n_key_share_gval_gcc13_O2 n (av:num->bool) (recd:num->bool) code acc
     (key:num->A) (none:A) ks =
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
 (`!n recd (code:num->int16) (acc:num->byte list->bool)
    (pre:(int16#byte list)list) (g:int16) (k:byte list).
     s2n_key_share_chosen_gcc13_O2 n recd code acc (APPEND pre [g,k]) =
     (let i = s2n_key_share_chosen_gcc13_O2 n recd code acc pre
      and jg = s2n_key_share_first_gcc13_O2 n (\j. recd j /\ code j = g) in
      if jg < i /\ acc jg k then jg else i)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[s2n_key_share_chosen_gcc13_O2] THEN
  ABBREV_TAC `i = s2n_key_share_first_gcc13_O2 n
    (\j. (recd:num->bool) j /\
         (!j'. j' < j /\ recd j' ==> ~((code:num->int16) j' = code j)) /\
         (?e. MEM e (pre:(int16#byte list)list) /\ FST e = code j /\
              (acc:num->byte list->bool) j (SND e)))` THEN
  ABBREV_TAC `jg = s2n_key_share_first_gcc13_O2 n
    (\j. (recd:num->bool) j /\ (code:num->int16) j = g)` THEN
  MP_TAC(ISPECL [`n:num`;
    `\j. (recd:num->bool) j /\
         (!j'. j' < j /\ recd j' ==> ~((code:num->int16) j' = code j)) /\
         (?e. MEM e (pre:(int16#byte list)list) /\ FST e = code j /\
              (acc:num->byte list->bool) j (SND e))`]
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
      EXISTS_TAC `e:int16#byte list` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
        lhs(concl th) = `e:int16#byte list`)) THEN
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
            not(free_in `pre:(int16#byte list)list` (concl th)))) THEN
          ASM_REWRITE_TAC[]];
        UNDISCH_TAC `jg < (if jg < i /\ (acc:num->byte list->bool) jg k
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
          not(free_in `pre:(int16#byte list)list` (concl th)))) THEN
        ASM_REWRITE_TAC[];
        EXISTS_TAC `(g:int16,k:byte list)` THEN REWRITE_TAC[FST; SND] THEN
        ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `i < n`)) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;
let S2N_KEY_SHARE_GSTEP_GCC13_O2_RFC = prove
 (`!n av keyeq recd (code:num->int16) (acc:num->byte list->bool) (key:num->A)
    none (pre:(int16#byte list)list) (g:int16) (k:byte list).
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
    (\j. (av:num->bool) j /\ recd j) code acc pre` THEN
  ABBREV_TAC `jg = s2n_key_share_first_gcc13_O2 n
    (\j. ((av:num->bool) j /\ recd j) /\ (code:num->int16) j = g)` THEN
  SUBGOAL_THEN `i <= n /\ (i < n ==> (av:num->bool) i)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN REWRITE_TAC[s2n_key_share_chosen_gcc13_O2] THEN
    MP_TAC(ISPECL [`n:num`;
      `\j. ((av:num->bool) j /\ recd j) /\
           (!j'. j' < j /\ av j' /\ recd j'
                 ==> ~((code:num->int16) j' = code j)) /\
           (?e. MEM e (pre:(int16#byte list)list) /\ FST e = code j /\
                (acc:num->byte list->bool) j (SND e))`]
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
 (`!n av keyeq recd (code:num->int16) (acc:num->byte list->bool) (key:num->A)
    none ks.
     (!i j. i < n /\ j < n /\ av i /\ av j ==> (keyeq j (key i) <=> j = i)) /\
     (!j. j < n /\ av j ==> ~keyeq j none)
     ==> s2n_key_share_gfold_gcc13_O2 n av keyeq recd code acc key none ks =
         s2n_key_share_gval_gcc13_O2 n av recd code acc key none ks`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!ks pre. s2n_key_share_gfold_gcc13_O2 n av keyeq recd code acc key
               (s2n_key_share_gval_gcc13_O2 n av recd code acc key none pre)
               ks =
             s2n_key_share_gval_gcc13_O2 n av recd code acc (key:num->A) none
               (APPEND pre ks)`
  (MP_TAC o SPECL [`ks:(int16#byte list)list`; `[]:(int16#byte list)list`])
  THENL
   [LIST_INDUCT_TAC THEN
    REWRITE_TAC[s2n_key_share_gfold_gcc13_O2; APPEND_NIL] THEN
    X_GEN_TAC `pre:(int16#byte list)list` THEN
    SUBST1_TAC(ISPEC `h:int16#byte list` (GSYM PAIR)) THEN
    MP_TAC(ISPECL [`n:num`; `av:num->bool`; `keyeq:num->A->bool`;
                   `recd:num->bool`; `code:num->int16`;
                   `acc:num->byte list->bool`; `key:num->A`; `none:A`;
                   `pre:(int16#byte list)list`; `FST(h:int16#byte list)`;
                   `SND(h:int16#byte list)`]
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
 (`!none nk kg ka kid kcv kkm kfirst kcs kpk kslot pv kv
    (st:int64#int64#int64) g k.
     s2n_key_share_kem_step_gcc13_O2 none nk kg ka kid kcv kkm kfirst kcs kpk
       kslot pv kv st (g,k) =
     (let j = s2n_key_share_first_gcc13_O2 nk
                (\j. ka j /\ (kg j = FST st \/ ~(kslot j = word 0) /\
                              kid j = g)) in
      if j < nk /\ ~(kg j = FST st) /\ LENGTH k = val(kcs j) + val(kpk j) /\
         s2n_key_share_kem_accept_gcc13_O2 none (kcv j) (kkm j)
          (bit 0 (kfirst j)) (val(kcs j)) (val(kpk j)) pv kv k
      then kg j,kkm j,(if kcv j = none then word 0 else kcv j)
      else st)`,
  REPLICATE_TAC 13 GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[s2n_key_share_kem_step_gcc13_O2; FST; SND]);;

let S2N_KEY_SHARE_CURVE_GCC13_O2_GFOLD = prove
 (`!nc cp cid csz cslot pv cc ks.
     s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot pv cc ks =
     s2n_key_share_gfold_gcc13_O2 nc (\j. T) (\j st. cp j = st)
       (\j. ~(cslot j = word 0)) cid
       (\j k. LENGTH k = val(csz j) /\ pv (cp j) k) cp cc ks`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_key_share_curve_gcc13_O2; s2n_key_share_gfold_gcc13_O2] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBST1_TAC(ISPEC `h:int16#byte list` (GSYM PAIR)) THEN
  REWRITE_TAC[s2n_key_share_curve_step_gcc13_O2;
              s2n_key_share_gstep_gcc13_O2]);;

let S2N_KEY_SHARE_KEM_GCC13_O2_GFOLD = prove
 (`!none nk kg ka kid kcv kkm kfirst kcs kpk kslot pv kv st ks.
     s2n_key_share_kem_gcc13_O2 none nk kg ka kid kcv kkm kfirst kcs kpk
       kslot pv kv st ks =
     s2n_key_share_gfold_gcc13_O2 nk ka
       (\j (st:int64#int64#int64). kg j = FST st)
       (\j. ~(kslot j = word 0)) kid
       (\j k. LENGTH k = val(kcs j) + val(kpk j) /\
              s2n_key_share_kem_accept_gcc13_O2 none (kcv j) (kkm j)
               (bit 0 (kfirst j)) (val(kcs j)) (val(kpk j)) pv kv k)
       (\j. kg j,kkm j,(if kcv j = none then word 0 else kcv j)) st ks`,
  REPLICATE_TAC 13 GEN_TAC THEN ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[s2n_key_share_kem_gcc13_O2; s2n_key_share_gfold_gcc13_O2] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBST1_TAC(ISPEC `h:int16#byte list` (GSYM PAIR)) THEN
  REWRITE_TAC[S2N_KEY_SHARE_KEM_STEP_GCC13_O2_EQ;
              s2n_key_share_gstep_gcc13_O2]);;
let S2N_KEY_SHARE_CURVE_GCC13_O2_RFC = prove
 (`!nc cp cid csz cslot pv ks.
     (!j. j < nc ==> ~(cp j = word 0)) /\
     (!i j. i < nc /\ j < nc /\ cp i = cp j ==> i = j)
     ==> s2n_key_share_curve_gcc13_O2 nc cp cid csz cslot pv (word 0) ks =
         (let j = s2n_key_share_chosen_gcc13_O2 nc (\j. ~(cslot j = word 0))
                    cid (\j k. LENGTH k = val(csz j) /\ pv (cp j) k) ks in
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
 (`!none nk kg ka kid kcv kkm kfirst kcs kpk kslot pv kv ks.
     (!j. j < nk /\ ka j ==> ~(kg j = word 0)) /\
     (!i j. i < nk /\ j < nk /\ ka i /\ ka j /\ kg i = kg j ==> i = j)
     ==> s2n_key_share_kem_gcc13_O2 none nk kg ka kid kcv kkm kfirst kcs kpk
           kslot pv kv (word 0,word 0,word 0) ks =
         (let j = s2n_key_share_chosen_gcc13_O2 nk
                    (\j. ka j /\ ~(kslot j = word 0)) kid
                    (\j k. LENGTH k = val(kcs j) + val(kpk j) /\
                           s2n_key_share_kem_accept_gcc13_O2 none (kcv j)
                            (kkm j) (bit 0 (kfirst j)) (val(kcs j))
                            (val(kpk j)) pv kv k) ks in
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
(* The contract of s2n_kem_recv_public_key(stuffer, kem_params): for the     *)
(* struct s2n_kem_params at kem_params (80 bytes: the KEM kem at 0, its      *)
(* public key, a struct s2n_blob, at 8) whose KEM has the 16-bit public key  *)
(* length pklen (at s2n_kem__public_key_length), and a stuffer with pklen    *)
(* bytes b left at its read cursor, the result is 0 if the library accepts   *)
(* the key (kv kem b), with the read cursor advanced by pklen, and -1        *)
(* otherwise. It may change the blob of the public key (which the library    *)
(* allocates), the read cursor of the stuffer, the region (lr,ll) and        *)
(* s2n-tls's thread-local variables, and use n bytes of stack.               *)
(* ------------------------------------------------------------------------- *)

let s2n_client_key_share_kem_recv_contract_gcc13_O2 = new_definition
 `s2n_client_key_share_kem_recv_contract_gcc13_O2
    (pc:num) (n:num) (tga:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num)
    (lr:int64) (ll:num) (kv:int64->byte list->bool) <=>
  !stuffer kem_params kem data rc wc pklen b returnaddress stackpointer.
     aligned 16 stackpointer /\ ~(stuffer = word 0) /\
     ~(kem_params = word 0) /\ ~(kem = word 0) /\ ~(data = word 0) /\
     val rc + val pklen <= val wc /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; lr,ll; stuffer,40; kem_params,32] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; lr,ll; stuffer,40; kem_params,32] /\
     ALL (nonoverlapping (lr,ll))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; stuffer,40; kem_params,32] /\
     nonoverlapping (stuffer,40) (kem_params,32)
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_kem_recv_public_key) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = stuffer /\ read X1 s = kem_params /\
               read (memory :> bytes64 kem_params) s = kem /\
               read (memory :> bytes16(word_add kem
                      (word s2n_kem__public_key_length))) s = pklen /\
               read (memory :> bytes64 stuffer) s = data /\
               read (memory :> bytes32(word_add stuffer (word 24))) s = rc /\
               read (memory :> bytes32(word_add stuffer (word 28))) s = wc /\
               read (memory :> bytelist(word_add data (word(val rc)),
                                        val pklen)) s = b /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if kv kem b
                then read X0 s = word 0 /\
                     read (memory :> bytes32(word_add stuffer (word 24))) s =
                     word(val rc + val pklen)
                else read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(word_add kem_params (word 8),24);
                      memory :> bytes(word_add stuffer (word 24),4);
                      memory :> bytes(lr,ll);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The contract of s2n_kem_group_free(params): the KEM keys (the three blobs *)
(* of the KEM parameters) and the curve's key of the struct                  *)
(* s2n_kem_group_params at params (not NULL) are freed, and the result is 0. *)
(* It may change the 104 bytes of the parameters, the region (lr,ll) and     *)
(* s2n-tls's thread-local variables, and use n bytes of stack. (The code     *)
(* fails only for a blob that owns no memory but is not empty, which s2n's   *)
(* allocation functions do not make.)                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_client_key_share_kem_free_contract_gcc13_O2 = new_definition
 `s2n_client_key_share_kem_free_contract_gcc13_O2
    (pc:num) (n:num) (tga:int64) (tlsb:int64) (ea:int64) (el:num) (ev:num)
    (lr:int64) (ll:num) <=>
  !params returnaddress stackpointer.
     aligned 16 stackpointer /\ ~(params = word 0) /\
     ALL (nonoverlapping (word_sub stackpointer (word n),n))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; lr,ll; params,104] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; lr,ll; params,104] /\
     ALL (nonoverlapping (lr,ll))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; params,104]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_kem_group_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\ read X0 s = word 0)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word n),n);
                      memory :> bytes(params,104);
                      memory :> bytes(lr,ll);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

(* ------------------------------------------------------------------------- *)
(* The statement. The regions that the function writes, which the tables     *)
(* must not overlap, are those of the connection, the stack, the TLS block,  *)
(* the stuffer and the library's region (lr,ll).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn extension config override cpolicy ep kp nc carr cp cid csz cslot
   nk garr kg kid kcv kkm knid kfirst kcs kpk kslot cc0 ck0 ckm0 ckc0
   actual mode cv sv htype sm eds bdata bsize rc wc l pv kv
   pc returnaddress stackpointer tga mmf tlsb ea el ev lr ll.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\ 2464 <= val stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     s2n_client_key_share_read_point_contract_gcc13_O2 pc tga tlsb ea el ev /\
     s2n_client_key_share_parse_point_contract_gcc13_O2 pc 2048 tga tlsb
      ea el ev lr ll pv /\
     s2n_client_key_share_params_free_contract_gcc13_O2 pc 2048 tga tlsb
      ea el ev lr ll /\
     s2n_client_key_share_kem_recv_contract_gcc13_O2 pc 2048 tga tlsb
      ea el ev lr ll kv /\
     s2n_client_key_share_kem_free_contract_gcc13_O2 pc 2048 tga tlsb
      ea el ev lr ll /\
     ALL (nonoverlapping (word_sub stackpointer (word 2464),2464))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; lr,ll] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; lr,ll] /\
     ALL (nonoverlapping (lr,ll))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0) /\ ~(extension = word 0)
      ==> val conn + s2n_connection_size <= 2 EXP 64 /\
          ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 2464),2464; tlsb,libs2n_tls_size;
            ea,el; lr,ll; extension,40; bdata,val bsize] /\
          ~(bdata = word 0) /\
          val rc <= val wc /\ val wc <= val bsize /\
          val bdata + val bsize < 2 EXP 64 /\
          ALL (nonoverlapping (extension,40))
           [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
            word_sub stackpointer (word 2464),2464; tlsb,libs2n_tls_size;
            ea,el; lr,ll; bdata,val bsize] /\
          ALL (nonoverlapping (bdata,val bsize))
           [word_sub stackpointer (word 2464),2464; tlsb,libs2n_tls_size;
            lr,ll] /\
          (~(config = word 0)
           ==> ALL (nonoverlapping (config,s2n_config_size))
                [conn,s2n_connection_size;
                 word_sub stackpointer (word 2464),2464;
                 tlsb,libs2n_tls_size; extension,40; lr,ll] /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> ~(kp = word 0) /\
                    ALL (nonoverlapping
                          ((if override = word 0 then cpolicy else override),
                           s2n_security_policy_size))
                     [conn,s2n_connection_size;
                      word_sub stackpointer (word 2464),2464;
                      tlsb,libs2n_tls_size; extension,40; lr,ll] /\
                    ALL (nonoverlapping (kp,s2n_kem_preferences_size))
                     [conn,s2n_connection_size;
                      word_sub stackpointer (word 2464),2464;
                      tlsb,libs2n_tls_size; extension,40; lr,ll] /\
                    nk <= 4 /\
                    (!j. j < nk
                         ==> ~(kg j = word 0) /\
                             ALL (nonoverlapping
                                   (word_add garr (word(8 * j)),8))
                              [conn,s2n_connection_size;
                               word_sub stackpointer (word 2464),2464;
                               tlsb,libs2n_tls_size; extension,40; lr,ll] /\
                             ALL (nonoverlapping (kg j,s2n_kem_group_size))
                              [conn,s2n_connection_size;
                               word_sub stackpointer (word 2464),2464;
                               tlsb,libs2n_tls_size; extension,40; lr,ll] /\
                             (~(kcv j = word 0) /\ ~(kkm j = word 0)
                              ==> val(kcs j) + val(kpk j) < 2 EXP 16 /\
                                  ALL (nonoverlapping
                                        (word_add (kkm j)
                                          (word s2n_kem__kem_nid),8))
                                   [conn,s2n_connection_size;
                                    word_sub stackpointer (word 2464),2464;
                                    tlsb,libs2n_tls_size; extension,40;
                                    lr,ll] /\
                                  ALL (nonoverlapping
                                        (word_add (kcv j) (word 16),1))
                                   [conn,s2n_connection_size;
                                    word_sub stackpointer (word 2464),2464;
                                    tlsb,libs2n_tls_size; extension,40;
                                    lr,ll])) /\
                    (~(ep = word 0)
                     ==> ALL (nonoverlapping (ep,s2n_ecc_preferences_size))
                          [conn,s2n_connection_size;
                           word_sub stackpointer (word 2464),2464;
                           tlsb,libs2n_tls_size; extension,40; lr,ll] /\
                         nc <= 4 /\
                         (!j. j < nc
                              ==> ~(cp j = word 0) /\
                                  ALL (nonoverlapping
                                        (word_add carr (word(8 * j)),8))
                                   [conn,s2n_connection_size;
                                    word_sub stackpointer (word 2464),2464;
                                    tlsb,libs2n_tls_size; extension,40;
                                    lr,ll] /\
                                  ALL (nonoverlapping (cp j,17))
                                   [conn,s2n_connection_size;
                                    word_sub stackpointer (word 2464),2464;
                                    tlsb,libs2n_tls_size; extension,40;
                                    lr,ll]) /\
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
                           (word s2n_ks_client_kem_group))) s = ck0 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ks_client_kem))) s = ckm0 /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_ks_client_kem_curve))) s = ckc0 /\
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
                                  read (memory :> bytes8(word_add (kcv j)
                                         (word 16))) s = kcs j))) /\
               read (memory :> bytes64 extension) s = bdata /\
               read (memory :> bytes32(word_add extension (word 8))) s =
               bsize /\
               read (memory :> bytes32(word_add extension (word 24))) s = rc /\
               read (memory :> bytes32(word_add extension (word 28))) s = wc /\
               read (memory :> bytelist(word_add bdata (word(val rc)),
                                        val wc - val rc)) s = l /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_s2n_ecc_curve_x25519)))
                    s = word(pc + data_s2n_ecc_curve_x25519) /\
               read (memory :> bytes64(word(pc + got_s2n_ecc_curve_none)))
                    s = word(pc + data_s2n_ecc_curve_none) /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ extension = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if LENGTH l < 2 then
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
                    ==> let ka = \j. ~(kg j = word 0) /\ ~(kcv j = word 0) /\
                                     ~(kkm j = word 0) /\ ~(knid j = word 0)
                        in
                        let cc = s2n_key_share_curve_gcc13_O2 nc cp cid csz
                                   cslot pv cc0 ks
                        and kst = s2n_key_share_kem_gcc13_O2
                                    (word(pc + data_s2n_ecc_curve_none)) nk kg
                                    ka kid kcv kkm kfirst kcs kpk kslot pv kv
                                    (ck0,ckm0,ckc0) ks in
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
                                 s = (if eds = word 1 then word 4 else eds)))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 2464),2464)]
           ,,
           (if conn = word 0 \/ extension = word 0
            then MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size)]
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
                            memory :> bytes(lr,ll);
                            memory :> bytes(tlsb,libs2n_tls_size)]))`;;

let S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_CLIENT_KEY_SHARE_RECV_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
