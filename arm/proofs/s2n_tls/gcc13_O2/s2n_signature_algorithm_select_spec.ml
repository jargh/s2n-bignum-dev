(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* s2n_signature_algorithm_select(conn) in the image: the choice of the      *)
(* signature scheme with which the struct s2n_connection at conn signs its   *)
(* CertificateVerify (RFC 8446, 4.4.3; ServerKeyExchange before TLS 1.3),    *)
(* stored in the field s2n_sig_scheme_slot_gcc13_O2 below (handshake_params. *)
(* client_cert_sig_scheme for the 32-bit mode 1, S2N_CLIENT, and             *)
(* server_cert_sig_scheme otherwise).                                        *)
(*                                                                           *)
(* For a NULL conn, secure (s2n_connection__secure) or cipher suite cs (the  *)
(* first field of secure) the error S2N_ERR_NULL is reported. A server       *)
(* (mode 0) whose suite has the RSA key exchange (the key exchange kex is    *)
(* the structure s2n_rsa) signs nothing: the result is 0 if                  *)
(* server_cert_sig_scheme (cur) is s2n_null_sig_scheme, and the error        *)
(* S2N_ERR_SAFETY otherwise. Before TLS 1.2 (the byte v of                   *)
(* actual_protocol_version at most 32) the scheme is the legacy default of   *)
(* s2n_signature_algorithms_get_legacy_default (ecdsa_sha1 for ECDSA, by the *)
(* client's certificate type ptype for a client and the method auth of the   *)
(* suite otherwise, rsa_pkcs1_md5_sha1 otherwise).                           *)
(*                                                                           *)
(* Otherwise the server's preferences are the struct                         *)
(* s2n_signature_preferences prefs of the security policy, from              *)
(* s2n_connection_get_signature_preferences (S2N_ERR_NULL for a NULL         *)
(* configuration config or prefs, S2N_ERR_INVALID_SIGNATURE_ALGORITHMS_      *)
(* PREFERENCES if neither the connection's policy override nor that of the   *)
(* configuration cpolicy is set): count schemes sch i (i < count) in the     *)
(* order of preference, at sarr. No schemes is the error                     *)
(* S2N_ERR_NO_VALID_SIGNATURE_SCHEME. A scheme is valid (ok i) when it is    *)
(* not NULL and both s2n_signature_scheme_validate_for_recv (the versions    *)
(* of the scheme and, for TLS 1.3, no SHA-1 and no RSASSA-PKCS1-v1_5) and    *)
(* s2n_is_sig_scheme_valid_for_auth (a certificate of the scheme's key type, *)
(* for TLS 1.3 with the scheme's curve, compatible with the suite) accept    *)
(* it, as s2n_sig_scheme_ok_gcc13_O2 below states with the fields read by    *)
(* those functions. The peer's list ss of 16-bit IANA codes is the struct    *)
(* s2n_sig_scheme_list at handshake_params.peer_sig_scheme_list, as          *)
(* s2n_recv_supported_sig_scheme_list stores it (for a server, the client's  *)
(* signature_algorithms; see s2n_recv_supported_sig_scheme_list_spec.ml).    *)
(*                                                                           *)
(* The choice is the first valid scheme in the server's order whose code     *)
(* iana i is in ss; the result is then 0. If there is none, the code         *)
(* reports S2N_ERR_NO_VALID_SIGNATURE_SCHEME for each valid scheme (it sets  *)
(* s2n_errno, the debug information and calls s2n_calculate_stacktrace) but  *)
(* goes on, and chooses a fallback (s2n_sig_fallback_gcc13_O2 below): the    *)
(* last valid scheme that is rsa_pkcs1_sha1 or ecdsa_sha1 (the structures    *)
(* s2n_rsa_pkcs1_sha1 and s2n_ecdsa_sha1, the defaults of TLS 1.2, RFC 5246, *)
(* 7.4.1.4.1), and otherwise the first valid scheme; the result is then 0,   *)
(* with the error code left in s2n_errno. Only when no scheme is valid is    *)
(* the result -1 with S2N_ERR_NO_VALID_SIGNATURE_SCHEME. So a scheme that    *)
(* the peer did not offer can be chosen: always when ss is empty (as it is   *)
(* when s2n_recv_supported_sig_scheme_list ignored a malformed list), and    *)
(* whenever no valid scheme is offered. The lemmas after the statement give  *)
(* the fallback in these terms.                                              *)
(*                                                                           *)
(* The function uses 112 bytes of stack for its frame and 96 more for its    *)
(* callees, which the structures it reads must not overlap, nor s2n-tls's    *)
(* thread-local variables (written in the loop); it writes the field only    *)
(* when the result is 0 (and not on the RSA path).                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/relative.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/libs2n.ml";;
needs "arm/proofs/utils/s2n_tls.ml";;
needs "arm/proofs/s2n_tls/contracts.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_calculate_stacktrace_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_get_signature_preferences_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_algorithms_get_legacy_default_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_signature_scheme_validate_for_recv_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_is_sig_scheme_valid_for_auth_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_recv_supported_sig_scheme_list_spec.ml";;

let () = List.iter (fun n -> ignore(layout n))
  ["got_s2n_rsa"; "data_s2n_rsa"; "got_s2n_null_sig_scheme";
   "data_s2n_null_sig_scheme"; "got_s2n_rsa_pkcs1_sha1";
   "data_s2n_rsa_pkcs1_sha1"; "got_s2n_ecdsa_sha1"; "data_s2n_ecdsa_sha1";
   "s2n_connection__handshake_params__peer_sig_scheme_list";
   "s2n_connection__handshake_params__server_cert_sig_scheme";
   "s2n_connection__handshake_params__client_cert_sig_scheme";
   "s2n_signature_preferences__count";
   "s2n_signature_preferences__signature_schemes";
   "S2N_ERR_NO_VALID_SIGNATURE_SCHEME"];;

(* ------------------------------------------------------------------------- *)
(* The validity of a scheme: the scheme sch (with its fields minv, maxv,     *)
(* hash, alg, lnid and cnid, the libcrypto_nid of its curve) is accepted by  *)
(* s2n_signature_scheme_validate_for_recv and                                *)
(* s2n_is_sig_scheme_valid_for_auth on the connection (with its version v,   *)
(* QUIC flag quic, mode, the suite's method auth and key exchange kex with   *)
(* its flag byte eph, and the certificates c t and their fields).            *)
(* ------------------------------------------------------------------------- *)

let s2n_sig_scheme_ok_gcc13_O2 = new_definition
 `s2n_sig_scheme_ok_gcc13_O2 (v:byte) (quic:bool) (mode:int32) (auth:int32)
     (kex:int64) (eph:byte) (c:num->int64) (pk:num->int64) (ch:num->int64)
     (hd:num->int64) (hpt:num->int32) (hnid:num->int32) (sch:int64)
     (minv:byte) (maxv:byte) (hash:int32) (alg:int32) (lnid:int16)
     (cnid:int32) <=>
    ~(sch = word 0) /\
    s2n_sig_scheme_recv_ok_gcc13_O2 v quic minv maxv hash alg /\
    s2n_sig_auth_error_gcc13_O2 v mode auth kex eph alg lnid cnid
      c pk ch hd hpt hnid = 0`;;

(* ------------------------------------------------------------------------- *)
(* Where the choice is stored: the field handshake_params.                   *)
(* client_cert_sig_scheme of the connection at conn for the 32-bit mode 1    *)
(* (S2N_CLIENT), and server_cert_sig_scheme otherwise.                       *)
(* ------------------------------------------------------------------------- *)

let s2n_sig_scheme_slot_gcc13_O2 = new_definition
 `s2n_sig_scheme_slot_gcc13_O2 (conn:int64) (mode:int32) =
    word_add conn
     (word(if mode = word 1
           then s2n_connection__handshake_params__client_cert_sig_scheme
           else s2n_connection__handshake_params__server_cert_sig_scheme))`;;

(* ------------------------------------------------------------------------- *)
(* The fallback after the first n schemes when none of them is both valid    *)
(* and offered: a valid scheme i replaces the fallback if it is special      *)
(* (sp i) or there is none yet (NULL).                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_sig_fallback_gcc13_O2 = new_recursive_definition num_RECURSION
 `(!ok sp sch. s2n_sig_fallback_gcc13_O2 ok sp sch 0 = (word 0:int64)) /\
  (!ok sp sch n.
     s2n_sig_fallback_gcc13_O2 ok sp sch (SUC n) =
     if ok n /\ (sp n \/ s2n_sig_fallback_gcc13_O2 ok sp sch n = word 0)
     then (sch:num->int64) n else s2n_sig_fallback_gcc13_O2 ok sp sch n)`;;

(* ------------------------------------------------------------------------- *)
(* The fallback in terms of the schemes: NULL just when no scheme is valid   *)
(* (valid schemes are not NULL), the last valid special scheme if there is   *)
(* one, and the first valid scheme otherwise. When no valid scheme is        *)
(* offered but one is valid, the fallback is a valid scheme that is not      *)
(* offered (NOT_OFFERED).                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_SIG_FALLBACK_GCC13_O2_EQ_0 = prove
 (`!ok sp sch n.
     (!i. ok i ==> ~(sch i = word 0))
     ==> (s2n_sig_fallback_gcc13_O2 ok sp sch n = word 0 <=>
          !i. i < n ==> ~ok i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN SPEC_TAC(`n:num`,`n:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[s2n_sig_fallback_gcc13_O2; LT] THEN
  REWRITE_TAC[TAUT `(p \/ q ==> r) <=> (p ==> r) /\ (q ==> r)`;
              FORALL_AND_THM; FORALL_UNWIND_THM2] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
    ASM_CASES_TAC `(ok:num->bool) n` THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]]);;

let S2N_SIG_FALLBACK_GCC13_O2_SPECIAL = prove
 (`!ok sp sch n i.
     (!i. ok i ==> ~(sch i = word 0)) /\
     i < n /\ ok i /\ sp i /\ (!j. i < j /\ j < n ==> ~(ok j /\ sp j))
     ==> s2n_sig_fallback_gcc13_O2 ok sp sch n = sch i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[LT; s2n_sig_fallback_gcc13_O2] THEN X_GEN_TAC `i:num` THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `s2n_sig_fallback_gcc13_O2 ok sp sch n = sch i`
     ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[LT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[LT] THEN
    ASM_MESON_TAC[]]);;

let S2N_SIG_FALLBACK_GCC13_O2_FIRST = prove
 (`!ok sp sch n i.
     (!i. ok i ==> ~(sch i = word 0)) /\
     (!j. j < n ==> ~(ok j /\ sp j)) /\
     i < n /\ ok i /\ (!j. j < i ==> ~ok j)
     ==> s2n_sig_fallback_gcc13_O2 ok sp sch n = sch i`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[LT; s2n_sig_fallback_gcc13_O2] THEN X_GEN_TAC `i:num` THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`ok:num->bool`; `sp:num->bool`; `sch:num->int64`; `n:num`]
      S2N_SIG_FALLBACK_GCC13_O2_EQ_0) THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN `s2n_sig_fallback_gcc13_O2 ok sp sch n = sch i`
     ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LT];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[LT]]);;

let S2N_SIG_FALLBACK_GCC13_O2_NOT_OFFERED = prove
 (`!ok sp sch (iana:num->int16) ss n.
     (!i. ok i ==> ~(sch i = word 0)) /\
     ~(?i. i < n /\ ok i /\ MEM (iana i) ss) /\ (?i. i < n /\ ok i)
     ==> ?i. i < n /\ ok i /\ ~MEM (iana i) ss /\
             s2n_sig_fallback_gcc13_O2 ok sp sch n = sch i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `?i. i < n /\ ok i /\ (sp:num->bool) i` THENL
   [MP_TAC(MATCH_MP (TAUT `(p <=> q) ==> p ==> q`)
     (BETA_RULE(ISPEC `\k. k < n /\ ok k /\ (sp:num->bool) k` num_MAX))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `n:num` THEN MESON_TAC[LT_IMP_LE];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC S2N_SIG_FALLBACK_GCC13_O2_SPECIAL THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NOT_LE];
    MP_TAC(MATCH_MP (TAUT `(p <=> q) ==> p ==> q`)
     (BETA_RULE(ISPEC `\k. k < n /\ (ok:num->bool) k` num_WOP))) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC S2N_SIG_FALLBACK_GCC13_O2_FIRST THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LT_TRANS]]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_SIGNATURE_ALGORITHM_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT =
 `!conn secure cs mode v kex auth eph cur ptype config override cpolicy
   prefs count sarr sch iana hash alg minv maxv lnid curve cnid cflags
   fflags ex wc em wm dc pk ch hd hpt hnid ss ok pc returnaddress
   stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     count < 256 /\ LENGTH ss <= 128 /\
     (!i. ok i <=>
          s2n_sig_scheme_ok_gcc13_O2 v
           (bit 2 cflags \/ ~(config = word 0) /\ bit 1 fflags) mode auth
           kex eph
           (\t. s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t))
           pk ch hd hpt hnid (sch i) (minv i) (maxv i) (hash i) (alg i)
           (lnid i) (cnid i)) /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     (~(conn = word 0)
      ==> ALL (nonoverlapping (conn,s2n_connection_size))
           [word pc,libs2n_size; word_sub stackpointer (word 208),208;
            tlsb,libs2n_tls_size] /\
          (~(secure = word 0)
           ==> ALL (nonoverlapping (secure,8))
                [word_sub stackpointer (word 208),208;
                 tlsb,libs2n_tls_size] /\
               (~(cs = word 0)
                ==> ALL (nonoverlapping (cs,s2n_cipher_suite_size))
                     [word_sub stackpointer (word 208),208;
                      tlsb,libs2n_tls_size] /\
                    (~(kex = word 0)
                     ==> ALL (nonoverlapping (kex,1))
                          [word_sub stackpointer (word 208),208;
                           tlsb,libs2n_tls_size]))) /\
          (~(config = word 0)
           ==> ALL (nonoverlapping (config,s2n_config_size))
                [word_sub stackpointer (word 208),208;
                 tlsb,libs2n_tls_size] /\
               (~(override = word 0 /\ cpolicy = word 0)
                ==> ALL (nonoverlapping
                          ((if override = word 0 then cpolicy else override),
                           s2n_security_policy_size))
                     [word_sub stackpointer (word 208),208;
                      tlsb,libs2n_tls_size] /\
                    (~(prefs = word 0)
                     ==> ALL (nonoverlapping (prefs,16))
                          [word_sub stackpointer (word 208),208;
                           tlsb,libs2n_tls_size] /\
                         ALL (nonoverlapping (sarr,8 * count))
                          [word_sub stackpointer (word 208),208;
                           tlsb,libs2n_tls_size] /\
                         (!i. i < count /\ ~(sch i = word 0)
                              ==> ALL (nonoverlapping (sch i,56))
                                   [word_sub stackpointer (word 208),208;
                                    tlsb,libs2n_tls_size] /\
                                  ALL (nonoverlapping
                                        (word_add (curve i) (word 4),4))
                                   [word_sub stackpointer (word 208),208;
                                    tlsb,libs2n_tls_size]))))) /\
     (!t. t < 4 /\
          ~(s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t) = word 0)
          ==> ALL (nonoverlapping
                    (s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t),
                     16))
               [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
              (~(ch t = word 0)
               ==> ALL (nonoverlapping (word_add (ch t) (word 8),8))
                    [word_sub stackpointer (word 208),208;
                     tlsb,libs2n_tls_size] /\
                   (~(hd t = word 0)
                    ==> ALL (nonoverlapping (hd t,68))
                         [word_sub stackpointer (word 208),208;
                          tlsb,libs2n_tls_size])))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_signature_algorithm_select) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               (~(conn = word 0)
                ==> read (memory :> bytes64(word_add conn
                           (word s2n_connection__secure))) s = secure /\
                    read (memory :> bytes32(word_add conn
                           (word s2n_connection__mode))) s = mode /\
                    read (memory :> bytes8(word_add conn
                           (word s2n_connection__actual_protocol_version))) s =
                    v /\
                    read (memory :> bytes64(word_add conn (word
                    s2n_connection__handshake_params__server_cert_sig_scheme)))
                      s = cur /\
                    read (memory :> bytes32(word_add conn (word
                    s2n_connection__handshake_params__client_cert_pkey_type)))
                      s = ptype /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__config))) s = config /\
                    read (memory :> bytes64(word_add conn
                           (word s2n_connection__security_policy_override)))
                         s = override /\
                    read (memory :> bytes8 conn) s = cflags /\
                    read (memory :> bytes8(word_add conn (word
                    s2n_connection__handshake_params__exact_sni_match_exists)))
                         s = ex /\
                    read (memory :> bytes8(word_add conn (word
                    s2n_connection__handshake_params__wc_sni_match_exists)))
                         s = wc /\
                    (!t. t < 4
                         ==> read (memory :> bytes64(word_add conn (word
                         (s2n_connection__handshake_params__exact_sni_matches +
                          8 * t)))) s = em t /\
                             read (memory :> bytes64(word_add conn (word
                         (s2n_connection__handshake_params__wc_sni_matches +
                          8 * t)))) s = wm t) /\
                    s2n_sig_scheme_list_gcc13_O2
                     (word_add conn (word
                       s2n_connection__handshake_params__peer_sig_scheme_list))
                     ss s /\
                    (~(secure = word 0)
                     ==> read (memory :> bytes64 secure) s = cs /\
                         (~(cs = word 0)
                          ==> read (memory :> bytes64(word_add cs
                                (word s2n_cipher_suite__key_exchange_alg))) s =
                              kex /\
                              read (memory :> bytes32(word_add cs
                                (word s2n_cipher_suite__auth_method))) s =
                              auth /\
                              (~(kex = word 0)
                               ==> read (memory :> bytes8 kex) s = eph))) /\
                    (~(config = word 0)
                     ==> read (memory :> bytes64(word_add config
                                (word s2n_config__security_policy))) s =
                         cpolicy /\
                         read (memory :> bytes8 config) s = fflags /\
                         (!t. t < 4
                              ==> read (memory :> bytes64(word_add config
                                    (word(s2n_config__default_certs_by_type +
                                          8 * t)))) s = dc t) /\
                         (~(override = word 0 /\ cpolicy = word 0)
                          ==> read (memory :> bytes64(word_add
                                     (if override = word 0 then cpolicy
                                      else override)
                                     (word
                                  s2n_security_policy__signature_preferences)))
                                    s = prefs /\
                              (~(prefs = word 0)
                               ==> read (memory :> bytes8 prefs) s =
                                   word count /\
                                   read (memory :> bytes64(word_add prefs
                                    (word
                                s2n_signature_preferences__signature_schemes)))
                                     s = sarr /\
                                   (!i. i < count
                                        ==> read (memory :> bytes64(word_add
                                              sarr (word(8 * i)))) s =
                                            sch i /\
                                            (~(sch i = word 0)
                                             ==> read (memory :> bytes16
                                                   (sch i)) s = iana i /\
                                                 read (memory :> bytes32
                                                   (word_add (sch i) (word
                                       s2n_signature_scheme__hash_alg))) s =
                                                 hash i /\
                                                 read (memory :> bytes32
                                                   (word_add (sch i) (word
                                       s2n_signature_scheme__sig_alg))) s =
                                                 alg i /\
                                                 read (memory :> bytes8
                                                   (word_add (sch i) (word
                             s2n_signature_scheme__minimum_protocol_version)))
                                                   s = minv i /\
                                                 read (memory :> bytes8
                                                   (word_add (sch i) (word
                             s2n_signature_scheme__maximum_protocol_version)))
                                                   s = maxv i /\
                                                 read (memory :> bytes16
                                                   (word_add (sch i) (word
                                       s2n_signature_scheme__libcrypto_nid)))
                                                   s = lnid i /\
                                                 read (memory :> bytes64
                                                   (word_add (sch i) (word
                                   s2n_signature_scheme__signature_curve)))
                                                   s = curve i /\
                                                 read (memory :> bytes32
                                                   (word_add (curve i) (word
                                       s2n_ecc_named_curve__libcrypto_nid)))
                                                   s = cnid i)))))) /\
               (!t. t < 4 /\
                    ~(s2n_compatible_cert_gcc13_O2 ex wc (em t) (wm t) (dc t) =
                      word 0)
                    ==> read (memory :> bytes64
                               (s2n_compatible_cert_gcc13_O2 ex wc (em t)
                                 (wm t) (dc t))) s = ch t /\
                        read (memory :> bytes64(word_add
                               (s2n_compatible_cert_gcc13_O2 ex wc (em t)
                                 (wm t) (dc t))
                               (word s2n_cert_chain_and_key__private_key))) s =
                        pk t /\
                        (~(ch t = word 0)
                         ==> read (memory :> bytes64(word_add (ch t)
                                    (word s2n_cert_chain__head))) s = hd t /\
                             (~(hd t = word 0)
                              ==> read (memory :> bytes32 (hd t)) s = hpt t /\
                                  read (memory :> bytes32(word_add (hd t)
                                    (word s2n_cert__info__public_key_nid))) s =
                                  hnid t))) /\
               read (memory :> bytes64(word(pc + got_s2n_rsa))) s =
               word(pc + data_s2n_rsa) /\
               read (memory :> bytes64(word(pc + got_s2n_null_sig_scheme))) s =
               word(pc + data_s2n_null_sig_scheme) /\
               read (memory :> bytes64(word(pc + got_s2n_rsa_pkcs1_md5_sha1)))
                    s = word(pc + data_s2n_rsa_pkcs1_md5_sha1) /\
               read (memory :> bytes64(word(pc + got_s2n_ecdsa_sha1))) s =
               word(pc + data_s2n_ecdsa_sha1) /\
               read (memory :> bytes64(word(pc + got_s2n_rsa_pkcs1_sha1))) s =
               word(pc + data_s2n_rsa_pkcs1_sha1) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               (if conn = word 0 \/ secure = word 0 \/ cs = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if mode = word 0 /\ kex = word(pc + data_s2n_rsa) then
                  (if cur = word(pc + data_s2n_null_sig_scheme)
                   then read X0 s = word 0
                   else
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_SAFETY)
                else if val v <= 32 then
                  (if mode = word 1 /\
                      ~(ptype = word 0 \/ ptype = word 1 \/ ptype = word 2)
                   then
                     read X0 s = word 0xffffffff /\
                     read (memory :> bytes32
                            (word_add tlsb (word tls_s2n_errno))) s =
                     word S2N_ERR_CERT_TYPE_UNSUPPORTED
                   else
                     read X0 s = word 0 /\
                     read (memory :> bytes64
                            (s2n_sig_scheme_slot_gcc13_O2 conn mode)) s =
                     (if (if mode = word 1 then ptype = word 1
                          else auth = word 1)
                      then word(pc + data_s2n_ecdsa_sha1)
                      else word(pc + data_s2n_rsa_pkcs1_md5_sha1)))
                else if config = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if override = word 0 /\ cpolicy = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s =
                  word S2N_ERR_INVALID_SIGNATURE_ALGORITHMS_PREFERENCES
                else if prefs = word 0 then
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NULL
                else if ?i. i < count /\ ok i /\ MEM (iana i) ss then
                  read X0 s = word 0 /\
                  ?i. i < count /\ ok i /\ MEM (iana i) ss /\
                      (!j. j < i ==> ~(ok j /\ MEM (iana j) ss)) /\
                      read (memory :> bytes64
                             (s2n_sig_scheme_slot_gcc13_O2 conn mode)) s =
                      sch i
                else if ?i. i < count /\ ok i then
                  read X0 s = word 0 /\
                  read (memory :> bytes64
                         (s2n_sig_scheme_slot_gcc13_O2 conn mode)) s =
                  s2n_sig_fallback_gcc13_O2 ok
                   (\i. sch i = word(pc + data_s2n_rsa_pkcs1_sha1) \/
                        sch i = word(pc + data_s2n_ecdsa_sha1))
                   sch count
                else
                  read X0 s = word 0xffffffff /\
                  read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                       s = word S2N_ERR_NO_VALID_SIGNATURE_SCHEME))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add conn (word
                     s2n_connection__handshake_params__server_cert_sig_scheme),
                                      16);
                      memory :> bytes(word_sub stackpointer (word 208),208);
                      memory :> bytes(tlsb,libs2n_tls_size)])`;;

let S2N_SIGNATURE_ALGORITHM_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  assume_spec
   S2N_SIGNATURE_ALGORITHM_SELECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
