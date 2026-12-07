(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The signature scheme and the certificate that s2n_process_client_hello    *)
(* stores are legal for the hello and the configuration (lemmas only, no     *)
(* machine code): tls_cv_scheme_ok of the code read at the scheme pointer    *)
(* (s2n_connection__handshake_params__server_cert_sig_scheme, conn + 1416)   *)
(* and a certificate of the configuration, the one of the pointer at conn    *)
(* + 1432 among the default certificates of the configuration                *)
(* (s2n_certs_at of toplevel_internal.ml), for which tls_cert_legal holds.   *)
(* The post of s2n_process_client_hello_spec.ml gives the scheme as a        *)
(* pointer x with s2n_prch_sa_stored_gcc13_O2 (the first scheme of the       *)
(* server's preferences that is valid and that the client lists; if the      *)
(* client lists none of the valid ones a fallback, so a scheme that the      *)
(* client did not offer) after s2n_prch_sa_err_gcc13_O2 = NONE, and the      *)
(* certificate as the compatible certificate of the key type of the scheme   *)
(* (s2n_prch_sc_post_gcc13_O2). S2N_CHB_SCHEME_CHOICE turns the two          *)
(* decisions into a scheme i of the preferences with ok i (and offered, or   *)
(* none offered is valid); S2N_CHB_SCHEME_OK_CHAR, S2N_CHB_SCHEME_SOUND      *)
(* and S2N_CHB_SCHEME_COMPLETE say what the validity ok i of                 *)
(* s2n_signature_algorithm_select_spec.ml means, given the facts about the   *)
(* scheme's row (s2n_chb_scheme_row: the table of the 21 scheme structs of   *)
(* the image, s2n_chb_in_table and S2N_CHB_SCHEME_ROW_IMAGE) and about the   *)
(* certificate of its key type (s2n_chb_cert_ghosts: the ghosts of the       *)
(* select spec read the chain, the key, the leaf and the type and curve of   *)
(* the leaf's key; S2N_CHB_CERT_GHOSTS_USE relates them to s2n_cert_rel of   *)
(* the configuration). S2N_CHB_OFFERED_OK: a scheme that a configured        *)
(* certificate makes and that is allowed in a CertificateVerify is valid     *)
(* when the compatible certificate of its type is that certificate.          *)
(* S2N_CHB_CERT_LEGAL is the lemma for a caller. The three ways of           *)
(* tls_cert_legal: the scheme is offered; or the client offers no scheme     *)
(* that a configured certificate makes (the code then falls back to a        *)
(* scheme that was not offered, which the RFC allows only in that case:      *)
(* tls_exit_ch does not cover it, ~tls_offered_usable holds); or the         *)
(* configuration has certificates of different key classes and the           *)
(* server_name of the hello (the flags fex, fwc of the matches of the name   *)
(* in the connection) made the code take a certificate that has no scheme    *)
(* offered while another has. The hypotheses that the caller supplies        *)
(* besides the facts of the post are: the decoder agreement                  *)
(* (tls_ch_sigalgs ch = SOME ss for the list that the callback stored),      *)
(* the domain-name map entries are NULL or the default certificate of the    *)
(* same key type (the map entries of s2n_map_entry_ok are not ordered by     *)
(* type, S2N_CHB_CERT_LEGAL needs that they are), the flags of a match       *)
(* imply a server_name extension, the default certificate of type 3 (ML-     *)
(* DSA, which the RFC predicates do not know) is NULL, the method of the     *)
(* TLS 1.3 suite accepts every key type below 3 (auth method sentinel, an    *)
(* ephemeral key exchange), and the preferences table: no NULL scheme        *)
(* pointer, not the null scheme, the fields read at each pointer and the     *)
(* row facts (the pointer is one of the image's scheme structs).             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_process_client_hello_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_internal.ml";;

(* ------------------------------------------------------------------------- *)
(* PART 1. The configuration through the pointers: the certificates of the   *)
(* default slots and the codes of the signature preferences.                 *)
(* ------------------------------------------------------------------------- *)

(* S2N_CHB_CERTS_AT_MEM: a certificate at the default slots with a given     *)
(* pointer is a certificate of the configuration.                            *)
let S2N_CHB_CERTS_AT_MEM = prove
 (`!defs (certs:tls_cert list) (p:int64) (c:tls_cert).
     MEM c (s2n_certs_at defs certs p) ==> MEM c certs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_certs_at; MEM] THEN
  X_GEN_TAC `certs:tls_cert list` THEN
  MP_TAC(ISPEC `certs:tls_cert list` (cases "list")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_certs_at; MEM] THEN
  X_GEN_TAC `p:int64` THEN X_GEN_TAC `c:tls_cert` THEN
  COND_CASES_TAC THEN REWRITE_TAC[MEM] THEN
  ASM_MESON_TAC[]);;

(* S2N_CHB_CERTS_REL_MEM: for a default slot (t,p) there is a certificate    *)
(* of the configuration at the pointer p for which s2n_cert_rel holds with   *)
(* the type t.                                                               *)
let S2N_CHB_CERTS_REL_MEM = prove
 (`!defs (certs:tls_cert list) pkv ka kl schemes s (t:num) (p:int64).
     s2n_certs_rel pkv ka kl schemes defs certs s /\ MEM (t,p) defs
     ==> ?c. MEM c (s2n_certs_at defs certs p) /\
             s2n_cert_rel pkv ka kl schemes t p c s`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN
  X_GEN_TAC `certs:tls_cert list` THEN
  MP_TAC(ISPEC `certs:tls_cert list` (cases "list")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_certs_rel; MEM] THEN
  MAP_EVERY X_GEN_TAC [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `schemes:int16 list`; `s:armstate`; `t:num`; `p:int64`] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> is_eq(concl th) &&
      is_pair(lhs(concl th)))) THEN
    EXISTS_TAC `a0:tls_cert` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
    ASM_REWRITE_TAC[s2n_certs_at; FST; SND; MEM];
    FIRST_X_ASSUM(MP_TAC o SPECL [`a1:tls_cert list`;
      `pkv:num->int64->num option`; `ka:int64`; `kl:num`;
      `schemes:int16 list`; `s:armstate`; `t:num`; `p:int64`] o
      check (fun th -> is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:tls_cert` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `c:tls_cert` THEN ASM_REWRITE_TAC[s2n_certs_at] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM]]);;

(* S2N_CHB_CERTS_REL_CERT: every certificate of the configuration sits at    *)
(* a default slot (t,p) with s2n_cert_rel.                                   *)
let S2N_CHB_CERTS_REL_CERT = prove
 (`!defs (certs:tls_cert list) pkv ka kl schemes s (c:tls_cert).
     s2n_certs_rel pkv ka kl schemes defs certs s /\ MEM c certs
     ==> ?t p. MEM (t,p) defs /\ MEM c (s2n_certs_at defs certs p) /\
               s2n_cert_rel pkv ka kl schemes t p c s`,
  LIST_INDUCT_TAC THEN
  X_GEN_TAC `certs:tls_cert list` THEN
  MP_TAC(ISPEC `certs:tls_cert list` (cases "list")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_certs_rel; MEM] THEN
  X_CHOOSE_THEN `t0:num` (X_CHOOSE_THEN `p0:int64` SUBST_ALL_TAC)
    (ISPEC `h:num#int64` PAIR_SURJECTIVE) THEN
  MAP_EVERY X_GEN_TAC [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `schemes:int16 list`; `s:armstate`; `c:tls_cert`] THEN
  REWRITE_TAC[FST; SND] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MAP_EVERY EXISTS_TAC [`t0:num`; `p0:int64`] THEN
    ASM_REWRITE_TAC[s2n_certs_at; MEM];
    FIRST_X_ASSUM(MP_TAC o SPECL [`a1:tls_cert list`;
      `pkv:num->int64->num option`; `ka:int64`; `kl:num`;
      `schemes:int16 list`; `s:armstate`; `c:tls_cert`] o
      check (fun th -> is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:num` (X_CHOOSE_THEN `p:int64`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`t:num`; `p:int64`] THEN
    ASM_REWRITE_TAC[s2n_certs_at; MEM] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM]]);;

(* S2N_CHB_DEFAULTS_MEM: (t,p) is a default slot iff t < 4, p is not NULL    *)
(* and p is the pointer in the slot t of the configuration.                  *)
let S2N_CHB_DEFAULTS_MEM = prove
 (`!(config:int64) (s:armstate) (t:num) (p:int64).
     MEM (t,p) (s2n_default_certs config s) <=>
     t < 4 /\ ~(p = word 0) /\
     read (memory :> bytes64(word_add config (word(24 + 8 * t)))) s = p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_default_certs; MEM_FILTER; MEM_MAP] THEN
  REWRITE_TAC[PAIR_EQ; MEM] THEN
  EQ_TAC THENL
   [REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MESON_TAC[ARITH_RULE `t = 0 \/ t = 1 \/ t = 2 \/ t = 3 <=> t < 4`];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `t:num` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `t < 4` THEN ARITH_TAC]);;

(* S2N_CHB_READ_CODES_MEM: a code is among the codes of the signature        *)
(* preferences iff it is the code at the pointer of one of the first n       *)
(* entries.                                                                  *)
let S2N_CHB_READ_CODES_MEM = prove
 (`!n (arr:int64) (s:armstate) x.
     MEM x (s2n_read_codes arr n s) <=>
     ?i. i < n /\ x = read (memory :> bytes16
           (read (memory :> bytes64 (word_add arr (word(8 * i)))) s)) s`,
  INDUCT_TAC THENL
   [REWRITE_TAC[s2n_read_codes; MEM; LT]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_read_codes; MEM] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!k. word_add (word_add (arr:int64) (word 8)) (word(8 * k)) =
                    word_add arr (word(8 * SUC k))` (LABEL_TAC "ADDR") THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  EQ_TAC THENL
   [STRIP_TAC THENL
     [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0] THEN
      ARITH_TAC;
      EXISTS_TAC `SUC i` THEN ASM_REWRITE_TAC[LT_SUC] THEN
      USE_THEN "ADDR" (fun th -> FIRST_ASSUM(fun e -> ACCEPT_TAC
        (REWRITE_RULE[th] e)))];
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `i:num` num_CASES) THEN STRIP_TAC THENL
     [DISJ1_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
      UNDISCH_TAC `x:int16 = read (memory :> bytes16
        (read (memory :> bytes64 (word_add arr (word(8 * 0)))) s)) s` THEN
      REWRITE_TAC[MULT_CLAUSES; WORD_ADD_0] THEN SIMP_TAC[];
      DISJ2_TAC THEN EXISTS_TAC `n':num` THEN
      FIRST_X_ASSUM SUBST_ALL_TAC THEN
      CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      USE_THEN "ADDR" (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM ACCEPT_TAC]]);;

(* S2N_CHB_SCHEMES_MEM: if the pointer of the entry i is sch i and the       *)
(* code at it is iana i, the codes of the preferences are the iana i for i   *)
(* < count.                                                                  *)
let S2N_CHB_SCHEMES_MEM = prove
 (`!sarr count (sch:num->int64) (iana:num->int16) (s:armstate) (x:int16).
     (!i. i < count
          ==> read (memory :> bytes64 (word_add sarr (word(8 * i)))) s =
              sch i /\ read (memory :> bytes16 (sch i)) s = iana i)
     ==> (MEM x (s2n_read_codes sarr count s) <=>
          ?i. i < count /\ x = iana i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_CHB_READ_CODES_MEM] THEN
  EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PART 2. The scheme that the decisions choose, and what its validity       *)
(* means.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* S2N_CHB_SCHEME_CHOICE: after s2n_prch_sa_err = NONE for a version above   *)
(* TLS 1.2, the stored scheme x is the scheme of an entry i < count with     *)
(* ok i, and either it is offered or no valid entry is offered.              *)
let S2N_CHB_SCHEME_CHOICE = prove
 (`!pc (v:byte) (auth:int32) (mode:int32) (ptype:int32) count
    (sch:num->int64) (iana:num->int16) (ok:num->bool) (ss:int16 list)
    (x:int64) (config:int64) (override:int64) (cpolicy:int64) (prefs:int64).
     32 < val v /\
     s2n_prch_sa_err_gcc13_O2 pc v mode ptype config override cpolicy prefs
       count iana ok ss = NONE /\
     s2n_prch_sa_stored_gcc13_O2 pc v auth mode ptype count sch iana ok ss x /\
     (!i. ok i ==> ~(sch i = word 0))
     ==> ?i. i < count /\ ok i /\ x = sch i /\
             (MEM (iana i) ss \/
              ~(?j. j < count /\ ok j /\ MEM (iana j) ss))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(?i. i < count /\ ok i /\ MEM ((iana:num->int16) i) ss) \/
                (?i. i < count /\ ok i)` ASSUME_TAC THENL
   [UNDISCH_TAC `s2n_prch_sa_err_gcc13_O2 pc v mode ptype config override
       cpolicy prefs count iana ok ss = NONE` THEN
    REWRITE_TAC[s2n_prch_sa_err_gcc13_O2] THEN
    SUBGOAL_THEN `~(val(v:byte) <= 32)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[option_DISTINCT] THEN
    FIRST_X_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `s2n_prch_sa_stored_gcc13_O2 pc v auth mode ptype count sch iana
       ok ss x` THEN
  REWRITE_TAC[s2n_prch_sa_stored_gcc13_O2] THEN
  SUBGOAL_THEN `~(val(v:byte) <= 32)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `?i. i < count /\ ok i /\ MEM ((iana:num->int16) i) ss` THEN
  ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN
    MP_TAC(SPECL [`ok:num->bool`;
      `\i. (sch:num->int64) i = word(pc + data_s2n_rsa_pkcs1_sha1) \/
           sch i = word(pc + data_s2n_ecdsa_sha1)`;
      `sch:num->int64`; `iana:num->int16`; `ss:int16 list`; `count:num`]
      S2N_SIG_FALLBACK_GCC13_O2_NOT_OFFERED) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `x = s2n_sig_fallback_gcc13_O2 ok
      (\i. (sch:num->int64) i = word(pc + data_s2n_rsa_pkcs1_sha1) \/
           sch i = word(pc + data_s2n_ecdsa_sha1)) sch count` THEN
    ASM_REWRITE_TAC[]]);;

(* S2N_CHB_AUTH_ERROR_ZERO: the error of the check of the certificate for    *)
(* a scheme is 0 iff the type t of the key is below 4, the compatible        *)
(* certificate of that type exists, the key, the chain, the leaf and the     *)
(* type and curve of the leaf's key are as TLS 1.3 needs for t = 1 or 3,     *)
(* and the suite's method accepts t.                                         *)
let S2N_CHB_AUTH_ERROR_ZERO = prove
 (`!v mode auth kex eph alg lnid cnid (c:num->int64) (pk:num->int64)
    (cha:num->int64) (hd:num->int64) (hpt:num->int32) (hnid:num->int32).
     s2n_sig_auth_error_gcc13_O2 v mode auth kex eph alg lnid cnid c pk cha
       hd hpt hnid = 0 <=>
     (let t = s2n_sig_alg_pkey_type_gcc13_O2 alg in
      t < 4 /\ ~(c t = word 0) /\
      (33 < val v /\ (t = 1 \/ t = 3)
       ==> ~(pk t = word 0) /\ ~(cha t = word 0) /\ ~(hd t = word 0) /\
           hpt t = word t /\
           hnid t = (if t = 1 then cnid else word_zx lnid)) /\
      s2n_sig_auth_mode_error_gcc13_O2 mode auth kex eph t = 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_sig_auth_error_gcc13_O2; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  SPEC_TAC(`s2n_sig_alg_pkey_type_gcc13_O2 alg`,`t:num`) THEN GEN_TAC THEN
  ASM_CASES_TAC `4 <= t` THENL
   [SUBGOAL_THEN `~(t < 4)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN TRY(CONV_TAC NUM_REDUCE_CONV);
    ALL_TAC] THEN
  SUBGOAL_THEN `t < 4` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(c:num->int64) t = word 0` THEN ASM_REWRITE_TAC[] THEN
  TRY(CONV_TAC NUM_REDUCE_CONV) THEN
  ASM_CASES_TAC `33 < val(v:byte) /\ (t = 1 \/ t = 3)` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(pk:num->int64) t = word 0` THEN ASM_REWRITE_TAC[] THEN
  TRY(CONV_TAC NUM_REDUCE_CONV) THEN
  ASM_CASES_TAC `(cha:num->int64) t = word 0` THEN ASM_REWRITE_TAC[] THEN
  TRY(CONV_TAC NUM_REDUCE_CONV) THEN
  ASM_CASES_TAC `(hd:num->int64) t = word 0` THEN ASM_REWRITE_TAC[] THEN
  TRY(CONV_TAC NUM_REDUCE_CONV) THEN
  ASM_CASES_TAC `(hpt:num->int32) t = word t /\
                 (hnid:num->int32) t =
                 (if t = 1 then (cnid:int32) else word_zx(lnid:int16))` THEN
  ASM_REWRITE_TAC[] THEN TRY(CONV_TAC NUM_REDUCE_CONV));;

(* S2N_CHB_AUTH_ERROR_ZERO': the same without the let.                       *)
let S2N_CHB_AUTH_ERROR_ZERO' =
  CONV_RULE(DEPTH_CONV BETA_CONV)
   (REWRITE_RULE[LET_DEF; LET_END_DEF] S2N_CHB_AUTH_ERROR_ZERO);;

(* s2n_chb_scheme_row: the facts of the table of the image about a scheme    *)
(* (its code iana, algorithm alg, curve NID cnid, versions minv and maxv,    *)
(* hash): above TLS 1.2 the scheme is valid for a receive with a key type    *)
(* below 3 iff it is allowed in a CertificateVerify (tls_cv_scheme_ok);      *)
(* such a scheme can be made by the key class of its algorithm (with its     *)
(* curve, for ECDSA); and nothing else makes it.                             *)
let s2n_chb_scheme_row = new_definition
 `s2n_chb_scheme_row (iana:int16) (alg:int32) (cnid:int32) (minv:byte)
                     (maxv:byte) (hash:int32) <=>
    (!v quic. 33 < val v
        ==> (tls_cv_scheme_ok iana <=>
             s2n_sig_scheme_recv_ok_gcc13_O2 v quic minv maxv hash alg /\
             s2n_sig_alg_pkey_type_gcc13_O2 alg < 3)) /\
    (tls_cv_scheme_ok iana
     ==> !nid. (s2n_sig_alg_pkey_type_gcc13_O2 alg = 1 ==> nid = val cnid)
               ==> tls_key_can_make (s2n_sig_alg_pkey_type_gcc13_O2 alg) nid
                     iana) /\
    (!t nid. tls_key_can_make t nid iana
             ==> t = s2n_sig_alg_pkey_type_gcc13_O2 alg /\
                 (t = 1 ==> nid = val cnid))`;;

(* S2N_CHB_SCHEME_OK_CHAR: the validity of a scheme in terms of its          *)
(* versions and the checks of S2N_CHB_AUTH_ERROR_ZERO.                       *)
let S2N_CHB_SCHEME_OK_CHAR = prove
 (`!v quic mode auth kex eph (c:num->int64) (pk:num->int64) (cha:num->int64)
    (hd:num->int64) (hpt:num->int32) (hnid:num->int32) sch minv maxv hash alg
    lnid cnid.
     s2n_sig_scheme_ok_gcc13_O2 v quic mode auth kex eph c pk cha hd hpt hnid
       sch minv maxv hash alg lnid cnid <=>
     ~(sch = word 0) /\
     s2n_sig_scheme_recv_ok_gcc13_O2 v quic minv maxv hash alg /\
     s2n_sig_alg_pkey_type_gcc13_O2 alg < 4 /\
     ~(c (s2n_sig_alg_pkey_type_gcc13_O2 alg) = word 0) /\
     (33 < val v /\ (s2n_sig_alg_pkey_type_gcc13_O2 alg = 1 \/
                     s2n_sig_alg_pkey_type_gcc13_O2 alg = 3)
      ==> ~(pk (s2n_sig_alg_pkey_type_gcc13_O2 alg) = word 0) /\
          ~(cha (s2n_sig_alg_pkey_type_gcc13_O2 alg) = word 0) /\
          ~(hd (s2n_sig_alg_pkey_type_gcc13_O2 alg) = word 0) /\
          hpt (s2n_sig_alg_pkey_type_gcc13_O2 alg) =
          word (s2n_sig_alg_pkey_type_gcc13_O2 alg) /\
          hnid (s2n_sig_alg_pkey_type_gcc13_O2 alg) =
          (if s2n_sig_alg_pkey_type_gcc13_O2 alg = 1 then cnid
           else word_zx lnid)) /\
     s2n_sig_auth_mode_error_gcc13_O2 mode auth kex eph
       (s2n_sig_alg_pkey_type_gcc13_O2 alg) = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_sig_scheme_ok_gcc13_O2; S2N_CHB_AUTH_ERROR_ZERO'] THEN
  CONV_TAC TAUT);;

(* S2N_CHB_SCHEME_SOUND: a valid scheme above TLS 1.2, with no certificate   *)
(* of type 3, is allowed in a CertificateVerify, has a key type t < 3 with   *)
(* a compatible certificate, and for ECDSA the leaf has the scheme's         *)
(* curve; the suite's method accepts t.                                      *)
let S2N_CHB_SCHEME_SOUND = prove
 (`!v quic mode auth kex eph (c:num->int64) (pk:num->int64) (cha:num->int64)
    (hd:num->int64) (hpt:num->int32) (hnid:num->int32) sch minv maxv hash alg
    lnid cnid (iana:int16) (t:num).
     33 < val v /\ c 3 = word 0 /\
     s2n_chb_scheme_row iana alg cnid minv maxv hash /\
     s2n_sig_alg_pkey_type_gcc13_O2 alg = t /\
     s2n_sig_scheme_ok_gcc13_O2 v quic mode auth kex eph c pk cha hd hpt hnid
       sch minv maxv hash alg lnid cnid
     ==> tls_cv_scheme_ok iana /\ t < 3 /\ ~(c t = word 0) /\
         (t = 1 ==> ~(pk 1 = word 0) /\ ~(cha 1 = word 0) /\
                    ~(hd 1 = word 0) /\ hpt 1 = word 1 /\ hnid 1 = cnid) /\
         s2n_sig_auth_mode_error_gcc13_O2 mode auth kex eph t = 0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_CHB_SCHEME_OK_CHAR; s2n_chb_scheme_row] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["V";"C3";"R1";"R2";"R3";"T";"SCH";"RECV";"LT4";"CNZ";"CHK";"MODE"]
         (CONJUNCTS th))) THEN
  REMOVE_THEN "T" SUBST_ALL_TAC THEN
  SUBGOAL_THEN `~(t = 3)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `t < 3` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `tls_cv_scheme_ok iana` ASSUME_TAC THENL
   [USE_THEN "V" (fun v -> USE_THEN "R1" (fun r ->
      REWRITE_TAC[MATCH_MP (SPECL [`v:byte`; `quic:bool`] r) v])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "CHK" MP_TAC THEN ASM_REWRITE_TAC[]);;

(* S2N_CHB_SCHEME_COMPLETE: conversely, a scheme that is allowed in a        *)
(* CertificateVerify is valid if its key type has a compatible certificate   *)
(* with the fields that are checked and the suite's method accepts the       *)
(* type.                                                                     *)
let S2N_CHB_SCHEME_COMPLETE = prove
 (`!v quic mode auth kex eph (c:num->int64) (pk:num->int64) (cha:num->int64)
    (hd:num->int64) (hpt:num->int32) (hnid:num->int32) sch minv maxv hash alg
    lnid cnid (iana:int16) (t:num).
     33 < val v /\ s2n_chb_scheme_row iana alg cnid minv maxv hash /\
     s2n_sig_alg_pkey_type_gcc13_O2 alg = t /\ tls_cv_scheme_ok iana /\
     ~(sch = word 0) /\ ~(c t = word 0) /\
     (t = 1 ==> ~(pk 1 = word 0) /\ ~(cha 1 = word 0) /\
                ~(hd 1 = word 0) /\ hpt 1 = word 1 /\ hnid 1 = cnid) /\
     s2n_sig_auth_mode_error_gcc13_O2 mode auth kex eph t = 0
     ==> s2n_sig_scheme_ok_gcc13_O2 v quic mode auth kex eph c pk cha hd hpt
           hnid sch minv maxv hash alg lnid cnid`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_CHB_SCHEME_OK_CHAR; s2n_chb_scheme_row] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["V";"R1";"R2";"R3";"T";"CV";"SCH";"CNZ";"CHK";"MODE"]
         (CONJUNCTS th))) THEN
  REMOVE_THEN "T" SUBST_ALL_TAC THEN
  USE_THEN "V" (fun v -> USE_THEN "R1" (fun r -> USE_THEN "CV" (fun cv ->
    STRIP_ASSUME_TAC(EQ_MP (MATCH_MP (SPECL [`v:byte`; `quic:bool`] r) v)
                           cv)))) THEN
  SUBGOAL_THEN `~(t = 3) /\ t < 4` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `t = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REMOVE_THEN "CHK" MP_TAC THEN ASM_REWRITE_TAC[ARITH];
    ASM_REWRITE_TAC[]]);;

(* s2n_chb_in_table: the 21 scheme structs of the image: code, algorithm,    *)
(* curve NID (for the ECDSA schemes of TLS 1.3; the NID of the others is     *)
(* not constrained), versions and hash, as the data of libs2n.so holds       *)
(* them.                                                                     *)
let s2n_chb_in_table = new_definition
 `s2n_chb_in_table (iana:int16) (alg:int32) (cnid:int32) (minv:byte)
                   (maxv:byte) (hash:int32) <=>
    (iana = word 0x0403 /\ alg = word 3 /\ cnid = word 415 /\
     minv = word 0 /\ maxv = word 0 /\ hash = word 4) \/
    (iana = word 0x0503 /\ alg = word 3 /\ cnid = word 715 /\
     minv = word 0 /\ maxv = word 0 /\ hash = word 5) \/
    (iana = word 0x0603 /\ alg = word 3 /\ cnid = word 716 /\
     minv = word 0 /\ maxv = word 0 /\ hash = word 6) \/
    (iana = word 0x0203 /\ alg = word 3 /\
     minv = word 0 /\ maxv = word 33 /\ hash = word 2) \/
    (iana = word 0x0303 /\ alg = word 3 /\
     minv = word 0 /\ maxv = word 33 /\ hash = word 3) \/
    (iana = word 0x0804 /\ alg = word 224 /\
     minv = word 0 /\ maxv = word 0 /\ hash = word 4) \/
    (iana = word 0x0805 /\ alg = word 224 /\
     minv = word 0 /\ maxv = word 0 /\ hash = word 5) \/
    (iana = word 0x0806 /\ alg = word 224 /\
     minv = word 0 /\ maxv = word 0 /\ hash = word 6) \/
    (iana = word 0x0809 /\ alg = word 225 /\
     minv = word 33 /\ maxv = word 0 /\ hash = word 4) \/
    (iana = word 0x080a /\ alg = word 225 /\
     minv = word 33 /\ maxv = word 0 /\ hash = word 5) \/
    (iana = word 0x080b /\ alg = word 225 /\
     minv = word 33 /\ maxv = word 0 /\ hash = word 6) \/
    (iana = word 0x0201 /\ alg = word 1 /\
     minv = word 0 /\ maxv = word 33 /\ hash = word 2) \/
    (iana = word 0x0301 /\ alg = word 1 /\
     minv = word 0 /\ maxv = word 33 /\ hash = word 3) \/
    (iana = word 0x0401 /\ alg = word 1 /\
     minv = word 0 /\ maxv = word 33 /\ hash = word 4) \/
    (iana = word 0x0501 /\ alg = word 1 /\
     minv = word 0 /\ maxv = word 33 /\ hash = word 5) \/
    (iana = word 0x0601 /\ alg = word 1 /\
     minv = word 0 /\ maxv = word 33 /\ hash = word 6) \/
    (iana = word 0xffff /\ alg = word 1 /\
     minv = word 0 /\ maxv = word 33 /\ hash = word 7) \/
    (iana = word 0x0904 /\ alg = word 226 /\
     minv = word 34 /\ maxv = word 0 /\ hash = word 8) \/
    (iana = word 0x0905 /\ alg = word 226 /\
     minv = word 34 /\ maxv = word 0 /\ hash = word 8) \/
    (iana = word 0x0906 /\ alg = word 226 /\
     minv = word 34 /\ maxv = word 0 /\ hash = word 8) \/
    (iana = word 0 /\ alg = word 0 /\
     minv = word 0 /\ maxv = word 0 /\ hash = word 0)`;;

(* S2N_CHB_SCHEME_ROW_IMAGE: each struct of the table has the row facts.     *)
let S2N_CHB_SCHEME_ROW_IMAGE = prove
 (`!iana alg cnid minv maxv hash.
     s2n_chb_in_table iana alg cnid minv maxv hash
     ==> s2n_chb_scheme_row iana alg cnid minv maxv hash`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_chb_in_table] THEN
  REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN
  REWRITE_TAC[s2n_chb_scheme_row; s2n_sig_scheme_recv_ok_gcc13_O2;
              s2n_sig_scheme_send_ok_gcc13_O2;
              s2n_sig_alg_pkey_type_gcc13_O2; tls_cv_scheme_ok;
              tls_key_can_make; MEM] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN TRY ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* PART 3. The certificates against the ghosts of the choice.                *)
(* ------------------------------------------------------------------------- *)

(* s2n_chb_cert_ghosts: the ghosts cha, pk, hd, hpt and hnid of the select   *)
(* spec are what memory holds for the compatible certificate c t of each     *)
(* type t.                                                                   *)
let s2n_chb_cert_ghosts = new_definition
 `s2n_chb_cert_ghosts (c:num->int64) (cha:num->int64) (pk:num->int64)
    (hd:num->int64) (hpt:num->int32) (hnid:num->int32) (s:armstate) <=>
    !t. t < 4 /\ ~(c t = word 0)
        ==> cha t = read (memory :> bytes64 (c t)) s /\
            pk t = read (memory :> bytes64 (word_add (c t) (word 8))) s /\
            (~(cha t = word 0)
             ==> hd t = read (memory :> bytes64 (word_add (cha t) (word 8)))
                          s /\
                 (~(hd t = word 0)
                  ==> hpt t = read (memory :> bytes32 (hd t)) s /\
                      hnid t = read (memory :> bytes32
                                (word_add (hd t) (word 64))) s))`;;

(* S2N_CHB_CERT_GHOSTS_USE: for the compatible certificate of type t,        *)
(* which is a default certificate with s2n_cert_rel, the key, the chain      *)
(* and the leaf are not NULL, the leaf's key has the type t, and the         *)
(* schemes of the certificate are the schemes of the preferences that the    *)
(* key class (t, the NID of the leaf) can make.                              *)
let S2N_CHB_CERT_GHOSTS_USE = prove
 (`!pkv ka kl schemes (t:num) (p:int64) (cert:tls_cert) (s:armstate)
    (c:num->int64) cha pk hd hpt hnid.
     s2n_cert_rel pkv ka kl schemes t p cert s /\
     s2n_chb_cert_ghosts c cha pk hd hpt hnid s /\ t < 4 /\ c t = p
     ==> ~(pk t = word 0) /\ ~(cha t = word 0) /\ ~(hd t = word 0) /\
         hpt t = word t /\
         tls_cert_schemes cert =
         FILTER (tls_key_can_make t (val(hnid t))) schemes`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_cert_rel; s2n_chb_cert_ghosts; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[WORD_ADD_0] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:num` o check(is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((cha:num->int64) t = word 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th
    (ASSUME `~((cha:num->int64) t = word 0)`))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~((hd:num->int64) t = word 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th
    (ASSUME `~((hd:num->int64) t = word 0)`))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* S2N_CHB_OFFERED_OK: a scheme of a certificate of the configuration that   *)
(* is allowed in a CertificateVerify is valid for the connection if the      *)
(* compatible certificate of the certificate's type is that certificate.     *)
let S2N_CHB_OFFERED_OK = prove
 (`!pkv ka kl (s:armstate) (schemes:int16 list) (t:num) (p:int64)
    (cert:tls_cert) (sc:int16) v quic mode auth kex eph (c:num->int64)
    (pk:num->int64) (cha:num->int64) (hd:num->int64) (hpt:num->int32)
    (hnid:num->int32) count (sch:num->int64) (iana:num->int16)
    (minv:num->byte) (maxv:num->byte) (hash:num->int32) (alg:num->int32)
    (lnid:num->int16) (cnid:num->int32) (ok:num->bool).
     33 < val v /\
     (!i. ok i <=>
          s2n_sig_scheme_ok_gcc13_O2 v quic mode auth kex eph c pk cha hd hpt
            hnid (sch i) (minv i) (maxv i) (hash i) (alg i) (lnid i)
            (cnid i)) /\
     (!i. i < count
          ==> ~(sch i = word 0) /\
              s2n_chb_scheme_row (iana i) (alg i) (cnid i) (minv i) (maxv i)
                (hash i)) /\
     (!x. MEM x schemes <=> ?i. i < count /\ x = iana i) /\
     s2n_cert_rel pkv ka kl schemes t p cert s /\
     s2n_chb_cert_ghosts c cha pk hd hpt hnid s /\ t < 4 /\ c t = p /\
     s2n_sig_auth_mode_error_gcc13_O2 mode auth kex eph t = 0 /\
     MEM sc (tls_cert_schemes cert) /\ tls_cv_scheme_ok sc
     ==> ?j. j < count /\ ok j /\ iana j = sc`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["V";"OK";"ROWS";"MEMS";"CERT";"GH";"T4";"CT";"MODE";"SC";"CV"]
         (CONJUNCTS th))) THEN
  SUBGOAL_THEN `~(p:int64 = word 0)` ASSUME_TAC THENL
   [USE_THEN "CERT" MP_TAC THEN
    REWRITE_TAC[s2n_cert_rel; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `schemes:int16 list`; `t:num`; `p:int64`; `cert:tls_cert`; `s:armstate`;
    `c:num->int64`; `cha:num->int64`; `pk:num->int64`; `hd:num->int64`;
    `hpt:num->int32`; `hnid:num->int32`] S2N_CHB_CERT_GHOSTS_USE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `MEM sc (tls_cert_schemes cert)` THEN
  ASM_REWRITE_TAC[MEM_FILTER] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `j:num` THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o
    check (fun th -> lhs(concl th) = `sc:int16`)) THEN
  ASM_REWRITE_TAC[] THEN
  REMOVE_THEN "ROWS" (fun th ->
    MP_TAC(MP (SPEC `j:num` th) (ASSUME `j:num < count`))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ROWJ")) THEN
  USE_THEN "ROWJ" (fun row ->
    let r3 = CONJUNCT2(CONJUNCT2(REWRITE_RULE[s2n_chb_scheme_row] row)) in
    let cm = ASSUME `tls_key_can_make t (val((hnid:num->int32) t))
                       ((iana:num->int16) j)` in
    STRIP_ASSUME_TAC(MP (SPECL [`t:num`; `val((hnid:num->int32) t)`] r3)
                        cm)) THEN
  MP_TAC(SPECL [`v:byte`; `quic:bool`; `mode:int32`; `auth:int32`;
    `kex:int64`; `eph:byte`; `c:num->int64`; `pk:num->int64`;
    `cha:num->int64`; `hd:num->int64`; `hpt:num->int32`; `hnid:num->int32`;
    `(sch:num->int64) j`; `(minv:num->byte) j`; `(maxv:num->byte) j`;
    `(hash:num->int32) j`; `(alg:num->int32) j`; `(lnid:num->int16) j`;
    `(cnid:num->int32) j`; `(iana:num->int16) j`; `t:num`]
    S2N_CHB_SCHEME_COMPLETE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(FIRST_ASSUM(fun th -> ACCEPT_TAC(SYM th))) THEN
    TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    DISCH_TAC THEN FIRST_X_ASSUM(SUBST_ALL_TAC o
      check (fun th -> try rhs(concl th) = `1` with Failure _ -> false)) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    REWRITE_TAC[GSYM VAL_EQ] THEN
    FIRST_ASSUM(fun th -> ACCEPT_TAC(MP th (REFL `1`)));
    DISCH_THEN ACCEPT_TAC]);;

(* S2N_CHB_SC_POST_SUCCESS: if the selection of the certificate returns 0,   *)
(* the scheme is not NULL and the pointer stored at conn + 1432 is the       *)
(* compatible certificate of the type of the scheme, not NULL.               *)
let S2N_CHB_SC_POST_SUCCESS = prove
 (`!pc conn (x:int64) (alg:int32) fex fwc (fem:num->int64) (fwm:num->int64)
    (dc:num->int64) tlsb (s:armstate).
     s2n_prch_sc_post_gcc13_O2 pc conn x alg fex fwc fem fwm dc tlsb s /\
     read X0 s = word 0
     ==> ~(x = word 0) /\ s2n_scfsa_cert_type_gcc13_O2 pc x alg < 4 /\
         read (memory :> bytes64 (word_add conn (word 1432))) s =
         s2n_compatible_cert_gcc13_O2 fex fwc
           (fem(s2n_scfsa_cert_type_gcc13_O2 pc x alg))
           (fwm(s2n_scfsa_cert_type_gcc13_O2 pc x alg))
           (dc(s2n_scfsa_cert_type_gcc13_O2 pc x alg)) /\
         ~(s2n_compatible_cert_gcc13_O2 fex fwc
             (fem(s2n_scfsa_cert_type_gcc13_O2 pc x alg))
             (fwm(s2n_scfsa_cert_type_gcc13_O2 pc x alg))
             (dc(s2n_scfsa_cert_type_gcc13_O2 pc x alg)) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_prch_sc_post_gcc13_O2] THEN
  ASM_CASES_TAC `x:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `~(word 0:int64 = word 0xffffffff)` MP_TAC THENL
     [CONV_TAC WORD_REDUCE_CONV; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `4 <= s2n_scfsa_cert_type_gcc13_O2 pc x alg` THEN
  ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `~(word 0:int64 = word 0xffffffff)` MP_TAC THENL
     [CONV_TAC WORD_REDUCE_CONV; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `s2n_compatible_cert_gcc13_O2 fex fwc
    ((fem:num->int64)(s2n_scfsa_cert_type_gcc13_O2 pc x alg))
    ((fwm:num->int64)(s2n_scfsa_cert_type_gcc13_O2 pc x alg))
    ((dc:num->int64)(s2n_scfsa_cert_type_gcc13_O2 pc x alg)) = word 0` THEN
  ASM_REWRITE_TAC[] THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `~(word 0:int64 = word 0xffffffff)` MP_TAC THENL
     [CONV_TAC WORD_REDUCE_CONV; ASM_MESON_TAC[]];
    STRIP_TAC THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]]);;

(* S2N_CHB_NOT_COMPAT: if the compatible certificate of a type is NULL or    *)
(* the default certificate, and the default certificate of that type has a   *)
(* scheme that is allowed in a CertificateVerify and that no valid entry     *)
(* has, the compatible certificate is NULL.                                  *)
let S2N_CHB_NOT_COMPAT = prove
 (`!pkv ka kl (s:armstate) (schemes:int16 list) (t:num) (p:int64)
    (cert:tls_cert) (sc:int16) v quic mode auth kex eph (c:num->int64)
    (dc:num->int64) (pk:num->int64) (cha:num->int64) (hd:num->int64)
    (hpt:num->int32) (hnid:num->int32) count (sch:num->int64)
    (iana:num->int16) (minv:num->byte) (maxv:num->byte) (hash:num->int32)
    (alg:num->int32) (lnid:num->int16) (cnid:num->int32) (ok:num->bool).
     (c t = word 0 \/ c t = dc t) /\ dc t = p /\
     33 < val v /\
     (!i. ok i <=>
          s2n_sig_scheme_ok_gcc13_O2 v quic mode auth kex eph c pk cha hd hpt
            hnid (sch i) (minv i) (maxv i) (hash i) (alg i) (lnid i)
            (cnid i)) /\
     (!i. i < count
          ==> ~(sch i = word 0) /\
              s2n_chb_scheme_row (iana i) (alg i) (cnid i) (minv i) (maxv i)
                (hash i)) /\
     (!x. MEM x schemes <=> ?i. i < count /\ x = iana i) /\
     s2n_cert_rel pkv ka kl schemes t p cert s /\
     s2n_chb_cert_ghosts c cha pk hd hpt hnid s /\ t < 4 /\
     s2n_sig_auth_mode_error_gcc13_O2 mode auth kex eph t = 0 /\
     MEM sc (tls_cert_schemes cert) /\ tls_cv_scheme_ok sc /\
     ~(?j. j < count /\ ok j /\ iana j = sc)
     ==> c t = word 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["CD";"DP";"V";"OK";"ROWS";"MEMS";"CERT";"GH";"T4";"MODE";"SC";"CV";
          "NOJ"] (CONJUNCTS th))) THEN
  ASM_CASES_TAC `(c:num->int64) t = word 0` THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->int64) t = p` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `s:armstate`; `schemes:int16 list`; `t:num`; `p:int64`; `cert:tls_cert`;
    `sc:int16`; `v:byte`; `quic:bool`; `mode:int32`; `auth:int32`;
    `kex:int64`; `eph:byte`; `c:num->int64`; `pk:num->int64`;
    `cha:num->int64`; `hd:num->int64`; `hpt:num->int32`; `hnid:num->int32`;
    `count:num`; `sch:num->int64`; `iana:num->int16`; `minv:num->byte`;
    `maxv:num->byte`; `hash:num->int32`; `alg:num->int32`;
    `lnid:num->int16`; `cnid:num->int32`; `ok:num->bool`]
    S2N_CHB_OFFERED_OK) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> USE_THEN "NOJ" (fun noj ->
    CONTR_TAC(MP (NOT_ELIM noj) th))));;

(* S2N_CHB_NO_OFFERED: if no valid entry is offered, no scheme of a          *)
(* certificate whose type has its certificate compatible is both allowed     *)
(* and offered.                                                              *)
let S2N_CHB_NO_OFFERED = prove
 (`!pkv ka kl (s:armstate) (schemes:int16 list) (t:num) (p:int64)
    (cert:tls_cert) (ch:tls_client_hello) (ss:int16 list) v quic mode auth
    kex eph (c:num->int64) (pk:num->int64) (cha:num->int64) (hd:num->int64)
    (hpt:num->int32) (hnid:num->int32) count (sch:num->int64)
    (iana:num->int16) (minv:num->byte) (maxv:num->byte) (hash:num->int32)
    (alg:num->int32) (lnid:num->int16) (cnid:num->int32) (ok:num->bool).
     tls_ch_sigalgs ch = SOME ss /\
     33 < val v /\
     (!i. ok i <=>
          s2n_sig_scheme_ok_gcc13_O2 v quic mode auth kex eph c pk cha hd hpt
            hnid (sch i) (minv i) (maxv i) (hash i) (alg i) (lnid i)
            (cnid i)) /\
     (!i. i < count
          ==> ~(sch i = word 0) /\
              s2n_chb_scheme_row (iana i) (alg i) (cnid i) (minv i) (maxv i)
                (hash i)) /\
     (!x. MEM x schemes <=> ?i. i < count /\ x = iana i) /\
     s2n_cert_rel pkv ka kl schemes t p cert s /\
     s2n_chb_cert_ghosts c cha pk hd hpt hnid s /\ t < 4 /\ c t = p /\
     s2n_sig_auth_mode_error_gcc13_O2 mode auth kex eph t = 0 /\
     ~(?j. j < count /\ ok j /\ MEM (iana j) ss)
     ==> ~EX (\sc. tls_cv_scheme_ok sc /\ tls_opt_mem sc (tls_ch_sigalgs ch))
             (tls_cert_schemes cert)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["SIG";"V";"OK";"ROWS";"MEMS";"CERT";"GH";"T4";"CT";"MODE";"NOJ"]
         (CONJUNCTS th))) THEN
  REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `sc:int16` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `s:armstate`; `schemes:int16 list`; `t:num`; `p:int64`; `cert:tls_cert`;
    `sc:int16`; `v:byte`; `quic:bool`; `mode:int32`; `auth:int32`;
    `kex:int64`; `eph:byte`; `c:num->int64`; `pk:num->int64`;
    `cha:num->int64`; `hd:num->int64`; `hpt:num->int32`; `hnid:num->int32`;
    `count:num`; `sch:num->int64`; `iana:num->int16`; `minv:num->byte`;
    `maxv:num->byte`; `hash:num->int32`; `alg:num->int32`;
    `lnid:num->int16`; `cnid:num->int32`; `ok:num->bool`]
    S2N_CHB_OFFERED_OK) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC `MEM (sc:int16) (tls_cert_schemes cert)` THEN
    MP_TAC(ASSUME `tls_cv_scheme_ok (sc:int16) /\
                   tls_opt_mem sc (tls_ch_sigalgs ch)`) THEN
    SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `MEM (sc:int16) ss` ASSUME_TAC THENL
   [UNDISCH_TAC `tls_opt_mem (sc:int16) (tls_ch_sigalgs ch)` THEN
    USE_THEN "SIG" (fun th -> REWRITE_TAC[th; tls_opt_mem]);
    ALL_TAC] THEN
  REMOVE_THEN "NOJ" (fun noj -> MATCH_MP_TAC (NOT_ELIM noj)) THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PART 4. The scheme and the certificate that the connection stores are     *)
(* legal.                                                                    *)
(* ------------------------------------------------------------------------- *)

(* S2N_CHB_CERT_LEGAL: the code read at the stored scheme pointer is         *)
(* allowed in a CertificateVerify, and some certificate of the               *)
(* configuration at the stored certificate pointer is legal for it           *)
(* (tls_cert_legal).                                                         *)
let S2N_CHB_CERT_LEGAL = prove
 (`!cfg ch (ss:int16 list) pkv ka kl (s:armstate) pc conn config
    v quic mode auth kex eph ptype override cpolicy prefs
    fex fwc (fem:num->int64) (fwm:num->int64) (dc:num->int64)
    (c:num->int64) (pk:num->int64) (cha:num->int64) (hd:num->int64)
    (hpt:num->int32) (hnid:num->int32)
    count sarr (sch:num->int64) (iana:num->int16) (minv:num->byte)
    (maxv:num->byte) (hash:num->int32) (alg:num->int32) (lnid:num->int16)
    (cnid:num->int32) (ok:num->bool) (x:int64) (alg32:int32) tlsb.
     tls_ch_sigalgs ch = SOME ss /\
     33 < val v /\
     (!i. ok i <=>
          s2n_sig_scheme_ok_gcc13_O2 v quic mode auth kex eph c pk cha hd hpt
            hnid (sch i) (minv i) (maxv i) (hash i) (alg i) (lnid i)
            (cnid i)) /\
     s2n_prch_sa_err_gcc13_O2 pc v mode ptype config override cpolicy prefs
       count iana ok ss = NONE /\
     s2n_prch_sa_stored_gcc13_O2 pc v auth mode ptype count sch iana ok ss
       x /\
     s2n_prch_sc_post_gcc13_O2 pc conn x alg32 fex fwc fem fwm dc tlsb s /\
     read X0 s = word 0 /\
     read (memory :> bytes64 (word_add conn (word 1416))) s = x /\
     read (memory :> bytes32 (word_add x (word 20))) s = alg32 /\
     c = (\t. s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t)) /\
     (!t. t < 4
          ==> read (memory :> bytes64
                (word_add config (word(24 + 8 * t)))) s = dc t) /\
     dc 3 = word 0 /\
     (!t. t < 4
          ==> (fem t = word 0 \/ fem t = dc t) /\
              (fwm t = word 0 \/ fwm t = dc t)) /\
     (~(fex = word 0 /\ fwc = word 0)
      ==> ~(tls_ch_ext ch tls_ext_server_name = NONE)) /\
     (!t. t < 3
          ==> s2n_sig_auth_mode_error_gcc13_O2 mode auth kex eph t = 0) /\
     s2n_chb_cert_ghosts c cha pk hd hpt hnid s /\
     s2n_certs_rel pkv ka kl (s2n_read_codes sarr count s)
       (s2n_default_certs config s) (tls_cfg_certs cfg) s /\
     (!i. i < count
          ==> ~(sch i = word 0) /\
              ~(sch i = word(pc + data_s2n_null_sig_scheme)) /\
              read (memory :> bytes64 (word_add sarr (word(8 * i)))) s =
              sch i /\
              read (memory :> bytes16 (sch i)) s = iana i /\
              read (memory :> bytes32 (word_add (sch i) (word 20))) s =
              alg i /\
              s2n_chb_scheme_row (iana i) (alg i) (cnid i) (minv i) (maxv i)
                (hash i))
     ==> tls_cv_scheme_ok (read (memory :> bytes16 x) s) /\
         EX (\cert. tls_cert_legal cfg ch cert
                      (read (memory :> bytes16 x) s))
            (s2n_certs_at (s2n_default_certs config s) (tls_cfg_certs cfg)
               (read (memory :> bytes64 (word_add conn (word 1432))) s))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["SIG";"V";"OK";"ERR";"STO";"SCP";"X0";"XEQ";"ALGEQ";"CDEF";"DCMEM";
          "DC3";"MAP";"SNI";"MODE";"GH";"CRT";"TAB"] (CONJUNCTS th))) THEN
  (* the compatible certificate by type *)
  SUBGOAL_THEN `!t. (c:num->int64) t =
      s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t)`
    (LABEL_TAC "CC") THENL
   [GEN_TAC THEN USE_THEN "CDEF" (fun th ->
      REWRITE_TAC[th]) THEN BETA_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. t < 4 ==> (c:num->int64) t = word 0 \/ c t = dc t`
    (LABEL_TAC "CM") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "MAP" (fun map ->
      MP_TAC(MP (SPEC `t:num` map) (ASSUME `t < 4`))) THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    USE_THEN "CC" (fun cc -> REWRITE_TAC[cc]) THEN
    REWRITE_TAC[s2n_compatible_cert_gcc13_O2] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->int64) 3 = word 0` (LABEL_TAC "C3") THENL
   [USE_THEN "CM" (MP_TAC o SPEC `3`) THEN ANTS_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    USE_THEN "DC3" (fun th -> REWRITE_TAC[th]) THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  (* the codes of the policy are the codes of the rows *)
  SUBGOAL_THEN `!y:int16. MEM y (s2n_read_codes sarr count s) <=>
                          (?i. i < count /\ y = iana i)` (LABEL_TAC "MEMS")
  THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`sarr:int64`; `count:num`; `sch:num->int64`;
      `iana:num->int16`; `s:armstate`; `y:int16`] S2N_CHB_SCHEMES_MEM) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      USE_THEN "TAB" (fun tab ->
        MP_TAC(MP (SPEC `i:num` tab) (ASSUME `i:num < count`))) THEN
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  (* the scheme chosen *)
  SUBGOAL_THEN `?i0. i0 < count /\ ok i0 /\ x = (sch:num->int64) i0 /\
        (MEM ((iana:num->int16) i0) ss \/
         ~(?j. j < count /\ ok j /\ MEM (iana j) ss))`
    (X_CHOOSE_THEN `i0:num` (fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["I0LT";"OK0";"XSCH";"CASE"] (CONJUNCTS th)))) THENL
   [MP_TAC(SPECL [`pc:num`; `v:byte`; `auth:int32`; `mode:int32`;
      `ptype:int32`; `count:num`; `sch:num->int64`; `iana:num->int16`;
      `ok:num->bool`; `ss:int16 list`; `x:int64`; `config:int64`;
      `override:int64`; `cpolicy:int64`; `prefs:int64`]
      S2N_CHB_SCHEME_CHOICE) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "V" MP_TAC THEN ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC;
        X_GEN_TAC `i:num` THEN
        USE_THEN "OK" (fun ok ->
          REWRITE_TAC[SPEC `i:num` ok; s2n_sig_scheme_ok_gcc13_O2]) THEN
        DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT1 th))];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "TAB" (fun tab -> USE_THEN "I0LT" (fun lt ->
    MP_TAC(MP (SPEC `i0:num` tab) lt))) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["SCH0";"NUL0";"R64";"R16";"R32";"ROW0"] (CONJUNCTS th))) THEN
  REMOVE_THEN "XSCH" SUBST_ALL_TAC THEN
  SUBGOAL_THEN `alg32 = (alg:num->int32) i0` (LABEL_TAC "A32") THENL
   [USE_THEN "ALGEQ" (fun a -> USE_THEN "R32" (fun r ->
      ACCEPT_TAC(TRANS (SYM a) r)));
    ALL_TAC] THEN
  (* the type of the key of the scheme and what the scheme needs of it *)
  SUBGOAL_THEN `?t0. s2n_sig_alg_pkey_type_gcc13_O2 ((alg:num->int32) i0) =
                     t0`
    (X_CHOOSE_THEN `t0:num` (LABEL_TAC "T0")) THENL
   [MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`v:byte`; `quic:bool`; `mode:int32`; `auth:int32`;
    `kex:int64`; `eph:byte`; `c:num->int64`; `pk:num->int64`;
    `cha:num->int64`; `hd:num->int64`; `hpt:num->int32`; `hnid:num->int32`;
    `(sch:num->int64) i0`; `(minv:num->byte) i0`; `(maxv:num->byte) i0`;
    `(hash:num->int32) i0`; `(alg:num->int32) i0`; `(lnid:num->int16) i0`;
    `(cnid:num->int32) i0`; `(iana:num->int16) i0`; `t0:num`]
    S2N_CHB_SCHEME_SOUND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST[FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "OK" (fun ok -> USE_THEN "OK0" (fun ok0 ->
            ACCEPT_TAC(EQ_MP (SPEC `i0:num` ok) ok0)))];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["CV0";"LT3";"CNZ0";"T1S";"MODE0"] (CONJUNCTS th))) THEN
  (* the certificate chosen *)
  MP_TAC(SPECL [`pc:num`; `conn:int64`; `(sch:num->int64) i0`;
    `alg32:int32`; `fex:byte`; `fwc:byte`; `fem:num->int64`;
    `fwm:num->int64`; `dc:num->int64`; `tlsb:int64`; `s:armstate`]
    S2N_CHB_SC_POST_SUCCESS) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_scfsa_cert_type_gcc13_O2 pc ((sch:num->int64) i0) alg32 =
                t0` (LABEL_TAC "TY") THENL
   [REWRITE_TAC[s2n_scfsa_cert_type_gcc13_O2] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "TY" (fun ty -> REWRITE_TAC[ty]) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["XNZ";"TY4";"CHK";"CHKNZ"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `(c:num->int64) t0 = (dc:num->int64) t0` (LABEL_TAC "CD0")
  THENL
   [USE_THEN "CM" (fun cm -> USE_THEN "TY4" (fun lt ->
      MP_TAC(MP (SPEC `t0:num` cm) lt))) THEN
    USE_THEN "CNZ0" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add conn (word 1432))) s =
                (dc:num->int64) t0` (LABEL_TAC "CHKDC") THENL
   [USE_THEN "CHK" (fun chk -> USE_THEN "CC" (fun cc ->
      USE_THEN "CD0" (fun cd ->
        ACCEPT_TAC(TRANS chk (TRANS (SYM (SPEC `t0:num` cc)) cd)))));
    ALL_TAC] THEN
  USE_THEN "CHKDC" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `~((dc:num->int64) t0 = word 0)` (LABEL_TAC "DNZ") THENL
   [USE_THEN "CNZ0" (fun cnz -> USE_THEN "CD0" (fun cd ->
      ACCEPT_TAC(REWRITE_RULE[cd] cnz)));
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (t0,(dc:num->int64) t0) (s2n_default_certs config s)`
    (LABEL_TAC "DMEM") THENL
   [REWRITE_TAC[S2N_CHB_DEFAULTS_MEM] THEN REPEAT CONJ_TAC THENL
     [USE_THEN "TY4" ACCEPT_TAC; USE_THEN "DNZ" ACCEPT_TAC;
      USE_THEN "DCMEM" (fun dcm -> USE_THEN "TY4" (fun lt ->
        ACCEPT_TAC(MP (SPEC `t0:num` dcm) lt)))];
    ALL_TAC] THEN
  MP_TAC(SPECL [`s2n_default_certs config s`; `tls_cfg_certs cfg`;
    `pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `s2n_read_codes sarr count s`; `s:armstate`; `t0:num`;
    `(dc:num->int64) t0`] S2N_CHB_CERTS_REL_MEM) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `cert:tls_cert` (fun th ->
    MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["CMEM";"CREL"] (CONJUNCTS th)))) THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `s2n_read_codes sarr count s`; `t0:num`; `(dc:num->int64) t0`;
    `cert:tls_cert`; `s:armstate`; `c:num->int64`; `cha:num->int64`;
    `pk:num->int64`; `hd:num->int64`; `hpt:num->int32`; `hnid:num->int32`]
    S2N_CHB_CERT_GHOSTS_USE) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["PK0";"CHA0";"HD0";"HPT0";"SEQ"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `MEM ((iana:num->int16) i0) (tls_cert_schemes cert)`
    (LABEL_TAC "MEMSC") THENL
   [USE_THEN "SEQ" (fun th -> REWRITE_TAC[th; MEM_FILTER]) THEN
    CONJ_TAC THENL
     [USE_THEN "ROW0" (fun row -> USE_THEN "CV0" (fun cv ->
        let r2 = CONJUNCT1(CONJUNCT2(REWRITE_RULE[s2n_chb_scheme_row]
                   row)) in
        let r2' = REWRITE_RULE[ASSUME `s2n_sig_alg_pkey_type_gcc13_O2
                    ((alg:num->int32) i0) = t0`] r2 in
        MP_TAC(SPEC `val((hnid:num->int32) t0)` (MP r2' cv)))) THEN
      ANTS_TAC THENL
       [DISCH_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
        USE_THEN "T1S" (fun t1s -> ASSUME_TAC(MP t1s (REFL `1`))) THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN ACCEPT_TAC];
      USE_THEN "MEMS" (fun th -> REWRITE_TAC[th]) THEN
      EXISTS_TAC `i0:num` THEN CONJ_TAC THENL
       [USE_THEN "I0LT" ACCEPT_TAC; REFL_TAC]];
    ALL_TAC] THEN
  (* the conclusion *)
  USE_THEN "R16" (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL [USE_THEN "CV0" ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM EX_MEM] THEN
  EXISTS_TAC `cert:tls_cert` THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "CMEM" ACCEPT_TAC] THEN
  REWRITE_TAC[tls_cert_legal] THEN
  CONJ_TAC THENL
   [USE_THEN "CMEM" (fun th -> ACCEPT_TAC(MATCH_MP S2N_CHB_CERTS_AT_MEM th));
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "MEMSC" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "CV0" ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "CASE" DISJ_CASES_TAC THENL
   [DISJ1_TAC THEN
    USE_THEN "SIG" (fun sg -> REWRITE_TAC[sg; tls_opt_mem]) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "NOJ") THEN
  ASM_CASES_TAC `tls_offered_usable cfg ch` THENL
   [ALL_TAC; DISJ2_TAC THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN FIRST_X_ASSUM(LABEL_TAC "USABLE") THEN
  (* no scheme of the chosen certificate is offered *)
  SUBGOAL_THEN `!i. i < count
      ==> ~((sch:num->int64) i = word 0) /\
          s2n_chb_scheme_row ((iana:num->int16) i) ((alg:num->int32) i)
            ((cnid:num->int32) i) ((minv:num->byte) i)
            ((maxv:num->byte) i) ((hash:num->int32) i)` (LABEL_TAC "ROWS")
  THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "TAB" (fun tab ->
      MP_TAC(MP (SPEC `i:num` tab) (ASSUME `i:num < count`))) THEN
    DISCH_THEN(fun th -> let l = CONJUNCTS th in
      CONJ_TAC THENL [ACCEPT_TAC(el 0 l); ACCEPT_TAC(el 5 l)]);
    ALL_TAC] THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `s:armstate`; `s2n_read_codes sarr count s`; `t0:num`;
    `(dc:num->int64) t0`; `cert:tls_cert`; `ch:tls_client_hello`;
    `ss:int16 list`; `v:byte`; `quic:bool`; `mode:int32`; `auth:int32`;
    `kex:int64`; `eph:byte`; `c:num->int64`; `pk:num->int64`;
    `cha:num->int64`; `hd:num->int64`; `hpt:num->int32`;
    `hnid:num->int32`; `count:num`; `sch:num->int64`;
    `iana:num->int16`; `minv:num->byte`; `maxv:num->byte`;
    `hash:num->int32`; `alg:num->int32`; `lnid:num->int16`;
    `cnid:num->int32`; `ok:num->bool`] S2N_CHB_NO_OFFERED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "NOEX") THEN
  (* another certificate of the configuration with an offered scheme *)
  USE_THEN "USABLE" (fun u ->
    MP_TAC(REWRITE_RULE[tls_offered_usable; GSYM EX_MEM] u)) THEN
  DISCH_THEN(X_CHOOSE_THEN `cert2:tls_cert` (CONJUNCTS_THEN2
    (X_CHOOSE_THEN `sc:int16` (fun th ->
       let t1,t2 = CONJ_PAIR th in
       let t11,t12 = CONJ_PAIR t1 in
       LABEL_TAC "CVSC" t11 THEN LABEL_TAC "OFSC" t12 THEN
       LABEL_TAC "SCIN" t2))
    (LABEL_TAC "CERT2"))) THEN
  SUBGOAL_THEN `MEM (sc:int16) ss` (LABEL_TAC "MEMSS") THENL
   [USE_THEN "OFSC" (fun th -> USE_THEN "SIG" (fun sg ->
      MP_TAC th THEN REWRITE_TAC[sg; tls_opt_mem]));
    ALL_TAC] THEN
  MP_TAC(SPECL [`s2n_default_certs config s`; `tls_cfg_certs cfg`;
    `pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `s2n_read_codes sarr count s`; `s:armstate`; `cert2:tls_cert`]
    S2N_CHB_CERTS_REL_CERT) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t2:num` (X_CHOOSE_THEN `p2:int64`
    (fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["DMEM2";"CAT2";"CREL2"] (CONJUNCTS th))))) THEN
  USE_THEN "DMEM2" (fun th ->
    MP_TAC(REWRITE_RULE[S2N_CHB_DEFAULTS_MEM] th)) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["T2LT";"P2NZ";"P2RD"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `(dc:num->int64) t2 = p2` (LABEL_TAC "DCP2") THENL
   [USE_THEN "DCMEM" (fun dcm -> USE_THEN "T2LT" (fun lt ->
      USE_THEN "P2RD" (fun rd ->
        ACCEPT_TAC(TRANS (SYM (MP (SPEC `t2:num` dcm) lt)) rd))));
    ALL_TAC] THEN
  SUBGOAL_THEN `t2 < 3` (LABEL_TAC "T23") THENL
   [SUBGOAL_THEN `~(t2 = 3)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(c:num->int64) t2 = word 0 \/ c t2 = dc t2`
    (LABEL_TAC "CM2") THENL
   [USE_THEN "CM" (fun cm -> USE_THEN "T2LT" (fun lt ->
      ACCEPT_TAC(MP (SPEC `t2:num` cm) lt)));
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_sig_auth_mode_error_gcc13_O2 mode auth kex eph t2 = 0`
    (LABEL_TAC "MODE2") THENL
   [USE_THEN "MODE" (fun md -> USE_THEN "T23" (fun lt ->
      ACCEPT_TAC(MP (SPEC `t2:num` md) lt)));
    ALL_TAC] THEN
  SUBGOAL_THEN `~(?j. j < count /\ ok j /\ (iana:num->int16) j = sc)`
    (LABEL_TAC "NOJ2") THENL
   [DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    USE_THEN "NOJ" (fun noj -> MATCH_MP_TAC (NOT_ELIM noj)) THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `s:armstate`; `s2n_read_codes sarr count s`; `t2:num`; `p2:int64`;
    `cert2:tls_cert`; `sc:int16`; `v:byte`; `quic:bool`; `mode:int32`;
    `auth:int32`; `kex:int64`; `eph:byte`; `c:num->int64`;
    `dc:num->int64`; `pk:num->int64`; `cha:num->int64`; `hd:num->int64`;
    `hpt:num->int32`; `hnid:num->int32`; `count:num`; `sch:num->int64`;
    `iana:num->int16`; `minv:num->byte`; `maxv:num->byte`;
    `hash:num->int32`; `alg:num->int32`; `lnid:num->int16`;
    `cnid:num->int32`; `ok:num->bool`] S2N_CHB_NOT_COMPAT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST[FIRST_ASSUM ACCEPT_TAC;
          USE_THEN "T2LT" ACCEPT_TAC;
          USE_THEN "CREL2" ACCEPT_TAC;
          USE_THEN "SCIN" ACCEPT_TAC;
          USE_THEN "CVSC" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "C2Z") THEN
  (* the compatible certificate is NULL only if the name was matched *)
  SUBGOAL_THEN `~((fex:byte) = word 0 /\ (fwc:byte) = word 0)`
    (LABEL_TAC "FL") THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `(c:num->int64) t2 = dc t2` ASSUME_TAC THENL
     [USE_THEN "CC" (fun cc ->
        REWRITE_TAC[SPEC `t2:num` cc; s2n_compatible_cert_gcc13_O2]) THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[tls_cfg_mixed; GSYM EX_MEM] THEN
    EXISTS_TAC `cert2:tls_cert` THEN CONJ_TAC THENL
     [EXISTS_TAC `cert:tls_cert` THEN CONJ_TAC THENL
       [DISCH_TAC THEN
        USE_THEN "NOEX" (fun noex -> MATCH_MP_TAC (NOT_ELIM noex)) THEN
        REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC `sc:int16` THEN
        REPEAT CONJ_TAC THEN
        FIRST[USE_THEN "CVSC" ACCEPT_TAC;
              USE_THEN "OFSC" ACCEPT_TAC;
              USE_THEN "SCIN" (fun sci -> FIRST_ASSUM(fun e ->
                ACCEPT_TAC(EQ_MP (AP_TERM `MEM (sc:int16)` e) sci)))];
        USE_THEN "CMEM" (fun th ->
          ACCEPT_TAC(MATCH_MP S2N_CHB_CERTS_AT_MEM th))];
      USE_THEN "CERT2" ACCEPT_TAC];
    USE_THEN "SNI" (fun sni -> USE_THEN "FL" (fun fl ->
      ACCEPT_TAC(MP sni fl)));
    USE_THEN "NOEX" ACCEPT_TAC]);;
