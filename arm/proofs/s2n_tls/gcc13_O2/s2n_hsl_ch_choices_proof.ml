(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the statements of s2n_hsl_ch_choices_spec.ml: the choices of    *)
(* s2n_establish_session for a ClientHello are choices that the abstract     *)
(* machine can make (package D3b of the lift of the handler).                *)
(*                                                                           *)
(* The proofs read the facts of the post of s2n_process_client_hello and the *)
(* invariant at one state, with the bridge lemmas of                         *)
(* s2n_ch_bridge_decode.ml, _suite.ml, _group.ml and _cert.ml (the exit file *)
(* of the bridge predates the invariant of the choices and is not used: its  *)
(* lemmas S2N_CHB_INT_CHOICE and S2N_CHB_RECV_POST are redone here as        *)
(* S2N_HCC_INT_CHOICE and S2N_HCC_RECV_POST for the definition of            *)
(* s2n_int_choice with the PRF, the curve that is not NULL and the           *)
(* Certificate of the messages). The tables of the image (suites, curves,    *)
(* schemes, record algorithms) are finite checks.                            *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_choices_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_decode.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_suite.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_group.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_ch_bridge_cert.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_msg.ml";;

(* ------------------------------------------------------------------------- *)
(* The messages with a hello appended.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCC_ORELSE_NONE = prove
 (`!(x:A option). tls_orelse x NONE = x`,
  GEN_TAC THEN MP_TAC(ISPEC `x:A option` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_orelse]);;

let S2N_HCC_ORELSE_ASSOC = prove
 (`!(a:A option) b c. tls_orelse (tls_orelse a b) c =
                      tls_orelse a (tls_orelse b c)`,
  GEN_TAC THEN MP_TAC(ISPEC `a:A option` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_orelse]);;

let S2N_HCC_LAST_DEC_APPEND = prove
 (`!(f:byte list->A option) ms m.
     tls_last_dec f (APPEND ms [m]) = tls_orelse (f m) (tls_last_dec f ms)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN X_GEN_TAC `m:byte list` THEN
  REWRITE_TAC[APPEND; tls_last_dec; tls_orelse; S2N_HCC_ORELSE_NONE] THEN
  ASM_REWRITE_TAC[S2N_HCC_ORELSE_ASSOC]);;

let S2N_HCC_MSG_CH_TYPE = prove
 (`!m (ch:tls_client_hello). tls_msg_ch m = SOME ch
     ==> ?body. tls_decode tls_get_handshake m =
                SOME(tls_msg_client_hello,body)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_msg_ch] THEN
  MP_TAC(ISPEC `tls_decode tls_get_handshake m` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_msg_ch_aux; option_DISTINCT] THEN
  X_CHOOSE_THEN `t:byte` (X_CHOOSE_THEN `body:byte list` SUBST_ALL_TAC)
    (ISPEC `a:byte#byte list` PAIR_SURJECTIVE) THEN
  REWRITE_TAC[tls_msg_ch_aux] THEN COND_CASES_TAC THEN
  REWRITE_TAC[option_DISTINCT] THEN DISCH_TAC THEN
  EXISTS_TAC `body:byte list` THEN ASM_REWRITE_TAC[]);;

let S2N_HCC_MS_CH_APPEND = prove
 (`!ms m (ch:tls_client_hello).
     tls_msg_ch m = SOME ch ==> tls_ms_ch (APPEND ms [m]) = SOME ch`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_ms_ch; S2N_HCC_LAST_DEC_APPEND] THEN
  ASM_REWRITE_TAC[tls_orelse]);;

let S2N_HCC_MS_SH_APPEND = prove
 (`!ms m (ch:tls_client_hello).
     tls_msg_ch m = SOME ch ==> tls_ms_sh (APPEND ms [m]) = tls_ms_sh ms`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_ms_sh; S2N_HCC_LAST_DEC_APPEND] THEN
  SUBGOAL_THEN `tls_dec_typed tls_msg_server_hello tls_get_server_hello m =
                NONE` (fun th -> REWRITE_TAC[th; tls_orelse]) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `body:byte list` o
    MATCH_MP S2N_HCC_MSG_CH_TYPE) THEN
  REWRITE_TAC[tls_dec_typed] THEN
  ASM_REWRITE_TAC[tls_dec_typed_aux; tls_msg_client_hello;
                  tls_msg_server_hello] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The abstract side: the choices of the invariant for the messages with a   *)
(* hello appended, and the shape of the post (the exit classes or the        *)
(* machine).                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HCC_INT_CHOICE_STMT =
 `!cfg conn (ms:(byte list)list) m (ch:tls_client_hello) (s:armstate)
   (config:int64).
    tls_msg_ch m = SOME ch /\
    ~(?m'. MEM m' ms /\ ~(m' = []) /\ HD m' = tls_msg_certificate) /\
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    tls_suite_legal cfg ch (s2n_conn_suite conn s) /\
    tls_group_legal cfg ch
      (read (memory :> bytes16
        (read (memory :> bytes64 (word_add conn (word 600))) s)) s) /\
    ~(read (memory :> bytes64 (word_add conn (word 600))) s = word 0) /\
    EX (\cert. tls_cert_legal cfg ch cert
          (read (memory :> bytes16
            (read (memory :> bytes64 (word_add conn (word 1416))) s)) s))
       (s2n_certs_at (s2n_default_certs config s) (tls_cfg_certs cfg)
          (read (memory :> bytes64 (word_add conn (word 1432))) s)) /\
    (!sh. tls_ms_sh ms = SOME sh
          ==> tls_sh_suite sh = s2n_conn_suite conn s) /\
    read (memory :> bytes32
      (word_add (read (memory :> bytes64
                  (word_add (read (memory :> bytes64
                              (word_add conn (word s2n_connection__secure)))
                             s)
                            (word s2n_crypto_parameters__cipher_suite))) s)
                (word s2n_cipher_suite__prf_alg))) s =
    word(tls_suite_prf (s2n_conn_suite conn s))
    ==> s2n_int_choice cfg conn (APPEND ms [m]) s`;;

let S2N_HCC_RECV_POST_STMT =
 `!P cfg (ms:(byte list)list) m (ch:tls_client_hello) conn (s:armstate)
   (config:int64).
    tls_msg_ch m = SOME ch /\
    ~(?m'. MEM m' ms /\ ~(m' = []) /\ HD m' = tls_msg_certificate) /\
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    tls_suite_legal cfg ch (s2n_conn_suite conn s) /\
    (!gs. tls_ch_groups ch = SOME gs
          ==> tls_group_legal cfg ch
                (read (memory :> bytes16
                  (read (memory :> bytes64
                    (word_add conn (word 600))) s)) s) /\
              ~(read (memory :> bytes64 (word_add conn (word 600))) s =
                word 0)) /\
    (!ss. tls_ch_sigalgs ch = SOME ss
          ==> EX (\cert. tls_cert_legal cfg ch cert
                   (read (memory :> bytes16
                     (read (memory :> bytes64
                       (word_add conn (word 1416))) s)) s))
                 (s2n_certs_at (s2n_default_certs config s)
                    (tls_cfg_certs cfg)
                    (read (memory :> bytes64
                      (word_add conn (word 1432))) s))) /\
    (!sh. tls_ms_sh ms = SOME sh
          ==> tls_sh_suite sh = s2n_conn_suite conn s) /\
    read (memory :> bytes32
      (word_add (read (memory :> bytes64
                  (word_add (read (memory :> bytes64
                              (word_add conn (word s2n_connection__secure)))
                             s)
                            (word s2n_crypto_parameters__cipher_suite))) s)
                (word s2n_cipher_suite__prf_alg))) s =
    word(tls_suite_prf (s2n_conn_suite conn s)) /\
    (~(ms = [])
     ==> ?m1 m2 hrr g0. ms = [m1;m2] /\
           tls_dec_typed tls_msg_server_hello tls_get_server_hello m2 =
           SOME hrr /\
           tls_sh_is_hrr hrr /\ tls_hrr_group hrr = SOME g0 /\
           tls_hrr_cookie hrr = NONE /\
           (tls_ch_ext ch tls_ext_key_share = NONE \/
            ?ks. tls_ch_shares ch = SOME ks /\ LENGTH ks = 1))
    ==> tls_exit_ch P cfg ms ch \/
        (tls_srv_ch_ok cfg ms ch /\
         s2n_int_choice cfg conn (APPEND ms [m]) s)`;;

let S2N_HCC_REL_CHOICE_OF = prove
 (`!cfg (ms:(byte list)list) m (ch:tls_client_hello) (cs:int16) (g:int16)
    (cert:tls_cert) (sg:int16).
     tls_msg_ch m = SOME ch /\ tls_suite_legal cfg ch cs /\
     tls_group_legal cfg ch g /\ tls_cert_legal cfg ch cert sg /\
     (!sh. tls_ms_sh ms = SOME sh ==> tls_sh_suite sh = cs)
     ==> s2n_rel_choice cfg (APPEND ms [m]) cs g cert sg`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_rel_choice] THEN DISCH_TAC THEN
  EXISTS_TAC `ch:tls_client_hello` THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP S2N_HCC_MS_CH_APPEND th;
                                    MATCH_MP S2N_HCC_MS_SH_APPEND th]) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCC_HD_HELLO = prove
 (`!m (ch:tls_client_hello).
     tls_msg_ch m = SOME ch
     ==> ~(m = []) /\ HD m = tls_msg_client_hello`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `body:byte list` o MATCH_MP S2N_HCC_MSG_CH_TYPE)
    THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TLS_DEC_HD) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[tls_handshake; NOT_CONS_NIL; HD]);;

let S2N_HCC_INT_CHOICE = prove
 (S2N_HCC_INT_CHOICE_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["MSG";"NOCERT";"CFG";"SU";"GR";"NZ";"CE";"SH";"PRF"]
         (CONJUNCTS th))) THEN
  REWRITE_TAC[s2n_int_choice; LET_DEF; LET_END_DEF; ADD_0] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN DISCH_TAC THEN
  USE_THEN "CFG" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "CE" (fun ce -> MP_TAC(REWRITE_RULE[GSYM EX_MEM] ce)) THEN
    REWRITE_TAC[GSYM EX_MEM] THEN
    DISCH_THEN(X_CHOOSE_THEN `cert:tls_cert` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `cert:tls_cert` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_HCC_REL_CHOICE_OF THEN
    EXISTS_TAC `ch:tls_client_hello` THEN ASM_REWRITE_TAC[];
    STRIP_TAC THEN
    (SUBGOAL_THEN `~(tls_msg_client_hello = tls_msg_certificate)`
       ASSUME_TAC THENL
      [REWRITE_TAC[tls_msg_client_hello; tls_msg_certificate] THEN
       CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]; ALL_TAC]) THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o REWRITE_RULE[MEM_APPEND; MEM]) THENL
     [ASM_MESON_TAC[];
      ASM_MESON_TAC[S2N_HCC_HD_HELLO]];
    USE_THEN "PRF" ACCEPT_TAC;
    USE_THEN "NZ" ACCEPT_TAC]);;

let S2N_HCC_SERVABLE_OF = prove
 (`!cfg ch (cs:int16) (g:int16) (cert:tls_cert) (sg:int16).
     tls_suite_legal cfg ch cs /\ tls_group_legal cfg ch g /\
     MEM cert (tls_cfg_certs cfg) /\ tls_cert_legal cfg ch cert sg
     ==> tls_ch_servable cfg ch`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["SU";"GR";"CM";"CL"] (CONJUNCTS th))) THEN
  REWRITE_TAC[tls_ch_servable; GSYM EX_MEM] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `cs:int16` THEN
    USE_THEN "SU" (fun th -> REWRITE_TAC[th] THEN
      MP_TAC th THEN REWRITE_TAC[tls_suite_legal] THEN MESON_TAC[]);
    EXISTS_TAC `g:int16` THEN
    USE_THEN "GR" (fun th -> REWRITE_TAC[th] THEN
      MP_TAC th THEN REWRITE_TAC[tls_group_legal] THEN MESON_TAC[]);
    EXISTS_TAC `cert:tls_cert` THEN
    USE_THEN "CM" (fun th -> REWRITE_TAC[th]) THEN
    EXISTS_TAC `sg:int16` THEN
    USE_THEN "CL" (fun th -> REWRITE_TAC[th] THEN
      MP_TAC th THEN REWRITE_TAC[tls_cert_legal] THEN MESON_TAC[])]);;

let S2N_HCC_CH_OK_OR_EXIT = prove
 (`!P cfg (ms:(byte list)list) ch (cs:int16) (g:int16) (sg:int16).
     tls_suite_legal cfg ch cs /\
     (!gs. tls_ch_groups ch = SOME gs ==> tls_group_legal cfg ch g) /\
     (!ss. tls_ch_sigalgs ch = SOME ss
           ==> ?cert. MEM cert (tls_cfg_certs cfg) /\
                      tls_cert_legal cfg ch cert sg) /\
     (~(ms = [])
      ==> ?m1 m2 hrr g0. ms = [m1;m2] /\
            tls_dec_typed tls_msg_server_hello tls_get_server_hello m2 =
            SOME hrr /\
            tls_sh_is_hrr hrr /\ tls_hrr_group hrr = SOME g0 /\
            tls_hrr_cookie hrr = NONE /\
            (tls_ch_ext ch tls_ext_key_share = NONE \/
             ?ks. tls_ch_shares ch = SOME ks /\ LENGTH ks = 1))
     ==> tls_exit_ch P cfg ms ch \/
         (tls_srv_ch_ok cfg ms ch /\
          (?gs. tls_ch_groups ch = SOME gs) /\
          (?ss. tls_ch_sigalgs ch = SOME ss))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["SU";"GR";"SG";"HRR"] (CONJUNCTS th))) THEN
  REWRITE_TAC[tls_exit_ch] THEN
  ASM_CASES_TAC `tls_ch_in_scope ch` THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPEC `tls_ch_sigalgs ch` (cases "option")) THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `tls_ch_groups ch` (cases "option")) THEN STRIP_TAC THENL
   [ASM_REWRITE_TAC[tls_opt_nonempty]; ALL_TAC] THEN
  ASM_CASES_TAC `a':int16 list = []` THENL
   [ASM_REWRITE_TAC[tls_opt_nonempty]; ALL_TAC] THEN
  SUBGOAL_THEN `?cert. MEM cert (tls_cfg_certs cfg) /\
                       tls_cert_legal cfg ch cert sg`
    (X_CHOOSE_THEN `cert:tls_cert` STRIP_ASSUME_TAC) THENL
   [USE_THEN "SG" (fun sg ->
      ACCEPT_TAC(MP (SPEC `a:int16 list` sg)
        (ASSUME `tls_ch_sigalgs ch = SOME a`)));
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_group_legal cfg ch g` (LABEL_TAC "GL") THENL
   [USE_THEN "GR" (fun gr ->
      ACCEPT_TAC(MP (SPEC `a':int16 list` gr)
        (ASSUME `tls_ch_groups ch = SOME a'`)));
    ALL_TAC] THEN
  SUBGOAL_THEN `tls_ch_servable cfg ch` (LABEL_TAC "SV") THENL
   [MP_TAC(SPECL [`cfg:tls_cfg`; `ch:tls_client_hello`; `cs:int16`;
      `g:int16`; `cert:tls_cert`; `sg:int16`] S2N_HCC_SERVABLE_OF) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ms:(byte list)list = []` THENL
   [DISJ2_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[tls_srv_ch_ok];
      EXISTS_TAC `a':int16 list` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `a:int16 list` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  USE_THEN "HRR" (fun h ->
    MP_TAC(MP h (ASSUME `~(ms:(byte list)list = [])`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:byte list` (X_CHOOSE_THEN `m2:byte list`
    (X_CHOOSE_THEN `hrr:tls_server_hello` (X_CHOOSE_THEN `g0:int16`
      (fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
        (zip ["MS";"DEC";"ISHRR";"HGRP";"NOCK";"KS"] (CONJUNCTS th))))))) THEN
  REMOVE_THEN "MS" SUBST_ALL_TAC THEN
  USE_THEN "KS" DISJ_CASES_TAC THENL
   [ASM_REWRITE_TAC[tls_x5; tls_opt_all];
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `ks:(int16#byte list)list` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> try
    lhs(concl th) = `LENGTH(ks:(int16#byte list)list)` with Failure _ ->
    false)) THEN
  REWRITE_TAC[ARITH_RULE `1 = SUC 0`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:int16#byte list` (X_CHOOSE_THEN
    `t:(int16#byte list)list` STRIP_ASSUME_TAC)) THEN
  X_CHOOSE_THEN `g2:int16` (X_CHOOSE_THEN `k:byte list` SUBST_ALL_TAC)
    (ISPEC `h:int16#byte list` PAIR_SURJECTIVE) THEN
  ASM_CASES_TAC `g2:int16 = g0` THENL
   [DISJ2_TAC THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[tls_srv_ch_ok] THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        DISJ2_TAC THEN
        ASM_REWRITE_TAC[tls_ch_after_hrr; tls_opt_all; tls_ch2_ok;
                        tls_has_share; tls_opt_has; tls_mem_fst]];
      EXISTS_TAC `a':int16 list` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `a:int16 list` THEN ASM_REWRITE_TAC[]];
    DISJ1_TAC THEN
    ASM_REWRITE_TAC[tls_x5; tls_opt_all; tls_one_other_share]]);;

let S2N_HCC_EXIT_AT_MEM = prove
 (`!defs (certs:tls_cert list) (p:int64) (c:tls_cert).
     MEM c (s2n_certs_at defs certs p) ==> MEM c certs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_certs_at; MEM] THEN
  X_GEN_TAC `certs:tls_cert list` THEN
  MP_TAC(ISPEC `certs:tls_cert list` (cases "list")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_certs_at; MEM] THEN
  X_GEN_TAC `p:int64` THEN X_GEN_TAC `c:tls_cert` THEN
  COND_CASES_TAC THEN REWRITE_TAC[MEM] THEN
  ASM_MESON_TAC[]);;

let S2N_HCC_RECV_POST = prove
 (S2N_HCC_RECV_POST_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["MSG";"NOCERT";"CFG";"SU";"GR";"SG";"SH";"PRF";"HRR"]
         (CONJUNCTS th))) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ms:(byte list)list`;
    `ch:tls_client_hello`; `s2n_conn_suite conn s`;
    `read (memory :> bytes16 (read (memory :> bytes64
        (word_add conn (word 600))) s)) s:int16`;
    `read (memory :> bytes16 (read (memory :> bytes64
        (word_add conn (word 1416))) s)) s:int16`]
    S2N_HCC_CH_OK_OR_EXIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "SU" ACCEPT_TAC;
      X_GEN_TAC `gs:int16 list` THEN DISCH_TAC THEN
      USE_THEN "GR" (fun gr ->
        ACCEPT_TAC(CONJUNCT1(MP (SPEC `gs:int16 list` gr)
          (ASSUME `tls_ch_groups ch = SOME gs`))));
      X_GEN_TAC `ss:int16 list` THEN DISCH_TAC THEN
      USE_THEN "SG" (fun sg -> MP_TAC(MP (SPEC `ss:int16 list` sg)
        (ASSUME `tls_ch_sigalgs ch = SOME ss`))) THEN
      REWRITE_TAC[GSYM EX_MEM] THEN
      DISCH_THEN(X_CHOOSE_THEN `cert:tls_cert` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `cert:tls_cert` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_HCC_EXIT_AT_MEM THEN
      EXISTS_TAC `s2n_default_certs config s` THEN
      EXISTS_TAC `read (memory :> bytes64 (word_add conn (word 1432))) s` THEN
      ASM_REWRITE_TAC[];
      USE_THEN "HRR" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
    (CONJUNCTS_THEN2 (fun ok -> DISJ2_TAC THEN CONJ_TAC THENL
         [ACCEPT_TAC ok; ALL_TAC])
       (CONJUNCTS_THEN2 (X_CHOOSE_THEN `gs:int16 list` (LABEL_TAC "GS"))
          (X_CHOOSE_THEN `ss:int16 list` (LABEL_TAC "SS"))))) THEN
  MATCH_MP_TAC S2N_HCC_INT_CHOICE THEN EXISTS_TAC `ch:tls_client_hello` THEN
  EXISTS_TAC `config:int64` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "GR" (fun gr -> USE_THEN "GS" (fun gs ->
      ACCEPT_TAC(CONJUNCT1(MP (SPEC `gs:int16 list` gr) gs))));
    USE_THEN "GR" (fun gr -> USE_THEN "GS" (fun gs ->
      ACCEPT_TAC(CONJUNCT2(MP (SPEC `gs:int16 list` gr) gs))));
    USE_THEN "SG" (fun sg -> USE_THEN "SS" (fun ss ->
      ACCEPT_TAC(MP (SPEC `ss:int16 list` sg) ss)))]);;

(* ------------------------------------------------------------------------- *)
(* The HelloRetryRequest of the trace.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_HCC_HRR_OK = prove
 (`!P cfg (ss:byte list) (c:byte list) (h:byte list) (r:bool)
    (hrr:tls_server_hello).
     tls_srv_ok P cfg ss [c] r h /\
     tls_dec_typed tls_msg_server_hello tls_get_server_hello h = SOME hrr /\
     tls_sh_is_hrr hrr
     ==> ?g0. tls_hrr_group hrr = SOME g0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[tls_dec_typed] THEN
  MP_TAC(ISPEC `tls_decode tls_get_handshake h` (cases "option")) THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[tls_dec_typed_aux; option_DISTINCT]; ALL_TAC] THEN
  X_CHOOSE_THEN `u:byte` (X_CHOOSE_THEN `body:byte list` SUBST_ALL_TAC)
    (ISPEC `a:byte#byte list` PAIR_SURJECTIVE) THEN
  ASM_REWRITE_TAC[tls_dec_typed_aux] THEN COND_CASES_TAC THENL
   [ALL_TAC; REWRITE_TAC[option_DISTINCT]] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[tls_srv_ok] o
    check (fun th -> can (find_term (fun t ->
      try fst(dest_const t) = "tls_srv_ok" with _ -> false)) (concl th))) THEN
  ASM_REWRITE_TAC[tls_opt_all] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[TLS_SH_TYPE_NE; tls_msg_client_hello; tls_msg_server_hello;
              tls_msg_encrypted_extensions; tls_msg_certificate_request;
              tls_msg_certificate; tls_msg_certificate_verify;
              tls_msg_finished] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN ASM_CASES_TAC `r:bool` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[tls_srv_sh_ok] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[tls_srv_hrr_ok] THEN
  STRIP_TAC THEN MP_TAC(ISPEC `tls_hrr_group hrr` (cases "option")) THEN
  STRIP_TAC THENL
   [MP_TAC(ISPEC `tls_msg_ch c` (cases "option")) THEN STRIP_TAC THEN
    UNDISCH_TAC `tls_opt_all
      (\ch. ~(tls_ch_ext ch tls_ext_key_share = NONE) /\
            tls_sh_sid hrr = tls_ch_sid ch /\
            tls_suite_legal cfg ch (tls_sh_suite hrr) /\
            tls_opt_all (\g. tls_group_legal cfg ch g /\ ~tls_has_share ch g)
                        (tls_hrr_group hrr))
      (tls_msg_ch c)` THEN ASM_REWRITE_TAC[tls_opt_all];
    ASM_MESON_TAC[]]);;

let S2N_HCC_LEGAL_ONE = prove
 (`!P cfg (ss:byte list) (tr:tls_ev list) (ms:(byte list)list) (b:byte list).
     tls_srv_legal P cfg ss ms tr /\ tls_ev_msgs tr = [b]
     ==> ?r. tls_srv_ok P cfg ss ms r b`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_ev_msgs; NOT_CONS_NIL] THEN MESON_TAC[NOT_CONS_NIL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`ms:(byte list)list`; `b:byte list`] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[tls_srv_legal; tls_ev_msgs; CONS_11] THEN
  STRIP_TAC THENL
   [ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`ms:(byte list)list`; `b:byte list`]) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HCC_HRR_FACTS_STMT =
 `!P cfg (ss:byte list) (tr:tls_ev list) (st:tls_server_state).
    tls_srv_trace P cfg ss tr st /\
    S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\ ~(tls_ev_msgs tr = []) /\
    tls_hrr_nocookie (tls_ev_msgs tr)
    ==> ?m1 m2 hrr g0. tls_ev_msgs tr = [m1;m2] /\
          tls_dec_typed tls_msg_server_hello tls_get_server_hello m2 =
          SOME hrr /\
          tls_sh_is_hrr hrr /\ tls_hrr_group hrr = SOME g0 /\
          tls_hrr_cookie hrr = NONE`;;

let S2N_HCC_LEGAL_TWO = prove
 (`!P cfg (ss:byte list) (tr:tls_ev list) (ms:(byte list)list) (a:byte list)
    (b:byte list).
     tls_srv_legal P cfg ss ms tr /\ tls_ev_msgs tr = [a;b]
     ==> (?r1. tls_srv_ok P cfg ss ms r1 a) /\
         ?r2. tls_srv_ok P cfg ss (APPEND ms [a]) r2 b`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[tls_ev_msgs] THEN MESON_TAC[NOT_CONS_NIL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`ms:(byte list)list`; `a:byte list`; `b:byte list`] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THEN
  REWRITE_TAC[tls_srv_legal; tls_ev_msgs; CONS_11] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_var(lhs(concl th)) then SUBST_ALL_TAC th
                            else failwith "no") THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
      `t:tls_ev list`; `APPEND ms [a:byte list]`; `b:byte list`]
      S2N_HCC_LEGAL_ONE) THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`ms:(byte list)list`; `a:byte list`;
                                  `b:byte list`]) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_HCC_HRR_FACTS = prove
 (S2N_HCC_HRR_FACTS_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `S2N_HCP_MS_SHAPE (tls_ev_msgs tr)` THEN
  REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> ASM_MESON_TAC[th])
    (X_CHOOSE_THEN `c:byte list` (X_CHOOSE_THEN `h:byte list`
       STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[TLS_HRR_EVAL]) THEN
  MP_TAC(ISPEC `tls_dec_typed tls_msg_server_hello tls_get_server_hello h`
              (cases "option")) THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[tls_opt_all]; ALL_TAC] THEN
  ASM_REWRITE_TAC[tls_opt_all] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`c:byte list`; `h:byte list`;
                        `a:tls_server_hello`] THEN
  ASM_REWRITE_TAC[tls_sh_is_hrr] THEN
  (SUBGOAL_THEN `tls_srv_legal P cfg ss [] tr` ASSUME_TAC THENL
    [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[TLS_SRV_TRACE_ORDER] o
       check (fun th -> can (find_term (fun t ->
         try fst(dest_const t) = "tls_srv_trace" with _ -> false))
         (concl th))) THEN
     STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
                `tr:tls_ev list`; `[]:(byte list)list`; `c:byte list`;
                `h:byte list`] S2N_HCC_LEGAL_TWO) THEN
  ASM_REWRITE_TAC[APPEND] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`; `c:byte list`;
                `h:byte list`; `r2:bool`; `a:tls_server_hello`]
         S2N_HCC_HRR_OK) THEN
  ASM_REWRITE_TAC[tls_sh_is_hrr] THEN STRIP_TAC THEN
  EXISTS_TAC `g0:int16` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `tls_hrr_nocookie (tls_ev_msgs tr)` THEN
  ASM_REWRITE_TAC[tls_hrr_nocookie; tls_has_hrr; LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[EL; HD; TL] THEN
  (SUBGOAL_THEN `EL 1 [c:byte list; h] = h` SUBST1_TAC THENL
    [REWRITE_TAC[num_CONV `1`; EL; TL; HD]; ALL_TAC]) THEN
  ASM_REWRITE_TAC[tls_opt_all]);;

(* ------------------------------------------------------------------------- *)
(* The static tables of the image.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_HCC_TAB_SUITES = prove
 (`ALL (\(a,iana,auth,prf,minv).
          33 < minv
          ==> tls_suite_known (word(256 * (iana MOD 256) + iana DIV 256)) /\
              prf = tls_suite_prf (word(256 * (iana MOD 256) + iana DIV 256))
                    /\ auth = 2)
       s2n_static_suites_gcc13_O2`,
  REWRITE_TAC[s2n_static_suites_gcc13_O2; ALL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[tls_suite_known; tls_suite_prf] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[]);;

let S2N_HCC_TAB_CURVES = prove
 (`ALL (\(a,iana,nid). tls_group_nid (word iana) = nid /\ ~(nid = 0))
       s2n_static_curves_gcc13_O2`,
  REWRITE_TAC[s2n_static_curves_gcc13_O2; ALL; tls_group_nid] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[]);;

let S2N_HCC_TAB_BOUNDS = prove
 (`ALL (\(a,iana,auth,prf,minv).
          iana < 65536 /\ minv < 256 /\ auth < 2 EXP 32 /\ prf < 2 EXP 32)
       s2n_static_suites_gcc13_O2`,
  REWRITE_TAC[s2n_static_suites_gcc13_O2; ALL] THEN
  CONV_TAC NUM_REDUCE_CONV);;


let S2N_HCC_TAB_SCHEMES = prove
 (`ALL (\(a,iana,hash,sigalg,minv,maxv,nid).
          !cnid:int32.
            (a = data_s2n_ecdsa_sha256 ==> cnid = word 415) /\
            (a = data_s2n_ecdsa_sha384 ==> cnid = word 715) /\
            (a = data_s2n_ecdsa_sha512 ==> cnid = word 716)
            ==> ~(a = data_s2n_null_sig_scheme)
                ==> s2n_chb_in_table (word iana) (word sigalg) cnid
                      (word minv) (word maxv) (word hash))
       s2n_static_schemes_gcc13_O2`,
  REWRITE_TAC[s2n_static_schemes_gcc13_O2; ALL] THEN
  REWRITE_TAC[s2n_chb_in_table] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
  REWRITE_TAC[]);;

let S2N_HCC_TAB_SCHEME_BOUNDS = prove
 (`ALL (\(a,iana,hash,sigalg,minv,maxv,nid).
          0 < a /\ a + 56 <= libs2n_data + libs2n_data_size /\
          iana < 65536 /\ hash < 2 EXP 32 /\ sigalg < 2 EXP 32 /\
          minv < 256 /\ maxv < 256 /\ nid < 65536)
       s2n_static_schemes_gcc13_O2`,
  REWRITE_TAC[s2n_static_schemes_gcc13_O2; ALL] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCC_TAB_ADDR = prove
 (`ALL (\(a,iana,auth,prf,minv).
          libs2n_data <= a /\ a + 104 <= libs2n_data + libs2n_data_size)
       s2n_static_suites_gcc13_O2 /\
   ALL (\(a,iana,nid).
          libs2n_data <= a /\ a + 8 <= libs2n_data + libs2n_data_size)
       s2n_static_curves_gcc13_O2 /\
   ALL (\(a,lim).
          libs2n_data <= a /\ a + 24 <= libs2n_data + libs2n_data_size)
       s2n_static_ras_gcc13_O2 /\
   ALL (\(a,iana,hash,sigalg,minv,maxv,nid).
          libs2n_data <= a /\ a + 56 <= libs2n_data + libs2n_data_size)
       s2n_static_schemes_gcc13_O2`,
  REWRITE_TAC[s2n_static_suites_gcc13_O2; s2n_static_curves_gcc13_O2;
              s2n_static_ras_gcc13_O2; s2n_static_schemes_gcc13_O2; ALL] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCC_CONTAINED_DATA = prove
 (`!pc a n.
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\ 0 < n /\
     libs2n_data <= a /\ a + n <= libs2n_data + libs2n_data_size
     ==> contained (word(pc + a):int64,n)
                   (word(pc + libs2n_data):int64,libs2n_data_size)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    X_CHOOSE_THEN `d:num` SUBST_ALL_TAC
      (REWRITE_RULE[LE_EXISTS] (CONJUNCT1(CONJUNCT2(CONJUNCT2 th))))) THEN
  REWRITE_TAC[contained; contained_modulo; DIMINDEX_64; VAL_WORD] THEN
  SUBGOAL_THEN `(pc + (libs2n_data + d)) MOD 2 EXP 64 =
                  pc + (libs2n_data + d) /\
                (pc + libs2n_data) MOD 2 EXP 64 = pc + libs2n_data`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  EXISTS_TAC `d + i` THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(pc + (libs2n_data + d)) + i = (pc + libs2n_data) + (d + i)`
   (fun th -> REWRITE_TAC[th; CONG_REFL]) THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Bytes of the connection and of the objects of the image.                  *)
(* ------------------------------------------------------------------------- *)

(* SPLICE and bytes lemmas *)
let S2N_HCC_ELP_ADD = prove
 (`!X Y a p m. X < 2 EXP (8 * a) /\ a <= p
     ==> s2n_elp_bytes_gcc13_O2 (X + 2 EXP (8 * a) * Y) p m =
         s2n_elp_bytes_gcc13_O2 Y (p - a) m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X + 2 EXP (8 * a) * Y`; `p:num`; `m:num`; `a:num`]
    S2N_CHB_ELP_BYTES_DIV) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  ASM_SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
  ASM_SIMP_TAC[DIV_LT; ADD_CLAUSES]);;

let S2N_HCC_ELP_LOW = prove
 (`!X Y a p m. X < 2 EXP (8 * a) /\ p + m <= a
     ==> s2n_elp_bytes_gcc13_O2 (X + 2 EXP (8 * a) * Y) p m =
         s2n_elp_bytes_gcc13_O2 X p m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X + 2 EXP (8 * a) * Y`; `p:num`; `m:num`; `a:num`]
    S2N_CHB_ELP_BYTES_MOD) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(X + 2 EXP (8 * a) * Y) MOD 2 EXP (8 * a) = X` SUBST1_TAC THENL
   [MP_TAC(SPECL [`Y:num`; `2 EXP (8 * a)`; `X:num`] (CONJUNCT1 MOD_MULT_ADD))
     THEN
    SUBGOAL_THEN `X + 2 EXP (8 * a) * Y = Y * 2 EXP (8 * a) + X`
      (fun th -> REWRITE_TAC[th]) THENL [CONV_TAC NUM_RING; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REFL_TAC);;

let S2N_HCC_SORTED = new_recursive_definition list_RECURSION
 `(S2N_HCC_SORTED (k0:num) ([]:(num#num#num)list) <=> T) /\
  (S2N_HCC_SORTED k0 (CONS (w:num#num#num) rest) <=>
     k0 <= FST w /\ S2N_HCC_SORTED (FST w + FST(SND w)) rest)`;;

let S2N_HCC_SPLICE_OUT = prove
 (`!(ws:(num#num#num)list) c k0 n k l.
     S2N_HCC_SORTED k0 ws /\ k0 <= k /\ k + l <= n /\
     ALL (\w. k + l <= FST w \/ FST w + FST(SND w) <= k) ws
     ==> s2n_elp_bytes_gcc13_O2 (s2n_prch_splice_gcc13_O2 c k0 n ws) (k - k0) l
       =
         s2n_elp_bytes_gcc13_O2 c k l`,
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[s2n_prch_splice_gcc13_O2] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`c DIV 2 EXP (8 * k0)`; `k - k0`; `l:num`; `n - k0`]
      S2N_CHB_ELP_BYTES_MOD) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`c:num`; `k:num`; `l:num`; `k0:num`] S2N_CHB_ELP_BYTES_DIV)
      THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `c:num` THEN X_GEN_TAC `k0:num` THEN X_GEN_TAC `n:num` THEN
  X_GEN_TAC `k:num` THEN X_GEN_TAC `l:num` THEN
  SUBGOAL_THEN `?wk wl wv. (h:num#num#num) = (wk,wl,wv)` STRIP_ASSUME_TAC THENL
   [MESON_TAC[PAIR_SURJECTIVE]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  REWRITE_TAC[S2N_HCC_SORTED; ALL; s2n_prch_splice_gcc13_O2; FST; SND] THEN
  STRIP_TAC THENL
   [(* the field is before the write *)
    MP_TAC(SPECL [`(c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (wk - k0))`;
                  `wv MOD 2 EXP (8 * wl) + 2 EXP (8 * wl) *
                   s2n_prch_splice_gcc13_O2 c (wk + wl) n t`;
                  `wk - k0`; `k - k0`; `l:num`] S2N_HCC_ELP_LOW) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
       ASM_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`c DIV 2 EXP (8 * k0)`; `k - k0`; `l:num`; `wk - k0`]
      S2N_CHB_ELP_BYTES_MOD) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`c:num`; `k:num`; `l:num`; `k0:num`] S2N_CHB_ELP_BYTES_DIV)
      THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    (* the field is after the write *)
    MP_TAC(SPECL [`(c DIV 2 EXP (8 * k0)) MOD 2 EXP (8 * (wk - k0))`;
                  `wv MOD 2 EXP (8 * wl) + 2 EXP (8 * wl) *
                   s2n_prch_splice_gcc13_O2 c (wk + wl) n t`;
                  `wk - k0`; `k - k0`; `l:num`] S2N_HCC_ELP_ADD) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
       ASM_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(k - k0) - (wk - k0) = k - wk` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`wv MOD 2 EXP (8 * wl)`;
                  `s2n_prch_splice_gcc13_O2 c (wk + wl) n t`;
                  `wl:num`; `k - wk`; `l:num`] S2N_HCC_ELP_ADD) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
       ASM_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(k - wk) - wl = k - (wk + wl)` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`c:num`; `wk + wl`; `n:num`; `k:num`;
      `l:num`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* the fields of the first piece of the connection after PG *)
let S2N_HCC_PIECE_FIELD = prove
 (`!(conn:int64) c1 v1 v2 v3 (s:armstate) ccp k.
     read (memory :> bytes(word_add conn (word 4),900)) s =
       s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,v1; 660,16,v2; 748,8,v3] /\
     s2n_elp_bytes_gcc13_O2 ccp 4 900 = c1 /\
     604 <= k /\ k + 8 <= 660
     ==> read (memory :> bytes64 (word_add conn (word (4 + k)))) s =
         word (s2n_elp_bytes_gcc13_O2 ccp (4 + k) 8)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`word_add conn (word 4):int64`; `900`;
     `s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,v1; 660,16,v2; 748,8,v3]`;
     `k:num`; `s:armstate`] S2N_CHB_READ_BYTES64) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `word (s2n_elp_bytes_gcc13_O2 ccp (4 + k) 8):int64 =
                word (s2n_elp_bytes_gcc13_O2 c1 k 8)` SUBST1_TAC THENL
   [AP_TERM_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      try rhs(concl th) = `c1:num` with Failure _ -> false)) THEN
    SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 ccp 4 900 =
                  (ccp DIV 2 EXP (8 * 4)) MOD 2 EXP (8 * 900)`
      SUBST1_TAC THENL [REWRITE_TAC[s2n_elp_bytes_gcc13_O2]; ALL_TAC] THEN
    MP_TAC(SPECL [`ccp DIV 2 EXP (8 * 4)`; `k:num`; `8`; `900`]
       S2N_CHB_ELP_BYTES_MOD) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`ccp:num`; `4 + k`; `8`; `4`] S2N_CHB_ELP_BYTES_DIV) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_SUB2] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL
    [`[596,8,v1; 660,16,v2; 748,8,v3]:(num#num#num)list`; `c1:num`; `0`;
     `900`; `k:num`; `8`] S2N_HCC_SPLICE_OUT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[S2N_HCC_SORTED; ALL; FST; SND] THEN
    REPEAT CONJ_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUB_0] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV
    (REWRITE_RULE[s2n_elp_bytes_gcc13_O2] th))) THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_HCC_CURVE_STORED = prove
 (`!(conn:int64) c1 v1 v2 v3 (s:armstate).
     read (memory :> bytes(word_add conn (word 4),900)) s =
       s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,v1; 660,16,v2; 748,8,v3]
     ==> read (memory :> bytes64(word_add conn (word 600))) s = word v1`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP (SPECL
    [`word_add conn (word 4):int64`; `900`;
     `s2n_prch_splice_gcc13_O2 c1 0 900 [596,8,v1; 660,16,v2; 748,8,v3]`;
     `596`; `s:armstate`] S2N_CHB_READ_BYTES64)
    (CONJ th (ARITH_RULE `596 + 8 <= 900`)))) THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `4 + 596 = 600`] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[S2N_CHB_SPLICE_FIELD; ARITH_RULE `8 * 8 = 64`] THEN
  REWRITE_TAC[S2N_CHB_WORD64_ADD_HIGH]);;

let S2N_HCC_POL_ARR_LENGTH = prove
 (`!n (arr:int64) (s:armstate). LENGTH (s2n_pol_arr arr n s) = n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[s2n_pol_arr; LENGTH]);;

let S2N_HCC_POL_ARR_EL = prove
 (`!n (arr:int64) (s:armstate) k. k < n
     ==> EL k (s2n_pol_arr arr n s) =
         read (memory :> bytes64 (word_add arr (word (8 * k)))) s`,
  INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  X_GEN_TAC `arr:int64` THEN X_GEN_TAC `s:armstate` THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[s2n_pol_arr; EL; HD; MULT_CLAUSES; WORD_ADD_0];
    DISCH_TAC THEN
    REWRITE_TAC[s2n_pol_arr; EL; TL] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`word_add arr (word 8):int64`; `s:armstate`;
                                  `k:num`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[WORD_ADD_ASSOC; WORD_ADD; MULT_SUC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ARITH_TAC]);;

let S2N_HCC_POL_ARR_MEM = prove
 (`!n (arr:int64) (s:armstate) k. k < n
     ==> MEM (read (memory :> bytes64 (word_add arr (word (8 * k)))) s)
             (s2n_pol_arr arr n s)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP S2N_HCC_POL_ARR_EL th)]) THEN
  MATCH_MP_TAC MEM_EL THEN REWRITE_TAC[S2N_HCC_POL_ARR_LENGTH] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCC_PRCH_RES = prove
 (`!pc wire cnt ncs av psk hm ex wcf em wm dc cs csv svv r b cr fs fc ciph
    boost v rafn cifn e p.
     s2n_prch_res_gcc13_O2 pc wire cnt ncs av psk hm ex wcf em wm dc cs csv
       svv r b cr fs fc ciph boost v rafn cifn e = (0,p)
     ==> ?k. k < val ncs /\ p = s2n_sca_eff_gcc13_O2 av cs csv k /\
             s2n_sca_listed_gcc13_O2 e (val cnt)
               (s2n_sca_iana_gcc13_O2 (csv k)) /\
             (33 < val av <=> 33 < s2n_sca_field_gcc13_O2 (csv k) 100 1) /\
             bit 0 (word(s2n_sca_field_gcc13_O2
                           (s2n_sca_effv_gcc13_O2 av csv svv k) 0 1):byte)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_prch_res_gcc13_O2] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`s2n_sca_g_gcc13_O2 e (val(cnt:int16)) av psk hm pc ex wcf em
                  wm dc cs csv svv r b cr fs fc ciph`;
                `~s2n_sca_boost_gcc13_O2 pc wire boost v rafn cifn`;
                `val(ncs:int16)`; `0`; `word 0:int64`; `word 0:int64`;
                `p:int64`; `0`; `val(ncs:int16)`] S2N_CHB_LOOP_RESULT) THEN
  ASM_REWRITE_TAC[LE_REFL; ADD_CLAUSES] THEN
  STRIP_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_CHB_CAND o
    REWRITE_RULE[s2n_sca_g_gcc13_O2] o
    check (fun th -> is_comb(concl th) && is_comb(rator(concl th)) &&
      (try fst(dest_const(rator(rator(concl th)))) = "<="
       with _ -> false))) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[s2n_sca_g_gcc13_O2] o
    check (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
      (try fst(dest_const(rator(lhs(concl th)))) = "FST"
       with _ -> false))) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* bytes of a suite from its 104 bytes *)
let S2N_HCC_FIELD_BYTES8 = prove
 (`!(a:int64) d k (s:armstate).
     read (memory :> bytes(a,104)) s = d /\ k + 1 <= 104
     ==> read (memory :> bytes8 (word_add a (word k))) s =
         word (s2n_sca_field_gcc13_O2 d k 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `104`; `d:num`; `k:num`; `s:armstate`]
    S2N_CHB_READ_BYTES8) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_sca_field_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MULT_CLAUSES; EXP_1; ARITH_RULE `8 * 1 = 8`] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_HCC_FIELD_BYTES16 = prove
 (`!(a:int64) d k (s:armstate).
     read (memory :> bytes(a,104)) s = d /\ k + 2 <= 104
     ==> read (memory :> bytes16 (word_add a (word k))) s =
         word (s2n_sca_field_gcc13_O2 d k 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `104`; `d:num`; `k:num`; `s:armstate`]
    S2N_CHB_READ_BYTES16) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_sca_field_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_HCC_FIELD_BYTES32 = prove
 (`!(a:int64) d k (s:armstate).
     read (memory :> bytes(a,104)) s = d /\ k + 4 <= 104
     ==> read (memory :> bytes32 (word_add a (word k))) s =
         word (s2n_sca_field_gcc13_O2 d k 4)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `104`; `d:num`; `k:num`; `s:armstate`]
    S2N_CHB_READ_BYTES32) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_sca_field_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_HCC_MOD_SPLIT = prove
 (`!x. x MOD 256 = (x MOD 65536) MOD 256 /\
       (x DIV 256) MOD 256 = (x MOD 65536) DIV 256`,
  GEN_TAC THEN
  MP_TAC(SPECL [`x:num`; `65536`] DIVISION) THEN ANTS_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = x DIV 65536` THEN ABBREV_TAC `r = x MOD 65536` THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`r:num`; `256`] DIVISION) THEN ANTS_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `h = r DIV 256` THEN ABBREV_TAC `l = r MOD 256` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `h < 256` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x DIV 256 = q * 256 + h /\ x MOD 256 = l`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(q * 256 + h) DIV 256 = q /\ (q * 256 + h) MOD 256 = h`
    STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCC_IANA_FIELD = prove
 (`!(csv:num) iana. s2n_sca_field_gcc13_O2 csv 24 2 = iana
     ==> s2n_sca_iana_gcc13_O2 csv =
         word(256 * (iana MOD 256) + iana DIV 256)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_sca_iana_gcc13_O2; s2n_sca_field_gcc13_O2] THEN
  AP_TERM_TAC THEN
  MP_TAC(SPEC `csv DIV 2 EXP (8 * 24)` S2N_HCC_MOD_SPLIT) THEN
  SUBGOAL_THEN `csv DIV 2 EXP (8 * 25) = (csv DIV 2 EXP (8 * 24)) DIV 256`
    SUBST1_TAC THENL
   [REWRITE_TAC[DIV_DIV] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HCC_WORD_INJ8 = prove
 (`!a b. a < 2 EXP 8 /\ b < 2 EXP 8 /\ (word a:byte) = word b ==> a = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(AP_TERM `val:byte->num` (ASSUME `(word a:byte) = word b`)) THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_8; MOD_LT]);;

let S2N_HCC_WORD_INJ16 = prove
 (`!a b. a < 2 EXP 16 /\ b < 2 EXP 16 /\ (word a:int16) = word b ==> a = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(AP_TERM `val:int16->num` (ASSUME `(word a:int16) = word b`)) THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_16; MOD_LT]);;

let S2N_HCC_WORD_INJ32 = prove
 (`!a b. a < 2 EXP 32 /\ b < 2 EXP 32 /\ (word a:int32) = word b ==> a = b`,
  REPEAT STRIP_TAC THEN
  MP_TAC(AP_TERM `val:int32->num` (ASSUME `(word a:int32) = word b`)) THEN
  ASM_SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]);;


let S2N_HCC_FIELD_LT = prove
 (`!csv off sz. s2n_sca_field_gcc13_O2 csv off sz < 2 EXP (8 * sz)`,
  REWRITE_TAC[s2n_sca_field_gcc13_O2; MOD_LT_EQ; EXP_EQ_0; ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The suite (S2N_HCC_SUITE).                                                *)
(* ------------------------------------------------------------------------- *)

(* the conjunct of s2n_lib_init that says that an available suite has a      *)
(* record algorithm: the ALL over a lambda whose body is an implication      *)
let s2n_hcc_all_imp c =
  try (let (f,_) = dest_comb c in
       let (a,lam) = dest_comb f in
       fst(dest_const a) = "ALL" && is_imp(snd(dest_abs lam)))
  with _ -> false;;

let S2N_HCC_SUITE_STATIC = prove
 (`!pc imp hs12 sm12 (conn:int64) (s:armstate) (q:int64).
     s2n_pol_closed pc conn s /\ s2n_srv_env pc imp hs12 sm12 s /\
     MEM q (s2n_pol_suite_list conn s)
     ==> ?a iana auth prf minv.
           MEM (a,iana,auth,prf,minv) s2n_static_suites_gcc13_O2 /\
           q = word(pc + a) /\
           read (memory :> bytes16 (word_add q (word 24))) s = word iana /\
           read (memory :> bytes32 (word_add q (word 40))) s = word auth /\
           read (memory :> bytes32 (word_add q (word 96))) s = word prf /\
           read (memory :> bytes8 (word_add q (word 100))) s = word minv /\
           (bit 0 (read (memory :> bytes8 q) s)
            ==> ~(read (memory :> bytes64 (word_add q (word 48))) s =
                  word 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[s2n_pol_closed] o
    check (fun th -> can (find_term (fun t ->
      try fst(dest_const t) = "s2n_pol_closed" with _ -> false)) (concl th)))
        THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `q:int64`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM; FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `d:num`
      (X_CHOOSE_THEN `e:num` STRIP_ASSUME_TAC))))) THEN
  MAP_EVERY EXISTS_TAC [`a:num`; `b:num`; `c:num`; `d:num`; `e:num`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `s2n_srv_env pc imp hs12 sm12 s` THEN
  REWRITE_TAC[s2n_srv_env] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["R"; "H1"; "H2"; "H3"; "H4"; "H5"; "ST"; "CH"; "TABI"; "INIT"]
         (CONJUNCTS th))) THEN
  USE_THEN "TABI" (MP_TAC o CONJUNCT1 o REWRITE_RULE[s2n_lib_static_tab]) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(a:num,b:num,c:num,d:num,e:num)`) THEN
  USE_THEN "INIT" (MP_TAC o find (fun th -> s2n_hcc_all_imp (concl th)) o
    CONJUNCTS o REWRITE_RULE[s2n_lib_init]) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(a:num,b:num,c:num,d:num,e:num)`) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_REWRITE_TAC[FST; ADD_0] THEN
  REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC] THEN
  CONV_TAC TAUT);;

let S2N_HCC_SUITE_ROW = prove
 (`!pc imp hs12 sm12 (conn:int64) (s:armstate) (q:int64) csv.
     s2n_pol_closed pc conn s /\ s2n_srv_env pc imp hs12 sm12 s /\
     MEM q (s2n_pol_suite_list conn s) /\
     read (memory :> bytes(q,104)) s = csv
     ==> (33 < s2n_sca_field_gcc13_O2 csv 100 1
          ==> tls_suite_known (s2n_sca_iana_gcc13_O2 csv) /\
              read (memory :> bytes32 (word_add q (word 96))) s =
              word(tls_suite_prf (s2n_sca_iana_gcc13_O2 csv)) /\
              s2n_sca_field_gcc13_O2 csv 40 4 = 2) /\
         (bit 0 (word(s2n_sca_field_gcc13_O2 csv 0 1):byte)
          ==> ~(read (memory :> bytes64 (word_add q (word 48))) s =
                word 0)) /\
         s2n_rd_be16 (word_add q (word 24)) s = s2n_sca_iana_gcc13_O2 csv`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                `conn:int64`; `s:armstate`; `q:int64`] S2N_HCC_SUITE_STATIC)
                  THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `iana:num`
    (X_CHOOSE_THEN `auth:num` (X_CHOOSE_THEN `prf:num`
      (X_CHOOSE_THEN `minv:num` STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(fun th -> if lhs(concl th) = `q:int64` then ALL_TAC
                          else failwith "no") THEN
  (* the bounds and the TLS 1.3 rows of the row *)
  MP_TAC S2N_HCC_TAB_BOUNDS THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(a:num,iana:num,auth:num,prf:num,minv:num)`) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  STRIP_TAC THEN
  MP_TAC S2N_HCC_TAB_SUITES THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(a:num,iana:num,auth:num,prf:num,minv:num)`) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(LABEL_TAC "T1") THEN
  (* the fields of csv *)
  MP_TAC(SPECL [`q:int64`; `csv:num`; `100`; `s:armstate`]
    S2N_HCC_FIELD_BYTES8) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "F100") THEN
  MP_TAC(SPECL [`q:int64`; `csv:num`; `24`; `s:armstate`]
    S2N_HCC_FIELD_BYTES16) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "F24") THEN
  MP_TAC(SPECL [`q:int64`; `csv:num`; `40`; `s:armstate`]
    S2N_HCC_FIELD_BYTES32) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "F40") THEN
  MP_TAC(SPECL [`q:int64`; `csv:num`; `0`; `s:armstate`]
    S2N_HCC_FIELD_BYTES8) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN(LABEL_TAC "F0") THEN
  MP_TAC(SPECL [`q:int64`; `104`; `csv:num`; `24`; `s:armstate`]
    S2N_CHB_RD_BE16) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "RD") THEN
  (* the equalities of the numbers *)
  SUBGOAL_THEN `s2n_sca_field_gcc13_O2 csv 100 1 = minv` (LABEL_TAC "E100")
  THENL
   [MATCH_MP_TAC S2N_HCC_WORD_INJ8 THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`csv:num`; `100`; `1`] S2N_HCC_FIELD_LT) THEN
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN ACCEPT_TAC;
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_sca_field_gcc13_O2 csv 24 2 = iana` (LABEL_TAC "E24")
  THENL
   [MATCH_MP_TAC S2N_HCC_WORD_INJ16 THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`csv:num`; `24`; `2`] S2N_HCC_FIELD_LT) THEN
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN ACCEPT_TAC;
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_sca_field_gcc13_O2 csv 40 4 = auth` (LABEL_TAC "E40")
  THENL
   [MATCH_MP_TAC S2N_HCC_WORD_INJ32 THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`csv:num`; `40`; `4`] S2N_HCC_FIELD_LT) THEN
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN ACCEPT_TAC;
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`csv:num`; `iana:num`] S2N_HCC_IANA_FIELD) THEN
  USE_THEN "E24" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(LABEL_TAC "IA") THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `33 < minv` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    USE_THEN "T1" (fun t1 -> MP_TAC(MP t1 (ASSUME `33 < minv`))) THEN
    STRIP_TAC THEN
    USE_THEN "IA" (fun ia -> REWRITE_TAC[ia]) THEN
    USE_THEN "E40" (fun e -> REWRITE_TAC[e]) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "F0" (fun th -> ASSUME_TAC th) THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_imp(concl th)) = `bit 0 (read (memory :> bytes8 q) s)`
      with _ -> false)) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN ACCEPT_TAC];
    USE_THEN "RD" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[s2n_sca_iana_gcc13_O2] THEN CONV_TAC NUM_REDUCE_CONV]);;

let S2N_HCC_POLICY_OF = prove
 (`!(conn:int64) (s:armstate) config override cpolicy pol.
     read (memory :> bytes64 (word_add conn (word 8))) s = config /\
     read (memory :> bytes64 (word_add conn (word 16))) s = override /\
     read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
     pol = (if override = word 0 then cpolicy else override)
     ==> s2n_policy_of conn s = pol`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_policy_of; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCC_POL_SUITE_LIST = prove
 (`!(conn:int64) (s:armstate) config override cpolicy pol cp ncs suites.
     read (memory :> bytes64 (word_add conn (word 8))) s = config /\
     read (memory :> bytes64 (word_add conn (word 16))) s = override /\
     read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
     pol = (if override = word 0 then cpolicy else override) /\
     read (memory :> bytes64 (word_add pol (word 8))) s = cp /\
     read (memory :> bytes16 cp) s = ncs /\
     read (memory :> bytes64 (word_add cp (word 8))) s = suites
     ==> s2n_pol_suite_list conn s = s2n_pol_arr suites (val ncs) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `config:int64`; `override:int64`;
                `cpolicy:int64`; `pol:int64`] S2N_HCC_POLICY_OF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `pol:int64`
                          then ALL_TAC else failwith "no") THEN
  REWRITE_TAC[s2n_pol_suite_list; s2n_pol_cp; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCC_CFG_FACTS = prove
 (`!pkv ka kl (conn:int64) cfg (s:armstate) config override cpolicy pol cp ep
   sp.
     s2n_cfg_rel pkv ka kl conn cfg s /\
     read (memory :> bytes64 (word_add conn (word 8))) s = config /\
     read (memory :> bytes64 (word_add conn (word 16))) s = override /\
     read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
     pol = (if override = word 0 then cpolicy else override) /\
     read (memory :> bytes64 (word_add pol (word 8))) s = cp /\
     read (memory :> bytes64 (word_add pol (word 40))) s = ep /\
     read (memory :> bytes64 (word_add pol (word 24))) s = sp
     ==> ~(config = word 0) /\ ~(pol = word 0) /\ ~(cp = word 0) /\
         ~(ep = word 0) /\ ~(sp = word 0) /\
         val (read (memory :> bytes16 cp) s) = LENGTH (tls_cfg_suites cfg) /\
         s2n_suites_rel (read (memory :> bytes64 (word_add cp (word 8))) s)
                        (tls_cfg_suites cfg) s /\
         val (read (memory :> bytes8 ep) s) = LENGTH (tls_cfg_groups cfg) /\
         s2n_codes_rel (read (memory :> bytes64 (word_add ep (word 8))) s)
                       (tls_cfg_groups cfg) s /\
         s2n_certs_rel pkv ka kl
           (s2n_read_codes (read (memory :> bytes64 (word_add sp (word 8))) s)
                           (val (read (memory :> bytes8 sp) s)) s)
           (s2n_default_certs config s) (tls_cfg_certs cfg) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `pol:int64`
                          then SUBST_ALL_TAC th else failwith "no") THEN
  UNDISCH_TAC `s2n_cfg_rel pkv ka kl conn cfg s` THEN
  REWRITE_TAC[s2n_cfg_rel; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HCC_SUITE = prove
 (S2N_HCC_SUITE_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "SUITES" o check (fun th ->
    is_forall(concl th) &&
    (try is_imp(snd(dest_forall(concl th))) with _ -> false) &&
    free_in `cs:num->int64` (concl th) && free_in `csv:num->num` (concl th) &&
    free_in `suites:int64` (concl th))) THEN
  (* the configuration *)
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `conn:int64`; `cfg:tls_cfg`; `s:armstate`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `pol:int64`; `cp:int64`;
    `read (memory :> bytes64 (word_add pol (word 40))) s`;
    `read (memory :> bytes64 (word_add pol (word 24))) s`] S2N_HCC_CFG_FACTS)
      THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (tls_cfg_suites cfg) = val (ncs:int16)` (LABEL_TAC
    "LEN")
  THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `read (memory :> bytes16 cp) s =
     (ncs:int16)`)] THEN
    ACCEPT_TAC(SYM(ASSUME `val (read (memory :> bytes16 cp) s) =
                           LENGTH (tls_cfg_suites cfg)`)); ALL_TAC] THEN
  SUBGOAL_THEN `s2n_suites_rel suites (tls_cfg_suites cfg) (s:armstate)`
    (LABEL_TAC "REL") THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `read (memory :> bytes64 (word_add cp (word
     8))) s = suites`)] THEN
    ACCEPT_TAC(ASSUME `s2n_suites_rel (read (memory :> bytes64
                     (word_add cp (word 8))) s) (tls_cfg_suites cfg) s`);
                       ALL_TAC] THEN
  (* the list of the policy *)
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `config:int64`; `override:int64`;
    `cpolicy:int64`; `pol:int64`; `cp:int64`; `ncs:int16`; `suites:int64`]
    S2N_HCC_POL_SUITE_LIST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "LIST") THEN
  SUBGOAL_THEN `!i. i < val (ncs:int16)
                    ==> MEM ((cs:num->int64) i) (s2n_pol_suite_list conn s)`
    (LABEL_TAC "MEMS") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "LIST" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(SPECL [`val (ncs:int16)`; `suites:int64`; `s:armstate`; `i:num`]
      S2N_HCC_POL_ARR_MEM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "SUITES" (fun th ->
      REWRITE_TAC[CONJUNCT1(MP (SPEC `i:num` th) (ASSUME `i < val
        (ncs:int16)`))]);
    ALL_TAC] THEN
  (* the table of the suites *)
  SUBGOAL_THEN `s2n_chb_suite_table csv (val (ncs:int16))` (LABEL_TAC "TAB")
  THENL
   [REWRITE_TAC[s2n_chb_suite_table] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
      `conn:int64`; `s:armstate`; `(cs:num->int64) i`; `(csv:num->num) i`]
      S2N_HCC_SUITE_ROW) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "MEMS" (fun th ->
          ACCEPT_TAC(MP (SPEC `i:num` th) (ASSUME `i < val (ncs:int16)`)));
        USE_THEN "SUITES" (fun th ->
          ACCEPT_TAC(CONJUNCT2(MP (SPEC `i:num` th)
            (ASSUME `i < val (ncs:int16)`))))];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN
      MP_TAC(MP th (ASSUME `33 < s2n_sca_field_gcc13_O2 ((csv:num->num) i) 100
        1`))) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  (* the legality *)
  MP_TAC(SPECL [`pc:num`; `wire:int64`; `ccnt:int16`; `ncs:int16`; `av:byte`;
    `psk:int64`; `hm:int32`; `ex:byte`; `wcf:byte`; `em:num->int64`;
    `wm:num->int64`; `dc:num->int64`; `cs:num->int64`; `csv:num->num`;
    `svv:num->num`; `r:num->int32`; `b:num->byte`; `cr:num->int32`;
    `fs:num->int64`; `fc:num->int64`; `ciph:num->int64`; `boost:byte`;
    `v:int16`; `rafn:num->int64`; `cifn:num->int64`; `e:num->int16`;
    `cfg:tls_cfg`; `ch:tls_client_hello`; `suites:int64`; `s:armstate`;
    `conn:int64`; `sec:int64`; `p:int64`] S2N_CHB_SUITE_CHOICE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(USE_THEN "LEN" ACCEPT_TAC) THEN
    TRY(USE_THEN "REL" ACCEPT_TAC) THEN
    TRY(USE_THEN "TAB" ACCEPT_TAC) THEN
    TRY(USE_THEN "SUITES" ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC;
    DISCH_TAC] THEN
  (* the suite chosen *)
  MP_TAC(SPECL [`pc:num`; `wire:int64`; `ccnt:int16`; `ncs:int16`; `av:byte`;
    `psk:int64`; `hm:int32`; `ex:byte`; `wcf:byte`; `em:num->int64`;
    `wm:num->int64`; `dc:num->int64`; `cs:num->int64`; `csv:num->num`;
    `svv:num->num`; `r:num->int32`; `b:num->byte`; `cr:num->int32`;
    `fs:num->int64`; `fc:num->int64`; `ciph:num->int64`; `boost:byte`;
    `v:int16`; `rafn:num->int64`; `cifn:num->int64`; `e:num->int16`;
    `p:int64`] S2N_HCC_PRCH_RES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(av:byte = word 30)` ASSUME_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try rhs(concl th) = `34` with _ -> false)) THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:int64) = (cs:num->int64) k` (LABEL_TAC "PK") THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try lhs(concl th) = `p:int64` && rand(rand(concl th)) = `k:num`
      with _ -> false)) THEN
    ASM_REWRITE_TAC[s2n_sca_eff_gcc13_O2]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if concl th = `p = s2n_sca_eff_gcc13_O2 av cs csv k`
                          then ALL_TAC else failwith "no") THEN
  SUBGOAL_THEN `s2n_sca_effv_gcc13_O2 av csv svv k = (csv:num->num) k`
    (LABEL_TAC "EFFV") THENL
   [ASM_REWRITE_TAC[s2n_sca_effv_gcc13_O2]; ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
      `conn:int64`; `s:armstate`; `p:int64`; `(csv:num->num) k`]
      S2N_HCC_SUITE_ROW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "PK" (fun pk -> REWRITE_TAC[pk]) THEN
      USE_THEN "MEMS" (fun th ->
        ACCEPT_TAC(MP (SPEC `k:num` th) (ASSUME `k < val (ncs:int16)`)));
      USE_THEN "PK" (fun pk -> REWRITE_TAC[pk]) THEN
      USE_THEN "SUITES" (fun th ->
        ACCEPT_TAC(CONJUNCT2(MP (SPEC `k:num` th)
          (ASSUME `k < val (ncs:int16)`))))];
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `s2n_conn_suite conn s = s2n_sca_iana_gcc13_O2 ((csv:num->num)
    k)`
    ASSUME_TAC THENL
   [REWRITE_TAC[s2n_conn_suite; WORD_ADD_0] THEN
    FIRST_ASSUM(fun th -> if concl th =
      `read (memory :> bytes64 (word_add conn (word 176))) s = sec`
      then REWRITE_TAC[th] else failwith "no") THEN
    FIRST_ASSUM(fun th -> if concl th = `read (memory :> bytes64 sec) s = p`
      then REWRITE_TAC[th] else failwith "no") THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "PK" (fun pk -> REWRITE_TAC[pk]) THEN
    USE_THEN "MEMS" (fun th ->
        ACCEPT_TAC(MP (SPEC `k:num` th) (ASSUME `k < val (ncs:int16)`)));
    FIRST_ASSUM(fun th -> if concl th = `s2n_conn_suite conn s =
                s2n_sca_iana_gcc13_O2 ((csv:num->num) k)`
                then REWRITE_TAC[th] else failwith "no") THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_imp(concl th)) =
          `33 < s2n_sca_field_gcc13_O2 ((csv:num->num) k) 100 1`
      with _ -> false)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(ACCEPT_TAC o CONJUNCT1 o CONJUNCT2);
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try fst(dest_imp(concl th)) =
          `bit 0 (word(s2n_sca_field_gcc13_O2 ((csv:num->num) k) 0 1):byte)`
      with _ -> false)) THEN
    ANTS_TAC THENL
     [FIRST_ASSUM(fun th -> if concl th =
        `bit 0 (word(s2n_sca_field_gcc13_O2
                      (s2n_sca_effv_gcc13_O2 av csv svv k) 0 1):byte)`
        then MP_TAC th else failwith "no") THEN
      USE_THEN "EFFV" (fun e -> REWRITE_TAC[e]);
      DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The group (S2N_HCC_GROUP).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_HCC_POL_CURVE_LIST = prove
 (`!(conn:int64) (s:armstate) config override cpolicy pol eccp ecnt
    (ecurves:int64).
     read (memory :> bytes64 (word_add conn (word 8))) s = config /\
     read (memory :> bytes64 (word_add conn (word 16))) s = override /\
     read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
     pol = (if override = word 0 then cpolicy else override) /\
     read (memory :> bytes64 (word_add pol (word 40))) s = eccp /\
     ~(eccp = word 0) /\
     read (memory :> bytes8 eccp) s = ecnt /\
     read (memory :> bytes64 (word_add eccp (word 8))) s = ecurves
     ==> s2n_pol_curve_list conn s = s2n_pol_arr ecurves (val ecnt) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `config:int64`; `override:int64`;
                `cpolicy:int64`; `pol:int64`] S2N_HCC_POLICY_OF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `pol:int64`
                          then ALL_TAC else failwith "no") THEN
  REWRITE_TAC[s2n_pol_curve_list; s2n_pol_ep; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCC_CURVE_TABLE = prove
 (`!pc imp hs12 sm12 (conn:int64) (s:armstate) (q:int64).
     s2n_pol_closed pc conn s /\ s2n_srv_env pc imp hs12 sm12 s /\
     MEM q (s2n_pol_curve_list conn s)
     ==> ~(tls_group_nid (read (memory :> bytes16 q) s) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o REWRITE_RULE[s2n_pol_closed] o
    check (fun th -> can (find_term (fun t ->
      try fst(dest_const t) = "s2n_pol_closed" with _ -> false)) (concl th)))
        THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `q:int64`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM; FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC))) THEN
  UNDISCH_TAC `s2n_srv_env pc imp hs12 sm12 s` THEN
  REWRITE_TAC[s2n_srv_env] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[s2n_lib_static_tab] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(a:num,b:num,c:num)`) THEN
  MP_TAC S2N_HCC_TAB_CURVES THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(a:num,b:num,c:num)`) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_0] THEN
  STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HCC_GROUP_AUX_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
   (cfg:tls_cfg) (ch:tls_client_hello) (body:byte list) (gs:int16 list)
   (ecnt:byte) (ecv:num->int64) (eids:num->int16) (oldc:num->int64)
   (csz:num->byte) (zs:(int16#byte list#bool)list) (cc:int64) (chosen:int64)
   (conn:int64) (config:int64) (override:int64) (cpolicy:int64) (pol:int64)
   (eccp:int64) (ecurves:int64) (ccp:num) (c1:num) (v2:num)
   (v3:num) (s:armstate).
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    tls_ch_groups ch = SOME gs /\
    s2n_pol_closed pc conn s /\
    s2n_srv_env pc imp hs12 sm12 s /\
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s = override /\
    read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 40))) s = eccp /\
    ~(eccp = word 0) /\
    read (memory :> bytes8 eccp) s = ecnt /\
    read (memory :> bytes64 (word_add eccp (word 8))) s = ecurves /\
    (!i. i < val ecnt
         ==> read (memory :> bytes64 (word_add ecurves (word (8 * i)))) s =
             ecv i /\
             read (memory :> bytes16 (ecv i)) s = eids i) /\
    (!j. oldc j = word 0 \/
         (j < val ecnt /\ oldc j = ecv j /\ MEM (eids j) gs)) /\
    word (s2n_elp_bytes_gcc13_O2 ccp 648 8) = cc /\
    s2n_elp_bytes_gcc13_O2 ccp 4 900 = c1 /\
    (!j. j < 4
         ==> word (s2n_elp_bytes_gcc13_O2 ccp (616 + 8 * j) 8) =
             s2n_sg_curve_slot_gcc13_O2 (val ecnt) ecv eids gs oldc j) /\
    cc = s2n_key_share_curve_gcc13_O2 (val ecnt) ecv eids csz
          (s2n_sg_curve_slot_gcc13_O2 (val ecnt) ecv eids gs oldc)
          (word 0) zs /\
    ~(chosen = word 0) /\
    s2n_chb_good_curve cfg ch (val ecnt) ecv eids chosen /\
    read (memory :> bytes(word_add conn (word 4),900)) s =
    s2n_prch_splice_gcc13_O2 c1 0 900
      [596,8,val chosen; 660,16,v2; 748,8,v3]
    ==> tls_group_legal cfg ch
          (read (memory :> bytes16
            (read (memory :> bytes64 (word_add conn (word 600))) s)) s) /\
        ~(read (memory :> bytes64 (word_add conn (word 600))) s = word 0) /\
        ALL (\off. let p = read (memory :> bytes64
                             (word_add conn (word off))) s in
                   p = word 0 \/ MEM p (s2n_pol_curve_list conn s))
            [s2n_connection__kex_params__server_ecc_evp_params;
             s2n_connection__kex_params__client_ecc_evp_params] /\
        (let msc = s2n_connection__kex_params__mutually_supported_curves in
         ALL (\j. let p = read (memory :> bytes64
                            (word_add conn (word(msc + 8 * j)))) s in
                  p = word 0 \/
                  (j < LENGTH (s2n_pol_curve_list conn s) /\
                   p = EL j (s2n_pol_curve_list conn s) /\
                   tls_opt_all
                    (\ch. tls_opt_all
                          (\gs. MEM (read (memory :> bytes16 p) s) gs)
                          (tls_ch_groups ch))
                    (tls_msg_ch (tls_handshake (word 1:byte,body)))))
             [0;1;2;3])`;;

let S2N_HCC_GROUP_AUX = prove
 (S2N_HCC_GROUP_AUX_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(LABEL_TAC "ECURVES" o check (fun th ->
    is_forall(concl th) && free_in `ecurves:int64` (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "OLDC" o check (fun th ->
    is_forall(concl th) && free_in `oldc:num->int64` (concl th) &&
    free_in `gs:int16 list` (concl th) &&
    not(free_in `ccp:num` (concl th)))) THEN
  FIRST_X_ASSUM(LABEL_TAC "SLOTS" o check (fun th ->
    is_forall(concl th) && free_in `ccp:num` (concl th) &&
    free_in `oldc:num->int64` (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "GL" o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "s2n_chb_good_curve"
    with _ -> false)) THEN
  (* the list of the curves of the policy *)
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `config:int64`; `override:int64`;
    `cpolicy:int64`; `pol:int64`; `eccp:int64`; `ecnt:byte`; `ecurves:int64`]
    S2N_HCC_POL_CURVE_LIST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "CLIST") THEN
  SUBGOAL_THEN `!j. j < val (ecnt:byte)
                    ==> MEM ((ecv:num->int64) j) (s2n_pol_curve_list conn s)`
    (LABEL_TAC "MEMC") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "CLIST" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(SPECL [`val (ecnt:byte)`; `ecurves:int64`; `s:armstate`; `j:num`]
      S2N_HCC_POL_ARR_MEM) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "ECURVES" (fun th ->
      REWRITE_TAC[CONJUNCT1(MP (SPEC `j:num` th) (ASSUME `j < val
        (ecnt:byte)`))]);
    ALL_TAC] THEN
  (* the pointer and its code *)
  SUBGOAL_THEN `read (memory :> bytes64 (word_add conn (word 600))) s = chosen`
    (LABEL_TAC "C600") THENL
   [MP_TAC(SPECL [`conn:int64`; `c1:num`; `val (chosen:int64)`;
      `v2:num`; `v3:num`; `s:armstate`] S2N_HCC_CURVE_STORED) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[WORD_VAL] THEN DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `tls_group_legal cfg ch (read (memory :> bytes16 chosen) s)`
    (LABEL_TAC "LEGAL") THENL
   [MP_TAC(SPECL [`cfg:tls_cfg`; `ch:tls_client_hello`; `val (ecnt:byte)`;
      `ecv:num->int64`; `eids:num->int16`; `chosen:int64`; `s:armstate`]
      S2N_CHB_GROUP_CODE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [USE_THEN "GL" ACCEPT_TAC;
        X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        USE_THEN "ECURVES" (fun th ->
          ACCEPT_TAC(CONJUNCT2(MP (SPEC `j:num` th)
            (ASSUME `j < val (ecnt:byte)`))))];
      DISCH_THEN ACCEPT_TAC]; ALL_TAC] THEN
  (* the memberships of the chosen curve and the client's curve *)
  SUBGOAL_THEN `MEM chosen (s2n_pol_curve_list conn s)` (LABEL_TAC "MEM600")
  THENL
   [USE_THEN "GL" (fun th -> MP_TAC th) THEN
    REWRITE_TAC[s2n_chb_good_curve] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) =
      `chosen:int64`
                            then SUBST1_TAC th else failwith "no") THEN
    USE_THEN "MEMC" (fun th ->
      ACCEPT_TAC(MP (SPEC `j:num` th) (ASSUME `j < val (ecnt:byte)`)));
    ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word_add conn (word 648))) s = cc`
    (LABEL_TAC "C648") THENL
   [MP_TAC(SPECL [`conn:int64`; `c1:num`; `val (chosen:int64)`; `v2:num`;
      `v3:num`; `s:armstate`; `ccp:num`; `644`] S2N_HCC_PIECE_FIELD)
        THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; ARITH_TAC; ARITH_TAC];
      ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th -> if concl th =
      `word (s2n_elp_bytes_gcc13_O2 ccp 648 8) = (cc:int64)`
      then ACCEPT_TAC th else failwith "no"); ALL_TAC] THEN
  (* the client's curve is NULL or a curve of the policy *)
  FIRST_X_ASSUM(LABEL_TAC "CCEQ" o check (fun th ->
    try is_eq(concl th) && lhs(concl th) = `cc:int64` with _ -> false)) THEN
  SUBGOAL_THEN `cc = word 0 \/ ?i. i < val (ecnt:byte) /\ cc = (ecv:num->int64)
    i`
    (LABEL_TAC "CCC") THENL
   [MP_TAC(SPECL [`val (ecnt:byte)`; `ecv:num->int64`; `eids:num->int16`;
        `csz:num->byte`;
        `s2n_sg_curve_slot_gcc13_O2 (val (ecnt:byte)) ecv eids gs oldc`;
        `\q:int64. ?i. i < val (ecnt:byte) /\ q = (ecv:num->int64) i`;
        `zs:(int16#byte list#bool)list`; `word 0:int64`]
       S2N_CHB_KS_CURVE_CLOSURE) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
        MP_TAC(SPECL [`val (ecnt:byte)`; `ecv:num->int64`; `eids:num->int16`;
          `gs:int16 list`; `oldc:num->int64`; `j:num`] S2N_CHB_SLOT_PROPS) THEN
        ANTS_TAC THENL [USE_THEN "OLDC" ACCEPT_TAC; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o C MP (ASSUME
          `~(s2n_sg_curve_slot_gcc13_O2 (val (ecnt:byte)) ecv eids gs oldc j =
             word 0)`)) THEN
        STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN BETA_TAC THEN EXISTS_TAC `j:num` THEN
        ASM_REWRITE_TAC[];
        DISJ1_TAC THEN REFL_TAC];
      ALL_TAC] THEN
    USE_THEN "CCEQ" (fun th -> REWRITE_TAC[GSYM th]) THEN BETA_TAC THEN
    DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  (* the slots of the mutually supported curves *)
  SUBGOAL_THEN
   `!j. j < 4
        ==> (let p = read (memory :> bytes64
                         (word_add conn (word(616 + 8 * j)))) s in
             p = word 0 \/
             (j < LENGTH (s2n_pol_curve_list conn s) /\
              p = EL j (s2n_pol_curve_list conn s) /\
              tls_opt_all
               (\ch. tls_opt_all
                     (\gs. MEM (read (memory :> bytes16 p) s) gs)
                     (tls_ch_groups ch))
               (tls_msg_ch (tls_handshake (word 1:byte,body)))))`
    (LABEL_TAC "FR") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    SUBGOAL_THEN `read (memory :> bytes64
                    (word_add conn (word (616 + 8 * j)))) s =
                  s2n_sg_curve_slot_gcc13_O2 (val (ecnt:byte)) ecv eids gs
                    oldc j` (LABEL_TAC "RS") THENL
     [MP_TAC(SPECL [`conn:int64`; `c1:num`; `val (chosen:int64)`; `v2:num`;
        `v3:num`; `s:armstate`; `ccp:num`; `612 + 8 * j`]
        S2N_HCC_PIECE_FIELD) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
          ASM_ARITH_TAC; ASM_ARITH_TAC];
        ALL_TAC] THEN
      REWRITE_TAC[ARITH_RULE `4 + (612 + 8 * j) = 616 + 8 * j`] THEN
      DISCH_THEN SUBST1_TAC THEN
      USE_THEN "SLOTS" (fun th -> ACCEPT_TAC(MP (SPEC `j:num` th)
        (ASSUME `j < 4`)));
      ALL_TAC] THEN
    ASM_CASES_TAC `s2n_sg_curve_slot_gcc13_O2 (val (ecnt:byte)) ecv eids gs
                     oldc j = word 0` THENL
     [USE_THEN "RS" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`val (ecnt:byte)`; `ecv:num->int64`; `eids:num->int16`;
      `gs:int16 list`; `oldc:num->int64`; `j:num`] S2N_CHB_SLOT_PROPS) THEN
    ANTS_TAC THENL [USE_THEN "OLDC" ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o C MP (ASSUME
      `~(s2n_sg_curve_slot_gcc13_O2 (val (ecnt:byte)) ecv eids gs oldc j =
         word 0)`)) THEN
    STRIP_TAC THEN
    USE_THEN "RS" (fun th -> REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "CLIST" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[S2N_HCC_POL_ARR_LENGTH] THEN
    MP_TAC(SPECL [`val (ecnt:byte)`; `ecurves:int64`; `s:armstate`; `j:num`]
      S2N_HCC_POL_ARR_EL) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    USE_THEN "ECURVES" (fun th ->
      MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < val (ecnt:byte)`))) THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[tls_opt_all];
    ALL_TAC] THEN
  (* the conclusion *)
  REPEAT CONJ_TAC THENL
   [USE_THEN "C600" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "LEGAL" ACCEPT_TAC;
    USE_THEN "C600" (fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ALL; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    CONJ_TAC THENL
     [USE_THEN "C600" (fun th -> REWRITE_TAC[th]) THEN
      DISJ2_TAC THEN USE_THEN "MEM600" ACCEPT_TAC;
      USE_THEN "C648" (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "CCC" (DISJ_CASES_THEN2 (fun th -> DISJ1_TAC THEN ACCEPT_TAC th)
        (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)) THEN
      DISJ2_TAC THEN
      FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `cc:int64`
                              then SUBST1_TAC th else failwith "no") THEN
      USE_THEN "MEMC" (fun th ->
        ACCEPT_TAC(MP (SPEC `i:num` th) (ASSUME `i < val (ecnt:byte)`)))];
    REWRITE_TAC[ALL; LET_DEF; LET_END_DEF] THEN
    CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "FR" (fun th -> MP_TAC(SPEC `0` th)) THEN
      ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV)
        THEN
      DISCH_THEN ACCEPT_TAC;
      USE_THEN "FR" (fun th -> MP_TAC(SPEC `1` th)) THEN
      ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV)
        THEN
      DISCH_THEN ACCEPT_TAC;
      USE_THEN "FR" (fun th -> MP_TAC(SPEC `2` th)) THEN
      ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV)
        THEN
      DISCH_THEN ACCEPT_TAC;
      USE_THEN "FR" (fun th -> MP_TAC(SPEC `3` th)) THEN
      ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[LET_DEF; LET_END_DEF] THEN CONV_TAC(DEPTH_CONV BETA_CONV)
        THEN
      DISCH_THEN ACCEPT_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The slots below four of the connection are all that the entry gives (the  *)
(* other positions of the function oldc are other fields).                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HCC_SLOT_CLAMP = prove
 (`!nc (cp:num->int64) (cid:num->int16) (gs:int16 list) (oldc:num->int64) j.
     j < 4
     ==> s2n_sg_curve_slot_gcc13_O2 nc cp cid gs
           (\i. if i < 4 then oldc i else word 0) j =
         s2n_sg_curve_slot_gcc13_O2 nc cp cid gs oldc j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_sg_curve_slot_gcc13_O2] THEN
  ASM_REWRITE_TAC[]);;

let S2N_HCC_FIRST_CONG = prove
 (`!n (P:num->bool) (Q:num->bool).
     (!i. i < n ==> (P i <=> Q i))
     ==> s2n_key_share_first_gcc13_O2 n P = s2n_key_share_first_gcc13_O2 n Q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_key_share_first_gcc13_O2] THEN
  SUBGOAL_THEN `!i. i < n /\ (P:num->bool) i <=> i < n /\ (Q:num->bool) i`
    (fun th -> REWRITE_TAC[th]) THEN
  ASM_MESON_TAC[]);;

let S2N_HCC_KSTEP_CONG = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (c1:num->int64)
    (c2:num->int64) (cc:int64) (e:int16#byte list#bool).
     (!j. j < nc ==> c1 j = c2 j)
     ==> s2n_key_share_curve_step_gcc13_O2 nc cp cid csz c1 cc e =
         s2n_key_share_curve_step_gcc13_O2 nc cp cid csz c2 cc e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SPEC_TAC(`e:int16#byte list#bool`,`e:int16#byte list#bool`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`g:int16`; `k:byte list`; `b:bool`] THEN
  REWRITE_TAC[s2n_key_share_curve_step_gcc13_O2; LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN
   `s2n_key_share_first_gcc13_O2 nc
      (\j. (cp:num->int64) j = cc \/ ~((c1:num->int64) j = word 0) /\
           (cid:num->int16) j = g) =
    s2n_key_share_first_gcc13_O2 nc
      (\j. (cp:num->int64) j = cc \/ ~((c2:num->int64) j = word 0) /\
           (cid:num->int16) j = g)`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC S2N_HCC_FIRST_CONG THEN BETA_TAC THEN ASM_MESON_TAC[]);;

let S2N_HCC_KSC_CONG = prove
 (`!nc (cp:num->int64) (cid:num->int16) (csz:num->byte) (c1:num->int64)
    (c2:num->int64) (zs:(int16#byte list#bool)list) (cc:int64).
     (!j. j < nc ==> c1 j = c2 j)
     ==> s2n_key_share_curve_gcc13_O2 nc cp cid csz c1 cc zs =
         s2n_key_share_curve_gcc13_O2 nc cp cid csz c2 cc zs`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "H") THEN
  SPEC_TAC(`cc:int64`,`cc:int64`) THEN
  SPEC_TAC(`zs:(int16#byte list#bool)list`,
           `zs:(int16#byte list#bool)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_key_share_curve_gcc13_O2] THEN
  X_GEN_TAC `cc:int64` THEN
  USE_THEN "H" (fun h ->
    MP_TAC(MP (SPECL [`nc:num`; `cp:num->int64`; `cid:num->int16`;
      `csz:num->byte`; `c1:num->int64`; `c2:num->int64`; `cc:int64`;
      `h:int16#byte list#bool`] S2N_HCC_KSTEP_CONG) h)) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM MATCH_ACCEPT_TAC);;

let S2N_HCC_CHOICE_CONG = prove
 (`!nc (c1:num->int64) (c2:num->int64).
     (!j. j < nc ==> c1 j = c2 j)
     ==> s2n_sg_curve_choice_gcc13_O2 nc c1 =
         s2n_sg_curve_choice_gcc13_O2 nc c2`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_sg_curve_choice_gcc13_O2] THEN
  SUBGOAL_THEN `!j. j < nc /\ ~((c1:num->int64) j = word 0) <=>
                    j < nc /\ ~((c2:num->int64) j = word 0)`
    (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MP_TAC(ISPEC `\j. j < nc /\ ~((c2:num->int64) j = word 0)` MINIMAL) THEN
    BETA_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[]]);;

(* ========================================================================= *)
(* S2N_HCC_GROUP_ALL is the statement of S2N_HCC_GROUP with the function     *)
(* oldc given at every position and no bound on the number of the curves     *)
(* of the policy. The statement of the spec gives oldc only at j < 4 (a      *)
(* caller's function is the bytes of the connection from 616 on, which       *)
(* are other fields above the four slots) and has val ecnt <= 4: the         *)
(* clamp of oldc to NULL above 4 gives the hypotheses of the original,       *)
(* and with at most four curves the choice of the curve and the curve of     *)
(* the key share read the slots below 4 only (the congruence lemmas).        *)
(* ========================================================================= *)

let S2N_HCC_GROUP_ALL_STMT =
 `!(pc:num) (imp:string->int64) (hs12:num) (sm12:num)
   (pkv:num->int64->num option) (ka:int64) (kl:num)
   (cfg:tls_cfg) (ch:tls_client_hello) (body:byte list) (gs:int16 list)
   (ecnt:byte) (ecv:num->int64) (eids:num->int16) (oldc:num->int64)
   (csz:num->byte) (zs:(int16#byte list#bool)list)
   (sc:int64) (skg:int64) (cc:int64) (ckg:int64) (ckm:int64) (x2:int64)
   (kd:num) (p0:int64) (p1:int64) (p2:int64) (p3:int64)
   (d0:int16) (d1:int16) (d2:int16) (d3:int16) (idv:num) (cnt:byte)
   (gp:int64) (cid:int16) (config:int64) (override:int64) (cpolicy:int64)
   (pol:int64) (eccp:int64) (ecurves:int64) (sm:int32) (conn:int64)
   (c1:num) (v2:num) (v3:num) (ccp:num) (s:armstate).
    tls_msg_ch (tls_handshake (word 1:byte,body)) = SOME ch /\
    tls_ch_groups ch = SOME gs /\
    s2n_cfg_rel pkv ka kl conn cfg s /\
    s2n_pol_closed pc conn s /\
    s2n_srv_env pc imp hs12 sm12 s /\
    read (memory :> bytes64 (word_add conn (word 8))) s = config /\
    read (memory :> bytes64 (word_add conn (word 16))) s = override /\
    read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
    pol = (if override = word 0 then cpolicy else override) /\
    read (memory :> bytes64 (word_add pol (word 40))) s = eccp /\
    read (memory :> bytes8 eccp) s = ecnt /\
    read (memory :> bytes64 (word_add eccp (word 8))) s = ecurves /\
    (!i. i < val ecnt
         ==> read (memory :> bytes64 (word_add ecurves (word (8 * i)))) s =
             ecv i /\
             read (memory :> bytes16 (ecv i)) s = eids i) /\
    (!j. oldc j = word 0 \/
         (j < val ecnt /\ oldc j = ecv j /\ MEM (eids j) gs)) /\
    word (s2n_elp_bytes_gcc13_O2 ccp 616 8) = p0 /\
    word (s2n_elp_bytes_gcc13_O2 ccp (616 + 8) 8) = p1 /\
    word (s2n_elp_bytes_gcc13_O2 ccp (616 + 16) 8) = p2 /\
    word (s2n_elp_bytes_gcc13_O2 ccp (616 + 24) 8) = p3 /\
    word (s2n_elp_bytes_gcc13_O2 ccp 600 8) = sc /\
    word (s2n_elp_bytes_gcc13_O2 ccp 648 8) = cc /\
    s2n_elp_bytes_gcc13_O2 ccp 4 900 = c1 /\
    (!j. j < 4
         ==> word (s2n_elp_bytes_gcc13_O2 ccp (616 + 8 * j) 8) =
             s2n_sg_curve_slot_gcc13_O2 (val ecnt) ecv eids gs oldc j) /\
    (sc = word 0 \/
     sc = s2n_sg_curve_choice_gcc13_O2 (val ecnt)
            (s2n_sg_curve_slot_gcc13_O2 (val ecnt) ecv eids gs oldc)) /\
    skg = word 0 /\ ckg = word 0 /\
    cc = s2n_key_share_curve_gcc13_O2 (val ecnt) ecv eids csz
          (s2n_sg_curve_slot_gcc13_O2 (val ecnt) ecv eids gs oldc)
          (word 0) zs /\
    x2 = s2n_sks_slot_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3
          (s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt)) /\
    kd = s2n_sks_kind_gcc13_O2
          ((sc = word 0 <=> skg = word 0) \/ config = word 0 \/
           override = word 0 /\ cpolicy = word 0)
          ckg ckm skg
          (~(gp = word 0) /\
           s2n_sks_index_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv (val cnt) <
           val cnt)
          cc (cid = s2n_sks_group_gcc13_O2 p0 p1 p2 p3 d0 d1 d2 d3 idv
                     (val cnt)) /\
    s2n_prch_sel_ok_gcc13_O2 sc skg kd sm /\
    ~(config = word 0) /\ ~(override = word 0 /\ cpolicy = word 0) /\
    read (memory :> bytes(word_add conn (word 4),900)) s =
    s2n_prch_splice_gcc13_O2 c1 0 900
      [596,8,val(if kd = 1 \/ kd = 2 then word 0
                 else if kd = 3 then cc else if kd = 4 then x2 else sc);
       660,16,v2; 748,8,v3]
    ==> tls_group_legal cfg ch
          (read (memory :> bytes16
            (read (memory :> bytes64 (word_add conn (word 600))) s)) s) /\
        ~(read (memory :> bytes64 (word_add conn (word 600))) s = word 0) /\
        ALL (\off. let p = read (memory :> bytes64
                             (word_add conn (word off))) s in
                   p = word 0 \/ MEM p (s2n_pol_curve_list conn s))
            [s2n_connection__kex_params__server_ecc_evp_params;
             s2n_connection__kex_params__client_ecc_evp_params] /\
        (let msc = s2n_connection__kex_params__mutually_supported_curves in
         ALL (\j. let p = read (memory :> bytes64
                            (word_add conn (word(msc + 8 * j)))) s in
                  p = word 0 \/
                  (j < LENGTH (s2n_pol_curve_list conn s) /\
                   p = EL j (s2n_pol_curve_list conn s) /\
                   tls_opt_all
                    (\ch. tls_opt_all
                          (\gs. MEM (read (memory :> bytes16 p) s) gs)
                          (tls_ch_groups ch))
                    (tls_msg_ch (tls_handshake (word 1:byte,body)))))
             [0;1;2;3])`;;

let S2N_HCC_GROUP_ALL = prove
 (S2N_HCC_GROUP_ALL_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(LABEL_TAC "ECURVES" o check (fun th ->
    is_forall(concl th) && free_in `ecurves:int64` (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "OLDC" o check (fun th ->
    is_forall(concl th) && free_in `oldc:num->int64` (concl th) &&
    free_in `gs:int16 list` (concl th) &&
    not(free_in `ccp:num` (concl th)))) THEN
  FIRST_X_ASSUM(LABEL_TAC "SLOTS" o check (fun th ->
    is_forall(concl th) && free_in `ccp:num` (concl th) &&
    free_in `oldc:num->int64` (concl th))) THEN
  (* the configuration *)
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
    `conn:int64`; `cfg:tls_cfg`; `s:armstate`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `pol:int64`;
    `read (memory :> bytes64 (word_add pol (word 8))) s`; `eccp:int64`;
    `read (memory :> bytes64 (word_add pol (word 24))) s`] S2N_HCC_CFG_FACTS)
      THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `LENGTH (tls_cfg_groups cfg) = val (ecnt:byte)` (LABEL_TAC
    "LEN")
  THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `read (memory :> bytes8 eccp) s =
     (ecnt:byte)`)] THEN
    ACCEPT_TAC(SYM(ASSUME `val (read (memory :> bytes8 eccp) s) =
                           LENGTH (tls_cfg_groups cfg)`)); ALL_TAC] THEN
  SUBGOAL_THEN `s2n_codes_rel ecurves (tls_cfg_groups cfg) (s:armstate)`
    (LABEL_TAC "CODES") THENL
   [ONCE_REWRITE_TAC[GSYM(ASSUME `read (memory :> bytes64 (word_add eccp (word
     8))) s = ecurves`)] THEN
    ACCEPT_TAC(ASSUME `s2n_codes_rel (read (memory :> bytes64
                     (word_add eccp (word 8))) s) (tls_cfg_groups cfg) s`);
    ALL_TAC] THEN
  (* the list of the curves of the policy *)
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `config:int64`; `override:int64`;
    `cpolicy:int64`; `pol:int64`; `eccp:int64`; `ecnt:byte`; `ecurves:int64`]
    S2N_HCC_POL_CURVE_LIST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "CLIST") THEN
  SUBGOAL_THEN `!j. j < val (ecnt:byte)
                    ==> MEM ((ecv:num->int64) j) (s2n_pol_curve_list conn s)`
    (LABEL_TAC "MEMC") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    USE_THEN "CLIST" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(SPECL [`val (ecnt:byte)`; `ecurves:int64`; `s:armstate`; `j:num`]
      S2N_HCC_POL_ARR_MEM) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "ECURVES" (fun th ->
      REWRITE_TAC[CONJUNCT1(MP (SPEC `j:num` th) (ASSUME `j < val
        (ecnt:byte)`))]);
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_chb_curve_table (eids:num->int16) (val (ecnt:byte))`
    (LABEL_TAC "CTAB") THENL
   [REWRITE_TAC[s2n_chb_curve_table] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
      `conn:int64`; `s:armstate`; `(ecv:num->int64) j`] S2N_HCC_CURVE_TABLE)
        THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        USE_THEN "MEMC" (fun th ->
          ACCEPT_TAC(MP (SPEC `j:num` th) (ASSUME `j < val (ecnt:byte)`)))];
      ALL_TAC] THEN
    USE_THEN "ECURVES" (fun th ->
      REWRITE_TAC[CONJUNCT2(MP (SPEC `j:num` th) (ASSUME `j < val
        (ecnt:byte)`))]);
    ALL_TAC] THEN
  (* the slots *)
  SUBGOAL_THEN `(p0:int64) = s2n_sg_curve_slot_gcc13_O2 (val (ecnt:byte)) ecv
    eids gs oldc 0` (LABEL_TAC "P0") THENL
   [USE_THEN "SLOTS" (MP_TAC o SPEC `0`) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])
      THEN
    FIRST_ASSUM(fun th -> if concl th = `word (s2n_elp_bytes_gcc13_O2 ccp 616
      8) = (p0:int64)` then ACCEPT_TAC(SYM(CONV_RULE NUM_REDUCE_CONV th)) else
      failwith "no"); ALL_TAC] THEN
  SUBGOAL_THEN `(p1:int64) = s2n_sg_curve_slot_gcc13_O2 (val (ecnt:byte)) ecv
    eids gs oldc 1` (LABEL_TAC "P1") THENL
   [USE_THEN "SLOTS" (MP_TAC o SPEC `1`) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])
      THEN
    FIRST_ASSUM(fun th -> if concl th = `word (s2n_elp_bytes_gcc13_O2 ccp (616
      + 8) 8) = (p1:int64)` then ACCEPT_TAC(SYM(CONV_RULE NUM_REDUCE_CONV th))
      else failwith "no"); ALL_TAC] THEN
  SUBGOAL_THEN `(p2:int64) = s2n_sg_curve_slot_gcc13_O2 (val (ecnt:byte)) ecv
    eids gs oldc 2` (LABEL_TAC "P2") THENL
   [USE_THEN "SLOTS" (MP_TAC o SPEC `2`) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])
      THEN
    FIRST_ASSUM(fun th -> if concl th = `word (s2n_elp_bytes_gcc13_O2 ccp (616
      + 16) 8) = (p2:int64)` then ACCEPT_TAC(SYM(CONV_RULE NUM_REDUCE_CONV th))
      else failwith "no"); ALL_TAC] THEN
  SUBGOAL_THEN `(p3:int64) = s2n_sg_curve_slot_gcc13_O2 (val (ecnt:byte)) ecv
    eids gs oldc 3` (LABEL_TAC "P3") THENL
   [USE_THEN "SLOTS" (MP_TAC o SPEC `3`) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM th])
      THEN
    FIRST_ASSUM(fun th -> if concl th = `word (s2n_elp_bytes_gcc13_O2 ccp (616
      + 24) 8) = (p3:int64)` then ACCEPT_TAC(SYM(CONV_RULE NUM_REDUCE_CONV th))
      else failwith "no"); ALL_TAC] THEN
  (* the choice of the group *)
  MP_TAC(SPECL [`cfg:tls_cfg`; `ch:tls_client_hello`; `gs:int16 list`;
    `val (ecnt:byte)`; `ecv:num->int64`; `eids:num->int16`; `oldc:num->int64`;
    `csz:num->byte`; `zs:(int16#byte list#bool)list`;
    `s2n_sg_curve_slot_gcc13_O2 (val (ecnt:byte)) ecv eids gs oldc`;
    `sc:int64`; `skg:int64`; `cc:int64`; `ckg:int64`; `ckm:int64`; `x2:int64`;
    `kd:num`; `p0:int64`; `p1:int64`; `p2:int64`; `p3:int64`; `d0:int16`;
    `d1:int16`; `d2:int16`; `d3:int16`; `idv:num`; `cnt:byte`; `gp:int64`;
    `cid:int16`; `config:int64`; `override:int64`; `cpolicy:int64`;
    `sm:int32`] S2N_CHB_GROUP_LEGAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      MP_TAC(SPECL [`cfg:tls_cfg`; `ecurves:int64`; `val (ecnt:byte)`;
        `ecv:num->int64`; `eids:num->int16`; `s:armstate`]
        S2N_CHB_CFG_GROUPS) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "LEN" ACCEPT_TAC; USE_THEN "CODES" ACCEPT_TAC;
          X_GEN_TAC `j:num` THEN DISCH_TAC THEN
          USE_THEN "ECURVES" (fun th ->
            ACCEPT_TAC(MP (SPEC `j:num` th) (ASSUME `j < val (ecnt:byte)`)));
          USE_THEN "CTAB" ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC];
      USE_THEN "OLDC" ACCEPT_TAC;
      GEN_TAC THEN REFL_TAC;
      USE_THEN "P0" ACCEPT_TAC; USE_THEN "P1" ACCEPT_TAC;
      USE_THEN "P2" ACCEPT_TAC; USE_THEN "P3" ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "GL")] THEN
  (* the lemma without the pointer *)
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
    `cfg:tls_cfg`; `ch:tls_client_hello`; `body:byte list`; `gs:int16 list`;
    `ecnt:byte`; `ecv:num->int64`; `eids:num->int16`; `oldc:num->int64`;
    `csz:num->byte`; `zs:(int16#byte list#bool)list`; `cc:int64`;
    `(if kd = 1 \/ kd = 2 then word 0 else if kd = 3 then cc
      else if kd = 4 then x2 else sc):int64`;
    `conn:int64`; `config:int64`; `override:int64`; `cpolicy:int64`;
    `pol:int64`; `eccp:int64`; `ecurves:int64`; `ccp:num`; `c1:num`;
    `v2:num`; `v3:num`; `s:armstate`] S2N_HCC_GROUP_AUX) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN TRY(USE_THEN "ECURVES" ACCEPT_TAC) THEN
    TRY(USE_THEN "OLDC" ACCEPT_TAC) THEN TRY(USE_THEN "SLOTS" ACCEPT_TAC) THEN
    TRY(USE_THEN "GL" (ACCEPT_TAC o CONJUNCT1)) THEN
    TRY(USE_THEN "GL" (ACCEPT_TAC o CONJUNCT2));
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The group with the slots given below 4 (S2N_HCC_GROUP).                   *)
(* ------------------------------------------------------------------------- *)

let S2N_HCC_GROUP = prove
 (S2N_HCC_GROUP_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(LABEL_TAC "OLDC" o check (fun th ->
    is_forall(concl th) && free_in `oldc:num->int64` (concl th) &&
    free_in `gs:int16 list` (concl th) &&
    not(free_in `ccp:num` (concl th)))) THEN
  FIRST_X_ASSUM(LABEL_TAC "SLOTS" o check (fun th ->
    is_forall(concl th) && free_in `ccp:num` (concl th) &&
    free_in `oldc:num->int64` (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "LE4" o check (fun th ->
    try concl th = `val (ecnt:byte) <= 4` with _ -> false)) THEN
  SUBGOAL_THEN
   `!j. j < val (ecnt:byte)
        ==> s2n_sg_curve_slot_gcc13_O2 (val ecnt) ecv eids gs
              (\i. if i < 4 then (oldc:num->int64) i else word 0) j =
            s2n_sg_curve_slot_gcc13_O2 (val ecnt) ecv eids gs oldc j`
    (LABEL_TAC "SEQ") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCC_SLOT_CLAMP THEN
    USE_THEN "LE4" (fun le4 -> MP_TAC le4 THEN MP_TAC(ASSUME
      `j < val (ecnt:byte)`)) THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(CONV_RULE(DEPTH_CONV BETA_CONV)
    (INST [`(\i. if i < 4 then (oldc:num->int64) i else word 0)`,
           `oldc:num->int64`] (SPEC_ALL S2N_HCC_GROUP_ALL))) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    FIRST
     [(* the slots of the entry *)
      X_GEN_TAC `j:num` THEN COND_CASES_TAC THENL
       [USE_THEN "OLDC" (fun th ->
          ACCEPT_TAC(MP (SPEC `j:num` th) (ASSUME `j < 4`)));
        REWRITE_TAC[]];
      (* the slots recorded *)
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      USE_THEN "SLOTS" (fun th ->
        MP_TAC(MP (SPEC `j:num` th) (ASSUME `j < 4`))) THEN
      MP_TAC(MP (SPECL [`val (ecnt:byte)`; `ecv:num->int64`;
        `eids:num->int16`; `gs:int16 list`; `oldc:num->int64`; `j:num`]
        S2N_HCC_SLOT_CLAMP) (ASSUME `j < 4`)) THEN
      DISCH_THEN(fun b -> DISCH_THEN(fun a -> ACCEPT_TAC(TRANS a (SYM b))));
      (* the choice of the curve *)
      MP_TAC(SPECL [`val (ecnt:byte)`;
        `s2n_sg_curve_slot_gcc13_O2 (val (ecnt:byte)) ecv eids gs
           (\i. if i < 4 then (oldc:num->int64) i else word 0)`;
        `s2n_sg_curve_slot_gcc13_O2 (val (ecnt:byte)) ecv eids gs oldc`]
        S2N_HCC_CHOICE_CONG) THEN
      ANTS_TAC THENL [USE_THEN "SEQ" ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC;
      (* the curve of the key share *)
      MP_TAC(SPECL [`val (ecnt:byte)`; `ecv:num->int64`; `eids:num->int16`;
        `csz:num->byte`;
        `s2n_sg_curve_slot_gcc13_O2 (val (ecnt:byte)) ecv eids gs
           (\i. if i < 4 then (oldc:num->int64) i else word 0)`;
        `s2n_sg_curve_slot_gcc13_O2 (val (ecnt:byte)) ecv eids gs oldc`;
        `zs:(int16#byte list#bool)list`; `word 0:int64`]
        S2N_HCC_KSC_CONG) THEN
      ANTS_TAC THENL [USE_THEN "SEQ" ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The scheme and the certificate (S2N_HCC_CERT).                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HCC_RELOCS = prove
 (`!pc imp hs12 sm12 (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes64 (word (pc + data_s2n_tls13_aes_128_gcm_sha256
       +
                s2n_cipher_suite__key_exchange_alg))) s =
         word (pc + data_s2n_tls13_kex) /\
         read (memory :> bytes64 (word (pc + data_s2n_tls13_aes_256_gcm_sha384
           +
                s2n_cipher_suite__key_exchange_alg))) s =
         word (pc + data_s2n_tls13_kex) /\
         read (memory :> bytes64 (word (pc +
                data_s2n_tls13_chacha20_poly1305_sha256 +
                s2n_cipher_suite__key_exchange_alg))) s =
         word (pc + data_s2n_tls13_kex) /\
         read (memory :> bytes64 (word (pc + data_s2n_ecdsa_sha256 +
                s2n_signature_scheme__signature_curve))) s =
         word (pc + data_s2n_ecc_curve_secp256r1) /\
         read (memory :> bytes64 (word (pc + data_s2n_ecdsa_sha384 +
                s2n_signature_scheme__signature_curve))) s =
         word (pc + data_s2n_ecc_curve_secp384r1) /\
         read (memory :> bytes64 (word (pc + data_s2n_ecdsa_sha512 +
                s2n_signature_scheme__signature_curve))) s =
         word (pc + data_s2n_ecc_curve_secp521r1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC
      (ELF_RELOCATED_SLOTS ~defs:[s2n_srv_env_relocated]
        ~select:(elf_slots_at [1063704; 1063600; 1063496; 1045416; 1045360;
                               1045304]) th)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM WORD_ADD]) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_HCC_CURVE_NIDS = prove
 (`!pc imp hs12 sm12 (s:armstate).
     s2n_srv_env pc imp hs12 sm12 s
     ==> read (memory :> bytes32 (word (pc + data_s2n_ecc_curve_secp256r1 +
                s2n_ecc_named_curve__libcrypto_nid))) s = word 415 /\
         read (memory :> bytes32 (word (pc + data_s2n_ecc_curve_secp384r1 +
                s2n_ecc_named_curve__libcrypto_nid))) s = word 715 /\
         read (memory :> bytes32 (word (pc + data_s2n_ecc_curve_secp521r1 +
                s2n_ecc_named_curve__libcrypto_nid))) s = word 716`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_srv_env] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[s2n_lib_static_tab] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[s2n_static_curves_gcc13_O2; ALL] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HCC_ECDSA_CNID = prove
 (`!pc imp hs12 sm12 (s:armstate) a (curve:int64) (cnid:int32).
     s2n_srv_env pc imp hs12 sm12 s /\
     read (memory :> bytes64 (word (pc + a + 32))) s = curve /\
     read (memory :> bytes32 (word_add curve (word 4))) s = cnid
     ==> (a = data_s2n_ecdsa_sha256 ==> cnid = word 415) /\
         (a = data_s2n_ecdsa_sha384 ==> cnid = word 715) /\
         (a = data_s2n_ecdsa_sha512 ==> cnid = word 716)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONV_RULE NUM_REDUCE_CONV
    (MATCH_MP (SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                      `s:armstate`] S2N_HCC_RELOCS) (ASSUME
      `s2n_srv_env pc imp hs12 sm12 (s:armstate)`))) THEN
  MP_TAC(CONV_RULE NUM_REDUCE_CONV
    (MATCH_MP (SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                      `s:armstate`] S2N_HCC_CURVE_NIDS) (ASSUME
      `s2n_srv_env pc imp hs12 sm12 (s:armstate)`))) THEN
  DISCH_THEN(LABEL_TAC "HN") THEN DISCH_THEN(LABEL_TAC "HR") THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    try rhs(concl th) = `curve:int64` with _ -> false)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    try rhs(concl th) = `cnid:int32` with _ -> false)) THEN
  REPEAT CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  USE_THEN "HR" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN CONV_TAC NUM_REDUCE_CONV THEN
  USE_THEN "HN" (fun th -> REWRITE_TAC[th]));;

let S2N_HCC_SCHEME_ROW = prove
 (`!pc imp hs12 sm12 (conn:int64) (s:armstate) (sch:int64) (iana:int16)
    (hash:int32) (alg:int32) (minv:byte) (maxv:byte) (curve:int64)
    (cnid:int32).
     pc + libs2n_data + libs2n_data_size <= 2 EXP 64 /\
     s2n_pol_closed pc conn s /\ s2n_srv_env pc imp hs12 sm12 s /\
     MEM sch (s2n_pol_scheme_list conn s) /\
     read (memory :> bytes16 sch) s = iana /\
     read (memory :> bytes32 (word_add sch (word 16))) s = hash /\
     read (memory :> bytes32 (word_add sch (word 20))) s = alg /\
     read (memory :> bytes8 (word_add sch (word 24))) s = minv /\
     read (memory :> bytes8 (word_add sch (word 25))) s = maxv /\
     read (memory :> bytes64 (word_add sch (word 32))) s = curve /\
     read (memory :> bytes32 (word_add curve (word 4))) s = cnid
     ==> ~(sch = word 0) /\ ~(sch = word (pc + data_s2n_null_sig_scheme)) /\
         s2n_chb_scheme_row iana alg cnid minv maxv hash /\
         EX (\(a,i',h',g',n',x',d').
               sch = word (pc + a) /\ hash = word h' /\ alg = word g')
            s2n_static_schemes_gcc13_O2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "CLOSED" o check (fun th -> can (find_term (fun t ->
      try fst(dest_const t) = "s2n_pol_closed" with _ -> false)) (concl th)))
        THEN
  FIRST_X_ASSUM(LABEL_TAC "ENV" o check (fun th -> can (find_term (fun t ->
      try fst(dest_const t) = "s2n_srv_env" with _ -> false)) (concl th))) THEN
  USE_THEN "CLOSED" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[s2n_pol_closed]) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `sch:int64`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM; FST] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:num`
    (X_CHOOSE_THEN `i':num` (X_CHOOSE_THEN `h':num` (X_CHOOSE_THEN `g':num`
      (X_CHOOSE_THEN `n':num` (X_CHOOSE_THEN `x':num`
        (X_CHOOSE_THEN `d':num` STRIP_ASSUME_TAC)))))))) THEN
  (* the bounds and the table *)
  MP_TAC S2N_HCC_TAB_SCHEME_BOUNDS THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(a:num,i':num,h':num,g':num,n':num,x':num,d':num)`)
    THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(LABEL_TAC "BOUNDS") THEN
  USE_THEN "ENV" (MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
    REWRITE_RULE[s2n_srv_env]) THEN
  REWRITE_TAC[s2n_lib_static_tab] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(a:num,i':num,h':num,g':num,n':num,x':num,d':num)`)
    THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(LABEL_TAC "TAB") THEN
  (* the values of the row *)
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try lhs(concl th) = `sch:int64` with _ -> false)) THEN
  RULE_ASSUM_TAC(fun th ->
    if (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "read"
        with _ -> false)
    then REWRITE_RULE[GSYM WORD_ADD; ADD_ASSOC; ADD_0] th else th) THEN
  USE_THEN "TAB" (fun tab -> LABEL_TAC "TAB2" (REWRITE_RULE[ADD_0; ADD_ASSOC]
    tab)) THEN
  SUBGOAL_THEN `(iana:int16) = word i' /\ (hash:int32) = word h' /\
                (alg:int32) = word g' /\ (minv:byte) = word n' /\
                (maxv:byte) = word x'` (LABEL_TAC "VALS") THENL
   [REPEAT CONJ_TAC THEN
    W(fun (asl,w) ->
      let v = lhs w in
      FIRST_ASSUM(fun th ->
        if is_eq(concl th) && rhs(concl th) = v
        then REWRITE_TAC[GSYM th] else failwith "no")) THEN
    USE_THEN "TAB2" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  (* the pointer is not NULL *)
  SUBGOAL_THEN `~(word (pc + a):int64 = word 0)` (LABEL_TAC "NZ") THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num`) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `pc + a < 2 EXP 64` ASSUME_TAC THENL
     [USE_THEN "BOUNDS" (fun b -> MP_TAC b) THEN
      FIRST_ASSUM(fun th -> if (try fst(dest_const(fst(strip_comb(
          fst(dest_comb(concl th)))))) = "<=" with _ -> false)
          then MP_TAC th else failwith "no") THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[MOD_LT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    USE_THEN "BOUNDS" (fun b -> MP_TAC b) THEN ARITH_TAC;
    ALL_TAC] THEN
  (* the curves of the ECDSA schemes *)
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
    `s:armstate`; `a:num`; `curve:int64`; `cnid:int32`] S2N_HCC_ECDSA_CNID)
      THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "ENV" ACCEPT_TAC;
      FIRST_ASSUM(fun th -> if rhs(concl th) = `curve:int64`
        then ACCEPT_TAC(REWRITE_RULE[GSYM ADD_ASSOC] th) else failwith "no");
      FIRST_ASSUM(fun th -> if rhs(concl th) = `cnid:int32`
        then ACCEPT_TAC th else failwith "no")];
    DISCH_THEN(LABEL_TAC "CNID")] THEN
  (* the row *)
  SUBGOAL_THEN `~(a = data_s2n_null_sig_scheme)` (LABEL_TAC "NN") THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `~(word (pc + a):int64 = word (pc + 1027256))`
      then MP_TAC th else failwith "no") THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "NZ" ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC [`a:num`; `i':num`; `h':num`; `g':num`; `n':num`;
                          `x':num`; `d':num`] THEN
    USE_THEN "VALS" (fun v -> REWRITE_TAC[v]) THEN
    FIRST_ASSUM(fun th -> if (try fst(dest_const(fst(strip_comb(concl th)))) =
      "MEM"
        with _ -> false) && free_in `d':num` (concl th) then
        REWRITE_TAC[th] else failwith "no")] THEN
  MATCH_MP_TAC S2N_CHB_SCHEME_ROW_IMAGE THEN
  USE_THEN "VALS" (fun v -> REWRITE_TAC[v]) THEN
  MP_TAC S2N_HCC_TAB_SCHEMES THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(a:num,i':num,h':num,g':num,n':num,x':num,d':num)`)
    THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(MP_TAC o SPEC `cnid:int32`) THEN
  USE_THEN "CNID" (fun c -> USE_THEN "NN" (fun n ->
    DISCH_THEN(fun th -> ACCEPT_TAC(MP (MP th c) n)))));;

let S2N_HCC_POL_SCHEME_LIST = prove
 (`!(conn:int64) (s:armstate) config override cpolicy pol sp a_count
    (sarr:int64).
     read (memory :> bytes64 (word_add conn (word 8))) s = config /\
     read (memory :> bytes64 (word_add conn (word 16))) s = override /\
     read (memory :> bytes64 (word_add config (word 96))) s = cpolicy /\
     pol = (if override = word 0 then cpolicy else override) /\
     read (memory :> bytes64 (word_add pol (word 24))) s = sp /\
     ~(sp = word 0) /\
     read (memory :> bytes8 sp) s = word a_count /\
     a_count < 256 /\
     read (memory :> bytes64 (word_add sp (word 8))) s = sarr
     ==> s2n_pol_scheme_list conn s = s2n_pol_arr sarr a_count s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `config:int64`; `override:int64`;
                `cpolicy:int64`; `pol:int64`] S2N_HCC_POLICY_OF) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `pol:int64`
                          then ALL_TAC else failwith "no") THEN
  REWRITE_TAC[s2n_pol_scheme_list; s2n_pol_sp; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `val(word a_count:byte) = a_count` (fun th -> REWRITE_TAC[th])
  THENL [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN MATCH_MP_TAC MOD_LT THEN
         ASM_ARITH_TAC]);;

let S2N_HCC_CFG_OK_DC3 = prove
 (`!pc (conn:int64) (s:armstate) (config:int64).
     s2n_cfg_ok pc conn s /\
     read (memory :> bytes64 (word_add conn (word 8))) s = config
     ==> read (memory :> bytes64 (word_add config (word 48))) s = word 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_cfg_ok pc conn s` THEN
  REWRITE_TAC[s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY MP_TAC (CONJUNCTS th)) THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  MESON_TAC[]);;

let S2N_HCC_CERT_GHOSTS = prove
 (`!(dc:num->int64) (fem:num->int64) (fwm:num->int64) (fex:byte) (fwc:byte)
    (cha:num->int64) (pk:num->int64) (hd:num->int64) (hpt:num->int32)
    (hnid:num->int32) (s:armstate).
     (!t. t < 4
          ==> (fem t = word 0 \/ fem t = dc t) /\
              (fwm t = word 0 \/ fwm t = dc t)) /\
     (!t. t < 4 /\ ~(dc t = word 0)
          ==> read (memory :> bytes64 (dc t)) s = cha t /\
              read (memory :> bytes64 (word_add (dc t) (word 8))) s = pk t) /\
     (!t. t < 4 /\ ~(dc t = word 0) /\ ~(cha t = word 0)
          ==> read (memory :> bytes64 (word_add (cha t) (word 8))) s = hd t) /\
     (!t. t < 4 /\ ~(dc t = word 0) /\ ~(cha t = word 0) /\ ~(hd t = word 0)
          ==> read (memory :> bytes32 (hd t)) s = hpt t /\
              read (memory :> bytes32 (word_add (hd t) (word 64))) s = hnid t)
     ==> s2n_chb_cert_ghosts
           (\t. s2n_compatible_cert_gcc13_O2 fex fwc (fem t) (fwm t) (dc t))
           cha pk hd hpt hnid s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["H0"; "H1"; "H2"; "H3"] (CONJUNCTS th))) THEN
  REWRITE_TAC[s2n_chb_cert_ghosts] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  X_GEN_TAC `t:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `s2n_compatible_cert_gcc13_O2 fex fwc (fem (t:num)) (fwm t) (dc
    t) =
                dc t` (LABEL_TAC "CC") THENL
   [USE_THEN "H0" (MP_TAC o SPEC `t:num`) THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~(s2n_compatible_cert_gcc13_O2 fex fwc (fem (t:num)) (fwm t)
      (dc t) =
                   word 0)` THEN
    REWRITE_TAC[s2n_compatible_cert_gcc13_O2] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if (try is_neg(concl th) with _ -> false)
                          then MP_TAC th else failwith "no") THEN
  USE_THEN "CC" (fun th -> REWRITE_TAC[th]) THEN DISCH_TAC THEN
  USE_THEN "H1" (MP_TAC o SPEC `t:num`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  USE_THEN "H2" (MP_TAC o SPEC `t:num`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  USE_THEN "H3" (MP_TAC o SPEC `t:num`) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HCC_AUTH_ZERO = prove
 (`!(mode:int32) (auth:int32) (kex:int64) (eph:byte) t.
     mode = word 0 /\ ~(kex = word 0) /\ bit 0 eph /\ auth = word 2
     ==> s2n_sig_auth_mode_error_gcc13_O2 mode auth kex eph t = 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_sig_auth_mode_error_gcc13_O2]);;

let S2N_HCC_TAB_SCHEME_NZ = prove
 (`ALL (\(a,iana,hash,sigalg,minv,maxv,nid).
          ~(a = data_s2n_null_sig_scheme) ==> ~(hash = 0))
       s2n_static_schemes_gcc13_O2`,
  REWRITE_TAC[s2n_static_schemes_gcc13_O2; ALL] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCC_PKEY_226 = prove
 (`!alg:int32. s2n_sig_alg_pkey_type_gcc13_O2 alg < 3 ==> ~(alg = word 226)`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `s2n_sig_alg_pkey_type_gcc13_O2 (word 226:int32) < 3` THEN
  REWRITE_TAC[s2n_sig_alg_pkey_type_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let s2n_hcc_quic =
  `bit 2 ((word_subword (flg1:int32) (0, 8)):byte) \/ ~(config:int64 = word 0)
    /\ bit 1 (fflags:byte)`;;
let s2n_hcc_auth =
  `word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 (av0:byte)
    (csv:num->num) (svv:num->num) (j:num)) 40 4):int32`;;
let s2n_hcc_kex =
  `s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 (av0:byte) (csv:num->num)
    (svv:num->num) (j:num))`;;
let s2n_hcc_c =
  `\t. s2n_compatible_cert_gcc13_O2 (fex6:byte) (fwc6:byte) ((fem6:num->int64)
    t) ((fwm6:num->int64) t) ((dc:num->int64) t)`;;
let s2n_hcc_ok =
  `\i. s2n_sig_scheme_ok_gcc13_O2 (av0:byte)
         (bit 2 ((word_subword (flg1:int32) (0, 8)):byte) \/ ~(config:int64 =
           word 0) /\ bit 1 (fflags:byte))
         (mode:int32)
         (word (s2n_sca_field_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0
           (csv:num->num) (svv:num->num) (j:num)) 40 4):int32)
         (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j))
         ((eph:num->byte) j)
         (\t. s2n_compatible_cert_gcc13_O2 (fex6:byte) (fwc6:byte)
           ((fem6:num->int64) t) ((fwm6:num->int64) t) ((dc:num->int64) t))
         (a_pk:num->int64) (a_ch:num->int64) (a_hd:num->int64)
           (a_hpt:num->int32) (a_hnid:num->int32)
         ((a_sch:num->int64) i) ((a_minv:num->byte) i) ((a_maxv:num->byte) i)
         ((a_hash:num->int32) i) ((a_alg:num->int32) i) ((a_lnid:num->int16) i)
           ((a_cnid:num->int32) i)`;;

let S2N_HCC_CERT = prove
 (S2N_HCC_CERT_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["MSG";"SSIG";"ASS";"AV";"MODE";"AUTH";"KEX";"EPH";"PCB";
          "CFG";"CFGOK";"CLOSED";"ENV";"CONFIG";"OVR";"CPOL";"POL";"PREFS";
          "COUNT";"CLT";"SARR";"SCH";"ROWS";"DC";"H1";"H2";"H3";"FEM";"SNI";
          "SAERR";"STORED";"XEQ";"XNZ";"CT";"C1432";"COMPNZ";"X0"]
         (CONJUNCTS th))) THEN
  REMOVE_THEN "ASS" SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(dc:num->int64) 3 = word 0` (LABEL_TAC "DC3") THENL
   [MP_TAC(SPECL [`pc:num`; `conn:int64`; `s:armstate`; `config:int64`]
      S2N_HCC_CFG_OK_DC3) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "CFGOK" ACCEPT_TAC; USE_THEN "CONFIG"
       ACCEPT_TAC];
      ALL_TAC] THEN
    USE_THEN "DC" (MP_TAC o SPEC `3`) THEN ANTS_TAC THENL [ARITH_TAC; ALL_TAC]
      THEN
    REWRITE_TAC[ARITH] THEN
    DISCH_THEN(fun a -> DISCH_THEN(fun b -> ACCEPT_TAC(TRANS (SYM a) b)));
    ALL_TAC] THEN
  MP_TAC(SPECL [`pkv:num->int64->num option`; `ka:int64`; `kl:num`;
      `conn:int64`; `cfg:tls_cfg`; `s:armstate`; `config:int64`;
      `override:int64`; `cpolicy:int64`; `pol:int64`;
      `read (memory :> bytes64 (word_add pol (word 8))) s`;
      `read (memory :> bytes64 (word_add pol (word 40))) s`;
      `a_prefs:int64`] S2N_HCC_CFG_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST (map (fun n -> USE_THEN n ACCEPT_TAC)
      ["CFG";"CONFIG";"OVR";"CPOL";"POL";"PREFS"] @ [REFL_TAC]);
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["CNZ";"PNZ";"CPNZ";"EPNZ";"SPNZ";"LS";"SREL";"LG";"CREL";"CERTS"]
         (CONJUNCTS th))) THEN
  SUBGOAL_THEN `val (word a_count:byte) = a_count` (LABEL_TAC "VALW") THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN MATCH_MP_TAC MOD_LT THEN
    USE_THEN "CLT" MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "CERTS" (fun c -> USE_THEN "SARR" (fun a -> USE_THEN "COUNT" (fun b
    ->
    USE_THEN "VALW" (fun v ->
      LABEL_TAC "CERTS2" (REWRITE_RULE[a; b; v] c))))) THEN
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `config:int64`; `override:int64`;
      `cpolicy:int64`; `pol:int64`; `a_prefs:int64`; `a_count:num`;
      `a_sarr:int64`] S2N_HCC_POL_SCHEME_LIST) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST (map (fun n -> USE_THEN n ACCEPT_TAC)
      ["CONFIG";"OVR";"CPOL";"POL";"PREFS";"SPNZ";"COUNT";"CLT";"SARR"]);
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "LIST") THEN
  SUBGOAL_THEN `!i. i < a_count
       ==> ~((a_sch:num->int64) i = word 0) /\
           ~(a_sch i = word(pc + data_s2n_null_sig_scheme)) /\
           s2n_chb_scheme_row (a_iana i) (a_alg i) (a_cnid i) (a_minv i)
             (a_maxv i) (a_hash i) /\
           EX (\(a,i',h',g',n',x',d').
                 a_sch i = word(pc + a) /\ a_hash i = word h' /\
                 a_alg i = word g')
              s2n_static_schemes_gcc13_O2` (LABEL_TAC "ROWS2") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "ROWS" (fun rows ->
      MP_TAC(MP (SPEC `i:num` rows) (ASSUME `i:num < a_count`))) THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
      `conn:int64`; `s:armstate`; `(a_sch:num->int64) i`;
      `(a_iana:num->int16) i`; `(a_hash:num->int32) i`;
      `(a_alg:num->int32) i`; `(a_minv:num->byte) i`; `(a_maxv:num->byte) i`;
      `(a_curve:num->int64) i`; `(a_cnid:num->int32) i`] S2N_HCC_SCHEME_ROW)
        THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [USE_THEN "PCB" ACCEPT_TAC; USE_THEN "CLOSED" ACCEPT_TAC;
        USE_THEN "ENV" ACCEPT_TAC;
        USE_THEN "LIST" (fun l -> REWRITE_TAC[l]) THEN
        MP_TAC(SPECL [`a_count:num`; `a_sarr:int64`; `s:armstate`; `i:num`]
          S2N_HCC_POL_ARR_MEM) THEN
        ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        USE_THEN "SCH" (fun sch -> DISCH_THEN(fun mem ->
          ACCEPT_TAC(REWRITE_RULE[MP (SPEC `i:num` sch)
            (ASSUME `i:num < a_count`)] mem)));
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
        FIRST_ASSUM ACCEPT_TAC];
      DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < a_count
       ==> ~((a_sch:num->int64) i = word 0) /\
           ~(a_sch i = word(pc + data_s2n_null_sig_scheme)) /\
           read (memory :> bytes64 (word_add a_sarr (word(8 * i)))) s =
           a_sch i /\
           read (memory :> bytes16 (a_sch i)) s = a_iana i /\
           read (memory :> bytes32 (word_add (a_sch i) (word 20))) s =
           a_alg i /\
           s2n_chb_scheme_row (a_iana i) (a_alg i) (a_cnid i) (a_minv i)
             (a_maxv i) (a_hash i)` (LABEL_TAC "TAB") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "ROWS" (fun rows ->
      MP_TAC(MP (SPEC `i:num` rows) (ASSUME `i:num < a_count`))) THEN
    USE_THEN "ROWS2" (fun rows ->
      MP_TAC(MP (SPEC `i:num` rows) (ASSUME `i:num < a_count`))) THEN
    USE_THEN "SCH" (fun sch ->
      MP_TAC(MP (SPEC `i:num` sch) (ASSUME `i:num < a_count`))) THEN
    DISCH_THEN(fun a -> DISCH_THEN(fun b -> DISCH_THEN(fun c ->
      MAP_EVERY ASSUME_TAC (a :: CONJUNCTS b @ CONJUNCTS c)))) THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`dc:num->int64`; `fem6:num->int64`; `fwm6:num->int64`;
      `fex6:byte`; `fwc6:byte`; `a_ch:num->int64`; `a_pk:num->int64`;
      `a_hd:num->int64`; `a_hpt:num->int32`; `a_hnid:num->int32`;
      `s:armstate`] S2N_HCC_CERT_GHOSTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST (map (fun n -> USE_THEN n ACCEPT_TAC) ["FEM";"H1";"H2";"H3"]);
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "GH") THEN
  SUBGOAL_THEN `!t. t < 3
       ==> s2n_sig_auth_mode_error_gcc13_O2 mode
             (word (s2n_sca_field_gcc13_O2
               (s2n_sca_effv_gcc13_O2 av0 csv svv j) 40 4):int32)
             (s2n_sca_kex_gcc13_O2 (s2n_sca_effv_gcc13_O2 av0 csv svv j))
             (eph j) t = 0` (LABEL_TAC "AUTH0") THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC S2N_HCC_AUTH_ZERO THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "MODE" ACCEPT_TAC; USE_THEN "KEX" ACCEPT_TAC;
      USE_THEN "EPH" ACCEPT_TAC; USE_THEN "AUTH" (fun a -> REWRITE_TAC[a])];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_prch_sc_post_gcc13_O2 pc conn x
        (read (memory :> bytes32 (word_add x (word 20))) s)
        fex6 fwc6 fem6 fwm6 dc (word 0:int64) s` (LABEL_TAC "SCP") THENL
   [REWRITE_TAC[s2n_prch_sc_post_gcc13_O2] THEN
    USE_THEN "XNZ" (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `~(4 <= s2n_scfsa_cert_type_gcc13_O2 pc x
        (read (memory :> bytes32 (word_add x (word 20))) s))`
      (fun th -> REWRITE_TAC[th]) THENL
     [USE_THEN "CT" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    USE_THEN "C1432" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "COMPNZ" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "X0" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`cfg:tls_cfg`; `ch:tls_client_hello`; `ss:int16 list`;
      `pkv:num->int64->num option`; `ka:int64`; `kl:num`; `s:armstate`;
      `pc:num`; `conn:int64`; `config:int64`; `av0:byte`; s2n_hcc_quic;
      `mode:int32`; s2n_hcc_auth; s2n_hcc_kex; `(eph:num->byte) j`;
        `a_ptype:int32`;
      `override:int64`; `cpolicy:int64`; `a_prefs:int64`; `fex6:byte`;
      `fwc6:byte`; `fem6:num->int64`; `fwm6:num->int64`; `dc:num->int64`;
      s2n_hcc_c; `a_pk:num->int64`; `a_ch:num->int64`; `a_hd:num->int64`;
      `a_hpt:num->int32`; `a_hnid:num->int32`; `a_count:num`; `a_sarr:int64`;
      `a_sch:num->int64`; `a_iana:num->int16`; `a_minv:num->byte`;
      `a_maxv:num->byte`; `a_hash:num->int32`; `a_alg:num->int32`;
      `a_lnid:num->int16`; `a_cnid:num->int32`; s2n_hcc_ok; `x:int64`;
      `read (memory :> bytes32 (word_add x (word 20))) s`; `word 0:int64`]
      S2N_CHB_CERT_LEGAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "SSIG" ACCEPT_TAC;
      USE_THEN "AV" MP_TAC THEN ARITH_TAC;
      X_GEN_TAC `i:num` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN REWRITE_TAC[];
      USE_THEN "SAERR" ACCEPT_TAC;
      USE_THEN "STORED" ACCEPT_TAC;
      USE_THEN "SCP" ACCEPT_TAC;
      USE_THEN "X0" ACCEPT_TAC;
      USE_THEN "XEQ" ACCEPT_TAC;
      REFL_TAC;
      REFL_TAC;
      USE_THEN "DC" ACCEPT_TAC;
      USE_THEN "DC3" ACCEPT_TAC;
      USE_THEN "FEM" ACCEPT_TAC;
      USE_THEN "SNI" ACCEPT_TAC;
      USE_THEN "AUTH0" ACCEPT_TAC;
      USE_THEN "GH" ACCEPT_TAC;
      USE_THEN "CERTS2" ACCEPT_TAC;
      USE_THEN "TAB" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> CONJ_TAC THENL [ACCEPT_TAC(CONJUNCT1 th);
    CONJ_TAC THENL [ACCEPT_TAC(CONJUNCT2 th); ALL_TAC]]) THEN
  SUBGOAL_THEN `s2n_compatible_cert_gcc13_O2 fex6 fwc6 ((fem6:num->int64) 3)
        ((fwm6:num->int64) 3) ((dc:num->int64) 3) = word 0` (LABEL_TAC "C3")
          THENL
   [USE_THEN "FEM" (MP_TAC o SPEC `3`) THEN ANTS_TAC THENL
     [ARITH_TAC; ALL_TAC] THEN
    USE_THEN "DC3" (fun d -> REWRITE_TAC[d]) THEN
    DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
    REWRITE_TAC[s2n_compatible_cert_gcc13_O2] THEN
    REPEAT COND_CASES_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; REFL_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`pc:num`; `av0:byte`; s2n_hcc_auth; `mode:int32`;
    `a_ptype:int32`;
      `a_count:num`; `a_sch:num->int64`; `a_iana:num->int16`; s2n_hcc_ok;
      `ss:int16 list`; `x:int64`; `config:int64`; `override:int64`;
      `cpolicy:int64`; `a_prefs:int64`] S2N_CHB_SCHEME_CHOICE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "AV" MP_TAC THEN ARITH_TAC;
      USE_THEN "SAERR" ACCEPT_TAC;
      USE_THEN "STORED" ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
      REWRITE_TAC[s2n_sig_scheme_ok_gcc13_O2] THEN
      DISCH_THEN(fun th -> ACCEPT_TAC(CONJUNCT1 th))];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i0:num` (fun th -> MAP_EVERY (fun (n,x) ->
    LABEL_TAC n x) (zip ["I0LT";"OK0";"XSCH";"CASE"] (CONJUNCTS th)))) THEN
  USE_THEN "OK0" (fun th -> LABEL_TAC "OKB" (BETA_RULE th)) THEN
  MP_TAC(SPECL [`av0:byte`; s2n_hcc_quic; `mode:int32`; s2n_hcc_auth;
    s2n_hcc_kex;
      `(eph:num->byte) j`; s2n_hcc_c; `a_pk:num->int64`; `a_ch:num->int64`;
      `a_hd:num->int64`; `a_hpt:num->int32`; `a_hnid:num->int32`;
      `(a_sch:num->int64) i0`; `(a_minv:num->byte) i0`;
      `(a_maxv:num->byte) i0`; `(a_hash:num->int32) i0`;
      `(a_alg:num->int32) i0`; `(a_lnid:num->int16) i0`;
      `(a_cnid:num->int32) i0`; `(a_iana:num->int16) i0`;
      `s2n_sig_alg_pkey_type_gcc13_O2 ((a_alg:num->int32) i0)`]
      S2N_CHB_SCHEME_SOUND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "AV" MP_TAC THEN ARITH_TAC;
      CONV_TAC(DEPTH_CONV BETA_CONV) THEN USE_THEN "C3" ACCEPT_TAC;
      USE_THEN "TAB" (fun tab -> USE_THEN "I0LT" (fun lt ->
        ACCEPT_TAC(last(CONJUNCTS(MP (SPEC `i0:num` tab) lt)))));
      REFL_TAC;
      USE_THEN "OKB" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> LABEL_TAC "LT3" (CONJUNCT1(CONJUNCT2 th))) THEN
  USE_THEN "I0LT" (fun lt -> USE_THEN "ROWS2" (fun r2 ->
    MP_TAC(MP (SPEC `i0:num` r2) lt))) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["NZ0";"NN0";"ROW0";"EX0"] (CONJUNCTS th))) THEN
  MATCH_MP_TAC EX_IMP THEN
  EXISTS_TAC `\(a:num,i':num,h':num,g':num,n':num,x':num,d':num).
     (a_sch:num->int64) i0 = word(pc + a) /\ (a_hash:num->int32) i0 = word h'
       /\
     (a_alg:num->int32) i0 = word g'` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`a:num`;`i':num`;`h':num`;`g':num`;`n':num`;`x':num`;
                         `d':num`] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["MEMT";"E1";"E2";"E3"] (CONJUNCTS th))) THEN
    SUBGOAL_THEN `~(a = data_s2n_null_sig_scheme)` (LABEL_TAC "NNA") THENL
     [DISCH_TAC THEN USE_THEN "NN0" MP_TAC THEN
      USE_THEN "E1" (fun e1 -> REWRITE_TAC[e1]) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "XEQ" (fun xe -> USE_THEN "XSCH" (fun xs ->
        USE_THEN "E1" (fun e1 -> ACCEPT_TAC(TRANS (TRANS xe xs) e1))));
      USE_THEN "NNA" ACCEPT_TAC;
      USE_THEN "NNA" (fun nna -> USE_THEN "MEMT" (fun memt ->
        ACCEPT_TAC(MP (CONV_RULE(DEPTH_CONV GEN_BETA_CONV)
          (MP (SPEC `(a:num,i':num,h':num,g':num,n':num,x':num,d':num)`
            (REWRITE_RULE[GSYM ALL_MEM] S2N_HCC_TAB_SCHEME_NZ)) memt)) nna)));
      DISCH_TAC THEN
      USE_THEN "LT3" (fun lt3 ->
        MP_TAC(MP (SPEC `(a_alg:num->int32) i0` S2N_HCC_PKEY_226) lt3)) THEN
      USE_THEN "E3" (fun e3 -> REWRITE_TAC[e3]) THEN ASM_REWRITE_TAC[]];
    USE_THEN "EX0" ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The suite chosen, for the scheme and the certificate (S2N_HCC_CHOSEN).    *)
(* ------------------------------------------------------------------------- *)

let S2N_HCC_FIELD_BYTES64 = prove
 (`!(a:int64) d k (s:armstate).
     read (memory :> bytes(a,104)) s = d /\ k + 8 <= 104
     ==> read (memory :> bytes64 (word_add a (word k))) s =
         word (s2n_sca_field_gcc13_O2 d k 8)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `104`; `d:num`; `k:num`; `s:armstate`]
    S2N_CHB_READ_BYTES64) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_sca_field_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_HCC_TAB_TLS13 = prove
 (`ALL (\(a,iana,auth,prf,minv).
          33 < minv
          ==> a = data_s2n_tls13_aes_128_gcm_sha256 \/
              a = data_s2n_tls13_aes_256_gcm_sha384 \/
              a = data_s2n_tls13_chacha20_poly1305_sha256)
       s2n_static_suites_gcc13_O2`,
  REWRITE_TAC[s2n_static_suites_gcc13_O2; ALL] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCC_SUITE_KEX = prove
 (`!pc imp hs12 sm12 (conn:int64) (s:armstate) (q:int64) csv.
     s2n_pol_closed pc conn s /\ s2n_srv_env pc imp hs12 sm12 s /\
     MEM q (s2n_pol_suite_list conn s) /\
     read (memory :> bytes(q,104)) s = csv /\
     33 < s2n_sca_field_gcc13_O2 csv 100 1
     ==> s2n_sca_kex_gcc13_O2 csv = word(pc + data_s2n_tls13_kex) /\
         read (memory :> bytes8 (word(pc + data_s2n_tls13_kex))) s = word 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                `conn:int64`; `s:armstate`; `q:int64`] S2N_HCC_SUITE_STATIC)
    THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `iana:num`
    (X_CHOOSE_THEN `auth:num` (X_CHOOSE_THEN `prf:num`
      (X_CHOOSE_THEN `minv:num` STRIP_ASSUME_TAC))))) THEN
  FIRST_X_ASSUM(LABEL_TAC "QA" o check (fun th ->
    try lhs(concl th) = `q:int64` with _ -> false)) THEN
  (* the bounds of the row *)
  MP_TAC S2N_HCC_TAB_BOUNDS THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(a:num,iana:num,auth:num,prf:num,minv:num)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  (* the minimum version of the row *)
  MP_TAC(SPECL [`q:int64`; `csv:num`; `100`; `s:armstate`]
    S2N_HCC_FIELD_BYTES8) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "F100") THEN
  SUBGOAL_THEN `s2n_sca_field_gcc13_O2 csv 100 1 = minv` (LABEL_TAC "E100")
  THENL
   [MATCH_MP_TAC S2N_HCC_WORD_INJ8 THEN REPEAT CONJ_TAC THENL
     [MP_TAC(SPECL [`csv:num`; `100`; `1`] S2N_HCC_FIELD_LT) THEN
      CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN ACCEPT_TAC;
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `33 < minv` (LABEL_TAC "M33") THENL
   [USE_THEN "E100" (fun e ->
      UNDISCH_TAC `33 < s2n_sca_field_gcc13_O2 csv 100 1` THEN
      REWRITE_TAC[e]);
    ALL_TAC] THEN
  (* the row is one of the three TLS 1.3 suites *)
  MP_TAC S2N_HCC_TAB_TLS13 THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(a:num,iana:num,auth:num,prf:num,minv:num)`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  USE_THEN "M33" (fun m -> DISCH_THEN(fun th -> MP_TAC(MP th m))) THEN
  DISCH_THEN(LABEL_TAC "ROW") THEN
  (* the relocated slots of the key exchange *)
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
                `s:armstate`] S2N_HCC_RELOCS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["R1";"R2";"R3";"C1";"C2";"C3"] (CONJUNCTS th))) THEN
  MP_TAC(SPECL [`q:int64`; `csv:num`; `32`; `s:armstate`]
    S2N_HCC_FIELD_BYTES64) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "F32") THEN
  SUBGOAL_THEN `read (memory :> bytes64 (word (pc + a + 32))) s =
                word (pc + data_s2n_tls13_kex)` (LABEL_TAC "RA") THENL
   [USE_THEN "ROW" (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    FIRST [USE_THEN "R1" ACCEPT_TAC; USE_THEN "R2" ACCEPT_TAC;
           USE_THEN "R3" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_sca_kex_gcc13_O2 csv = word(pc + data_s2n_tls13_kex)`
    (LABEL_TAC "KEX") THENL
   [REWRITE_TAC[s2n_sca_kex_gcc13_O2] THEN
    SUBGOAL_THEN `word_add q (word 32):int64 = word (pc + a + 32)`
      (LABEL_TAC "QW") THENL
     [USE_THEN "QA" (fun qa -> REWRITE_TAC[qa]) THEN CONV_TAC WORD_RULE;
      ALL_TAC] THEN
    USE_THEN "F32" (fun f -> USE_THEN "RA" (fun ra -> USE_THEN "QW" (fun qw ->
      ACCEPT_TAC(TRANS (SYM(REWRITE_RULE[qw] f)) ra))));
    ALL_TAC] THEN
  (* the ephemeral flag of the key exchange *)
  USE_THEN "KEX" (fun k -> REWRITE_TAC[k]) THEN
  UNDISCH_TAC `s2n_srv_env pc imp hs12 sm12 s` THEN
  REWRITE_TAC[s2n_srv_env] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["R0"; "H1"; "H2"; "H3"; "H4"; "H5"; "ST"; "CH"; "TABI"; "INIT"]
         (CONJUNCTS th))) THEN
  USE_THEN "TABI" (MP_TAC o CONJUNCT1 o CONJUNCT2 o
    REWRITE_RULE[s2n_lib_static_tab]) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(data_s2n_tls13_kex,1)`) THEN
  REWRITE_TAC[s2n_static_kexs_gcc13_O2; MEM; PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCC_CHOSEN = prove
 (S2N_HCC_CHOSEN_STMT,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "SUITES" o check (fun th ->
    is_forall(concl th) &&
    (try is_imp(snd(dest_forall(concl th))) with _ -> false) &&
    free_in `cs:num->int64` (concl th) && free_in `csv:num->num` (concl th) &&
    free_in `suites:int64` (concl th))) THEN
  FIRST_X_ASSUM(LABEL_TAC "EPH" o check (fun th ->
    is_forall(concl th) && free_in `eph:num->byte` (concl th))) THEN
  (* the list of the policy *)
  MP_TAC(SPECL [`conn:int64`; `s:armstate`; `config:int64`; `override:int64`;
    `cpolicy:int64`; `pol:int64`; `cp:int64`; `ncs:int16`; `suites:int64`]
    S2N_HCC_POL_SUITE_LIST) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "LIST") THEN
  SUBGOAL_THEN `!i. i < val (ncs:int16)
                    ==> MEM ((cs:num->int64) i) (s2n_pol_suite_list conn s)`
    (LABEL_TAC "MEMS") THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    USE_THEN "LIST" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(SPECL [`val (ncs:int16)`; `suites:int64`; `s:armstate`; `i:num`]
      S2N_HCC_POL_ARR_MEM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "SUITES" (fun th ->
      REWRITE_TAC[CONJUNCT1(MP (SPEC `i:num` th) (ASSUME `i < val
        (ncs:int16)`))]);
    ALL_TAC] THEN
  (* the suite chosen by the loop *)
  MP_TAC(SPECL [`pc:num`; `wire:int64`; `ccnt:int16`; `ncs:int16`; `av:byte`;
    `psk:int64`; `hm:int32`; `ex:byte`; `wcf:byte`; `em:num->int64`;
    `wm:num->int64`; `dc:num->int64`; `cs:num->int64`; `csv:num->num`;
    `svv:num->num`; `r:num->int32`; `b:num->byte`; `cr:num->int32`;
    `fs:num->int64`; `fc:num->int64`; `ciph:num->int64`; `boost:byte`;
    `v:int16`; `rafn:num->int64`; `cifn:num->int64`; `e:num->int16`;
    `p:int64`] S2N_HCC_PRCH_RES) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `~(av:byte = word 30)` (LABEL_TAC "AV30") THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
      try rhs(concl th) = `34` with _ -> false)) THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. s2n_sca_eff_gcc13_O2 av cs csv i = (cs:num->int64) i`
    (LABEL_TAC "EFF") THENL
   [GEN_TAC THEN USE_THEN "AV30" (fun a ->
      REWRITE_TAC[s2n_sca_eff_gcc13_O2; a]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. s2n_sca_effv_gcc13_O2 av csv svv i = (csv:num->num) i`
    (LABEL_TAC "EFFV") THENL
   [GEN_TAC THEN USE_THEN "AV30" (fun a ->
      REWRITE_TAC[s2n_sca_effv_gcc13_O2; a]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. s2n_sca_effv_gcc13_O2 (word 0:byte) csv svv i =
                    (csv:num->num) i`
    (LABEL_TAC "EFFV0") THENL
   [GEN_TAC THEN REWRITE_TAC[s2n_sca_effv_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  (* the indices j and k denote the same suite *)
  SUBGOAL_THEN `(p:int64) = (cs:num->int64) j` (LABEL_TAC "PJ") THENL
   [USE_THEN "EFF" (fun eff -> FIRST_ASSUM(fun th ->
      if (try lhs(concl th) = `p:int64` && rand(rand(concl th)) = `j:num`
          with _ -> false)
      then ACCEPT_TAC(REWRITE_RULE[eff] th) else failwith "no"));
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:int64) = (cs:num->int64) k` (LABEL_TAC "PK") THENL
   [USE_THEN "EFF" (fun eff -> FIRST_ASSUM(fun th ->
      if (try lhs(concl th) = `p:int64` && rand(rand(concl th)) = `k:num`
          with _ -> false)
      then ACCEPT_TAC(REWRITE_RULE[eff] th) else failwith "no"));
    ALL_TAC] THEN
  SUBGOAL_THEN `(csv:num->num) k = csv j` (LABEL_TAC "CSVK") THENL
   [USE_THEN "SUITES" (fun su ->
      USE_THEN "PJ" (fun pj -> USE_THEN "PK" (fun pk ->
      MP_TAC(CONJUNCT2(MP (SPEC `k:num` su) (ASSUME `k < val (ncs:int16)`)))
      THEN
      MP_TAC(CONJUNCT2(MP (SPEC `j:num` su) (ASSUME `j < val (ncs:int16)`)))
      THEN
      REWRITE_TAC[GSYM pj; GSYM pk] THEN
      DISCH_THEN(fun a -> DISCH_THEN(fun b ->
        ACCEPT_TAC(TRANS (SYM b) a)))))); ALL_TAC] THEN
  (* the suite is a TLS 1.3 suite *)
  SUBGOAL_THEN `33 < s2n_sca_field_gcc13_O2 ((csv:num->num) j) 100 1`
    (LABEL_TAC "V33") THENL
   [MP_TAC(ASSUME `(33 < val (av:byte) <=>
                    33 < s2n_sca_field_gcc13_O2 ((csv:num->num) k) 100
                      1)`) THEN
    USE_THEN "CSVK" (fun c -> REWRITE_TAC[c]) THEN
    FIRST_X_ASSUM(fun th -> if (try rhs(concl th) = `34` with _ -> false)
      then REWRITE_TAC[th] else failwith "no") THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  (* the fields of the suite in the static table *)
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
      `conn:int64`; `s:armstate`; `(cs:num->int64) j`; `(csv:num->num) j`]
      S2N_HCC_SUITE_ROW) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "MEMS" (fun th ->
        ACCEPT_TAC(MP (SPEC `j:num` th) (ASSUME `j < val (ncs:int16)`)));
      USE_THEN "SUITES" (fun th ->
        ACCEPT_TAC(CONJUNCT2(MP (SPEC `j:num` th)
          (ASSUME `j < val (ncs:int16)`))))];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  USE_THEN "V33" (fun v33 -> DISCH_THEN(fun th -> MP_TAC(MP th v33))) THEN
  DISCH_THEN(LABEL_TAC "ROW") THEN
  MP_TAC(SPECL [`pc:num`; `imp:string->int64`; `hs12:num`; `sm12:num`;
      `conn:int64`; `s:armstate`; `(cs:num->int64) j`; `(csv:num->num) j`]
      S2N_HCC_SUITE_KEX) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
      USE_THEN "MEMS" (fun th ->
        ACCEPT_TAC(MP (SPEC `j:num` th) (ASSUME `j < val (ncs:int16)`)));
      USE_THEN "SUITES" (fun th ->
        ACCEPT_TAC(CONJUNCT2(MP (SPEC `j:num` th)
          (ASSUME `j < val (ncs:int16)`))));
      USE_THEN "V33" ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["KX1"; "KX2"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `~(word (pc + data_s2n_tls13_kex):int64 = word 0)`
    (LABEL_TAC "NZ") THENL
   [DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
    SUBGOAL_THEN `(pc + data_s2n_tls13_kex) MOD 2 EXP 64 =
                  pc + data_s2n_tls13_kex` (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  (* the conclusion *)
  REWRITE_TAC[] THEN
  USE_THEN "EFFV" (fun e -> REWRITE_TAC[e]) THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "ROW" (fun th -> ACCEPT_TAC(CONJUNCT2(CONJUNCT2 th)));
    USE_THEN "KX1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "NZ" ACCEPT_TAC;
    USE_THEN "EPH" (fun eph -> USE_THEN "KX1" (fun kx1 -> USE_THEN "KX2" (fun
      kx2 -> USE_THEN "NZ" (fun nz -> USE_THEN "EFFV0" (fun e0 ->
      MP_TAC(SPEC `j:num` eph) THEN
      REWRITE_TAC[e0; kx1; kx2; nz] THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
      CONV_TAC WORD_BLAST)))))]);;

(* ------------------------------------------------------------------------- *)
(* The static regions of the choice (S2N_HCC_STATIC).                        *)
(* ------------------------------------------------------------------------- *)

let S2N_HCC_STATIC = prove
 (S2N_HCC_STATIC_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip
      ["PCB";"CLOSED";"ENV";"MSNE";"SEC";"P";"MEMP";"RA";"CVNZ";"CVALL";"SCH"]
         (CONJUNCTS th))) THEN
  USE_THEN "CLOSED" (fun cl ->
    MP_TAC(CONJUNCT1(REWRITE_RULE[s2n_pol_closed] cl))) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `p:int64`) THEN
  USE_THEN "MEMP" (fun m -> REWRITE_TAC[m]) THEN
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM; FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `i0:num`
    (X_CHOOSE_THEN `au:num` (X_CHOOSE_THEN `pr:num` (X_CHOOSE_THEN `mv:num`
    (fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["PEQ";"TUP"] (CONJUNCTS th)))))))) THEN
  MP_TAC(CONJUNCT1 S2N_HCC_TAB_ADDR) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(a:num,i0:num,au:num,pr:num,mv:num)`) THEN
  USE_THEN "TUP" (fun t -> REWRITE_TAC[t]) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(LABEL_TAC "ABD") THEN
  USE_THEN "ENV" (fun env ->
    let li = el 9 (CONJUNCTS (REWRITE_RULE[s2n_srv_env] env)) in
    let c7 = el 6 (CONJUNCTS (REWRITE_RULE[s2n_lib_init] li)) in
    MP_TAC c7) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(a:num,i0:num,au:num,pr:num,mv:num)`) THEN
  USE_THEN "TUP" (fun t -> REWRITE_TAC[t]) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST] THEN
  DISCH_THEN(LABEL_TAC "RAD") THEN
  USE_THEN "RA" (fun ra -> USE_THEN "PEQ" (fun peq ->
    LABEL_TAC "RA2" (REWRITE_RULE[peq; GSYM WORD_ADD; GSYM ADD_ASSOC] ra)))
      THEN
  USE_THEN "RAD" (fun rad -> USE_THEN "RA2" (fun ra2 ->
    MP_TAC(REWRITE_RULE[ra2] rad))) THEN
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM; FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `ar:num` (X_CHOOSE_THEN `lim:num`
    (fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["RPEQ";"RTUP"] (CONJUNCTS th))))) THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 S2N_HCC_TAB_ADDR))) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(ar:num,lim:num)`) THEN
  USE_THEN "RTUP" (fun t -> REWRITE_TAC[t]) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(LABEL_TAC "RBD") THEN
  USE_THEN "CVALL" (fun c -> MP_TAC(CONJUNCT1(REWRITE_RULE[ALL; LET_DEF;
    LET_END_DEF] c))) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  USE_THEN "CVNZ" (fun t -> REWRITE_TAC[t]) THEN
  DISCH_THEN(LABEL_TAC "CVM") THEN
  USE_THEN "CLOSED" (fun cl ->
    MP_TAC(CONJUNCT2(CONJUNCT2(REWRITE_RULE[s2n_pol_closed] cl)))) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `read (memory :> bytes64 (word_add conn (word 600)))
    s`) THEN
  USE_THEN "CVM" (fun m -> REWRITE_TAC[m]) THEN
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM; FST] THEN
  DISCH_THEN(X_CHOOSE_THEN `ac:num` (X_CHOOSE_THEN `ic:num`
    (X_CHOOSE_THEN `nc:num` (fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["CPEQ";"CTUP"] (CONJUNCTS th)))))) THEN
  MP_TAC(CONJUNCT1(CONJUNCT2 S2N_HCC_TAB_ADDR)) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `(ac:num,ic:num,nc:num)`) THEN
  USE_THEN "CTUP" (fun t -> REWRITE_TAC[t]) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(LABEL_TAC "CBD") THEN
  USE_THEN "SCH" (fun sc -> MP_TAC sc) THEN
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `asc:num` (X_CHOOSE_THEN `i1:num`
    (X_CHOOSE_THEN `h1:num` (X_CHOOSE_THEN `g1:num` (X_CHOOSE_THEN `n1:num`
    (X_CHOOSE_THEN `x1:num` (X_CHOOSE_THEN `d1:num`
    (fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["SPEQ";"SNN";"SH0";"SG0";"STUP"] (CONJUNCTS th)))))))))) THEN
  MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 S2N_HCC_TAB_ADDR))) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC
    `(asc:num,i1:num,h1:num,g1:num,n1:num,x1:num,d1:num)`) THEN
  USE_THEN "STUP" (fun t -> REWRITE_TAC[t]) THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(LABEL_TAC "SBD") THEN
  REWRITE_TAC[MEM_APPEND; s2n_fp_suite; s2n_fp_kex; s2n_fp_choice; s2n_fp_be16;
              MEM; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  USE_THEN "MSNE" (fun t -> REWRITE_TAC[t]) THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  USE_THEN "SEC" (fun sec -> USE_THEN "P" (fun p -> USE_THEN "PEQ" (fun peq ->
  USE_THEN "RPEQ" (fun rpeq -> USE_THEN "CPEQ" (fun cpeq ->
  USE_THEN "SPEQ" (fun speq ->
  REWRITE_TAC[sec; WORD_ADD_0; p; peq; GSYM WORD_ADD; GSYM ADD_ASSOC; rpeq;
    cpeq; speq; MEM])))))) THEN
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  EXISTS_TAC `word(pc + libs2n_data):int64` THEN EXISTS_TAC `205832` THEN
  (CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[MEM]]) THEN
  MATCH_MP_TAC S2N_HCC_CONTAINED_DATA THEN
  REPEAT CONJ_TAC THEN FIRST [USE_THEN "PCB" ACCEPT_TAC; ARITH_TAC;
    ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The second hello (S2N_HCC_RETRY, S2N_HCC_SAME).                           *)
(* ------------------------------------------------------------------------- *)

let s2n_hcc_rec_th t mn =
  TLS13_RFC_CONV_GCC13_O2
    (parse_term (Printf.sprintf
      "tls13_rfc_records_of_gcc13_O2 %d 0 \
       (SUB_LIST(0,%d) (tls13_handshake_row_gcc13_O2 %d))" t mn t));;

let s2n_hcc_len_th t =
  TLS13_RFC_CONV_GCC13_O2
    (parse_term (Printf.sprintf "LENGTH(tls13_handshake_gcc13_O2 %d)" t));;

let s2n_hcc_len_of t =
  int_of_string(string_of_term(rhs(concl(s2n_hcc_len_th t))));;

let s2n_hcc_table_for t =
  let n = s2n_hcc_len_of t in
  s2n_hcc_len_th t :: map (fun mn -> s2n_hcc_rec_th t mn) (0 -- (n-1));;

let S2N_HCC_TREC_DIST = distinctness "tls_server_record_event";;
let S2N_HCC_TREC_INJ = injectivity "tls_server_record_event";;
let S2N_HCC_TEV_DIST = distinctness "tls_server_event";;

let S2N_HCC_RETRY_ROWS = prove
 (`!(E:(tls_server_record_event option)list) (t:num) mn.
    (E = [SOME(HandshakeEvent RecvClientHello);
          SOME(HandshakeEvent SendHelloRetryRequest)] \/
     E = [SOME(HandshakeEvent RecvClientHello);
          SOME(HandshakeEvent SendHelloRetryRequest);
          SOME SendChangeCipherSpec]) /\
    (t = 35 \/ t = 51)
    ==> mn < LENGTH(tls13_handshake_gcc13_O2 t)
        ==> tls_opt_all (\rs. E = tls_no_rccs (MAP SOME rs))
              (tls13_rfc_records_of_gcc13_O2 t 0
                (SUB_LIST(0,mn) (tls13_handshake_row_gcc13_O2 t)))
            ==> t = 51 /\ 2 <= mn`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)
    (REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC)) THEN
  REWRITE_TAC[s2n_hcc_len_th 35; s2n_hcc_len_th 51] THEN
  SPEC_TAC(`mn:num`,`mn:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC(s2n_hcc_table_for 35 @ s2n_hcc_table_for 51 @
    [tls_opt_all; tls_no_rccs; MAP; FILTER; CONS_11; NOT_CONS_NIL;
     S2N_HCC_TREC_DIST; S2N_HCC_TREC_INJ; S2N_HCC_TEV_DIST; option_DISTINCT;
       option_INJ; ARITH;
     LENGTH]));;

let S2N_HCC_MSGS_NE = prove
 (`!(tr:tls_ev list). ~(tls_ev_msgs tr = [])
     ==> ~(tls_no_rccs (MAP tls_ev_event tr) = [])`,
  REWRITE_TAC[tls_no_rccs] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[tls_ev_msgs; MAP; FILTER] THEN
  STRUCT_CASES_TAC(ISPEC `h:tls_ev` (cases "tls_ev")) THENL
   [REWRITE_TAC[tls_ev_msgs] THEN
    SUBGOAL_THEN `~(tls_ev_event (EvMsg a0 a1) = SOME RecvChangeCipherSpec)`
     (fun th -> REWRITE_TAC[th; NOT_CONS_NIL]) THEN
    REWRITE_TAC[tls_ev_event] THEN
    MP_TAC(ISPEC `tls_server_event_of a0 a1` (cases "option")) THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[tls_opt_map; option_DISTINCT; option_INJ;
                    S2N_HCC_TREC_DIST; S2N_HCC_TREC_INJ];
    REWRITE_TAC[tls_ev_msgs] THEN BOOL_CASES_TAC `a:bool` THEN
    REWRITE_TAC[tls_ev_event; option_INJ; S2N_HCC_TREC_DIST;
                S2N_HCC_TREC_INJ; NOT_CONS_NIL] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let S2N_HCC_RD_IANA = prove
 (`!(q:int64) (csv:num) (s:armstate).
     read (memory :> bytes(q,104)) s = csv
     ==> s2n_rd_be16 (word_add q (word 24)) s = s2n_sca_iana_gcc13_O2 csv`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`q:int64`; `104`; `csv:num`; `24`; `s:armstate`]
    S2N_CHB_RD_BE16) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[s2n_sca_iana_gcc13_O2] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_HCC_RETRY = prove
 (S2N_HCC_RETRY_STMT,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_srv_fields_in; LET_DEF; LET_END_DEF] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  ABBREV_TAC `tw = read (memory :> bytes32 (word_add conn
    (word s2n_connection__handshake__handshake_type))) s0` THEN
  ABBREV_TAC `mw = read (memory :> bytes32 (word_add conn
    (word s2n_connection__handshake__message_number))) s0` THEN
  ABBREV_TAC `smw = read (memory :> bytes32 (word_add conn
    (word s2n_connection__handshake__state_machine))) s0` THEN
  DISCH_THEN(fun th ->
    let cs = CONJUNCTS th in
    let rec take k l = if k = 0 then [] else
      match l with [] -> [] | h::t -> h :: take (k - 1) t in
    MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
      (zip ["MODE";"NEG";"T256";"MN30";"PROG";"ROW2";"ROW0";"SENT";"NOCK"]
           (take 9 cs) @
       zip ["SHAPE";"MSNE"] (rev(take 2 (rev cs))))) THEN
  SUBGOAL_THEN `val (smw:int32) = 2` (LABEL_TAC "SM2") THENL
   [ASM_CASES_TAC `val (smw:int32) = 2` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    USE_THEN "PROG" MP_TAC THEN REWRITE_TAC[s2n_rel_progress] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_THEN SUBST_ALL_TAC THEN
    USE_THEN "MSNE" MP_TAC THEN REWRITE_TAC[tls_ev_msgs];
    ALL_TAC] THEN
  USE_THEN "ROW2" (fun r -> USE_THEN "SM2" (fun s2 ->
    MP_TAC(MP r s2))) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN(LABEL_TAC "TCASE") THEN
  USE_THEN "SM2" (fun s2 -> USE_THEN "PROG" (fun pr ->
    LABEL_TAC "PROG2" (REWRITE_RULE[s2n_rel_progress; s2] pr))) THEN
  USE_THEN "MSNE" (fun m -> MP_TAC(MATCH_MP S2N_HCC_MSGS_NE m)) THEN
  USE_THEN "SHAPE" (fun sh -> MP_TAC(REWRITE_RULE[S2N_HCP_TR_SHAPE] sh)) THEN
  DISCH_THEN(fun sh -> DISCH_THEN(fun ne ->
    LABEL_TAC "ECASE" (REWRITE_RULE[ne] sh))) THEN
  USE_THEN "ROW2" (fun r -> USE_THEN "SM2" (fun s2 ->
    LABEL_TAC "LENMW" (last (CONJUNCTS (MP r s2))))) THEN
  MP_TAC(SPECL [`tls_no_rccs (MAP tls_ev_event tr)`; `val (tw:int32)`;
                `val (mw:int32)`] S2N_HCC_RETRY_ROWS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST [USE_THEN "ECASE" ACCEPT_TAC;
                         USE_THEN "TCASE" ACCEPT_TAC];
    ALL_TAC] THEN
  USE_THEN "LENMW" (fun l -> DISCH_THEN(fun th -> MP_TAC(MP th l))) THEN
  USE_THEN "PROG2" (fun p -> DISCH_THEN(fun th -> MP_TAC(MP th p))) THEN
  STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `tw:int32` WORD_VAL) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_ACCEPT_TAC(WORD_BLAST `bit 4 (word 51:int32)`);
    ASM_ARITH_TAC]);;

let S2N_HCC_SAME = prove
 (S2N_HCC_SAME_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["SEC0";"OCS";"LA";"OLD";"SEC1";"P1";"CSV";"AV";"HT";"RETRY";"GUARD"]
         (CONJUNCTS th))) THEN
  X_GEN_TAC `sh:tls_server_hello` THEN DISCH_THEN(LABEL_TAC "SH") THEN
  SUBGOAL_THEN `~(ms:(byte list)list = [])` (LABEL_TAC "MSNE") THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `tls_ms_sh [] = SOME (sh:tls_server_hello)` THEN
    REWRITE_TAC[tls_ms_sh; tls_last_dec; option_DISTINCT];
    ALL_TAC] THEN
  SUBGOAL_THEN `la = tls_u16 (s2n_conn_suite conn s0)` (LABEL_TAC "LAOLD")
    THENL
   [REWRITE_TAC[s2n_conn_suite; WORD_ADD_0] THEN
    USE_THEN "SEC0" (fun t -> REWRITE_TAC[t]) THEN
    USE_THEN "OCS" (fun t -> REWRITE_TAC[t]) THEN
    REWRITE_TAC[S2N_CHB_RD_BE16_BYTELIST] THEN
    USE_THEN "LA" (fun t -> ACCEPT_TAC(SYM t));
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_conn_suite conn s = s2n_sca_iana_gcc13_O2 ((csv:num->num)
    j)`
    (LABEL_TAC "NEW") THENL
   [REWRITE_TAC[s2n_conn_suite; WORD_ADD_0] THEN
    USE_THEN "SEC1" (fun t -> REWRITE_TAC[t]) THEN
    USE_THEN "P1" (fun t -> REWRITE_TAC[t]) THEN
    MATCH_MP_TAC S2N_HCC_RD_IANA THEN USE_THEN "CSV" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(av0 = word 0:byte) /\ ~(av0 = word 30:byte)` (LABEL_TAC
    "AVNE") THENL
   [CONJ_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `val:byte->num`) THEN
    USE_THEN "AV" (fun a -> REWRITE_TAC[a]) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_sca_effv_gcc13_O2 av0 csv svv j = (csv:num->num) j`
    (LABEL_TAC "EFFV") THENL
   [REWRITE_TAC[s2n_sca_effv_gcc13_O2] THEN
    USE_THEN "AVNE" (fun a -> REWRITE_TAC[CONJUNCT2 a]);
    ALL_TAC] THEN
  SUBGOAL_THEN `val (s2n_connection_protocol_version_gcc13_O2 av0 mode cv1 sv1)
    = 34`
    (LABEL_TAC "PV") THENL
   [REWRITE_TAC[s2n_connection_protocol_version_gcc13_O2] THEN
    USE_THEN "AVNE" (fun a -> REWRITE_TAC[CONJUNCT1 a]) THEN
    USE_THEN "AV" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:int32. bit 4 (word_or x (word 16))` (LABEL_TAC "OR16") THENL
   [GEN_TAC THEN REWRITE_TAC[BIT_WORD_OR; DIMINDEX_32; ARITH] THEN DISJ2_TAC
     THEN
    MATCH_ACCEPT_TAC(WORD_BLAST `bit 4 (word 16:int32)`);
    ALL_TAC] THEN
  USE_THEN "RETRY" (fun r -> USE_THEN "MSNE" (fun m ->
    MP_TAC(MP r m))) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x) (zip
    ["BT0";"MNPOS";"MNLT"] (CONJUNCTS th))) THEN
  SUBGOAL_THEN `bit 4 (if ~(kd = 0 \/ kd = 1 \/ kd = 3)
                        then word_or (htype2:int32) (word 16) else htype2)`
    (LABEL_TAC "B4") THENL
   [COND_CASES_TAC THENL
     [USE_THEN "OR16" MATCH_ACCEPT_TAC;
      USE_THEN "HT" (DISJ_CASES_THEN SUBST1_TAC) THENL
       [USE_THEN "BT0" ACCEPT_TAC; USE_THEN "OR16" MATCH_ACCEPT_TAC]];
    ALL_TAC] THEN
  USE_THEN "GUARD" MP_TAC THEN
  USE_THEN "PV" (fun pv -> USE_THEN "B4" (fun b4 -> USE_THEN "MNPOS" (fun mp ->
    USE_THEN "MNLT" (fun ml -> USE_THEN "EFFV" (fun ef ->
    USE_THEN "NEW" (fun nw ->
      REWRITE_TAC[pv; b4; mp; ml; ef; GSYM nw; ARITH; NOT_CLAUSES;
                  AND_CLAUSES])))))) THEN
  USE_THEN "LAOLD" (fun lo -> REWRITE_TAC[lo]) THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_CHB_U16_INJ) THEN
  USE_THEN "OLD" (fun old -> USE_THEN "SH" (fun sh ->
    DISCH_THEN(fun eq -> ACCEPT_TAC(TRANS (MP (SPEC `sh:tls_server_hello` old)
      sh) eq)))));;

(* ------------------------------------------------------------------------- *)
(* The messages and the choices together (S2N_HCC_RECV).                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HCC_NOCERT_STMT =
 `!ms:(byte list)list. S2N_HCP_MS_SHAPE ms
     ==> ~(?m':byte list. MEM m' ms /\ ~(m' = []) /\ HD m' =
       tls_msg_certificate)`;;

let S2N_HCC_NOCERT = prove
 (S2N_HCC_NOCERT_STMT,
  GEN_TAC THEN REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th; MEM])
      (X_CHOOSE_THEN `c:byte list` (X_CHOOSE_THEN `h:byte list`
        (fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
          (zip ["MS2";"CNE";"CHD";"HNE";"HRR1"] (CONJUNCTS th)))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `m':byte list` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th -> if (try fst(dest_const(rator(rator(concl th)))) =
    "MEM"
                                    with _ -> false) then
        MP_TAC th else failwith "no") THEN
  USE_THEN "MS2" (fun t -> REWRITE_TAC[t; MEM]) THEN
  DISCH_THEN(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [USE_THEN "CHD" (fun chd -> FIRST_ASSUM(fun th ->
      if (try rand(concl th) = `tls_msg_certificate` with _ -> false)
      then MP_TAC(TRANS (SYM th) chd) else failwith "no")) THEN
    REWRITE_TAC[tls_msg_client_hello; tls_msg_certificate] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[];
    USE_THEN "HRR1" (fun h -> FIRST_ASSUM(fun th ->
      if (try rand(concl th) = `tls_msg_certificate` with _ -> false)
      then MP_TAC(TRANS (SYM th) (CONJUNCT2(MATCH_MP TLS_HRR_HD h))) else
        failwith "no")) THEN
    REWRITE_TAC[tls_msg_server_hello; tls_msg_certificate] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]]);;

let S2N_HCC_RECV = prove
 (S2N_HCC_RECV_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["TRACE";"SHAPE";"NOCK";"MSG";"CFG";"SEC";"PP";"SU";"PRFP";"GR";"SG";
          "SH";"SHARES"] (CONJUNCTS th))) THEN
  USE_THEN "SHAPE" (fun sh -> LABEL_TAC "NOCERT" (MATCH_MP S2N_HCC_NOCERT sh))
    THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `tls_ev_msgs (tr:tls_ev list)`;
      `m:byte list`; `ch:tls_client_hello`; `conn:int64`; `s:armstate`;
      `config:int64`] S2N_HCC_RECV_POST) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "MSG" ACCEPT_TAC;
      USE_THEN "NOCERT" ACCEPT_TAC;
      USE_THEN "CFG" ACCEPT_TAC;
      USE_THEN "SU" ACCEPT_TAC;
      USE_THEN "GR" ACCEPT_TAC;
      USE_THEN "SG" ACCEPT_TAC;
      USE_THEN "SH" ACCEPT_TAC;
      (* the PRF of the suite struct, through the secure parameters *)
      REWRITE_TAC[WORD_ADD_0] THEN
      USE_THEN "SEC" (fun t -> REWRITE_TAC[t]) THEN
      USE_THEN "PP" (fun t -> REWRITE_TAC[t]) THEN
      USE_THEN "PRFP" ACCEPT_TAC;
      (* the retry: the HelloRetryRequest and its group, no cookie, one
         share *)
      DISCH_TAC THEN
      MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ss:byte list`;
        `tr:tls_ev list`; `st:tls_server_state`] S2N_HCC_HRR_FACTS) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [USE_THEN "TRACE" ACCEPT_TAC; USE_THEN "SHAPE" ACCEPT_TAC;
          FIRST_ASSUM ACCEPT_TAC; USE_THEN "NOCK" ACCEPT_TAC];
        ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `m1:byte list` (X_CHOOSE_THEN `m2:byte list`
        (X_CHOOSE_THEN `hrr:tls_server_hello` (X_CHOOSE_THEN `g0:int16`
          STRIP_ASSUME_TAC)))) THEN
      MAP_EVERY EXISTS_TAC [`m1:byte list`; `m2:byte list`;
                            `hrr:tls_server_hello`; `g0:int16`] THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "SHARES" (fun t -> FIRST_ASSUM(fun ne -> ACCEPT_TAC(MP t ne)))];
    DISCH_THEN ACCEPT_TAC]);;
