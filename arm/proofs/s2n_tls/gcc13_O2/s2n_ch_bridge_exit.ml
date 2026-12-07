(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The ClientHello that the server receives is legal or in an exit class,    *)
(* and the choices stored by s2n_process_client_hello are legal for it       *)
(* (lemmas only, no machine code). The statement of the top-level theorem    *)
(* for the receive handler of the ClientHello asks, when the call returns    *)
(* 0, for tls_srv_ch_ok (the hello is in scope, servable and, for the        *)
(* second one after a HelloRetryRequest, an update of the first              *)
(* (tls_ch_after_hrr)) and for s2n_int_choice (the suite, the group, the     *)
(* signature scheme and the certificate that the connection stores are       *)
(* legal: tls_suite_legal, tls_group_legal, tls_cert_legal for the hello     *)
(* just received, and the suite of an earlier HelloRetryRequest is the       *)
(* same). S2N_CHB_RECV_POST gives that from the legality of the stored       *)
(* choices (the lemmas of s2n_ch_bridge_suite.ml, _group.ml and _cert.ml)    *)
(* or the exit classes of tls_exit_ch: X1, the hello is not in scope (no     *)
(* TLS 1.3 offered, or early_data or quic_transport_parameters), which the   *)
(* proof takes as a case split, so that nothing needs to be shown about      *)
(* the extensions of the hello then; X2, no signature_algorithms that the    *)
(* RFC decodes; X3, no supported_groups, or an empty list; X5, the second    *)
(* hello has no key_share, or its only share is for a group other than the   *)
(* HelloRetryRequest's. What remains is the second hello with a share for    *)
(* the group g0 of the HelloRetryRequest and the HelloRetryRequest's         *)
(* cookie echoed (the HelloRetryRequest of the library has none:             *)
(* tls_hrr_cookie = NONE is a hypothesis). The hypothesis about the shares   *)
(* of the second hello is that its key_share is absent or has exactly one    *)
(* share: s2n_client_key_share_recv reports an error for a retried           *)
(* handshake and any other number of shares, so that a successful call       *)
(* gives it (a hello with an empty list or with two or more shares, none     *)
(* for g0, is neither tls_ch_after_hrr nor X5). The lemmas before it: the    *)
(* last ClientHello and the last ServerHello of the messages with the new    *)
(* hello appended (S2N_CHB_MS_CH_APPEND, S2N_CHB_MS_SH_APPEND),              *)
(* s2n_rel_choice for the appended messages (S2N_CHB_REL_CHOICE_OF),         *)
(* s2n_int_choice for the values that the connection stores                  *)
(* (S2N_CHB_INT_CHOICE: the suite at conn + 176, the curve at conn + 600,    *)
(* the scheme at conn + 1416 and the chain and key at conn + 1432) and       *)
(* tls_ch_servable from legal choices (S2N_CHB_SERVABLE_OF).                 *)
(* ========================================================================= *)

needs "common/tls13_server_policy.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/toplevel_internal.ml";;

(* ------------------------------------------------------------------------- *)
(* PART 1. The messages with the new ClientHello appended.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CHB_ORELSE_NONE = prove
 (`!(x:A option). tls_orelse x NONE = x`,
  GEN_TAC THEN MP_TAC(ISPEC `x:A option` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_orelse]);;

let S2N_CHB_ORELSE_ASSOC = prove
 (`!(a:A option) b c. tls_orelse (tls_orelse a b) c =
                      tls_orelse a (tls_orelse b c)`,
  GEN_TAC THEN MP_TAC(ISPEC `a:A option` (cases "option")) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[tls_orelse]);;

(* S2N_CHB_LAST_DEC_APPEND: the last decode of a list of messages with a     *)
(* message appended.                                                         *)
let S2N_CHB_LAST_DEC_APPEND = prove
 (`!(f:byte list->A option) ms m.
     tls_last_dec f (APPEND ms [m]) = tls_orelse (f m) (tls_last_dec f ms)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN X_GEN_TAC `m:byte list` THEN
  REWRITE_TAC[APPEND; tls_last_dec; tls_orelse; S2N_CHB_ORELSE_NONE] THEN
  ASM_REWRITE_TAC[S2N_CHB_ORELSE_ASSOC]);;

(* S2N_CHB_MSG_CH_TYPE: a message that decodes as a ClientHello has the      *)
(* handshake type of a ClientHello.                                          *)
let S2N_CHB_MSG_CH_TYPE = prove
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

(* S2N_CHB_MS_CH_APPEND: the last ClientHello of the messages with a         *)
(* ClientHello appended is that ClientHello.                                 *)
let S2N_CHB_MS_CH_APPEND = prove
 (`!ms m (ch:tls_client_hello).
     tls_msg_ch m = SOME ch ==> tls_ms_ch (APPEND ms [m]) = SOME ch`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_ms_ch; S2N_CHB_LAST_DEC_APPEND] THEN
  ASM_REWRITE_TAC[tls_orelse]);;

(* S2N_CHB_MS_SH_APPEND: appending a ClientHello does not change the last    *)
(* ServerHello or HelloRetryRequest.                                         *)
let S2N_CHB_MS_SH_APPEND = prove
 (`!ms m (ch:tls_client_hello).
     tls_msg_ch m = SOME ch ==> tls_ms_sh (APPEND ms [m]) = tls_ms_sh ms`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[tls_ms_sh; S2N_CHB_LAST_DEC_APPEND] THEN
  SUBGOAL_THEN `tls_dec_typed tls_msg_server_hello tls_get_server_hello m =
                NONE` (fun th -> REWRITE_TAC[th; tls_orelse]) THEN
  FIRST_ASSUM(X_CHOOSE_TAC `body:byte list` o
    MATCH_MP S2N_CHB_MSG_CH_TYPE) THEN
  REWRITE_TAC[tls_dec_typed] THEN
  ASM_REWRITE_TAC[tls_dec_typed_aux; tls_msg_client_hello;
                  tls_msg_server_hello] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]);;

(* S2N_CHB_REL_CHOICE_OF: legal choices for the hello, with the suite of     *)
(* an earlier ServerHello or HelloRetryRequest the same, give                *)
(* s2n_rel_choice for the messages with the hello appended.                  *)
let S2N_CHB_REL_CHOICE_OF = prove
 (`!cfg ms m (ch:tls_client_hello) (cs:int16) (g:int16) (cert:tls_cert)
    (sg:int16).
     tls_msg_ch m = SOME ch /\ tls_suite_legal cfg ch cs /\
     tls_group_legal cfg ch g /\ tls_cert_legal cfg ch cert sg /\
     (!sh. tls_ms_sh ms = SOME sh ==> tls_sh_suite sh = cs)
     ==> s2n_rel_choice cfg (APPEND ms [m]) cs g cert sg`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_rel_choice] THEN DISCH_TAC THEN
  EXISTS_TAC `ch:tls_client_hello` THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP S2N_CHB_MS_CH_APPEND th;
                                    MATCH_MP S2N_CHB_MS_SH_APPEND th]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PART 2. The choices stored in the connection.                             *)
(* ------------------------------------------------------------------------- *)

(* S2N_CHB_INT_CHOICE: s2n_int_choice for the messages with the hello        *)
(* appended, from the legality of the suite (conn + 176), the code of the    *)
(* curve at conn + 600, the code of the scheme at conn + 1416 and a          *)
(* certificate of the configuration at conn + 1432.                          *)
let S2N_CHB_INT_CHOICE = prove
 (`!cfg conn ms m (ch:tls_client_hello) (s:armstate) (config:int64).
     tls_msg_ch m = SOME ch /\
     read (memory :> bytes64 (word_add conn (word 8))) s = config /\
     tls_suite_legal cfg ch (s2n_conn_suite conn s) /\
     tls_group_legal cfg ch
       (read (memory :> bytes16
         (read (memory :> bytes64 (word_add conn (word 600))) s)) s) /\
     EX (\cert. tls_cert_legal cfg ch cert
           (read (memory :> bytes16
             (read (memory :> bytes64 (word_add conn (word 1416))) s)) s))
        (s2n_certs_at (s2n_default_certs config s) (tls_cfg_certs cfg)
           (read (memory :> bytes64 (word_add conn (word 1432))) s)) /\
     (!sh. tls_ms_sh ms = SOME sh
           ==> tls_sh_suite sh = s2n_conn_suite conn s)
     ==> s2n_int_choice cfg conn (APPEND ms [m]) s`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["MSG";"CFG";"SU";"GR";"CE";"SH"] (CONJUNCTS th))) THEN
  REWRITE_TAC[s2n_int_choice; LET_DEF; LET_END_DEF; ADD_0] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN DISCH_TAC THEN
  USE_THEN "CFG" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "CE" (fun ce -> MP_TAC(REWRITE_RULE[GSYM EX_MEM] ce)) THEN
  REWRITE_TAC[GSYM EX_MEM] THEN
  DISCH_THEN(X_CHOOSE_THEN `cert:tls_cert` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `cert:tls_cert` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_CHB_REL_CHOICE_OF THEN
  EXISTS_TAC `ch:tls_client_hello` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* PART 3. The hello is servable, and in scope, servable and an update of    *)
(* the first hello, or in an exit class.                                     *)
(* ------------------------------------------------------------------------- *)

(* S2N_CHB_SERVABLE_OF: a legal suite, group and certificate with a legal    *)
(* scheme make the hello servable.                                           *)
let S2N_CHB_SERVABLE_OF = prove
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

(* S2N_CHB_CH_OK_OR_EXIT: the hello is in an exit class of tls_exit_ch, or   *)
(* it is in scope, servable and, if it is the second one, an update of the   *)
(* first, and it has supported_groups and signature_algorithms lists.        *)
let S2N_CHB_CH_OK_OR_EXIT = prove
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
      `g:int16`; `cert:tls_cert`; `sg:int16`] S2N_CHB_SERVABLE_OF) THEN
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

(* S2N_CHB_EXIT_AT_MEM: a certificate at the default slots with a given      *)
(* pointer is a certificate of the configuration (as S2N_CHB_CERTS_AT_MEM    *)
(* of s2n_ch_bridge_cert.ml).                                                *)
let S2N_CHB_EXIT_AT_MEM = prove
 (`!defs (certs:tls_cert list) (p:int64) (c:tls_cert).
     MEM c (s2n_certs_at defs certs p) ==> MEM c certs`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_certs_at; MEM] THEN
  X_GEN_TAC `certs:tls_cert list` THEN
  MP_TAC(ISPEC `certs:tls_cert list` (cases "list")) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[s2n_certs_at; MEM] THEN
  X_GEN_TAC `p:int64` THEN X_GEN_TAC `c:tls_cert` THEN
  COND_CASES_TAC THEN REWRITE_TAC[MEM] THEN
  ASM_MESON_TAC[]);;

(* S2N_CHB_RECV_POST: the hello is in an exit class or the receive           *)
(* handler's post holds: tls_srv_ch_ok and s2n_int_choice for the messages   *)
(* with the hello appended.                                                  *)
let S2N_CHB_RECV_POST = prove
 (`!P cfg (ms:(byte list)list) m (ch:tls_client_hello) conn (s:armstate)
    (config:int64).
     tls_msg_ch m = SOME ch /\
     read (memory :> bytes64 (word_add conn (word 8))) s = config /\
     tls_suite_legal cfg ch (s2n_conn_suite conn s) /\
     (!gs. tls_ch_groups ch = SOME gs
           ==> tls_group_legal cfg ch
                 (read (memory :> bytes16
                   (read (memory :> bytes64
                     (word_add conn (word 600))) s)) s)) /\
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
          s2n_int_choice cfg conn (APPEND ms [m]) s)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun (n,x) -> LABEL_TAC n x)
    (zip ["MSG";"CFG";"SU";"GR";"SG";"SH";"HRR"] (CONJUNCTS th))) THEN
  MP_TAC(SPECL [`P:tls_prims`; `cfg:tls_cfg`; `ms:(byte list)list`;
    `ch:tls_client_hello`; `s2n_conn_suite conn s`;
    `read (memory :> bytes16 (read (memory :> bytes64
        (word_add conn (word 600))) s)) s:int16`;
    `read (memory :> bytes16 (read (memory :> bytes64
        (word_add conn (word 1416))) s)) s:int16`]
    S2N_CHB_CH_OK_OR_EXIT) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [USE_THEN "SU" ACCEPT_TAC;
      USE_THEN "GR" ACCEPT_TAC;
      X_GEN_TAC `ss:int16 list` THEN DISCH_TAC THEN
      USE_THEN "SG" (fun sg -> MP_TAC(MP (SPEC `ss:int16 list` sg)
        (ASSUME `tls_ch_sigalgs ch = SOME ss`))) THEN
      REWRITE_TAC[GSYM EX_MEM] THEN
      DISCH_THEN(X_CHOOSE_THEN `cert:tls_cert` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `cert:tls_cert` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_CHB_EXIT_AT_MEM THEN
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
  MATCH_MP_TAC S2N_CHB_INT_CHOICE THEN EXISTS_TAC `ch:tls_client_hello` THEN
  EXISTS_TAC `config:int64` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [USE_THEN "GR" (fun gr -> USE_THEN "GS" (fun gs ->
      ACCEPT_TAC(MP (SPEC `gs:int16 list` gr) gs)));
    USE_THEN "SG" (fun sg -> USE_THEN "SS" (fun ss ->
      ACCEPT_TAC(MP (SPEC `ss:int16 list` sg) ss)))]);;
