(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_KT_INST_VERS of s2n_chv2_kt_inst_vers_spec.ml: the scope of  *)
(* the handler says that the hello offers TLS 1.3 (tls_ch_in_scope: 0x0304   *)
(* is among the versions that tls_get_supported_versions_client decodes);    *)
(* the decoder of the image accepts the same data (S2N_CHB_VERSIONS), so     *)
(* that the data of the extension 43 decode to a list of versions with       *)
(* 0x0304. The stages of S2N_KT_INST_PRES (s2n_chv2_kt_inst_pres_proof.ml)   *)
(* give the hypotheses of the hello; the last stage is the scope lemma.      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_vers_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_pres_proof.ml";;

let S2N_KT_SCOPE4 = prove
 (`!P cfg ms (body:byte list) hv hr hsid hcs hcm hes hrest.
     s2n_get_client_hello_gcc13_O2 body =
       SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
     LENGTH body < 2 EXP 24 /\
     ~tls_exit_msg P cfg ms (tls_handshake (word 1:byte,body))
     ==> ?es d vs. hes = SOME es /\
                   tls_find_ext (word 43:int16) es = SOME(d:byte list) /\
                   s2n_get_supported_versions_gcc13_O2 d =
                     SOME(vs:int16 list,[]) /\
                   MEM (word 0x0304:int16) vs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `tls_ch_in_scope (ClientHello hv hr hsid hcs [word 0] hes)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`body:byte list`;
                  `ClientHello hv hr hsid hcs hcm hes`;
                  `hrest:byte list`] S2N_CHB_MSG_CH_HS) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[tls_handshake_wf; tls_bounded] THEN
        ASM_ARITH_TAC;
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[tls_ch_repair] THEN DISCH_TAC THEN
    UNDISCH_TAC `~tls_exit_msg P cfg ms (tls_handshake (word 1:byte,body))`
      THEN
    REWRITE_TAC[tls_exit_msg; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC
      `ClientHello hv hr hsid hcs [word 0] hes`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[tls_exit_ch; DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `tls_ch_in_scope (ClientHello hv hr hsid hcs [word 0] hes)` THEN
  REWRITE_TAC[tls_ch_in_scope] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(ISPEC `tls_ch_versions (ClientHello hv hr hsid hcs [word 0] hes)`
    (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x:int16 list` ASSUME_TAC)) THENL
   [ASM_REWRITE_TAC[tls_opt_mem];
    ASM_REWRITE_TAC[tls_opt_mem] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ClientHello hv hr hsid hcs [word 0] hes`;
                  `x:int16 list`] S2N_CHB_VERSIONS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:byte list` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `hes:tls_exts option` (cases "option")) THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `es:tls_exts` ASSUME_TAC)) THENL
     [UNDISCH_TAC `tls_ch_ext (ClientHello hv hr hsid hcs [word 0] hes)
                    tls_ext_supported_versions = SOME(d:byte list)` THEN
      ASM_REWRITE_TAC[tls_ch_ext; distinctness "option"];
      MAP_EVERY EXISTS_TAC [`es:tls_exts`; `d:byte list`; `x:int16 list`] THEN
      UNDISCH_TAC `tls_ch_ext (ClientHello hv hr hsid hcs [word 0] hes)
                    tls_ext_supported_versions = SOME(d:byte list)` THEN
      ASM_REWRITE_TAC[tls_ch_ext; tls_ext_supported_versions]]]);;

let s2n_kt_vers_final : tactic =
  MP_TAC(SPECL [`P:tls_prims`; `cfgr:tls_cfg`;
                `tls_ev_msgs (tls_g_tr g)`; `body:byte list`;
                `hv:int16`; `hr:byte list`; `hsid:byte list`;
                `hcs:int16 list`; `hcm:byte list`; `hes:tls_exts option`;
                `hrest:byte list`] S2N_KT_SCOPE4) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(fun lb -> if concl lb = `(l:byte list) = body` then
        FIRST_ASSUM(fun dec ->
          if concl dec = `s2n_get_client_hello_gcc13_O2 (l:byte list) =
            SOME(ClientHello hv hr hsid hcs hcm hes,hrest)`
          then ACCEPT_TAC(REWRITE_RULE[lb] dec) else NO_TAC)
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN ACCEPT_TAC];;

let s2n_kt_vers_stages =
  s2n_kt_pres_prefix @
  ["intro2", s2n_kt_pres_intro2;
   "kemx", S2N_KT_EXPAND_ALL_TAC;
   "scope", s2n_kt_vers_final];;

let S2N_KT_INST_VERS =
  let th = prove(S2N_KT_INST_VERS_STMT,
                 EVERY (map snd s2n_kt_vers_stages)) in
  fun () -> th;;
