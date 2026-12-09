(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of S2N_KT_INST_PRES of s2n_chv2_kt_inst_pres_spec.ml: the table of  *)
(* the parse (S2N_CHV2_PEL) says, for a type t that the library supports,    *)
(* that its entry has a data pointer exactly if the extension list es of the *)
(* hello has an extension of that type (S2N_KT_PRES_IFF: from the entry of   *)
(* the table at the id of t, which is zero if the type is not in es, and the *)
(* pointer into the message if it is). The scope facts (S2N_KT_SCOPE3) come  *)
(* from the fact that the message is not an exit of the machine, as those of *)
(* S2N_KT_SCOPE2 of s2n_chv2_kt_inst_proof.ml, whose stages the proof reuses.*)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_pres_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_proof.ml";;

(* ----------------------------------------------------------------------- *)
(* The lemmas about the table of the parse.                                *)
(* ----------------------------------------------------------------------- *)

let S2N_KT_IANA_15 = prove
 (`S2N_KT_IANA 15 = word 57`,
  REWRITE_TAC[S2N_KT_IANA] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[]);;

let S2N_KT_IANA_19 = prove
 (`S2N_KT_IANA 19 = word 41`,
  REWRITE_TAC[S2N_KT_IANA] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[]);;

let S2N_KT_ABSENT = prove
 (`!c0 ccx es md B0 t.
     S2N_CHV2_PEL c0 2808 (word_add md (word B0)) es /\
     S2N_KT_SAME [(162,2);(600,8)] c0 ccx /\
     MEM t s2n_supported_extensions_gcc13_O2 /\ tls_find_ext t es = NONE
     ==> s2n_elp_pdata_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
          (s2n_extension_id_gcc13_O2 t) = word 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPECL [`c0:num`; `2808`; `word_add md (word B0):int64`;
                `es:tls_exts`; `t:int16`] S2N_KT_PEL2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `t:int16` S2N_CHB_ID_MEM) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`c0:num`; `ccx:num`; `32 * s2n_extension_id_gcc13_O2 t`;
                `8`] S2N_KT_PT_BYTES) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC;
                    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]; ALL_TAC] THEN
  REWRITE_TAC[s2n_elp_pdata_gcc13_O2] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP S2N_KT_ZERO_SUB8 th)) THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let S2N_KT_PRES_IFF = prove
 (`!c0 ccx es md B0 j.
     S2N_CHV2_PEL c0 2808 (word_add md (word B0)) es /\
     S2N_KT_SAME [(162,2);(600,8)] c0 ccx /\
     val md + B0 + LENGTH(tls_list tls_extension es) < 2 EXP 64 /\ j < 20
     ==> (S2N_KT_PRES (s2n_elp_bytes_gcc13_O2 ccx 2808 704) j <=>
          ~(tls_find_ext (S2N_KT_IANA j) es = NONE))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(SPEC `j:num` S2N_KT_SUPP) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `tls_find_ext (S2N_KT_IANA j) es = NONE` THENL
   [SUBGOAL_THEN
     `s2n_elp_pdata_gcc13_O2 (s2n_elp_bytes_gcc13_O2 ccx 2808 704)
       (s2n_extension_id_gcc13_O2 (S2N_KT_IANA j)) = word 0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC(SPECL [`c0:num`; `ccx:num`; `es:tls_exts`; `md:int64`;
                          `B0:num`; `S2N_KT_IANA j`] S2N_KT_ABSENT) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[S2N_KT_PRES];
    MP_TAC(ISPEC `tls_find_ext (S2N_KT_IANA j) es` (cases "option")) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `dd:byte list` ASSUME_TAC) THEN
    MP_TAC(SPECL [`c0:num`; `ccx:num`; `es:tls_exts`; `md:int64`; `B0:num`;
                  `S2N_KT_IANA j`; `dd:byte list`] S2N_KT_PRES_OF_FIND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[S2N_KT_PRES; distinctness "option"]]);;

let S2N_KT_SCOPE3 = prove
 (`!P cfg ms (body:byte list) hv hr hsid hcs hcm hes hrest.
     s2n_get_client_hello_gcc13_O2 body =
       SOME(ClientHello hv hr hsid hcs hcm hes,hrest) /\
     LENGTH body < 2 EXP 24 /\
     ~tls_exit_msg P cfg ms (tls_handshake (word 1:byte,body))
     ==> ?es. hes = SOME es /\ ~(tls_find_ext (word 43) es = NONE) /\
              tls_find_ext (word 42) es = NONE /\
              tls_find_ext (word 57) es = NONE /\
              tls_find_ext (word 41) es = NONE`,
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
  MP_TAC(ISPEC `hes:tls_exts option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `es:tls_exts` SUBST_ALL_TAC)) THENL
   [UNDISCH_TAC `tls_ch_in_scope (ClientHello hv hr hsid hcs [word 0] NONE)`
    THEN REWRITE_TAC[tls_ch_in_scope; tls_ch_ext; tls_ch_versions;
                     tls_ext_supported_versions; tls_opt_decode; tls_opt_mem];
    EXISTS_TAC `es:tls_exts` THEN REWRITE_TAC[] THEN
    UNDISCH_TAC
      `tls_ch_in_scope (ClientHello hv hr hsid hcs [word 0] (SOME es))` THEN
    REWRITE_TAC[tls_ch_in_scope; tls_ch_ext; tls_ch_versions;
                tls_ext_early_data; tls_ext_pre_shared_key;
                tls_ext_supported_versions] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN
    UNDISCH_TAC `tls_opt_mem (word 0x0304:int16)
       (tls_opt_decode tls_get_supported_versions_client
          (tls_find_ext (word 43) es))` THEN
    ASM_REWRITE_TAC[tls_opt_decode; tls_opt_mem]]);;

let S2N_KT_PRES_PURE2 = prove
 (`!(c0e:num) (c0:num) (cci:num) (ccx:num) (md:int64) (l:byte list)
   (wc:int32) (fl8:byte) hv hr hsid hcs hcm hrest (es:tls_exts) (b:bool)
   v1 v2 (nn:num).
   LENGTH l = nn /\
   val md + nn < 2 EXP 64 /\
   s2n_get_client_hello_gcc13_O2 l =
   SOME(ClientHello hv hr hsid hcs hcm (SOME es),hrest) /\
   S2N_CHV2_PARSED c0e c0 md nn wc fl8
    (ClientHello hv hr hsid hcs hcm (SOME es)) /\
   cci = (if b then c0
          else s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,v1]) /\
   ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,v2]
   ==> !j. j < 20
           ==> (S2N_KT_PRES (s2n_elp_bytes_gcc13_O2 ccx 2808 704) j <=>
                ~(tls_find_ext (S2N_KT_IANA j) es = NONE))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && rand(concl th) = `nn:num`)) THEN
  SUBGOAL_THEN
   `LENGTH(l:byte list) =
    (40 + LENGTH(hsid:byte list) + 2 * LENGTH(hcs:int16 list) +
     LENGTH(hcm:byte list)) +
    LENGTH(tls_list tls_extension (es:tls_exts)) + LENGTH(hrest:byte list)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [`l:byte list`; `hv:int16`; `hr:byte list`;
                        `hsid:byte list`; `hcs:int16 list`; `hcm:byte list`;
                        `es:tls_exts`; `hrest:byte list`] S2N_KT_HELLO_LEN)
                          THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `S2N_CHV2_PEL (c0:num) 2808
      (word_add (md:int64) (word(40 + LENGTH(hsid:byte list) +
         2 * LENGTH(hcs:int16 list) + LENGTH(hcm:byte list)))) (es:tls_exts)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t ->
       is_const t && fst(dest_const t) = "S2N_CHV2_PARSED")) (concl th)))
         THEN
    REWRITE_TAC[S2N_CHV2_PARSED; S2N_CHV2_FIELDS] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
    REWRITE_TAC[injectivity "option"; distinctness "option"] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `es:tls_exts`) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `S2N_KT_SAME [(162,2);(600,8)] c0 ccx` ASSUME_TAC THENL
   [MATCH_MP_TAC(SPECL [`c0:num`; `cci:num`; `ccx:num`; `b:bool`; `v1:num`;
                        `v2:num`] S2N_KT_CCX_SAME) THEN
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC(SPECL [`c0:num`; `ccx:num`; `es:tls_exts`; `md:int64`;
    `40 + LENGTH(hsid:byte list) + 2 * LENGTH(hcs:int16 list) +
     LENGTH(hcm:byte list)`; `j:num`] S2N_KT_PRES_IFF) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `val(md:int64) + LENGTH(l:byte list) < 2 EXP 64` THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) &&
      lhs(concl th) = `LENGTH(l:byte list)` then SUBST1_TAC th
      else NO_TAC) THEN
  ARITH_TAC);;

(* ----------------------------------------------------------------------- *)
(* The stages of the instance lemma.                                       *)
(* ----------------------------------------------------------------------- *)

let s2n_kt_pres_scope : tactic =
  SUBGOAL_THEN
     `?es. hes = SOME es /\ ~(tls_find_ext (word 43) es = NONE) /\
           tls_find_ext (word 42) es = NONE /\
           tls_find_ext (word 57) es = NONE /\
           tls_find_ext (word 41) es = NONE` (LABEL_TAC "scope") THENL
     [MP_TAC(SPECL [`P:tls_prims`; `cfgr:tls_cfg`;
                    `tls_ev_msgs (tls_g_tr g)`; `body:byte list`;
                    `hv:int16`; `hr:byte list`; `hsid:byte list`;
                    `hcs:int16 list`; `hcm:byte list`;
                    `hes:tls_exts option`; `hrest:byte list`] S2N_KT_SCOPE3)
                      THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [FIRST_ASSUM(fun lb -> if concl lb = `(l:byte list) = body` then
            FIRST_ASSUM(fun dec ->
              if concl dec = `s2n_get_client_hello_gcc13_O2 (l:byte list) =
                SOME(ClientHello hv hr hsid hcs hcm hes,hrest)`
              then ACCEPT_TAC(REWRITE_RULE[lb] dec) else NO_TAC)
          else NO_TAC);
          FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC];
        DISCH_THEN ACCEPT_TAC];
      ALL_TAC];;

let s2n_kt_pres_intro2 =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `c0:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  DISCH_TAC;;

let s2n_kt_pres_choose : tactic =
  USE_THEN "scope" (X_CHOOSE_THEN `es:tls_exts` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `hes:tls_exts option`));;

let s2n_kt_pres_pure_tac : tactic = fun (asl,w) ->
  let parsed = s2n_kt_find_asm asl (s2n_kt_head_is "S2N_CHV2_PARSED") in
  let pargs = snd(strip_comb(concl parsed)) in
  let c0e = el 0 pargs and c0 = el 1 pargs and md = el 2 pargs
  and nn = el 3 pargs and wc = el 4 pargs and fl8 = el 5 pargs
  and hello = el 6 pargs in
  let hargs = snd(strip_comb hello) in
  let hv = el 0 hargs and hr = el 1 hargs and hsid = el 2 hargs
  and hcs = el 3 hargs and hcm = el 4 hargs in
  let cci_eq = s2n_kt_find_asm asl (fun c -> is_eq c && lhs c = `cci:num`) in
  let ccx_eq = s2n_kt_find_asm asl (fun c -> is_eq c && lhs c = `ccx:num`) in
  let (b,(_,x1)) = dest_cond (rhs(concl cci_eq)) in
  let v1 = snd(dest_pair(snd(dest_pair(hd(dest_list(last(snd(strip_comb
    x1))))))))
  in
  let v2 = snd(dest_pair(snd(dest_pair(hd(dest_list(last(snd(strip_comb
             (rhs(concl ccx_eq))))))))))
  in
  let th = SPECL [c0e; c0; `cci:num`; `ccx:num`; md; `l:byte list`; wc; fl8;
                  hv; hr; hsid; hcs; hcm; `hrest:byte list`; `es:tls_exts`;
                  b; v1; v2; nn] S2N_KT_PRES_PURE2 in
  MP_TAC th (asl,w);;

let s2n_kt_pres_ants : tactic =
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "pres");;

let s2n_kt_pres_final : tactic =
  REWRITE_TAC[tls_ch_repair; tls_ch_ext] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "pres" ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    USE_THEN "pres" (MP_TAC o SPEC `15`) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[S2N_KT_IANA_15; S2N_KT_PRES] THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]) THEN NO_TAC;
    USE_THEN "pres" (MP_TAC o SPEC `19`) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[S2N_KT_IANA_19; S2N_KT_PRES] THEN
    DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]) THEN NO_TAC];;

let s2n_kt_pres_prefix =
  map (fun (n,t) -> if n = "intro" then (n, REPEAT GEN_TAC) else (n,t))
      s2n_kt_st_prefix;;

let s2n_kt_pres_stages =
  s2n_kt_pres_prefix @
  ["intro2", s2n_kt_pres_intro2;
   "kemx", S2N_KT_EXPAND_ALL_TAC;
   "scope", s2n_kt_pres_scope;
   "ptsubst", FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      rhs(concl th) = `s2n_elp_bytes_gcc13_O2 ccx 2808 704`));
   "choose", s2n_kt_pres_choose;
   "pure", s2n_kt_pres_pure_tac;
   "ants", s2n_kt_pres_ants;
   "final", s2n_kt_pres_final];;

let S2N_KT_INST_PRES =
  let th = prove(S2N_KT_INST_PRES_STMT,
                 EVERY (map snd s2n_kt_pres_stages)) in
  fun () -> th;;
