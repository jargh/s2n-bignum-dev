(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the lemmas of s2n_chv2_cbl_rs2_spec.ml: the callbacks of the    *)
(* extensions of the ClientHello for the summary S2N_KT_RS2.                 *)
(*                                                                           *)
(* THE LEAF 0 is proved with the tactics of s2n_chv2_cbl_proof.ml, which are *)
(* about the summary S2N_KT_RS. The tactics that read the weak K/T           *)
(* invariant at the state of the call (S2N_KW_INV, S2N_KW_REACH) are copied  *)
(* here for the invariant of RS2 (S2N_KW_INV2, S2N_KW_REACH2 of              *)
(* s2n_chv2_kw_rs2_proof.ml) with the suffix _RS2; for the types other than  *)
(* 0, 1, 2, 3 and 4 the summaries are equal (S2N_KT_RS2_FUNEQ), so the goal  *)
(* is rewritten to RS and the case is that of s2n_chv2_cbl_proof.ml. The     *)
(* five types have their own cases:                                          *)
(*  - 0 (supported_versions) starts from an actual protocol version that is  *)
(*    0 or 34 (S2N_CHV2_GAP_APV), not 34: the version in effect is the       *)
(*    server version 34 in both cases (S2N_CHV2_CASE_SV2);                   *)
(*  - 1 (supported_groups) is the old case with the copied tactics;          *)
(*  - 2 (key share) is the assumed lemma S2N_HVC of                          *)
(*    s2n_chv2_kt_inst_rs2_spec.ml (S2N_CHV2_CASE_HVC);                      *)
(*  - 3 (signature_algorithms): RS2 has a clause more (the callback succeeds *)
(*    only if the list decodes), the instance lemma S2N_KT_INST_3_RS2 is    *)
(*    that of s2n_chv2_callbacks_proof.ml for RS2;                          *)
(*  - 4 (server_name): RS2 says that the first byte of the name afterwards,  *)
(*    if it is not 0, is that of the entry or that of the name of the hello, *)
(*    which needs no tie of the entry with the hello: S2N_KT_INST_4_RS2.     *)
(* THE LEAF 1 is the old proof with the copied tactics (the if_missing      *)
(* functions). THE LEAF 13 does not use the reachable states (its proof      *)
(* only discharges the fact that the state is reached): the tactic is that   *)
(* of the old file. THE INTERFACE S2N_HSL_CH_CB2 is assembled as             *)
(* S2N_HSL_CH_CB of s2n_chv2_cbl_proof.ml, with the leaves 5 to 12 from      *)
(* S2N_KT_INST_KT2.                                                          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_cbl_rs2_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_cbl_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_rs2_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The summaries RS2 and RS are the same relation for the types other than   *)
(* 2, 3 and 4 (as functions of the bytes and the contents).                  *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_RS2_FUNEQ = prove
 (`!j. ~(j = 2) /\ ~(j = 3) /\ ~(j = 4)
       ==> !mdr d nc cp cid csz cnid kv ptf P.
             S2N_KT_RS2 mdr d nc cp cid csz cnid kv ptf P j =
             S2N_KT_RS mdr d nc cp cid csz cnid kv ptf j`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC S2N_KT_RS2_EQ_RS THEN ASM_REWRITE_TAC[]);;

let S2N_KT_RS2_FUNEQ_J (j:int) : thm =
  let jt = mk_small_numeral j in
  MP (SPEC jt S2N_KT_RS2_FUNEQ)
     (EQT_ELIM(NUM_REDUCE_CONV(subst [jt,`jj:num`]
        `~(jj = 2) /\ ~(jj = 3) /\ ~(jj = 4)`)));;

(* ------------------------------------------------------------------------- *)
(* The instance lemmas of the types 3 and 4 for RS2 (the generators are      *)
(* those of s2n_chv2_callbacks_proof.ml).                                    *)
(* ------------------------------------------------------------------------- *)

let s2n_kt_rs2_conv j =
  let jt = mk_small_numeral j in
  let eqs = map (fun k -> NUM_EQ_CONV (mk_eq(jt, mk_small_numeral k)))
                (0--20) in
  let lt = NUM_LT_CONV (mk_binary "<" (jt, `20`)) in
  REWRITE_CONV (lt :: eqs @ [S2N_KT_RS2; S2N_KT_W]);;

let s2n_kt_rs2_tm j =
  list_mk_comb(`S2N_KT_RS2`,
    [`mdr:num->int64->num->(byte)list->bool`; `dd:num->byte list`; `nc:num`;
     `cp:num->int64`; `cid:num->int16`; `csz:num->byte`; `cnid:num->int32`;
     `kv:num->int64->kex_obj option`; `ptf:num->byte list->byte list`;
     `P:tls_prims`; mk_small_numeral j; `cx:num`; `m:num`; `c':num`;
     `m':num`]);;

let s2n_kt_rs2_th j = s2n_kt_rs2_conv j (s2n_kt_rs2_tm j);;

let s2n_kt_inst2_stmt (j:int) (lifted:thm) : term =
  let vs,body = strip_forall(concl lifted) in
  let ants,con = dest_imp body in
  let f,args = strip_comb con in
  let n = length args in
  let cc = el (n-4) args in
  let rs = list_mk_comb(`S2N_KT_RS2`,
    [`rs_mdr:num->int64->num->(byte)list->bool`;
     `rs_dd:num->byte list`; `rs_nc:num`; `rs_cp:num->int64`;
     `rs_cid:num->int16`; `rs_csz:num->byte`; `rs_cnid:num->int32`;
     `rs_kv:num->int64->kex_obj option`;
     `rs_ptf:num->byte list->byte list`; `rs_P:tls_prims`;
     mk_small_numeral j; cc]) in
  let es = list_mk_comb(`S2N_KT_ES`,[mk_small_numeral j; cc]) in
  let con' = list_mk_comb(f, (fst(chop_list (n-2) args)) @ [rs; es]) in
  let body' = mk_imp(ants,con') in
  let fvs = frees body' in
  let vs' = filter (fun v -> mem v fvs) vs @
            filter (fun v -> not(mem v vs))
              (sort (fun a b -> fst(dest_var a) <= fst(dest_var b)) fvs) in
  list_mk_forall(vs',body');;

let s2n_kt_inst2_stmt_l (j:int) (lifted:thm) : term =
  let st = s2n_kt_inst2_stmt j lifted in
  let vs,body = strip_forall st in
  let ants,con = dest_imp body in
  let args = snd(strip_comb con) in
  let n = length args in
  let d = el (n-3) args in
  let link = mk_eq(d,mk_comb(`rs_dd:num->byte list`,mk_small_numeral j)) in
  list_mk_forall(vs,mk_imp(mk_conj(link,ants),con));;

let s2n_kt_inst2_prove_l (j:int) (lifted:thm) (rtac:tactic) : thm =
  let stmt = s2n_kt_inst2_stmt_l j lifted in
  let th0 = SPEC_ALL lifted in
  prove(stmt,
   REPEAT GEN_TAC THEN
   DISCH_THEN(fun a ->
     MAP_EVERY ASSUME_TAC (CONJUNCTS a) THEN
     s2n_kt_mono_tac (MP th0 (CONJUNCT2 a)) rtac s2n_kt_es_tac));;

(* the signature algorithms (3) *)

let s2n_kt_rtac_sa2 : tactic =
  REWRITE_TAC[s2n_kt_rs2_th 3] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  s2n_kt_split_assumptions THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `d:byte list`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  MP_TAC(SPECL [`cc:num`; `rs_dd 3:byte list`] S2N_KT_SA_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_KT_SAME_PUT];;

let S2N_KT_INST_3_RS2 =
  s2n_kt_inst2_prove_l 3 S2N_RG_CLIENT_SIGNATURE_ALGORITHMS_RECV
    s2n_kt_rtac_sa2;;

(* the server name (4): if the name at the entry does not start with a 0     *)
(* byte the callback keeps it                                                *)

let S2N_KT_PSN_KEEP = prove
 (`!(sn:byte list) d. ~(HD sn = word 0)
     ==> s2n_extension_process_server_name_gcc13_O2 sn d = sn`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[s2n_extension_process_server_name_gcc13_O2]);;

let S2N_KT_SN_UNCH = prove
 (`!c d c'.
     c' = s2n_elp_put_gcc13_O2 c 2128 256
            (num_of_bytelist(s2n_extension_process_server_name_gcc13_O2
              (bytelist_of_num 256 (s2n_elp_bytes_gcc13_O2 c 2128 256)) d)) /\
     ~(s2n_elp_bytes_gcc13_O2 c 2128 1 = 0)
     ==> s2n_elp_bytes_gcc13_O2 c' 2128 1 = s2n_elp_bytes_gcc13_O2 c 2128 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `sn = bytelist_of_num 256
                     (s2n_elp_bytes_gcc13_O2 c 2128 256)` THEN
  SUBGOAL_THEN `LENGTH(sn:byte list) = 256` ASSUME_TAC THENL
   [EXPAND_TAC "sn" THEN REWRITE_TAC[LENGTH_BYTELIST_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `word(s2n_elp_bytes_gcc13_O2 c 2128 1):byte = HD sn`
    ASSUME_TAC THENL
   [MP_TAC(MP (SPECL [`c:num`; `2128`; `256`; `0`] S2N_KT_BYTE_OF_BYTES)
              (ARITH_RULE `0 < 256`)) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; EL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(HD(sn:byte list) = word 0)` ASSUME_TAC THENL
   [MP_TAC(MP (ISPECL [`s2n_elp_bytes_gcc13_O2 c 2128 1`; `HD(sn:byte list)`]
                 S2N_KT_BYTE_IFF0)
              (CONJ (SPECL [`c:num`; `2128`] S2N_KT_BYTE_LT)
                    (ASSUME `word(s2n_elp_bytes_gcc13_O2 c 2128 1):byte =
                             HD(sn:byte list)`))) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `c' = c:num` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `c':num`
                            then SUBST1_TAC th else NO_TAC) THEN
    MP_TAC(SPECL [`sn:byte list`; `d:byte list`] S2N_KT_PSN_KEEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "sn" THEN
    REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM] THEN
    SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c 2128 256 MOD 256 EXP 256 =
                  s2n_elp_bytes_gcc13_O2 c 2128 256` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      SUBGOAL_THEN `256 EXP 256 = 2 EXP (8 * 256)` SUBST1_TAC THENL
       [REWRITE_TAC[EXP_MULT] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      MP_TAC(SPECL [`c:num`; `2128`; `256`] S2N_KT_BYTES_BOUND) THEN
      REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[S2N_KT_PUT_ID]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if concl th = `c':num = c` then SUBST1_TAC th
                          else NO_TAC) THEN
  REFL_TAC);;

let s2n_kt_rtac_sn2 : tactic =
  REWRITE_TAC[s2n_kt_rs2_th 4] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  s2n_kt_split_assumptions THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `d:byte list`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  W(fun (asl,w) ->
    let eq = snd(find (fun (_,th) -> is_eq(concl th) &&
                       lhs(concl th) = `c':num`) asl) in
    let snf = MP (SPECL [`cc:num`; `rs_dd 4:byte list`; `c':num`]
                   S2N_KT_SN_FACTS) eq in
    let fa,fr = CONJ_PAIR snf in
    let fb,fr2 = CONJ_PAIR fr in
    let fc,fd = CONJ_PAIR fr2 in
    let unch = SPECL [`cc:num`; `rs_dd 4:byte list`; `c':num`]
                     S2N_KT_SN_UNCH in
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[S2N_KT_SAME_PUT];
      FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[];
      ACCEPT_TAC fa;
      ACCEPT_TAC fb;
      MAP_EVERY X_GEN_TAC [`h:byte list`; `r:byte list`] THEN
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
      MP_TAC(SPECL [`h:byte list`; `r:byte list`] fc) THEN
      ANTS_TAC THENL
       [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
        DISCH_THEN ACCEPT_TAC];
      DISCH_THEN(fun h -> ACCEPT_TAC (MP unch (CONJ eq h)));
      ACCEPT_TAC fd]);;

let S2N_KT_INST_4_RS2 =
  s2n_kt_inst2_prove_l 4 S2N_RG_CLIENT_SERVER_NAME_RECV s2n_kt_rtac_sn2;;

(* ------------------------------------------------------------------------- *)
(* The tactics of s2n_chv2_cbl_aux_proof.ml and s2n_chv2_cbl_proof.ml that   *)
(* read the weak K/T invariant, for the invariant of RS2 (generated copies). *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_STAGE4_RS2 : tactic =
  fun (asl,w) ->
    let kwh = s2n_chv2_find_asm asl (s2n_chv2_head_is "S2N_KW_HYP") in
    let reach = s2n_chv2_find_asm asl (s2n_chv2_head_is
                  "s2n_elg_reach_gcc13_O2") in
    let ilt = s2n_chv2_find_asm asl (fun c -> c = `i < n`) in
    let n20 = s2n_chv2_find_asm asl (fun c -> c = `n = 20`) in
    let ile = MP (ARITH_RULE `i < 20 ==> i <= 20`) (REWRITE_RULE[n20] ilt) in
    let ptv = lhand(concl(s2n_chv2_find_asm asl (fun c ->
      is_eq c && rand c = `s2n_elp_bytes_gcc13_O2 ccx 2808 704`))) in
    let th = SPECL [`mdr:num->int64->num->(byte)list->bool`;
      `(\j. S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l))
            ((iana:num->int16) j))`;
      `ccx:num`; `val(ecnt:byte)`; `ecv:num->int64`; `eids:num->int16`;
      `cvsz:num->byte`; `cvnid:num->int32`;
      `kv:num->int64->kex_obj option`;
      `pt:num->byte list->byte list`; `P:tls_prims`; ptv; `n:num`;
      `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
      `i:num`; `m:num`; `mm:num`; `cx:num`] S2N_KW_REACH2 in
    ASSUME_TAC (MP th (end_itlist CONJ [kwh; ile; reach])) (asl,w);;

let S2N_CHV2_PRELUDE_RS2 =
  S2N_CHV2_STAGE1 THEN S2N_CHV2_STAGE2 THEN S2N_CHV2_STAGE3 THEN
  S2N_CHV2_STAGE4_RS2;;

let S2N_CHV2_STAGE5_RS2 : tactic = fun (asl,w) ->
  let parsed = s2n_chv2_find_asm asl (s2n_chv2_head_is "S2N_CHV2_PARSED") in
  let pargs = snd(strip_comb(concl parsed)) in
  let c0e = el 0 pargs and c0 = el 1 pargs in
  let cci_eq = s2n_chv2_find_asm asl (fun c -> is_eq c && lhs c = `cci:num`) in
  let ccx_eq = s2n_chv2_find_asm asl (fun c -> is_eq c && lhs c = `ccx:num`) in
  let (b,(_,x1)) = dest_cond (rhs(concl cci_eq)) in
  let v1 = snd(dest_pair(snd(dest_pair(hd(dest_list(last(snd(strip_comb
    x1))))))))
  in
  let v2 = snd(dest_pair(snd(dest_pair(hd(dest_list(last(snd(strip_comb
             (rhs(concl ccx_eq))))))))))
  in
  let same_ccx = MP (SPECL [c0; `cci:num`; `ccx:num`; b; v1; v2]
                       S2N_KT_CCX_SAME) (CONJ cci_eq ccx_eq) in
  let keep = CONJUNCT1(REWRITE_RULE[S2N_CHV2_PARSED] parsed) in
  let same_c0 = MP (SPECL [c0e; c0] S2N_KT_PARSE_SAME) keep in
  let invc = s2n_chv2_find_asm asl (fun c ->
    is_conj c && s2n_chv2_head_is "S2N_KW_INV2" (lhand c)) in
  let invth = REWRITE_RULE[S2N_KW_INV2; S2N_KW_INV02] (CONJUNCT1 invc) in
  let inv0 = CONJUNCT1 invth in
  let same_wall = CONJUNCT1 inv0 and wkeep = CONJUNCT1(CONJUNCT2 inv0) in
  let same_u = MP (SPECL [c0e; c0; `ccx:num`; `cx:num`] S2N_CHV2_SAME_UNION)
                  (CONJ same_c0 (CONJ same_ccx same_wall)) in
  let same_e = MP (SPECL [c0e; c0; `ccx:num`] S2N_CHV2_SAME_UNION0)
                  (CONJ same_c0 same_ccx) in
  MAP_EVERY ASSUME_TAC [same_u; same_e; wkeep] (asl,w);;

let S2N_CHV2_CBL1_TAC_WITH_RS2 (cases:tactic list) : tactic =
  S2N_CHV2_PRELUDE_RS2 THEN S2N_CHV2_STAGE5_RS2 THEN
  (fun (asl,w) ->
    let hh = s2n_chv2_hh asl in
    let reloc = MP (SPEC_ALL S2N_CHV2_M_RELOC) hh in
    let ilt = s2n_chv2_find_asm asl (fun c -> c = `i < n`) in
    let n20 = s2n_chv2_find_asm asl (fun c -> c = `n = 20`) in
    let i20 = REWRITE_RULE[n20] ilt in
    let relocn = CONJUNCT2 (MP (SPEC `i:num` reloc) ilt) in
    let cs = MP (SPEC `i:num` S2N_CHV2_I20) i20 in
    (ASSUME_TAC relocn THEN MP_TAC cs THEN
     DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
     RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV EL_CONV))) (asl,w)) THENL
  cases;;

let S2N_CHV2_CBL1_TAC_RS2 : tactic =
  S2N_CHV2_CBL1_TAC_WITH_RS2 (map S2N_CHV2_CBL1_CASE (0--19));;

let S2N_CHV2_SG_PREP_RS2 : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let mp lem = s2n_chv2_mp_hh (SPEC_ALL lem) hh in
  let ovr = mp S2N_CHV2_M_OVR in
  let invc = s2n_chv2_find_asm asl (fun c ->
    is_conj c && s2n_chv2_head_is "S2N_KW_INV2" (lhand c)) in
  let invth = REWRITE_RULE[S2N_KW_INV2; S2N_KW_INV02] (CONJUNCT1 invc) in
  let inv0 = CONJUNCT1 invth in
  let cj = CONJUNCTS inv0 in
  let kemz = find (fun th -> s2n_chv2_head_is "S2N_KT_KEMZ" (concl th)) cj in
  let curs = find (fun th -> s2n_chv2_head_is "S2N_KW_CURS" (concl th)) cj in
  let entry = s2n_chv2_find_asm asl (s2n_chv2_head_is "S2N_KW_ENTRY") in
  let nc4 = CONJUNCT1(REWRITE_RULE[S2N_KW_ENTRY] entry) in
  (S2N_CHV2_CXB 16 8 THEN
   MAP_EVERY ASSUME_TAC [ovr; kemz; REWRITE_RULE[S2N_KW_CURS] curs; nc4])
  (asl,w);;

let S2N_CHV2_CASE_SG_RS2 : tactic =
  S2N_CHV2_SG_PREP_RS2 THEN
  S2N_CHV2_USE_TAC S2N_KT_INST_1 s2n_chv2_sg_extras THEN
  REPEAT CONJ_TAC THENL
   [S2N_CHV2_LINK_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
    REFL_TAC; REFL_TAC; REFL_TAC; FIRST_ASSUM ACCEPT_TAC;
    S2N_CHV2_MODEL_ACCEPT;
    REWRITE_TAC[S2N_CHV2_WORD64_OF_BYTES] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[S2N_CHV2_WORD64_OF_BYTES] THEN ASM_REWRITE_TAC[];
    REFL_TAC; REFL_TAC; REFL_TAC; REFL_TAC;
    GEN_TAC THEN DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN REFL_TAC;
    GEN_TAC THEN DISCH_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN REFL_TAC;
    S2N_CHV2_SG_ENV; S2N_CHV2_SG_STATE];;

(* ------------------------------------------------------------------------- *)
(* The type 0 (supported_versions) with the actual protocol version 0 (first *)
(* hello) or 34 (second hello): the version in effect is then 34, the        *)
(* server version, as the mode of the connection is the server.              *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_M_MODE_STMT =
  s2n_hsl_ch_mk_lemma [] [`s2n_elp_bytes_gcc13_O2 c0e 92 4 = 0`];;

let S2N_CHV2_M_MODE = prove(S2N_CHV2_M_MODE_STMT,
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_fields_in;
                  LET_DEF; LET_END_DEF] THEN
  MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `92`; `s:armstate`]
    S2N_CHV2_READ32) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                  ALL_TAC] THEN
  DISCH_THEN(fun th ->
    FIRST_ASSUM(fun a ->
      if concl a = `read (memory :> bytes32 (word_add conn (word 92)))
                      (s:armstate) = mode`
      then FIRST_ASSUM(fun b ->
             if concl b = `mode:int32 = word 0`
             then MP_TAC(TRANS (SYM th) (TRANS a b)) else NO_TAC)
      else NO_TAC)) THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int32->num`) THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c0e 92 4 MOD 4294967296 =
                s2n_elp_bytes_gcc13_O2 c0e 92 4` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MP_TAC(SPECL [`c0e:num`; `92`; `4`] S2N_KT_BYTES_BOUND) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[]);;

(* the facts of the entry as S2N_CHV2_SV_PREP, with the bytes of the actual  *)
(* version at the call state tied to those of the entry (and the entry gap)  *)

let S2N_CHV2_SV_PREP2 : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let mp lem = s2n_chv2_mp_hh (SPEC_ALL lem) hh in
  let tls13 = mp S2N_CHV2_M_TLS13 in
  let sv34 = mp S2N_CHV2_M_SV34 in
  let apv = mp (S2N_CHV2_GAP_APV ()) in
  let mode = mp S2N_CHV2_M_MODE in
  let ovr = mp S2N_CHV2_M_OVR in
  let parsed = s2n_chv2_find_asm asl (s2n_chv2_head_is "S2N_CHV2_PARSED") in
  let pargs = snd(strip_comb(concl parsed)) in
  let c0e = el 0 pargs and c0 = el 1 pargs in
  let cci_eq = s2n_chv2_find_asm asl (fun c -> is_eq c && lhs c = `cci:num`) in
  let ccx_eq = s2n_chv2_find_asm asl (fun c -> is_eq c && lhs c = `ccx:num`) in
  let (b,(_,x1)) = dest_cond (rhs(concl cci_eq)) in
  let v1 = snd(dest_pair(snd(dest_pair(hd(dest_list(last(snd(strip_comb
    x1))))))))
  in
  let v2 = snd(dest_pair(snd(dest_pair(hd(dest_list(last(snd(strip_comb
             (rhs(concl ccx_eq))))))))))
  in
  let keep = CONJUNCT1(REWRITE_RULE[S2N_CHV2_PARSED] parsed) in
  let same_c0 = MP (SPECL [c0e; c0] S2N_KT_PARSE_SAME) keep in
  let reach = s2n_chv2_find_asm asl (s2n_chv2_head_is "s2n_elg_reach_gcc13_O2")
    in
  let cxeq = CONJUNCT2 (REWRITE_RULE[s2n_elg_reach_gcc13_O2] reach) in
  let ccxb k =
    let kt = mk_small_numeral k in
    let ant = end_itlist CONJ
      [tls13; cci_eq; ccx_eq; same_c0;
       EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<" (kt,`4280`)));
       EQT_ELIM(NUM_REDUCE_CONV(mk_neg(mk_conj(mk_binary "<=" (`128`,kt),
                                               mk_binary "<" (kt,`162`)))));
       EQT_ELIM(NUM_REDUCE_CONV(mk_neg(mk_conj(mk_binary "<=" (`1896`,kt),
                                               mk_binary "<" (kt,`1900`)))));
       EQT_ELIM(NUM_REDUCE_CONV(mk_neg(mk_conj(mk_binary "<=" (`2752`,kt),
                                               mk_binary "<" (kt,`3592`)))));
       EQT_ELIM(NUM_REDUCE_CONV(mk_neg(mk_conj(mk_binary "<=" (`600`,kt),
                                               mk_binary "<" (kt,`608`)))))] in
    let th = MP (SPECL [c0e; c0; `cci:num`; `ccx:num`; b; v1; v2; kt]
                   S2N_CHV2_CCX_BYTE) ant in
    SUBS [SYM cxeq] th in      (* bytes cx k 1 = bytes c0e k 1 *)
  let fb162 = TRANS (ccxb 162) sv34 and fb163 = ccxb 163 in
  MAP_EVERY ASSUME_TAC [fb162; fb163; apv; mode; ovr] (asl,w);;

(* the version in effect is above 33 *)

let S2N_CHV2_SV_E1_2 : tactic =
  REWRITE_TAC[S2N_CHV2_WORD8_OF_BYTES; S2N_CHV2_WORD32_OF_BYTES] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if is_disj(concl th) &&
       s2n_chv2_has_sub (string_of_term(concl th)) "163"
    then DISJ_CASES_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[s2n_connection_protocol_version_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;;

let S2N_CHV2_CASE_SV2 : tactic =
  S2N_CHV2_SV_PREP2 THEN S2N_CHV2_CXB 16 8 THEN S2N_CHV2_CXB 92 4 THEN
  S2N_CHV2_USE_TAC S2N_KT_INST_0 s2n_chv2_sv_extras THEN
  REPEAT CONJ_TAC THENL
   [S2N_CHV2_LINK_TAC; S2N_CHV2_SV_E1_2; S2N_CHV2_SV_E2; S2N_CHV2_SV_E3;
    S2N_CHV2_MODEL_ACCEPT; REFL_TAC; REFL_TAC; REFL_TAC; REFL_TAC; REFL_TAC;
    REFL_TAC; REFL_TAC;
    REWRITE_TAC[S2N_CHV2_WORD64_OF_BYTES] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[S2N_CHV2_WORD64_OF_BYTES] THEN ASM_REWRITE_TAC[];
    REFL_TAC; S2N_CHV2_SV_ENV; S2N_CHV2_SV_STATE];;

(* ------------------------------------------------------------------------- *)
(* The type 2 (key share): the assumed lemma S2N_HVC.                        *)
(* ------------------------------------------------------------------------- *)

let s2n_kt_mentions (n:string) (t:term) : bool =
  can (find_term (fun u -> is_const u && fst(dest_const u) = n)) t;;

let S2N_CHV2_CASE_HVC : tactic = fun (asl,w) ->
  let t = s2n_chv2_leaf_inst (S2N_HVC ()) asl in
  let t1 = SPECL [`mm:num`; `cx:num`] t in
  let ilt = s2n_chv2_find_asm asl (fun c ->
    try rator(rator c) = `(<):num->num->bool` && lhand c = `2`
    with Failure _ -> false) in
  let reach = s2n_chv2_find_asm asl (fun c ->
    s2n_chv2_head_is "s2n_elg_reach_gcc13_O2" c &&
    s2n_kt_mentions "S2N_KT_RS2" c) in
  let pres = s2n_chv2_find_asm asl (fun c ->
    is_neg c && is_eq(dest_neg c) &&
    s2n_chv2_has_sub (string_of_term c) "s2n_elp_pdata") in
  ACCEPT_TAC (MP (MP t1 (CONJ ilt reach)) pres) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The type 4 (server_name): the case of s2n_chv2_cbl_proof.ml without the   *)
(* gap of the tie of the first byte of the name with the hello.              *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_CASE_SN2 : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let kwinv = s2n_chv2_find_asm asl (fun c ->
    is_conj c && s2n_chv2_head_is "S2N_KW_INV2" (lhand c)) in
  let inv0 = CONJUNCT1(REWRITE_RULE[S2N_KW_INV2; S2N_KW_INV02]
                         (CONJUNCT1 kwinv)) in
  let c4 = find (fun th ->
    concl th = `4 <= 4 ==> s2n_elp_bytes_gcc13_O2 cx 2128 1 =
                           s2n_elp_bytes_gcc13_O2 ccx 2128 1`)
             (CONJUNCTS inv0) in
  ignore c4;
  let connb = s2n_chv2_mp_hh (SPEC_ALL S2N_CHV2_M_CONNB) hh in
  (S2N_CHV2_USE_TAC S2N_KT_INST_4_RS2 S2N_CHV2_EXTRA THEN
   REPEAT CONJ_TAC THENL
    [S2N_CHV2_LINK_TAC;
     S2N_CHV2_MODEL_ACCEPT;
     DISCH_THEN(K ALL_TAC) THEN ACCEPT_TAC connb]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The leaves 0, 1 and 13, and the interface of the lift.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_RS2_TO_RS (j:int) : tactic =
  REWRITE_TAC[S2N_KT_RS2_FUNEQ_J j];;

let S2N_CHV2_CBL0_RS2_CASE (j:int) : tactic =
  if j = 2 then S2N_CHV2_CASE_HVC
  else if j = 3 then
    S2N_CHV2_REWRITE_RECVX THEN S2N_CHV2_CASE_LINK S2N_KT_INST_3_RS2
  else if j = 4 then
    S2N_CHV2_REWRITE_RECVX THEN S2N_CHV2_CASE_SN2
  else if j = 0 then
    S2N_CHV2_RS2_TO_RS 0 THEN S2N_CHV2_REWRITE_RECVX THEN S2N_CHV2_CASE_SV2
  else if j = 1 then
    S2N_CHV2_RS2_TO_RS 1 THEN S2N_CHV2_REWRITE_RECVX THEN
    S2N_CHV2_CASE_SG_RS2
  else S2N_CHV2_RS2_TO_RS j THEN S2N_CHV2_CBL0_CASE j;;

let S2N_CHV2_CBL0_RS2_TAC_WITH (cases:tactic list) : tactic =
  S2N_CHV2_PRELUDE_RS2 THEN S2N_CHV2_STAGE5_RS2 THEN S2N_CHV2_STAGE6 THEN
  S2N_CHV2_STAGE6B THEN
  S2N_CHV2_NPOS_TAC THEN S2N_CHV2_MODEL_FACT THEN
  (fun (asl,w) ->
    let hh = s2n_chv2_hh asl in
    let reloc = MP (SPEC_ALL S2N_CHV2_M_RELOC) hh in
    let ilt = s2n_chv2_find_asm asl (fun c -> c = `i < n`) in
    let n20 = s2n_chv2_find_asm asl (fun c -> c = `n = 20`) in
    let i20 = REWRITE_RULE[n20] ilt in
    let relocn = CONJUNCT1 (MP (SPEC `i:num` reloc) ilt) in
    let cs = MP (SPEC `i:num` S2N_CHV2_I20) i20 in
    (ASSUME_TAC relocn THEN MP_TAC cs THEN
     DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
     RULE_ASSUM_TAC(CONV_RULE(DEPTH_CONV EL_CONV))) (asl,w)) THENL
  cases;;

let S2N_CHV2_CBL0_RS2 =
  let th = prove(S2N_CHV2_CBL0_RS2_STMT,
    S2N_CHV2_CBL0_RS2_TAC_WITH (map S2N_CHV2_CBL0_RS2_CASE (0--19))) in
  fun () -> th;;

let S2N_CHV2_CBL1_RS2 =
  let th = prove(S2N_CHV2_CBL1_RS2_STMT, S2N_CHV2_CBL1_TAC_RS2) in
  fun () -> th;;

let S2N_CHV2_CBL13_RS2 =
  let th = prove(S2N_CHV2_CBL13_RS2_STMT, S2N_CHV2_CBL13_TAC) in
  fun () -> th;;

let S2N_HSL_CH_CB2 =
  let th = prove(S2N_HSL_CH_CB2_STMT,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    (fun (asl,w) ->
      let hh = snd(hd asl) in
      let ls = map (fun lem -> s2n_chv2_cb_apply lem hh)
                [S2N_CHV2_CBL0_RS2; S2N_CHV2_CBL1_RS2; S2N_CHV2_CBL2;
                 S2N_CHV2_CBL3; S2N_CHV2_CBL4] in
      let kt = CONJUNCTS(s2n_chv2_cb_apply S2N_KT_INST_KT2 hh) in
      let l13 = s2n_chv2_cb_apply S2N_CHV2_CBL13_RS2 hh in
      ACCEPT_TAC (end_itlist CONJ (ls @ kt @ [l13])) (asl,w))) in
  fun () -> th;;
