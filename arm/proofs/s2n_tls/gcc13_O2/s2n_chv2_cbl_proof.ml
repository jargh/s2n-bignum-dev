(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The cases of the types for the leaf 0 of S2N_HSL_CH_CB (the receive       *)
(* callback of the type i meets the generalized contract of the receive      *)
(* callbacks with the summary relation of the type, in every state of the    *)
(* loop that has the extension in the hello), the proofs of the leaves 0, 1  *)
(* and 13, and the interface of the lift (S2N_HSL_CH_CB: the leaves 0 to 4   *)
(* and 13 from their lemmas, the leaves 5 to 12 from the K/T lemma           *)
(* S2N_KT_INST_KT).                                                          *)
(*                                                                           *)
(* A case instantiates the instance lemma S2N_KT_INST_<i> of the type (the   *)
(* exact lemma of the callback with the summary in place of its relations:   *)
(* the file s2n_chv2_callbacks_proof.ml) and proves its antecedents at the   *)
(* state of the call from the invariant: the link of the data with the       *)
(* table, the allocator model, the fields of the connection that the         *)
(* callback reads (from the entry by the bytes that the earlier callbacks    *)
(* did not write), and the facts about the configuration, the policy and the *)
(* library that the contract states for any state with the contents of the   *)
(* second region and of the data segment (s2n_cdx_state_gcc13_O2). The type  *)
(* 2 (key share) is the assumed lemma S2N_CHV2_CASE_KS_LEMMA of              *)
(* s2n_chv2_cbl_gaps_spec.ml.                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_cbl_aux_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_vers_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The cases of the types for the leaf 0: facts before the split in types.   *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_STAGE6 : tactic =
  S2N_CHV2_CXB 8 8 THEN S2N_CHV2_CXB 4048 4 THEN S2N_CHV2_CXB 4064 8 THEN
  S2N_CHV2_CXB 4072 4 THEN
  (fun (asl,w) ->
    let hh = s2n_chv2_hh asl in
    let mq = CONJUNCTS(s2n_chv2_mp_hh (SPEC_ALL S2N_CHV2_M_QUIC) hh) in
    let mc = CONJUNCTS(s2n_chv2_mp_hh (SPEC_ALL S2N_CHV2_M_CFG) hh) in
    let ne = s2n_chv2_find_asm asl (fun c -> c = `~(eccp:int64 = word 0)`) in
    let pres = CONJUNCTS(MP (s2n_chv2_leaf_inst (S2N_KT_INST_PRES ()) asl) ne)
      in
    MAP_EVERY ASSUME_TAC (mq @ mc @ pres) (asl,w));;

let S2N_CHV2_BITK_BYTES = prove
 (`!x k. k < 8 ==> (bit k (word(s2n_elp_bytes_gcc13_O2 x 0 4):int32) <=>
                    bit k (word(s2n_elp_bytes_gcc13_O2 x 0 1):byte))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_CHV2_WORD32_BYTES0; S2N_CHV2_WORD8_BYTES0] THEN
  REWRITE_TAC[BIT_WORD; DIMINDEX_8; DIMINDEX_32] THEN
  SUBGOAL_THEN `k < 32` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* the first byte of the configuration is the first byte of its contents *)

let S2N_CHV2_STAGE6B : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let ghs = CONJUNCTS hh in
  let rg = find (fun th ->
    concl th = `read (memory :> bytes (config,552)) s = xv`) ghs in
  let rf = find (fun th ->
    concl th = `read (memory :> bytes8 config) s = fflags`) ghs in
  let f0 = MATCH_MP S2N_CHV2_READ8_0 (CONJ rg (EQT_ELIM(NUM_REDUCE_CONV `1 <=
    552`))) in
  ASSUME_TAC (TRANS (SYM rf) f0) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The cases of the types of the leaf 0.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_EX_MODEL_TAC : tactic =
  MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`;
                        `free:H->int64->H`] THEN S2N_CHV2_MODEL_ACCEPT;;

(* the types with the model and the link of the data *)
let S2N_CHV2_CASE_LINK (th:thm) : tactic =
  S2N_CHV2_USE_TAC th S2N_CHV2_EXTRA THEN
  CONJ_TAC THENL [S2N_CHV2_LINK_TAC; S2N_CHV2_MODEL_ACCEPT];;

(* the types with the existential model only *)
let S2N_CHV2_CASE_EXM (th:thm) : tactic =
  S2N_CHV2_USE_TAC th [] THEN S2N_CHV2_EX_MODEL_TAC;;

(* the types that are not in the table of the hello: the presence of the     *)
(* entry in the table of the iteration is false                              *)

let S2N_CHV2_CASE_ABSENT (j:int) : tactic = fun (asl,w) ->
  let jt = mk_small_numeral j in
  let static = snd(find (fun (_,th) ->
    let c = concl th in
    is_forall c &&
    (let _,b = dest_forall c in
     is_imp b && is_conj(snd(dest_imp b)) &&
     s2n_chv2_has_sub (string_of_term c) "S2N_KT_RESP")) asl) in
  let lt = EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<" (jt,`20`))) in
  let iana_j = CONJUNCT1(MP (SPEC jt static) lt) in
  let pres = snd(find (fun (_,th) ->
    let c = concl th in
    is_neg c && is_eq(dest_neg c) &&
    s2n_chv2_has_sub (string_of_term c) "s2n_elp_table") asl) in
  let pres' = REWRITE_RULE[S2N_KT_TABLE_PDATA; iana_j]
                (if j = 17 then REWRITE_RULE[iana_j; S2N_KT_IANA_17] pres
                 else pres) in
  let absent =
    if j = 17 then
      (let tbl = snd(find (fun (_,th) ->
         s2n_chv2_head_is "S2N_KT_TABLE" (concl th)) asl) in
       let t3 = el 2 (CONJUNCTS(REWRITE_RULE[S2N_KT_TABLE] tbl)) in
       REWRITE_RULE[S2N_KT_IANA_17] t3)
    else
      (let np = snd(find (fun (_,th) ->
         concl th = subst [jt,`jj:num`] `~S2N_KT_PRES pt' jj`) asl) in
       REWRITE_RULE[S2N_KT_PRES] np) in
  CONTR_TAC (MP (NOT_ELIM pres') absent) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The types that read the configuration: 6, 9, 10, 13, 14.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_WORD32_OF_BYTES = prove
 (`!c k. word(c DIV 2 EXP (8 * k)):int32 =
         word(s2n_elp_bytes_gcc13_O2 c k 4)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32] THEN
  AP_TERM_TAC THEN REWRITE_TAC[ARITH_RULE `32 = 8 * 4`; MOD_MOD_REFL]);;

(* a region of the configuration is in the second region (config,552) *)
let S2N_CHV2_CONTAINED_OFF = prove
 (`!(a:int64) k m n. k + m <= n /\ n < 2 EXP 64
                     ==> contained (word_add a (word k),m) (a,n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTAINED_QFREE; DIMINDEX_64] THEN
  SUBGOAL_THEN `word_sub (word_add a (word k)) a = word k:int64`
  SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_ARITH_TAC);;

let S2N_CHV2_BYTELIST0 = prove
 (`!(a:int64) s. read (memory :> bytelist(a,0)) s = ([]:byte list)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH; num_of_bytelist;
              READ_COMPONENT_COMPOSE] THEN
  MP_TAC(ISPECL [`a:int64`; `0`; `read memory (s:armstate)`]
    READ_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let S2N_CHV2_CONTAINED_SELF = prove
 (`!(a:int64) m n. m <= n /\ n < 2 EXP 64 ==> contained (a,m) (a,n)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `0`; `m:num`; `n:num`] S2N_CHV2_CONTAINED_OFF) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES]);;

(* a conjunct of the antecedent of an instance for the configuration *)

let S2N_CHV2_ENV_TAC : tactic =
  REWRITE_TAC[s2n_cdx_env_gcc13_O2] THEN DISJ2_TAC THEN DISJ2_TAC THEN
  FIRST [MATCH_MP_TAC S2N_CHV2_CONTAINED_SELF THEN
         CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         MATCH_MP_TAC S2N_CHV2_CONTAINED_OFF THEN
         CONV_TAC NUM_REDUCE_CONV THEN NO_TAC];;

let S2N_CHV2_BIT_TAC (k:int) : tactic =
  let kt = mk_small_numeral k in
  fun (asl,w) ->
    let bk = MP (SPECL [`xv:num`; kt] S2N_CHV2_BITK_BYTES)
                (EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<" (kt,`8`)))) in
    let fl = s2n_chv2_find_asm asl (fun c ->
      c = `(fflags:byte) = word(s2n_elp_bytes_gcc13_O2 xv 0 1)`) in
    (REWRITE_TAC[bk; GSYM fl] THEN FIRST_ASSUM ACCEPT_TAC) (asl,w);;

(* the types 9 and 10: the first word of the configuration has a bit clear *)

let S2N_CHV2_CASE_CFGBIT (th:thm) (k:int) (link:bool) : tactic =
  S2N_CHV2_USE_TAC th
    (S2N_CHV2_EXTRA @
     ["config",`config:int64`;
      "acc",`word(s2n_elp_bytes_gcc13_O2 xv 0 4):int32`]) THEN
  REPEAT CONJ_TAC THENL
   ((if link then [S2N_CHV2_LINK_TAC] else []) @
    [S2N_CHV2_MODEL_ACCEPT;
     REWRITE_TAC[S2N_CHV2_WORD64_OF_BYTES] THEN ASM_REWRITE_TAC[];
     FIRST_ASSUM ACCEPT_TAC;
     S2N_CHV2_ENV_TAC;
     X_GEN_TAC `s':armstate` THEN
     DISCH_THEN(ACCEPT_TAC o MATCH_MP S2N_CHV2_STATE_CFG32_0);
     S2N_CHV2_BIT_TAC k]);;

(* ------------------------------------------------------------------------- *)
(* The renegotiation info (13), the cookie (14) and the next protocol        *)
(* negotiation (6).                                                          *)
(* ------------------------------------------------------------------------- *)

(* the byte of the data segment at pc + 1221908 in every state of the call  *)

let S2N_CHV2_UT_CORE : tactic =
  fun (asl,w) ->
    let hh = s2n_chv2_hh asl in
    let ghs = CONJUNCTS hh in
    let dvf = find (fun th ->
      concl th = `read (memory :> bytes(word(pc + 1016080),205832)) s = dv`)
      ghs in
    let utf = find (fun th ->
      concl th = `read (memory :> bytes8 (word (pc + 1221908))) s = uint`)
      ghs in
    let st = find (fun th ->
      s2n_chv2_head_is "s2n_cdx_state_gcc13_O2" (concl th)) (map snd asl) in
    let th0 = MP (SPECL [`pc:num`; `config:int64`; `552`; `xv:num`; `dv:num`;
                         `s:armstate`; `s':armstate`; `205828`]
                  S2N_CHV2_STATE_DATA8)
                (CONJ st (CONJ dvf (EQT_ELIM(NUM_REDUCE_CONV
                  `205828 + 1 <= libs2n_data_size`)))) in
    let th1 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) th0 in
    ACCEPT_TAC (TRANS th1 utf) (asl,w);;

let S2N_CHV2_UT_STATE : tactic =
  X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN S2N_CHV2_UT_CORE;;

let S2N_CHV2_CASE_RENEG : tactic =
  S2N_CHV2_USE_TAC S2N_KT_INST_13
    (S2N_CHV2_EXTRA @
     ["ut",`uint:byte`;
      "rnb",`word(cx DIV 2 EXP (8 * 2056)):byte`;
      "flen",`word(cx DIV 2 EXP (8 * 2025)):byte`]) THEN
  REPEAT CONJ_TAC THENL
   [S2N_CHV2_MODEL_ACCEPT; REFL_TAC; REFL_TAC; S2N_CHV2_UT_STATE];;

(* the cookie: the connection has no cookie (its data NULL, its size 0)     *)

let S2N_CHV2_CASE_COOKIE : tactic =
  S2N_CHV2_USE_TAC S2N_KT_INST_14
    (S2N_CHV2_EXTRA @
     ["wo",`0`; "wl",`0`; "ut",`uint:byte`;
      "cdata",`word(cx DIV 2 EXP (8 * 4064)):int64`;
      "csize",`word(cx DIV 2 EXP (8 * 4072)):int32`;
      "cv",`[]:byte list`]) THEN
  SUBGOAL_THEN `word(cx DIV 2 EXP (8 * 4064)):int64 = word 0` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_CHV2_WORD64_OF_BYTES] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `word(cx DIV 2 EXP (8 * 4072)):int32 = word 0` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_CHV2_WORD32_OF_BYTES] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [S2N_CHV2_MODEL_ACCEPT; ARITH_TAC; ARITH_TAC; ARITH_TAC; REFL_TAC; REFL_TAC;
    ASM_REWRITE_TAC[VAL_WORD_0; s2n_cdx_env_gcc13_O2] THEN
    DISJ2_TAC THEN DISJ2_TAC THEN REWRITE_TAC[CONTAINED_QFREE] THEN
    CONV_TAC NUM_REDUCE_CONV;
    X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN CONJ_TAC THENL
     [S2N_CHV2_UT_CORE;
      ASM_REWRITE_TAC[VAL_WORD_0; S2N_CHV2_BYTELIST0]]];;

(* a read of the configuration in the state s' of the call, from the second  *)
(* region                                                                    *)

let S2N_CHV2_ST_READ (lem:thm) (k:int) : tactic =
  fun (asl,w) ->
    let st = find (fun th ->
      s2n_chv2_head_is "s2n_cdx_state_gcc13_O2" (concl th)) (map snd asl) in
    let s' = last(snd(strip_comb(concl st))) in
    let kt = mk_small_numeral k in
    let th = MP (SPECL [`pc:num`; `config:int64`; `xv:num`; `dv:num`; s'; kt]
                   lem)
                (CONJ st (EQT_ELIM(NUM_REDUCE_CONV
                   (mk_binary "<=" (mk_binary "+" (kt,
                      if lem == S2N_CHV2_STATE_CFG64 then `8` else `4`),
                      `552`))))) in
    ACCEPT_TAC th (asl,w);;

let S2N_CHV2_CASE_NPN : tactic =
  S2N_CHV2_USE_TAC S2N_KT_INST_6
    (S2N_CHV2_EXTRA @
     ["osize",`word(cx DIV 2 EXP (8 * 4048)):int32`;
      "config",`config:int64`;
      "cfgw",`word(s2n_elp_bytes_gcc13_O2 xv 0 4):int32`;
      "bdata",`word(s2n_elp_bytes_gcc13_O2 xv 56 8):int64`;
      "bsz",`word(s2n_elp_bytes_gcc13_O2 xv 64 4):int32`]) THEN
  SUBGOAL_THEN `word(cx DIV 2 EXP (8 * 4048)):int32 = word 0` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_CHV2_WORD32_OF_BYTES] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [S2N_CHV2_MODEL_ACCEPT;
    REFL_TAC;
    REWRITE_TAC[S2N_CHV2_WORD64_OF_BYTES] THEN ASM_REWRITE_TAC[];
    FIRST_ASSUM ACCEPT_TAC;
    S2N_CHV2_ENV_TAC;
    X_GEN_TAC `s':armstate` THEN
    DISCH_THEN(ACCEPT_TAC o MATCH_MP S2N_CHV2_STATE_CFG32_0);
    DISCH_TAC THEN CONJ_TAC THENL
     [S2N_CHV2_ENV_TAC;
      X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN CONJ_TAC THENL
       [S2N_CHV2_ST_READ S2N_CHV2_STATE_CFG64 56;
        S2N_CHV2_ST_READ S2N_CHV2_STATE_CFG32 64]];
    DISCH_TAC THEN FIRST_X_ASSUM(fun th ->
      if is_neg(concl th) then
        (FIRST_ASSUM(fun a -> CONTR_TAC(MP (NOT_ELIM th) a)))
      else NO_TAC)];;

(* ------------------------------------------------------------------------- *)
(* The server name (4).                                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_M_CONNB_STMT =
  s2n_hsl_ch_mk_lemma [] [`val(conn:int64) + 4280 <= 2 EXP 64`];;
let S2N_CHV2_M_CONNB = prove(S2N_CHV2_M_CONNB_STMT,
  s2n_chv2_start S2N_CHV2_APART_DEFS THEN
  SUBGOAL_THEN `ALL (nonoverlapping (word 0:int64,1)) regions0` ASSUME_TAC
    THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `ALL (nonoverlapping (word 0:int64,4096)) regions0`
      then ACCEPT_TAC(MP (SPECL [`(word 0:int64,1)`; `(word 0:int64,4096)`;
                                 `regions0:(int64#num)list`]
                                S2N_CHV2_ALL_SUB)
                         (CONJ S2N_CHV2_P0_SUB th))
      else NO_TAC);
    ALL_TAC] THEN
  MP_TAC S2N_CHV2_CARVE_INST THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_KT_IANA_4 = prove
 (`S2N_KT_IANA 4 = word 0`,
  REWRITE_TAC[S2N_KT_IANA] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[]);;

let S2N_CHV2_CASE_SN : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let dec = s2n_chv2_find_asm asl (fun c ->
    try lhand c = `s2n_get_client_hello_gcc13_O2 (l:byte list)` && is_eq c
    with Failure _ -> false) in
  let hello = rand(rand(concl dec)) in
  ignore hello;
  let kwinv = s2n_chv2_find_asm asl (fun c ->
    is_conj c && s2n_chv2_head_is "S2N_KW_INV" (lhand c)) in
  let inv0 = CONJUNCT1(REWRITE_RULE[S2N_KW_INV; S2N_KW_INV0] (CONJUNCT1 kwinv))
    in
  let c4 = find (fun th ->
    concl th = `4 <= 4 ==> s2n_elp_bytes_gcc13_O2 cx 2128 1 =
                           s2n_elp_bytes_gcc13_O2 ccx 2128 1`)
             (CONJUNCTS inv0) in
  let b1 = MP c4 (ARITH_RULE `4 <= 4`) in
  let same_e = s2n_chv2_find_asm asl (fun c ->
    c = `S2N_KT_SAME S2N_CHV2_UNION0 c0e ccx`) in
  let disj = EQT_ELIM((REWRITE_CONV[S2N_CHV2_UNION0; APPEND; S2N_KT_DISJ] THENC
                       NUM_REDUCE_CONV) `S2N_KT_DISJ (2128,1) S2N_CHV2_UNION0`)
                         in
  let b2 = MP (SPECL [`1`; `S2N_CHV2_UNION0`; `c0e:num`; `ccx:num`; `2128`]
                 S2N_KT_BYTES_FROM_SAME)
              (CONJ same_e (CONJ disj (EQT_ELIM(NUM_REDUCE_CONV
                 `2128 + 1 <= 4280`)))) in
  let gap = s2n_chv2_mp_hh (SPEC_ALL (S2N_CHV2_GAP_SN ())) hh in
  let hello_th = MATCH_MP S2N_HSL_CH_HELLO_SOME dec in
  let static = snd(find (fun (_,th) ->
    let c = concl th in
    is_forall c &&
    (let _,b = dest_forall c in
     is_imp b && is_conj(snd(dest_imp b)) &&
     s2n_chv2_has_sub (string_of_term c) "S2N_KT_RESP")) asl) in
  let iana4 = TRANS (CONJUNCT1(MP (SPEC `4` static)
                (EQT_ELIM(NUM_REDUCE_CONV `4 < 20`)))) S2N_KT_IANA_4 in
  let dd_eq = REWRITE_CONV[hello_th; S2N_HSL_CH_EXTS; iana4]
    `S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO (l:byte list)))
                   ((iana:num->int16) 4)` in
  let gapi = MP (SPECL [`hv:int16`;`hr:byte list`;`hsid:byte list`;
                        `hcs:int16 list`;`hcm:byte list`;
                        `hes:tls_exts option`;`hrest:byte list`] gap) dec in
  let connb = s2n_chv2_mp_hh (SPEC_ALL S2N_CHV2_M_CONNB) hh in
  (S2N_CHV2_USE_TAC S2N_KT_INST_4 S2N_CHV2_EXTRA THEN
   REPEAT CONJ_TAC THENL
    [S2N_CHV2_LINK_TAC;
     REWRITE_TAC[b1; b2; dd_eq] THEN ACCEPT_TAC gapi;
     S2N_CHV2_MODEL_ACCEPT;
     DISCH_THEN(K ALL_TAC) THEN ACCEPT_TAC connb]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The application layer protocol negotiation (5): in the scope the          *)
(* configuration has no protocols and the connection none, so that the       *)
(* callback returns before it reads anything else (the lemma for the empty   *)
(* list of the server) and keeps the connection.                             *)
(* ------------------------------------------------------------------------- *)

let S2N_CDXG_CLIENT_ALPN_EMPTY = S2N_CDX_LIFT S2N_CDX5_ALPN_EMPTY;;

let s2n_kt_rtac_alpn : tactic =
  REWRITE_TAC[s2n_kt_rs_th 5] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_KT_PUT_ID; S2N_KT_SAME_REFL] THEN
  ASM_MESON_TAC[];;

let S2N_KT_INST_5 =
  s2n_kt_inst_prove_l 5 S2N_CDXG_CLIENT_ALPN_EMPTY s2n_kt_rtac_alpn;;

let S2N_CHV2_M_CONFB_STMT =
  s2n_hsl_ch_mk_lemma [] [`val(config:int64) + 552 <= 2 EXP 64`];;
let S2N_CHV2_M_CONFB = prove(S2N_CHV2_M_CONFB_STMT,
  s2n_chv2_start S2N_CHV2_APART_DEFS THEN
  SUBGOAL_THEN `ALL (nonoverlapping (word 0:int64,1)) regions0` ASSUME_TAC
    THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `ALL (nonoverlapping (word 0:int64,4096)) regions0`
      then ACCEPT_TAC(MP (SPECL [`(word 0:int64,1)`; `(word 0:int64,4096)`;
                                 `regions0:(int64#num)list`]
                                S2N_CHV2_ALL_SUB)
                         (CONJ S2N_CHV2_P0_SUB th))
      else NO_TAC);
    ALL_TAC] THEN
  MP_TAC S2N_CHV2_CARVE_INST THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_CHV2_M_ALPN0_STMT =
  s2n_hsl_ch_mk_lemma []
   [`word(s2n_elp_bytes_gcc13_O2 xv 64 4):int32 = word 0`];;
let S2N_CHV2_M_ALPN0 = prove(S2N_CHV2_M_ALPN0_STMT,
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_rel;
                  s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  MP_TAC(SPECL [`config:int64`; `552`; `xv:num`; `64`; `s:armstate`]
    S2N_CHV2_READ32) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                  ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(fun a ->
    if concl a = `read (memory :> bytes32 (word_add config (word 64))) s =
                  word 0` then ACCEPT_TAC(TRANS (SYM th) a) else NO_TAC)));;
  (length (hyp S2N_CHV2_M_ALPN0));;

let S2N_CHV2_CASE_ALPN : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let confb = s2n_chv2_mp_hh (SPEC_ALL S2N_CHV2_M_CONFB) hh in
  let alpn0 = s2n_chv2_mp_hh (SPEC_ALL S2N_CHV2_M_ALPN0) hh in
  (S2N_CHV2_USE_TAC S2N_KT_INST_5 (S2N_CHV2_EXTRA @ ["config",`config:int64`])
    THEN
   SUBGOAL_THEN `word(cx DIV 2 EXP (8 * 4048)):int32 = word 0` ASSUME_TAC THENL
    [REWRITE_TAC[S2N_CHV2_WORD32_OF_BYTES] THEN ASM_REWRITE_TAC[]; ALL_TAC]
      THEN
   REPEAT CONJ_TAC THENL
    [S2N_CHV2_LINK_TAC;
     S2N_CHV2_MODEL_ACCEPT;
     FIRST_ASSUM ACCEPT_TAC;
     REWRITE_TAC[S2N_CHV2_WORD64_OF_BYTES] THEN ASM_REWRITE_TAC[];
     FIRST_ASSUM ACCEPT_TAC;
     ACCEPT_TAC confb;
     S2N_CHV2_ENV_TAC;
     X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
     CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
     FIRST_ASSUM(fun st ->
       if s2n_chv2_head_is "s2n_cdx_state_gcc13_O2" (concl st) then
         ACCEPT_TAC(TRANS
           (MP (SPECL [`pc:num`; `config:int64`; `xv:num`; `dv:num`;
                       `s':armstate`; `64`] S2N_CHV2_STATE_CFG32)
               (CONJ st (EQT_ELIM(NUM_REDUCE_CONV `64 + 4 <= 552`))))
           alpn0)
       else NO_TAC)]) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The supported versions callback (type 0): the region.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_PUT_OTHER = prove
 (`!x k l v p m.
     (p + m <= k \/ k + l <= p)
     ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) p m =
         s2n_elp_bytes_gcc13_O2 x p m`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1 S2N_KT_BYTES_PUT) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2 S2N_KT_BYTES_PUT)) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_CHV2_PUT2_OTHER = prove
 (`!x k1 l1 v1 k2 l2 v2 p m.
     (p + m <= k1 \/ k1 + l1 <= p) /\ (p + m <= k2 \/ k2 + l2 <= p)
     ==> s2n_elp_bytes_gcc13_O2
          (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2 x k1 l1 v1) k2 l2 v2)
          p m =
         s2n_elp_bytes_gcc13_O2 x p m`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[S2N_CHV2_PUT_OTHER]);;

let S2N_CHV2_PUT3_OTHER = prove
 (`!x k1 l1 v1 k2 l2 v2 k3 l3 v3 p m.
     (p + m <= k1 \/ k1 + l1 <= p) /\ (p + m <= k2 \/ k2 + l2 <= p) /\
     (p + m <= k3 \/ k3 + l3 <= p)
     ==> s2n_elp_bytes_gcc13_O2
          (s2n_elp_put_gcc13_O2 (s2n_elp_put_gcc13_O2
            (s2n_elp_put_gcc13_O2 x k1 l1 v1) k2 l2 v2) k3 l3 v3) p m =
         s2n_elp_bytes_gcc13_O2 x p m`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[S2N_CHV2_PUT_OTHER]);;

(* a byte inside the region written by a put *)

let S2N_CHV2_PUT_IN = prove
 (`!c k n x i. i < n
      ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 c k n x) (k + i) 1 =
          s2n_elp_bytes_gcc13_O2 x i 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s2n_elp_put_gcc13_O2 c k n x`; `k:num`; `n:num`; `i:num`;
                `1`] S2N_KT_BYTES_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_KT_BYTES_PUT)] THEN
  MP_TAC(SPECL [`x:num`; `i:num`; `1`; `n:num`] S2N_KT_BYTES_MOD) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN
  REWRITE_TAC[GSYM(REWRITE_CONV[s2n_elp_bytes_gcc13_O2]
      `s2n_elp_bytes_gcc13_O2 y i 1`)] THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; ARITH_RULE `8 * 1 = 8`] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_CHV2_SAME_PUTREG = prove
 (`!c k n x (w:(num#num)list).
     (!i. i < n /\ ~S2N_KT_IN (k + i) w
          ==> s2n_elp_bytes_gcc13_O2 x i 1 =
              s2n_elp_bytes_gcc13_O2 c (k + i) 1)
     ==> S2N_KT_SAME w c (s2n_elp_put_gcc13_O2 c k n x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_KT_SAME] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `q < k` THENL
   [MATCH_MP_TAC S2N_CHV2_PUT_OTHER THEN DISJ1_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `k + n <= q` THENL
   [MATCH_MP_TAC S2N_CHV2_PUT_OTHER THEN DISJ2_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `q = k + (q - k)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `q - k < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:num`; `k:num`; `n:num`; `x:num`; `q - k`] S2N_CHV2_PUT_IN)
    THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q - k`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `k + (q - k) = q` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* the bytes of a window of c *)
let S2N_CHV2_BYTES_WIN = prove
 (`!c k n i. i < n
      ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 c k n) i 1 =
          s2n_elp_bytes_gcc13_O2 c (k + i) 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:num`; `k:num`; `n:num`; `i:num`; `1`] S2N_KT_BYTES_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2]);;

(* the region of the supported versions callback: only the bytes 0, 2 and    *)
(* 1696 of the window may change                                             *)

let S2N_CHV2_SV_REGION_OTHER = prove
 (`!pv config override cpolicy lo sv alert (d:byte list) (cw:num) i.
     i < 1697 /\ ~(i = 0) /\ ~(i = 2) /\ ~(i = 1696)
     ==> s2n_elp_bytes_gcc13_O2
          (s2n_cdx5_sv_region_gcc13_O2 pv config override cpolicy lo sv alert
            d cw) i 1 = s2n_elp_bytes_gcc13_O2 cw i 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_cdx5_sv_region_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[s2n_cdx5_sv_reset_gcc13_O2] THEN
    MATCH_MP_TAC S2N_CHV2_PUT3_OTHER THEN ASM_ARITH_TAC;
    COND_CASES_TAC THENL
     [REWRITE_TAC[s2n_cdx5_sv_reset_gcc13_O2] THEN
      MATCH_MP_TAC S2N_CHV2_PUT3_OTHER THEN ASM_ARITH_TAC;
      MATCH_MP_TAC S2N_CHV2_PUT2_OTHER THEN ASM_ARITH_TAC]]);;

(* the choice of the version: copies of the lemmas of                       *)
(* s2n_extensions_client_supported_versions_process_proof.ml                *)

let S2N_CHV2_SELV_CLAUSES = prove
 (`(!lo hi. s2n_selected_version_gcc13_O2 lo hi [] = 0) /\
   (!lo hi v vs.
      s2n_selected_version_gcc13_O2 lo hi (CONS v vs) =
      if lo <= s2n_version_number_gcc13_O2 v /\
         s2n_version_number_gcc13_O2 v <= hi
      then MAX (s2n_version_number_gcc13_O2 v)
               (s2n_selected_version_gcc13_O2 lo hi vs)
      else s2n_selected_version_gcc13_O2 lo hi vs)`,
  REWRITE_TAC[s2n_selected_version_gcc13_O2; ITLIST]);;

let S2N_CHV2_SELV_OFFERED = prove
 (`!lo hi vs.
     ~(s2n_selected_version_gcc13_O2 lo hi vs = 0)
     ==> ?v. MEM v vs /\
             s2n_version_number_gcc13_O2 v =
             s2n_selected_version_gcc13_O2 lo hi vs /\
             lo <= s2n_selected_version_gcc13_O2 lo hi vs /\
             s2n_selected_version_gcc13_O2 lo hi vs <= hi`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[S2N_CHV2_SELV_CLAUSES; MEM; MAX] THEN
  REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let S2N_CHV2_SELV_HIGHEST = prove
 (`!lo hi vs v.
     MEM v vs /\ lo <= s2n_version_number_gcc13_O2 v /\
     s2n_version_number_gcc13_O2 v <= hi
     ==> s2n_version_number_gcc13_O2 v <=
         s2n_selected_version_gcc13_O2 lo hi vs`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[S2N_CHV2_SELV_CLAUSES; MEM; MAX] THEN
  REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
  ASM_MESON_TAC[LE_TRANS; LE_REFL; NOT_LE; LT_IMP_LE]);;

let S2N_CHV2_SV_SEL = prove
 (`!lo (vs:int16 list) (sv:byte).
     val sv = 34 /\ MEM (word 772:int16) vs /\
     ~(s2n_selected_version_gcc13_O2 lo (val sv) vs = 0)
     ==> s2n_selected_version_gcc13_O2 lo (val sv) vs = 34`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`lo:num`; `val(sv:byte)`; `vs:int16 list`]
    S2N_CHV2_SELV_OFFERED) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`lo:num`; `val(sv:byte)`; `vs:int16 list`; `word 772:int16`]
    S2N_CHV2_SELV_HIGHEST) THEN
  SUBGOAL_THEN `s2n_version_number_gcc13_O2 (word 772:int16) = 34`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_version_number_gcc13_O2; VAL_WORD; DIMINDEX_16] THEN
    CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ASM_ARITH_TAC]);;


let S2N_CHV2_SV_ERR_FACTS = prove
 (`!pv config override cpolicy lo sv htype mnum (d:byte list).
     33 < val pv /\
     s2n_cdx5_sv_error_gcc13_O2 pv config override cpolicy lo sv htype mnum
       d = NONE
     ==> ~(config = word 0) /\ ~(override = word 0 /\ cpolicy = word 0) /\
         ~(d = []) /\
         ~(tls_decode s2n_get_supported_versions_gcc13_O2 d = NONE) /\
         ~(s2n_client_version_gcc13_O2 (s2n_cdx5_sv_vs_gcc13_O2 d) = 0) /\
         ~(s2n_selected_version_gcc13_O2 lo (val sv)
            (s2n_cdx5_sv_vs_gcc13_O2 d) = 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cdx5_sv_error_gcc13_O2] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN ASM_ARITH_TAC);;


let S2N_CHV2_SV_BYTE = prove
 (`!pv config override cpolicy lo sv htype mnum alert (d:byte list) (cc:num).
     33 < val pv /\ val sv = 34 /\
     (!vs. tls_decode s2n_get_supported_versions_gcc13_O2 d = SOME vs
           ==> MEM (word 772:int16) vs) /\
     s2n_cdx5_sv_error_gcc13_O2 pv config override cpolicy lo sv htype mnum
       d = NONE
     ==> s2n_elp_bytes_gcc13_O2
          (s2n_elp_put_gcc13_O2 cc 161 1697
            (s2n_cdx5_sv_region_gcc13_O2 pv config override cpolicy lo sv
              alert d (s2n_elp_bytes_gcc13_O2 cc 161 1697))) 163 1 = 34`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`pv:byte`; `config:int64`; `override:int64`;
                `cpolicy:int64`; `lo:num`; `sv:byte`; `htype:int32`;
                `mnum:int32`; `d:byte list`] S2N_CHV2_SV_ERR_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?vs0. tls_decode s2n_get_supported_versions_gcc13_O2 d =
                      SOME(vs0:int16 list)` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `tls_decode s2n_get_supported_versions_gcc13_O2
                    (d:byte list)` (cases "option")) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_cdx5_sv_vs_gcc13_O2 d = vs0` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[s2n_cdx5_sv_vs_gcc13_O2; S2N_CDX5_THE]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (word 772:int16) vs0` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_forall(concl th) then
        FIRST_ASSUM(fun eq ->
          if concl eq = `tls_decode s2n_get_supported_versions_gcc13_O2
                          (d:byte list) = SOME(vs0:int16 list)`
          then ACCEPT_TAC(MP (SPEC `vs0:int16 list` th) eq) else NO_TAC)
      else NO_TAC); ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if concl th = `s2n_cdx5_sv_vs_gcc13_O2 (d:byte list) = (vs0:int16 list)`
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th else NO_TAC) THEN
  SUBGOAL_THEN `s2n_selected_version_gcc13_O2 lo 34 (vs0:int16 list) = 34`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`lo:num`; `vs0:int16 list`; `sv:byte`] S2N_CHV2_SV_SEL) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_elp_bytes_gcc13_O2
     (s2n_elp_put_gcc13_O2 cc 161 1697
       (s2n_cdx5_sv_region_gcc13_O2 pv config override cpolicy lo sv alert d
         (s2n_elp_bytes_gcc13_O2 cc 161 1697))) (161 + 2) 1 =
    s2n_elp_bytes_gcc13_O2
       (s2n_cdx5_sv_region_gcc13_O2 pv config override cpolicy lo sv alert d
         (s2n_elp_bytes_gcc13_O2 cc 161 1697)) 2 1`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CHV2_PUT_IN THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC) THEN CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `~(val(pv:byte) <= 33)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_cdx5_sv_region_gcc13_O2] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_EQ; COND_CLAUSES] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_KT_BYTES_PUT)] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The instance of the supported versions callback (type 0).                 *)
(* ------------------------------------------------------------------------- *)

let s2n_kt_extra_sv =
 `33 < val(s2n_connection_protocol_version_gcc13_O2 (actual:byte)
            (mode:int32) (cv:byte) (sv:byte)) /\
  val sv = 34 /\
  (!vs. tls_decode s2n_get_supported_versions_gcc13_O2 (d:byte list) =
        SOME vs ==> MEM (word 772:int16) vs)`;;

let s2n_kt_rtac_sv : tactic =
  REWRITE_TAC[s2n_kt_rs_th 0] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhs(concl th) = `c':num`
    then SUBST_ALL_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhs(concl th) = `m':num`
    then SUBST_ALL_TAC th else NO_TAC) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_CHV2_SAME_PUTREG THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[S2N_KT_IN] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(i = 0) /\ ~(i = 2) /\ ~(i = 1696)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[S2N_CHV2_SV_REGION_OTHER; S2N_CHV2_BYTES_WIN];
    REFL_TAC;
    REFL_TAC;
    MATCH_MP_TAC S2N_CHV2_SV_BYTE THEN
    MAP_EVERY EXISTS_TAC [`htype:int32`; `mnum:int32`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let S2N_KT_INST_0 =
  s2n_kt_inst_prove_x 0 S2N_CDXG_CLIENT_SUPPORTED_VERSIONS_RECV
    s2n_kt_extra_sv s2n_kt_rtac_sv;;

(* ------------------------------------------------------------------------- *)
(* The policy supports TLS 1.3, in the ghost form of the entry.              *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_SPS_CONG = prove
 (`!(policy:int64) n (pol:num->int64) (pol':num->int64) (fl:num->byte)
    (fl':num->byte) cp cnt (mrv:num->byte) (mrv':num->byte).
     (!i. i < n ==> pol' i = pol i) /\ (!i. i < n ==> fl' i = fl i) /\
     (!j. j < val cnt ==> mrv' j = mrv j)
     ==> (s2n_sps_supports_tls13_gcc13_O2 policy n pol' fl' cp cnt mrv' <=>
          s2n_sps_supports_tls13_gcc13_O2 policy n pol fl cp cnt mrv)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "P")
    (CONJUNCTS_THEN2 (LABEL_TAC "F") (LABEL_TAC "M"))) THEN
  REWRITE_TAC[s2n_sps_supports_tls13_gcc13_O2] THEN
  ASM_CASES_TAC `policy:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\i. i < n /\ pol' i = (policy:int64)) =
                (\i. i < n /\ pol i = policy)` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN BETA_TAC THEN
    ASM_CASES_TAC `i < n` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `?i. i < n /\ pol i = (policy:int64)` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(minimal i. i < n /\ pol i = (policy:int64)) < n`
      ASSUME_TAC THENL
     [MP_TAC(ISPEC `\i. i < n /\ pol i = (policy:int64)` MINIMAL) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
      SUBGOAL_THEN `(fl':num->byte) (minimal i. i < n /\ pol i =
          (policy:int64)) =
                    (fl:num->byte) (minimal i. i < n /\ pol i = policy)`
        (fun th -> REWRITE_TAC[th]) THEN
      USE_THEN "F" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let S2N_CHV2_POL_ARR_EL = prove
 (`!n (arr:int64) (s:armstate) j. j < n
     ==> EL j (s2n_pol_arr arr n s) =
         read (memory :> bytes64 (word_add arr (word (8 * j)))) s`,
  INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  X_GEN_TAC `arr:int64` THEN X_GEN_TAC `s:armstate` THEN
  X_GEN_TAC `j:num` THEN
  STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THENL
   [DISCH_TAC THEN
    REWRITE_TAC[s2n_pol_arr; EL; HD; MULT_CLAUSES; WORD_ADD_0];
    REWRITE_TAC[LT_SUC; s2n_pol_arr; EL; TL] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`word_add (arr:int64) (word 8)`;
                                  `s:armstate`; `n':num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `word_add (word_add (arr:int64) (word 8)) (word (8 * n')) =
                  word_add arr (word (8 * SUC n'))`
    (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[MULT_CLAUSES; ADD1] THEN
    CONV_TAC WORD_RULE]);;


let S2N_CHV2_M_TLS13_STMT =
  s2n_hsl_ch_mk_lemma []
   [`s2n_sps_supports_tls13_gcc13_O2
      (if override:int64 = word 0 then cpolicy:int64 else override) 216
      ptab ftab cp ncs mrv`];;

let S2N_CHV2_M_TLS13 = prove(S2N_CHV2_M_TLS13_STMT,
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_ok;
                  LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `s2n_policy_of (conn:int64) (s:armstate) =
          (if override:int64 = word 0 then cpolicy:int64 else override)`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_policy_of; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_pol_cp (conn:int64) (s:armstate) = (cp:int64)`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_cp] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `read (memory :> bytes16 (cp:int64)) (s:armstate) =
                (ncs:int16)` ASSUME_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_pol_suite_list (conn:int64) (s:armstate) =
          s2n_pol_arr (suites:int64) (val(ncs:int16)) s` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_suite_list; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j < val(ncs:int16)
        ==> read (memory :> bytes8
              (word_add (EL j (s2n_pol_arr (suites:int64) (val ncs)
                                 (s:armstate))) (word 100))) s =
            (mrv:num->byte) j` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`val(ncs:int16)`; `suites:int64`; `s:armstate`; `j:num`]
      S2N_CHV2_POL_ARR_EL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         (let b = snd(dest_forall(concl th)) in
          is_imp b && can (find_term (fun t -> t = `mrv:num->byte`)) b &&
          can (find_term (fun t -> t = `cs:num->int64`)) b)
      then
        (let inst = MP (SPEC `j:num` th) (ASSUME `j < val(ncs:int16)`) in
         let a,b = CONJ_PAIR inst in
         REWRITE_TAC[a] THEN ACCEPT_TAC b)
      else NO_TAC); ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_pol_tls13 pc (conn:int64) (s:armstate)` then
      MP_TAC(REWRITE_RULE[s2n_pol_tls13] th) else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_pol_suite_list (conn:int64) (s:armstate) =
                   s2n_pol_arr (suites:int64) (val(ncs:int16)) s`
    then REWRITE_TAC[th] else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_policy_of (conn:int64) (s:armstate) =
          (if override:int64 = word 0 then cpolicy:int64 else override)`
    then REWRITE_TAC[th] else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_pol_cp (conn:int64) (s:armstate) = (cp:int64)`
    then REWRITE_TAC[th] else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `read (memory :> bytes16 (cp:int64)) (s:armstate) =
                   (ncs:int16)`
    then REWRITE_TAC[th] else NO_TAC) THEN
  MP_TAC(SPECL
   [`(if override:int64 = word 0 then cpolicy:int64 else override)`; `216`;
    `ptab:num->int64`;
    `(\i. read (memory :> bytes64 (word (pc + 1141744 + 24 * i + 8)))
            (s:armstate)):num->int64`;
    `ftab:num->byte`;
    `(\i. read (memory :> bytes8 (word (pc + 1141744 + 24 * i + 16)))
            (s:armstate)):num->byte`;
    `cp:int64`; `ncs:int16`; `mrv:num->byte`;
    `(\j. read (memory :> bytes8
            (word_add (EL j (s2n_pol_arr (suites:int64) (val(ncs:int16))
                               (s:armstate))) (word 100))) s):num->byte`]
   S2N_CHV2_SPS_CONG) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THENL
     [FIRST_ASSUM(fun th ->
        if is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
           (let b = snd(dest_forall(concl th)) in
            lhand b = `i < 216` && is_conj(rand b) &&
            can (find_term (fun t -> t = `ptab:num->int64`)) b)
        then ACCEPT_TAC(CONJUNCT1(MP (SPEC `i:num` th) (ASSUME `i < 216`)))
        else NO_TAC);
      FIRST_ASSUM(fun th ->
        if is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
           (let b = snd(dest_forall(concl th)) in
            lhand b = `i < 216` && is_conj(rand b) &&
            can (find_term (fun t -> t = `ptab:num->int64`)) b)
        then ACCEPT_TAC(CONJUNCT2(MP (SPEC `i:num` th) (ASSUME `i < 216`)))
        else NO_TAC);
      FIRST_ASSUM(fun th ->
        if is_forall(concl th) &&
           (let b = snd(dest_forall(concl th)) in
            is_imp b && can (find_term (fun t -> t = `mrv:num->byte`)) b &&
            not(is_conj(rand b)))
        then ACCEPT_TAC(MP (SPEC `i:num` th) (ASSUME `i < val(ncs:int16)`))
        else NO_TAC)];
    ALL_TAC] THEN
  DISCH_THEN(fun iff -> DISCH_THEN(fun f -> ACCEPT_TAC(EQ_MP iff f))));;

(* ------------------------------------------------------------------------- *)
(* The facts at the entry for the supported versions callback.               *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_M_SV34_STMT =
  s2n_hsl_ch_mk_lemma [] [`s2n_elp_bytes_gcc13_O2 c0e 162 1 = 34`];;
let S2N_CHV2_M_SV34 = prove(S2N_CHV2_M_SV34_STMT,
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_ok;
                  s2n_srv_int_core; s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `162`; `s:armstate`]
    S2N_CHV2_READ8) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                  ALL_TAC] THEN
  DISCH_THEN(fun th ->
    FIRST_ASSUM(fun a ->
      if concl a = `read (memory :> bytes8
                    (word_add conn (word 162))) (s:armstate) = sv0` then
        FIRST_ASSUM(fun b ->
          if concl b = `sv0:byte = word 34` then
            (let eq = TRANS (SYM th) (TRANS a b) in
             MP_TAC(MP (SPECL [`s2n_elp_bytes_gcc13_O2 c0e 162 1`; `34`]
                          S2N_KT_BYTE_EQ)
                       (CONJ (SPECL [`c0e:num`; `162`] S2N_KT_BYTE_LT)
                             (EQT_ELIM(NUM_REDUCE_CONV `34 < 256`)))) THEN
             REWRITE_TAC[eq])
          else NO_TAC)
      else NO_TAC)));;

let S2N_CHV2_M_UPV_STMT =
  s2n_hsl_ch_mk_lemma []
   [`read (memory :> bytes64 (word(pc + 1048344))) (s:armstate) =
     word(pc + 1221748)`];;

let S2N_CHV2_M_UPV = prove(S2N_CHV2_M_UPV_STMT,
  s2n_chv2_start [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                  LET_DEF; LET_END_DEF] THEN
  ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
    ~select:(elf_slots_at [1048344]) THEN
  RULE_ASSUM_TAC s2n_chv2_slot_norm THEN
  FIRST_ASSUM(fun th ->
    if concl th = `read (memory :> bytes64 (word (pc + 1048344))) (s:armstate)
                   = word (pc + 1221748)`
    then ACCEPT_TAC th else NO_TAC));;


let S2N_CHV2_M_FLAG_STMT =
  s2n_hsl_ch_mk_lemma []
   [`read (memory :> bytes8 (word(pc + 1221748))) (s:armstate) = word 0`];;
let S2N_CHV2_M_FLAG = prove(S2N_CHV2_M_FLAG_STMT,
  s2n_chv2_start [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                  s2n_lib_static; LET_DEF; LET_END_DEF] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `read (memory :> bytes8 (word (pc + 1221748)))
                    (s:armstate) = word 0`
    then ACCEPT_TAC th else NO_TAC));;

let S2N_CHV2_M_POL72_STMT =
  s2n_hsl_ch_mk_lemma []
   [`s2n_cdx_env_gcc13_O2 pc (config:int64) 552
      ((if override:int64 = word 0 then cpolicy:int64 else override),72)`];;

let S2N_CHV2_M_POL72 = prove(S2N_CHV2_M_POL72_STMT,
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_ok;
                  LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `s2n_policy_of (conn:int64) (s:armstate) =
          (if override:int64 = word 0 then cpolicy:int64 else override)`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_policy_of; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_pol_static pc (conn:int64) (s:armstate)` then
      MP_TAC(REWRITE_RULE[s2n_pol_static; s2n_pol_regions; LET_DEF;
                          LET_END_DEF; ALL_APPEND; ALL] th)
    else NO_TAC) THEN
  DISCH_THEN(fun th -> MP_TAC(CONJUNCT1(CONJUNCT1 th))) THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_policy_of (conn:int64) (s:armstate) =
          (if override:int64 = word 0 then cpolicy:int64 else override)`
    then REWRITE_TAC[th] else NO_TAC) THEN
  REWRITE_TAC[s2n_cdx_env_gcc13_O2; EX; ARITH_EQ] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A read of a region of the image, of the data segment or of the second     *)
(* region is the same in two states of the callback.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_CONT_READ = prove
 (`!(b:int64) m (c:int64) n (s:armstate) (s':armstate).
     contained (b,m) (c,n) /\ n < 2 EXP 64 /\
     read (memory :> bytes(c,n)) s' = read (memory :> bytes(c,n)) s
     ==> read (memory :> bytes(b,m)) s' = read (memory :> bytes(b,m)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`b:int64`; `c:int64`; `m:num`; `n:num`]
    CONTAINED_BYTES_AS_SUBCOMPONENT) THEN
  ASM_REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_THEN(X_CHOOSE_THEN `cc:(num,num)component` SUBST1_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  REWRITE_TAC[COMPONENT_COMPOSE_ASSOC; READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHV2_IMG_READ = prove
 (`!pc (s:armstate).
     aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc
     ==> read (memory :> bytes(word pc,libs2n_size)) s =
         num_of_bytelist s2n_tls_libs2n_gcc13_O2_mc`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[aligned_bytes_loaded; bytes_loaded; READ_BYTELIST_EQ_BYTES;
              LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] THEN
  MESON_TAC[]);;

let S2N_CHV2_ENV_READ = prove
 (`!pc xa xl xv dv (s:armstate) (s':armstate) (a:int64) n (b:int64) m.
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s /\
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s' /\
     s2n_cdx_env_gcc13_O2 pc xa xl (a,n) /\ contained (b,m) (a,n) /\
     xl < 2 EXP 64
     ==> read (memory :> bytes(b,m)) s' = read (memory :> bytes(b,m)) s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_cdx_env_gcc13_O2; s2n_cdx_state_gcc13_O2] THEN
  STRIP_TAC THEN MATCH_MP_TAC S2N_CHV2_CONT_READ THENL
   [EXISTS_TAC `word pc:int64` THEN EXISTS_TAC `libs2n_size:num` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_TRANS THEN EXISTS_TAC `a:int64` THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      MP_TAC(SPECL [`pc:num`; `s':armstate`] S2N_CHV2_IMG_READ) THEN
      MP_TAC(SPECL [`pc:num`; `s:armstate`] S2N_CHV2_IMG_READ) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC `word(pc + libs2n_data):int64` THEN
    EXISTS_TAC `libs2n_data_size:num` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_TRANS THEN EXISTS_TAC `a:int64` THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
      ASM_REWRITE_TAC[]];
    EXISTS_TAC `xa:int64` THEN EXISTS_TAC `xl:num` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_TRANS THEN EXISTS_TAC `a:int64` THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]]]);;

let S2N_CHV2_CCX_BYTE = prove
 (`!c0e c0 cci ccx (b:bool) v1 v2 k.
     b /\
     cci = (if b then c0
            else s2n_prch_splice_gcc13_O2 c0 0 4280 [162,2,v1]) /\
     ccx = s2n_prch_splice_gcc13_O2 cci 0 4280 [600,8,v2] /\
     S2N_KT_SAME [(128,34);(1896,4);(2752,840)] c0e c0 /\
     k < 4280 /\ ~(128 <= k /\ k < 162) /\ ~(1896 <= k /\ k < 1900) /\
     ~(2752 <= k /\ k < 3592) /\ ~(600 <= k /\ k < 608)
     ==> s2n_elp_bytes_gcc13_O2 ccx k 1 = s2n_elp_bytes_gcc13_O2 c0e k 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(cci:num) = c0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhs(concl th) = `cci:num` &&
         is_cond(rhs(concl th)) then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `S2N_KT_SAME [(600,8)] cci ccx` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_KT_SPLICE1_SAME THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `k < s2n_connection_size` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 ccx k 1 =
                s2n_elp_bytes_gcc13_O2 cci k 1` ASSUME_TAC THENL
   [UNDISCH_TAC `S2N_KT_SAME [(600,8)] cci ccx` THEN
    REWRITE_TAC[S2N_KT_SAME] THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[S2N_KT_IN] THEN ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c0 k 1 =
                s2n_elp_bytes_gcc13_O2 c0e k 1` ASSUME_TAC THENL
   [UNDISCH_TAC `S2N_KT_SAME [(128,34);(1896,4);(2752,840)] c0e c0` THEN
    REWRITE_TAC[S2N_KT_SAME] THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[S2N_KT_IN] THEN ASM_ARITH_TAC; DISCH_THEN ACCEPT_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHV2_VAL_BYTES64 = prove
 (`!(a:int64) (s:armstate).
     val(read (memory :> bytes64 a) s) = read (memory :> bytes(a,8)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES64_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let S2N_CHV2_BYTES8_FROM = prove
 (`!(a:int64) (s:armstate) (s':armstate).
     read (memory :> bytes(a,1)) s' = read (memory :> bytes(a,1)) s
     ==> read (memory :> bytes8 a) s' = read (memory :> bytes8 a) s`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  ASM_REWRITE_TAC[S2N_KT_G_VAL_BYTE8]);;

let S2N_CHV2_BYTES64_FROM = prove
 (`!(a:int64) (s:armstate) (s':armstate).
     read (memory :> bytes(a,8)) s' = read (memory :> bytes(a,8)) s
     ==> read (memory :> bytes64 a) s' = read (memory :> bytes64 a) s`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  ASM_REWRITE_TAC[S2N_CHV2_VAL_BYTES64]);;

let S2N_CHV2_DATA_READ = prove
 (`!pc xa xl xv dv (s:armstate) (s':armstate) k m.
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s /\
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s' /\
     xl < 2 EXP 64 /\ libs2n_data <= k /\
     k + m <= libs2n_data + libs2n_data_size
     ==> read (memory :> bytes(word(pc + k),m)) s' =
         read (memory :> bytes(word(pc + k),m)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`;
                `s:armstate`; `s':armstate`; `word(pc + libs2n_data):int64`;
                `libs2n_data_size:num`; `word(pc + k):int64`; `m:num`]
    S2N_CHV2_ENV_READ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[s2n_cdx_env_gcc13_O2] THEN DISJ2_TAC THEN DISJ1_TAC THEN
      MATCH_MP_TAC S2N_CHV2_CONTAINED_SELF THEN
      CONV_TAC NUM_REDUCE_CONV;
      SUBGOAL_THEN `word(pc + k):int64 =
                    word_add (word(pc + libs2n_data)) (word(k - libs2n_data))`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC] THEN AP_TERM_TAC THEN
        ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC S2N_CHV2_CONTAINED_OFF THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC];
    DISCH_THEN ACCEPT_TAC]);;

let S2N_CHV2_M_OVR_STMT =
  s2n_hsl_ch_mk_lemma []
   [`word(s2n_elp_bytes_gcc13_O2 c0e 16 8):int64 = override`];;
let S2N_CHV2_M_OVR = prove(S2N_CHV2_M_OVR_STMT,
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; LET_DEF;
                  LET_END_DEF] THEN
  MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `16`; `s:armstate`]
    S2N_CHV2_READ64) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                  ALL_TAC] THEN
  FIRST_ASSUM(fun gh ->
    if concl gh = `read (memory :> bytes64 (word_add conn (word 16))) s =
                   (override:int64)`
    then (fun g -> MP_TAC gh g) else NO_TAC) THEN
  MESON_TAC[]);;

let S2N_CHV2_PV34 = prove
 (`!(mode:int32) (cv:byte) (sv:byte).
     s2n_connection_protocol_version_gcc13_O2 (word 34) mode cv sv = word 34`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_connection_protocol_version_gcc13_O2]
    THEN
  SUBGOAL_THEN `~(word 34:byte = word 0)` (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_CHV2_STATE_DATA64 = prove
 (`!pc xa xl xv dv (s:armstate) (s':armstate) k.
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s' /\
     read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s = dv /\
     k + 8 <= libs2n_data_size
     ==> read (memory :> bytes64 (word(pc + (libs2n_data + k)))) s' =
         read (memory :> bytes64 (word(pc + (libs2n_data + k)))) s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `word(pc + (libs2n_data + k)):int64 =
    word_add (word(pc + libs2n_data)) (word k)`
  SUBST1_TAC THENL [REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP S2N_CHV2_STATE_REGION) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`word(pc + libs2n_data):int64`; `libs2n_data_size:num`;
                `dv:num`; `k:num`; `s:armstate`] S2N_CHV2_READ64) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`word(pc + libs2n_data):int64`; `libs2n_data_size:num`;
                `dv:num`; `k:num`; `s':armstate`] S2N_CHV2_READ64) THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHV2_M_STATE0_STMT =
  s2n_hsl_ch_mk_lemma []
   [`s2n_cdx_state_gcc13_O2 pc (config:int64) 552 xv dv (s:armstate)`];;

let S2N_CHV2_M_STATE0 = prove(S2N_CHV2_M_STATE0_STMT,
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; LET_DEF;
                  LET_END_DEF] THEN
  REWRITE_TAC[s2n_cdx_state_gcc13_O2] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let S2N_KT_IANA_0 = prove
 (`S2N_KT_IANA 0 = word 43`,
  REWRITE_TAC[S2N_KT_IANA] THEN CONV_TAC(DEPTH_CONV EL_CONV) THEN
  REWRITE_TAC[]);;

let S2N_CHV2_EXTD_SOME = prove
 (`!es t (d:byte list). tls_find_ext t es = SOME d
                        ==> S2N_CHV2_EXTD (SOME es) t = d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_EXTD] THEN
  ASM_REWRITE_TAC[distinctness "option"; injectivity "option"] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN MESON_TAC[]);;

(* the first part of the case: facts and the instance *)

let S2N_CHV2_SV_PREP : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let mp lem = s2n_chv2_mp_hh (SPEC_ALL lem) hh in
  let tls13 = mp S2N_CHV2_M_TLS13 in
  let sv34 = mp S2N_CHV2_M_SV34 in
  let act34 = mp (S2N_CHV2_GAP_ACT ()) in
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
  let ccxb k sv =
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
    let th2 = TRANS th sv in   (* bytes ccx k 1 = 34 *)
    SUBS [SYM cxeq] th2 in     (* bytes cx k 1 = 34 *)
  let fb162 = ccxb 162 sv34 and fb163 = ccxb 163 act34 in
  MAP_EVERY ASSUME_TAC [fb162; fb163; ovr] (asl,w);;

let S2N_CHV2_M_CPOL_STMT =
  s2n_hsl_ch_mk_lemma []
   [`word(s2n_elp_bytes_gcc13_O2 xv 96 8):int64 = cpolicy`];;
let S2N_CHV2_M_CPOL = prove(S2N_CHV2_M_CPOL_STMT,
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; LET_DEF;
                  LET_END_DEF] THEN
  MP_TAC(SPECL [`config:int64`; `552`; `xv:num`; `96`; `s:armstate`]
    S2N_CHV2_READ64) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                  ALL_TAC] THEN
  FIRST_ASSUM(fun gh ->
    if concl gh = `read (memory :> bytes64 (word_add config (word 96))) s =
                   (cpolicy:int64)`
    then (fun g -> MP_TAC gh g) else NO_TAC) THEN
  MESON_TAC[]);;

(* the extras and the part of the case after the preparation *)

let s2n_chv2_sv_extras =
  S2N_CHV2_EXTRA @
  ["actual",`word(cx DIV 2 EXP (8 * 163)):byte`;
   "mode",`word(cx DIV 2 EXP (8 * 92)):int32`;
   "cv",`word(cx DIV 2 EXP (8 * 161)):byte`;
   "sv",`word(cx DIV 2 EXP (8 * 162)):byte`;
   "htype",`word(cx DIV 2 EXP (8 * 2028)):int32`;
   "mnum",`word(cx DIV 2 EXP (8 * 2032)):int32`;
   "alert",`word(cx DIV 2 EXP (8 * 1857)):byte`;
   "config",`config:int64`; "override",`override:int64`;
   "cflags",`word cx:byte`; "cpolicy",`cpolicy:int64`;
   "fflags",`fflags:byte`; "pmin",`minb:byte`];;

let S2N_CHV2_SV_E3 : tactic = fun (asl,w) ->
  let ne = s2n_chv2_find_asm asl (fun c -> c = `~(eccp:int64 = word 0)`) in
  let vers = MP (s2n_chv2_leaf_inst (S2N_KT_INST_VERS ()) asl) ne in
  let dec = s2n_chv2_find_asm asl (fun c ->
    try lhand c = `s2n_get_client_hello_gcc13_O2 (l:byte list)` && is_eq c
    with Failure _ -> false) in
  let hello = MATCH_MP S2N_HSL_CH_HELLO_SOME dec in
  let stat = snd(find (fun (_,th) ->
    let c = concl th in
    is_forall c &&
    (let _,b = dest_forall c in
     is_imp b && is_conj(snd(dest_imp b)) &&
     s2n_chv2_has_sub (string_of_term c) "S2N_KT_RESP")) asl) in
  let iana0 = CONJUNCT1(MP (SPEC `0` stat)
                (EQT_ELIM(NUM_REDUCE_CONV `0 < 20`))) in
  let iana0 = REWRITE_RULE[S2N_KT_IANA_0] iana0 in
  (MP_TAC vers THEN
   DISCH_THEN(X_CHOOSE_THEN `es:tls_exts`
     (X_CHOOSE_THEN `d:byte list`
       (X_CHOOSE_THEN `vs:int16 list` STRIP_ASSUME_TAC))) THEN
   X_GEN_TAC `vs':int16 list` THEN DISCH_TAC THEN
   SUBGOAL_THEN
    `S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l)) (iana 0) =
     (d:byte list)` ASSUME_TAC THENL
    [REWRITE_TAC[hello; S2N_HSL_CH_EXTS; iana0] THEN ASM_REWRITE_TAC[] THEN
     MATCH_MP_TAC S2N_CHV2_EXTD_SOME THEN ASM_REWRITE_TAC[];
     ALL_TAC] THEN
   UNDISCH_TAC `tls_decode s2n_get_supported_versions_gcc13_O2
                 (S2N_CHV2_EXTD (S2N_HSL_CH_EXTS (S2N_HSL_CH_HELLO l))
                   (iana 0)) = SOME(vs':int16 list)` THEN
   ASM_REWRITE_TAC[tls_decode; tls_complete; injectivity "option"] THEN
   DISCH_THEN(SUBST_ALL_TAC o SYM) THEN ASM_REWRITE_TAC[]) (asl,w);;

let S2N_CHV2_SV_ENV : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let pol72 = s2n_chv2_mp_hh (SPEC_ALL S2N_CHV2_M_POL72) hh in
  (DISCH_TAC THEN CONJ_TAC THENL
    [S2N_CHV2_ENV_TAC; DISCH_TAC THEN ACCEPT_TAC pol72]) (asl,w);;

let S2N_CHV2_SV_STATE : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let ghs = CONJUNCTS hh in
  let mp lem = s2n_chv2_mp_hh (SPEC_ALL lem) hh in
  let upv = mp S2N_CHV2_M_UPV in
  let flag = mp S2N_CHV2_M_FLAG in
  let st0 = mp S2N_CHV2_M_STATE0 in
  let cpol = mp S2N_CHV2_M_CPOL in
  let pol72 = mp S2N_CHV2_M_POL72 in
  let dvf = find (fun th ->
    concl th = `read (memory :> bytes(word(pc + 1016080),205832)) s = dv`)
    ghs in
  let gh7 = find (fun th ->
    concl th = `read (memory :> bytes8
                (if override = word 0 then cpolicy else override)) s = minb`)
    ghs in
  let a3 = s2n_chv2_find_asm asl (fun c ->
    c = `(fflags:byte) = word(s2n_elp_bytes_gcc13_O2 xv 0 1)`) in
  (X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
   fun (asl',w') ->
     let st' = s2n_chv2_find_asm asl' (s2n_chv2_head_is
       "s2n_cdx_state_gcc13_O2") in
     let reg' = CONJUNCT1(MATCH_MP S2N_CHV2_STATE_REGION st') in
     let d64 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
       (MP (SPECL [`pc:num`; `config:int64`; `552`; `xv:num`; `dv:num`;
                   `s:armstate`; `s':armstate`; `32264`] S2N_CHV2_STATE_DATA64)
           (CONJ st' (CONJ dvf (EQT_ELIM(NUM_REDUCE_CONV
              `32264 + 8 <= 205832`))))) in
     let d8 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
       (MP (SPECL [`pc:num`; `config:int64`; `552`; `xv:num`; `dv:num`;
                   `s:armstate`; `s':armstate`; `205668`] S2N_CHV2_STATE_DATA8)
           (CONJ st' (CONJ dvf (EQT_ELIM(NUM_REDUCE_CONV
              `205668 + 1 <= 205832`))))) in
     let c64 = MP (SPECL [`pc:num`; `config:int64`; `xv:num`; `dv:num`;
                          `s':armstate`; `96`] S2N_CHV2_STATE_CFG64)
                  (CONJ st' (EQT_ELIM(NUM_REDUCE_CONV `96 + 8 <= 552`))) in
     let f8 = TRANS (MATCH_MP S2N_CHV2_READ8_0
                (CONJ reg' (EQT_ELIM(NUM_REDUCE_CONV `1 <= 552`)))) (SYM a3) in
     let polb = `(if override:int64 = word 0 then cpolicy:int64 else override)`
       in
     let pmin = TRANS
       (MATCH_MP S2N_CHV2_BYTES8_FROM
          (MP (SPECL [`pc:num`; `config:int64`; `552`; `xv:num`; `dv:num`;
                      `s:armstate`; `s':armstate`; polb; `72`; polb; `1`]
                 S2N_CHV2_ENV_READ)
              (end_itlist CONJ
                [st0; st'; pol72;
                 MP (SPECL [polb; `1`; `72`] S2N_CHV2_CONTAINED_SELF)
                    (EQT_ELIM(NUM_REDUCE_CONV `1 <= 72 /\ 72 < 2 EXP 64`));
                 EQT_ELIM(NUM_REDUCE_CONV `552 < 2 EXP 64`)]))) gh7 in
     (REPEAT CONJ_TAC THENL
       [ACCEPT_TAC (TRANS d64 upv);
        ACCEPT_TAC (TRANS d8 flag);
        DISCH_TAC THEN REPEAT CONJ_TAC THENL
         [ACCEPT_TAC (TRANS c64 cpol);
          ACCEPT_TAC f8;
          DISCH_TAC THEN ACCEPT_TAC pmin]]) (asl',w')) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The supported groups callback (type 1): the region.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_PUT_WIN = prove
 (`!c k n x i m. i + m <= n
      ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 c k n x) (k + i) m =
          s2n_elp_bytes_gcc13_O2 x i m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s2n_elp_put_gcc13_O2 c k n x`; `k:num`; `n:num`; `i:num`;
                `m:num`] S2N_KT_BYTES_SUB) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_KT_BYTES_PUT)] THEN
  MP_TAC(SPECL [`x:num`; `i:num`; `m:num`; `n:num`] S2N_KT_BYTES_MOD) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

(* a put of 8 bytes that does not meet the bytes p, m: for peeling *)
let S2N_CHV2_PUT_OTHER2 = prove
 (`!x k l v p m z.
     (p + m <= k \/ k + l <= p) /\ s2n_elp_bytes_gcc13_O2 x p m = z
     ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 x k l v) p m = z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[S2N_CHV2_PUT_OTHER]);;

(* the value of the field put last at its offset *)
let S2N_CHV2_PUT8_SELF = prove
 (`!x k (w:int64) .
     s2n_elp_bytes_gcc13_O2 (s2n_cdx5_put8_gcc13_O2 x k w) k 8 = val w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cdx5_put8_gcc13_O2] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_KT_BYTES_PUT)] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `w:int64` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let s2n_chv2_peel : tactic =
  MATCH_MP_TAC S2N_CHV2_PUT_OTHER2 THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC];;

let S2N_CHV2_SGR_OTHER = prove
 (`!cw curve cslot kgrp kem kcurve (kslot:num->int64) i.
     i < 304 /\
     ((8 <= i /\ i < 16) \/ (48 <= i /\ i < 64) \/ (80 <= i /\ i < 152) \/
      (160 <= i /\ i < 272))
     ==> s2n_elp_bytes_gcc13_O2
          (s2n_cdx5_sg_region_gcc13_O2 cw curve cslot kgrp kem kcurve kslot)
          i 1 = s2n_elp_bytes_gcc13_O2 cw i 1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_cdx5_sg_region_gcc13_O2; s2n_cdx5_put8_gcc13_O2] THEN
  REPEAT s2n_chv2_peel THEN REFL_TAC);;

let S2N_CHV2_PUT8_OTHER2 = prove
 (`!x k (w:int64) p m z.
     (p + m <= k \/ k + 8 <= p) /\ s2n_elp_bytes_gcc13_O2 x p m = z
     ==> s2n_elp_bytes_gcc13_O2 (s2n_cdx5_put8_gcc13_O2 x k w) p m = z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_cdx5_put8_gcc13_O2] THEN
  MATCH_MP_TAC S2N_CHV2_PUT_OTHER2 THEN ASM_REWRITE_TAC[]);;

let s2n_chv2_peel8 : tactic =
  MATCH_MP_TAC S2N_CHV2_PUT8_OTHER2 THEN CONJ_TAC THENL
   [ARITH_TAC; ALL_TAC];;

let S2N_CHV2_SGR_FIELDS = prove
 (`!cw curve (cslot:num->int64) kgrp kem kcurve (kslot:num->int64).
     s2n_elp_bytes_gcc13_O2
       (s2n_cdx5_sg_region_gcc13_O2 cw curve cslot kgrp kem kcurve kslot)
       0 8 = val curve /\
     s2n_elp_bytes_gcc13_O2
       (s2n_cdx5_sg_region_gcc13_O2 cw curve cslot kgrp kem kcurve kslot)
       16 8 = val(cslot 0) /\
     s2n_elp_bytes_gcc13_O2
       (s2n_cdx5_sg_region_gcc13_O2 cw curve cslot kgrp kem kcurve kslot)
       24 8 = val(cslot 1) /\
     s2n_elp_bytes_gcc13_O2
       (s2n_cdx5_sg_region_gcc13_O2 cw curve cslot kgrp kem kcurve kslot)
       32 8 = val(cslot 2) /\
     s2n_elp_bytes_gcc13_O2
       (s2n_cdx5_sg_region_gcc13_O2 cw curve cslot kgrp kem kcurve kslot)
       40 8 = val(cslot 3) /\
     s2n_elp_bytes_gcc13_O2
       (s2n_cdx5_sg_region_gcc13_O2 cw curve cslot kgrp kem kcurve kslot)
       64 8 = val kgrp /\
     s2n_elp_bytes_gcc13_O2
       (s2n_cdx5_sg_region_gcc13_O2 cw curve cslot kgrp kem kcurve kslot)
       72 8 = val kem /\
     s2n_elp_bytes_gcc13_O2
       (s2n_cdx5_sg_region_gcc13_O2 cw curve cslot kgrp kem kcurve kslot)
       152 8 = val kcurve`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_cdx5_sg_region_gcc13_O2] THEN
  REPEAT CONJ_TAC THEN
  REPEAT s2n_chv2_peel8 THEN
  MATCH_ACCEPT_TAC S2N_CHV2_PUT8_SELF);;

let S2N_CHV2_SG_KEMCH0 = prove
 (`!(kslot:num->int64) ka. s2n_sg_kem_choice_gcc13_O2 0 kslot ka = NONE`,
  REWRITE_TAC[s2n_sg_kem_choice_gcc13_O2; LT; COND_CLAUSES] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN MESON_TAC[]);;

let S2N_CHV2_SG_KEMSLOT0 = prove
 (`!tls13 nc cid (kg:num->int64) ka kid gs (oldk:num->int64).
     s2n_sg_kem_slot_gcc13_O2 tls13 nc cid 0 kg ka kid gs oldk = oldk`,
  REWRITE_TAC[FUN_EQ_THM; s2n_sg_kem_slot_gcc13_O2; LT]);;

let S2N_CHV2_SG_CC_CONG = prove
 (`!nc (f:num->int64) (g:num->int64).
     (!j. j < nc ==> f j = g j)
     ==> s2n_sg_curve_choice_gcc13_O2 nc f = s2n_sg_curve_choice_gcc13_O2 nc
       g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_sg_curve_choice_gcc13_O2] THEN
  SUBGOAL_THEN `(\j. j < nc /\ ~((f:num->int64) j = word 0)) =
                (\j. j < nc /\ ~((g:num->int64) j = word 0))` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `j:num` THEN BETA_TAC THEN
    ASM_CASES_TAC `j < nc` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `?j. j < nc /\ ~((g:num->int64) j = word 0)` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(minimal j. j < nc /\ ~((g:num->int64) j = word 0)) < nc`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `\j. j < nc /\ ~((g:num->int64) j = word 0)` MINIMAL) THEN
      BETA_TAC THEN ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[]]);;

let S2N_CHV2_SG_NEW = prove
 (`!cc (pv:byte) nc (cp:num->int64) (cid:num->int16) (kg:num->int64)
    (kid:num->int16) (kcv:num->int64) (kkm:num->int64) (knid:num->int32)
    (oldc:num->int64) (oldk:num->int64) (gs:int16 list) c'.
     nc <= 4 /\
     (!j. j < 4 ==> word(s2n_elp_bytes_gcc13_O2 cc (616 + 8 * j) 8) = oldc j)
     /\ S2N_KT_KEMZ cc /\
     c' = s2n_elp_put_gcc13_O2 cc 600 304
           (s2n_cdx5_sg_new_gcc13_O2 pv nc cp cid 0 kg kid kcv kkm knid
             oldc oldk gs (s2n_elp_bytes_gcc13_O2 cc 600 304))
     ==> S2N_KT_SAME [(600,8);(616,32);(664,16);(752,8);(872,32)] cc c' /\
         (!k. k < 4
              ==> S2N_KT_SLOTS c' k =
                  s2n_sg_curve_slot_gcc13_O2 nc cp cid gs (S2N_KT_SLOTS cc) k)
         /\
         word(s2n_elp_bytes_gcc13_O2 c' 600 8):int64 =
         s2n_sg_curve_choice_gcc13_O2 nc
           (s2n_sg_curve_slot_gcc13_O2 nc cp cid gs (S2N_KT_SLOTS cc)) /\
         S2N_KT_KEMZ c'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && lhs(concl th) = `c':num` then MP_TAC th
    else NO_TAC) THEN
  REWRITE_TAC[s2n_cdx5_sg_new_gcc13_O2; LET_DEF; LET_END_DEF;
              S2N_CHV2_SG_KEMCH0; S2N_CHV2_SG_KEMSLOT0; distinctness "option";
              COND_CLAUSES] THEN
  ABBREV_TAC `cslot = s2n_sg_curve_slot_gcc13_O2 nc cp cid gs oldc` THEN
  ABBREV_TAC `R = s2n_cdx5_sg_region_gcc13_O2
    (s2n_elp_bytes_gcc13_O2 cc 600 304)
    (s2n_sg_curve_choice_gcc13_O2 nc cslot) cslot (word 0) (word 0) (word 0)
    oldk` THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`s2n_elp_bytes_gcc13_O2 cc 600 304`;
                `s2n_sg_curve_choice_gcc13_O2 nc cslot`; `cslot:num->int64`;
                `word 0:int64`; `word 0:int64`; `word 0:int64`;
                `oldk:num->int64`] S2N_CHV2_SGR_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `S2N_KT_SAME [(600,8);(616,32);(664,16);(752,8);(872,32)] cc
      (s2n_elp_put_gcc13_O2 cc 600 304 R)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CHV2_SAME_PUTREG THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[S2N_KT_IN] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(8 <= i /\ i < 16) \/ (48 <= i /\ i < 64) \/
                  (80 <= i /\ i < 152) \/ (160 <= i /\ i < 272)`
    ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`s2n_elp_bytes_gcc13_O2 cc 600 304`;
                  `s2n_sg_curve_choice_gcc13_O2 nc cslot`;
                  `cslot:num->int64`; `word 0:int64`; `word 0:int64`;
                  `word 0:int64`; `oldk:num->int64`; `i:num`]
      S2N_CHV2_SGR_OTHER) THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`cc:num`; `600`; `304`; `i:num`] S2N_CHV2_BYTES_WIN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun a -> DISCH_THEN(fun b -> ACCEPT_TAC(TRANS b a)));
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. k < 4 ==> s2n_sg_curve_slot_gcc13_O2 nc cp cid gs oldc k =
                  s2n_sg_curve_slot_gcc13_O2 nc cp cid gs
                    (S2N_KT_SLOTS cc) k` ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[s2n_sg_curve_slot_gcc13_O2; S2N_KT_SLOTS] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> t = `oldc:num->int64`))
        (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `!off. off + 8 <= 304
      ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 cc 600 304 R)
            (600 + off) 8 = s2n_elp_bytes_gcc13_O2 R off 8` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CHV2_PUT_WIN THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if is_forall(concl th) && is_imp(snd(dest_forall(concl th))) &&
       lhand(snd(dest_forall(concl th))) = `off + 8 <= 304`
    then
      MAP_EVERY (fun off ->
        ASSUME_TAC(CONV_RULE NUM_REDUCE_CONV (SPEC (mk_small_numeral off) th)))
        [0; 16; 24; 32; 40; 64; 72; 152]
    else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       (let b = snd(dest_forall(concl th)) in is_imp b &&
        lhand b = `k < 4` &&
        can (find_term (fun t -> t = `oldc:num->int64`)) b)
    then
      MAP_EVERY (fun k ->
        ASSUME_TAC(REWRITE_RULE[ARITH_RULE `0 < 4 /\ 1 < 4 /\ 2 < 4 /\ 3 < 4`;
            ARITH_RULE `0 < 4`; ARITH_RULE `1 < 4`; ARITH_RULE `2 < 4`;
            ARITH_RULE `3 < 4`]
          (SPEC (mk_small_numeral k) th))) [0;1;2;3]
    else NO_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && rhs(concl th) = `cslot:num->int64`
    then SUBST_ALL_TAC(SYM th) else NO_TAC) THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[S2N_KT_SLOTS] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[WORD_VAL];
    ASM_REWRITE_TAC[WORD_VAL] THEN
    MATCH_MP_TAC S2N_CHV2_SG_CC_CONG THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `j < 4` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC (`j:num`,`j:num`) THEN
    CONV_TAC EXPAND_CASES_CONV THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[S2N_KT_KEMZ] THEN
    SUBGOAL_THEN
     `!p. p + 8 <= 4280 /\ S2N_KT_DISJ (p,8)
       [(600,8);(616,32);(664,16);(752,8);(872,32)]
          ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 cc 600 304 R) p 8 =
              s2n_elp_bytes_gcc13_O2 cc p 8` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_BYTES_FROM_SAME THEN
      EXISTS_TAC `[(600,8);(616,32);(664,16);(752,8);(872,32)]` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `S2N_KT_KEMZ cc` THEN REWRITE_TAC[S2N_KT_KEMZ] THEN
    STRIP_TAC THEN
    ASM_REWRITE_TAC[VAL_WORD_0] THEN
    REPEAT CONJ_TAC THEN
    (fun (asl,w) ->
      let p = rand(rator(lhs w)) in
      let th = snd(find (fun (_,th) ->
        let c = concl th in is_forall c && is_imp(snd(dest_forall c)) &&
        lhand(snd(dest_forall c)) =
          `p + 8 <= 4280 /\ S2N_KT_DISJ (p,8)
           [(600,8);(616,32);(664,16);(752,8);(872,32)]`) asl) in
      (MP_TAC(SPEC p th) THEN
       ANTS_TAC THENL
        [REWRITE_TAC[S2N_KT_DISJ] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
       DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC) (asl,w))]);;

(* ------------------------------------------------------------------------- *)
(* The instance of the supported groups callback (type 1).                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_GROUPS_SOME = prove
 (`!(d:byte list) (gs:int16 list) r.
     s2n_get_supported_groups_gcc13_O2 d = SOME(gs,r)
     ==> S2N_KT_GROUPS d = gs`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_KT_GROUPS] THEN
  ASM_REWRITE_TAC[distinctness "option"] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:int16 list` THEN BETA_TAC THEN
  EQ_TAC THENL
   [STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> t = `r':byte list`)) (concl th) ||
      true)) THEN
    ASM_REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `r:byte list` THEN
    ASM_REWRITE_TAC[]]);;

let S2N_CHV2_GROUPS_NONE = prove
 (`!(d:byte list). s2n_get_supported_groups_gcc13_O2 d = NONE
                   ==> S2N_KT_GROUPS d = []`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[S2N_KT_GROUPS]);;

let S2N_CHV2_SG_SLOT_NIL = prove
 (`!nc (cp:num->int64) cid (old:num->int64) k.
     s2n_sg_curve_slot_gcc13_O2 nc cp cid [] old k = old k`,
  REWRITE_TAC[s2n_sg_curve_slot_gcc13_O2; s2n_sg_curve_recorded_gcc13_O2;
              MEM]);;

let s2n_kt_extra_sg =
 `(nk:num) = 0 /\ (nc:num) <= 4 /\ nc = (rs_nc:num) /\
  (cp:num->int64) = (rs_cp:num->int64) /\ (cid:num->int16) =
    (rs_cid:num->int16) /\
  S2N_KT_KEMZ (cc:num)`;;

let s2n_kt_rtac_sg : tactic =
  REWRITE_TAC[s2n_kt_rs_th 1] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_var(lhs(concl th)) &&
       mem (lhs(concl th)) [`d:byte list`; `nc:num`; `cp:num->int64`;
                            `cid:num->int16`; `nk:num`; `c':num`; `m':num`]
    then SUBST_ALL_TAC th else NO_TAC)) THEN
  ASM_CASES_TAC `s2n_get_supported_groups_gcc13_O2 (rs_dd 1) = NONE` THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `s2n_get_supported_groups_gcc13_O2 (rs_dd 1) = NONE`
      then ASSUME_TAC(MP (SPEC `rs_dd 1:byte list` S2N_CHV2_GROUPS_NONE) th)
      else NO_TAC) THEN
    ASM_REWRITE_TAC[S2N_KT_PUT_ID; S2N_KT_SAME_REFL; S2N_CHV2_SG_SLOT_NIL;
                    distinctness "option"] THEN
    ALL_TAC;
    (* the case: the extension of the groups decodes *)
    SUBGOAL_THEN `?gs:int16 list r:byte list.
                  s2n_get_supported_groups_gcc13_O2 (rs_dd 1) = SOME(gs,r)`
    ASSUME_TAC THENL
     [MP_TAC(ISPEC `s2n_get_supported_groups_gcc13_O2 (rs_dd 1)`
        (cases "option")) THEN
      ASM_REWRITE_TAC[EXISTS_PAIR_THM]; ALL_TAC] THEN
    FIRST_ASSUM(fun th ->
      if concl th = `?gs:int16 list r:byte list.
                  s2n_get_supported_groups_gcc13_O2 (rs_dd 1) = SOME(gs,r)`
      then ASSUME_TAC(EQT_INTRO th) else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `?gs:int16 list r:byte list.
                  s2n_get_supported_groups_gcc13_O2 (rs_dd 1) = SOME(gs,r)`
      then STRIP_ASSUME_TAC th else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if is_disj(concl th) &&
         lhand(concl th) = `s2n_get_supported_groups_gcc13_O2 (rs_dd 1) = NONE`
      then MP_TAC th else NO_TAC) THEN
    ASM_REWRITE_TAC[TAUT `~(a \/ b \/ c) <=> ~a /\ ~b /\ ~c`] THEN
    STRIP_TAC THEN
    FIRST_ASSUM(fun th ->
      if concl th = `s2n_get_supported_groups_gcc13_O2 (rs_dd 1) =
                     SOME(gs:int16 list,r:byte list)`
      then ASSUME_TAC(MP (SPECL [`rs_dd 1:byte list`; `gs:int16 list`;
                                 `r:byte list`] S2N_CHV2_GROUPS_SOME) th)
      else NO_TAC) THEN
    ASM_REWRITE_TAC[S2N_CDX5_THE; FST] THEN
    MATCH_MP_TAC S2N_CHV2_SG_NEW THEN
    MAP_EVERY EXISTS_TAC
     [`s2n_connection_protocol_version_gcc13_O2 actual mode cv sv`;
      `kg:num->int64`; `kid:num->int16`; `kcv:num->int64`;
      `kkm:num->int64`; `knid:num->int32`; `oldc:num->int64`;
      `oldk:num->int64`] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM(fun th ->
        if is_forall(concl th) &&
           (let b = snd(dest_forall(concl th)) in is_imp b &&
            lhand b = `j < 4` &&
            can (find_term (fun t -> t = `oldc:num->int64`)) b &&
            can (find_term (fun t -> t = `616`)) b)
        then ACCEPT_TAC(REWRITE_RULE[S2N_CHV2_WORD64_OF_BYTES] th)
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC;
      REFL_TAC]];;

let S2N_KT_INST_1 =
  s2n_kt_inst_prove_x 1 S2N_CDXG_CLIENT_SUPPORTED_GROUPS_RECV s2n_kt_extra_sg
    s2n_kt_rtac_sg;;

(* ------------------------------------------------------------------------- *)
(* Facts of the policy for the groups and the key share callbacks.           *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_ENV_SUB = prove
 (`!pc xa xl (b:int64) m (a:int64) n.
     contained (b,m) (a,n) /\ s2n_cdx_env_gcc13_O2 pc xa xl (a,n)
     ==> s2n_cdx_env_gcc13_O2 pc xa xl (b,m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cdx_env_gcc13_O2] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`b:int64`; `m:num`; `a:int64`; `n:num`;
                 `word pc:int64`; `libs2n_size:num`] CONTAINED_TRANS) THEN
  MP_TAC(ISPECL [`b:int64`; `m:num`; `a:int64`; `n:num`;
                 `word(pc + libs2n_data):int64`; `libs2n_data_size:num`]
         CONTAINED_TRANS) THEN
  MP_TAC(ISPECL [`b:int64`; `m:num`; `a:int64`; `n:num`;
                 `xa:int64`; `xl:num`] CONTAINED_TRANS) THEN
  ASM_MESON_TAC[]);;

let S2N_CHV2_STATIC_ENV = prove
 (`!pc xa xl (r:int64#num).
     (SND r = 0 \/ (~(FST r = word 0) /\
        EX (contained r) [word pc,846976; word(pc + 1016080),205832])) /\
     ~(SND r = 0)
     ==> s2n_cdx_env_gcc13_O2 pc xa xl r`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cdx_env_gcc13_O2; EX] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN MESON_TAC[]);;

let S2N_CHV2_ALL_EL = prove
 (`!(P:A->bool) l j. ALL P l /\ j < LENGTH l ==> P (EL j l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH; LT];
    X_GEN_TAC `j:num` THEN
    STRUCT_CASES_TAC(SPEC `j:num` num_CASES) THENL
     [REWRITE_TAC[ALL; EL; HD] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ALL; LENGTH; LT_SUC; EL; TL] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[]]]);;

let S2N_CHV2_CURVE_STATIC = prove
 (`!pc (cu:int64).
     pc + 1016080 + 205832 <= 2 EXP 64 /\
     EX (\t. cu = word(pc + FST (t:num#num#num))) s2n_static_curves_gcc13_O2
     ==> ~(cu = word 0) /\ contained (cu,32) (word(pc + 1016080),205832)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_static_curves_gcc13_O2; EX] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST] THEN
  SUBGOAL_THEN
   `!k. 0 < k /\ k + 32 <= 205832 /\ pc + 1016080 + 205832 <= 2 EXP 64
        ==> ~(word(pc + (1016080 + k)):int64 = word 0) /\
            contained (word(pc + (1016080 + k)):int64,32)
                      (word(pc + 1016080),205832)` ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_64; VAL_WORD_0] THEN
      SUBGOAL_THEN `(pc + (1016080 + k)) MOD 2 EXP 64 = pc + (1016080 + k)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_ARITH_TAC;
      SUBGOAL_THEN `word(pc + (1016080 + k)):int64 =
                    word_add (word(pc + 1016080)) (word k)`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]; ALL_TAC] THEN
      MATCH_MP_TAC S2N_CHV2_CONTAINED_OFF THEN
      CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  FIRST_X_ASSUM(fun gen ->
    if is_forall(concl gen) then
      MAP_EVERY (fun k ->
        ASSUME_TAC(CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
          (MP (SPEC (mk_small_numeral k) gen)
             (CONJ (EQT_ELIM(NUM_REDUCE_CONV
                      (mk_binary "<" (`0`,mk_small_numeral k))))
                (CONJ (EQT_ELIM(NUM_REDUCE_CONV
                      (mk_binary "<=" (mk_binary "+"
                        (mk_small_numeral k,`32`),`205832`))))
                   (ASSUME `pc + 1016080 + 205832 <= 2 EXP 64`))))))
        [1568; 1536; 1504; 1472]
    else NO_TAC) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let S2N_CHV2_POL_ARR_LENGTH = prove
 (`!n (arr:int64) (s:armstate). LENGTH (s2n_pol_arr arr n s) = n`,
  INDUCT_TAC THEN REWRITE_TAC[s2n_pol_arr; LENGTH] THEN ASM_REWRITE_TAC[]);;

let S2N_CHV2_M_SGENV_STMT =
  s2n_hsl_ch_mk_lemma []
   [`~(eccp:int64 = word 0)
     ==> s2n_cdx_env_gcc13_O2 pc (config:int64) 552 (eccp,16) /\
         (!j. j < val(ecnt:byte)
              ==> s2n_cdx_env_gcc13_O2 pc config 552
                    (word_add ecurves (word(8 * j)),8) /\
                  ~((ecv:num->int64) j = word 0) /\
                  contained (ecv j,32) (word(pc + 1016080),205832))`];;

let s2n_chv2_static_form =
 `!r. MEM r (s2n_pol_regions (conn:int64) (s:armstate))
      ==> (SND r = 0 \/ (~(FST r = word 0) /\
           EX (contained r) [word pc,846976; word(pc + 1016080),205832]))`;;

let S2N_CHV2_M_SGENV = prove(S2N_CHV2_M_SGENV_STMT,
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_ok;
                  LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN `s2n_policy_of (conn:int64) (s:armstate) =
          (if override:int64 = word 0 then cpolicy:int64 else override)`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_policy_of; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s2n_pol_ep (conn:int64) (s:armstate) = (eccp:int64)`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_ep] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(eccp:int64 = word 0)` &&
       is_conj(rand(concl th)) &&
       can (find_term (fun t -> t = `ecurves:int64`)) (concl th)
    then MAP_EVERY ASSUME_TAC
           (CONJUNCTS(MP th (ASSUME `~(eccp:int64 = word 0)`)))
    else NO_TAC) THEN
  SUBGOAL_THEN `s2n_pol_curve_list (conn:int64) (s:armstate) =
                s2n_pol_arr (ecurves:int64) (val(ecnt:byte)) s` ASSUME_TAC
  THENL
   [REWRITE_TAC[s2n_pol_curve_list; LET_DEF; LET_END_DEF] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN s2n_chv2_static_form ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `s2n_pol_static pc (conn:int64) (s:armstate)` then
        MP_TAC(CONJUNCT1(REWRITE_RULE[s2n_pol_static] th)) else NO_TAC) THEN
    REWRITE_TAC[ALL_MEM] THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN
    DISCH_THEN ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (eccp:int64,16) (s2n_pol_regions (conn:int64)
    (s:armstate))`
  ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM] THEN
    ASM_REWRITE_TAC[PAIR_EQ; MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (ecurves:int64,8 * val(ecnt:byte))
                 (s2n_pol_regions (conn:int64) (s:armstate))` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_regions; LET_DEF; LET_END_DEF; MEM_APPEND; MEM] THEN
    ASM_REWRITE_TAC[PAIR_EQ; MEM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_ASSUM(fun st ->
      if concl st = s2n_chv2_static_form
      then
        FIRST_ASSUM(fun mem ->
          if concl mem = `MEM (eccp:int64,16)
                            (s2n_pol_regions (conn:int64) (s:armstate))`
          then
            ACCEPT_TAC(MP (SPECL [`pc:num`; `config:int64`; `552`;
                                  `(eccp:int64,16)`] S2N_CHV2_STATIC_ENV)
              (CONJ (MP (SPEC `(eccp:int64,16)` st) mem)
                    (EQT_ELIM(REWRITE_CONV[SND]
                       `~(SND(eccp:int64,16) = 0)` |>
                       CONV_RULE (RAND_CONV NUM_REDUCE_CONV)))))
          else NO_TAC)
      else NO_TAC);
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM(fun st ->
      if concl st = s2n_chv2_static_form
      then
        FIRST_ASSUM(fun mem ->
          if concl mem = `MEM (ecurves:int64,8 * val(ecnt:byte))
                            (s2n_pol_regions (conn:int64) (s:armstate))`
          then
            (MATCH_MP_TAC(SPECL [`pc:num`; `config:int64`; `552`;
                `word_add (ecurves:int64) (word(8 * j))`; `8`;
                `ecurves:int64`; `8 * val(ecnt:byte)`] S2N_CHV2_ENV_SUB) THEN
             CONJ_TAC THENL
              [MATCH_MP_TAC S2N_CHV2_CONTAINED_OFF THEN
               MP_TAC(ISPEC `ecnt:byte` VAL_BOUND) THEN
               REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
               UNDISCH_TAC `j < val(ecnt:byte)` THEN ARITH_TAC;
               MATCH_MP_TAC(SPECL [`pc:num`; `config:int64`; `552`;
                                   `(ecurves:int64,8 * val(ecnt:byte))`]
                              S2N_CHV2_STATIC_ENV) THEN
               CONJ_TAC THENL
                [ACCEPT_TAC(MP (SPEC `(ecurves:int64,8 * val(ecnt:byte))` st)
                               mem);
                 REWRITE_TAC[SND] THEN UNDISCH_TAC `j < val(ecnt:byte)` THEN
                 ARITH_TAC]])
          else NO_TAC)
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `j < LENGTH (s2n_pol_arr (ecurves:int64) (val(ecnt:byte))
                   (s:armstate))` ASSUME_TAC THENL
   [REWRITE_TAC[S2N_CHV2_POL_ARR_LENGTH] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `s2n_pol_closed pc (conn:int64) (s:armstate)` then
      MP_TAC(CONJUNCT2(CONJUNCT2(REWRITE_RULE[s2n_pol_closed] th)))
    else NO_TAC) THEN
  FIRST_ASSUM(fun cl ->
    if concl cl = `s2n_pol_curve_list (conn:int64) (s:armstate) =
                   s2n_pol_arr (ecurves:int64) (val(ecnt:byte)) s`
    then REWRITE_TAC[cl] else NO_TAC) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\cu:int64. EX (\t. cu = word(pc + FST (t:num#num#num)))
                          s2n_static_curves_gcc13_O2`;
                 `s2n_pol_arr (ecurves:int64) (val(ecnt:byte)) (s:armstate)`;
                 `j:num`] S2N_CHV2_ALL_EL) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN DISCH_TAC THEN
  SUBGOAL_THEN `EL j (s2n_pol_arr (ecurves:int64) (val(ecnt:byte))
                  (s:armstate)) = (ecv:num->int64) j` ASSUME_TAC THENL
   [MP_TAC(SPECL [`val(ecnt:byte)`; `ecurves:int64`; `s:armstate`; `j:num`]
      S2N_CHV2_POL_ARR_EL) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_ASSUM(fun th ->
      if is_forall(concl th) &&
         (let b = snd(dest_forall(concl th)) in is_imp b &&
          lhand b = `i < val(ecnt:byte)` && is_conj(rand b) &&
          can (find_term (fun t -> t = `ecv:num->int64`)) b)
      then ACCEPT_TAC(CONJUNCT1(MP (SPEC `j:num` th)
                                  (ASSUME `j < val(ecnt:byte)`)))
      else NO_TAC);
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = "EX" with _ -> false)
       && can (find_term (fun t -> t = `s2n_static_curves_gcc13_O2`))
              (concl th)
       && can (find_term (fun t -> t = `EL j (s2n_pol_arr (ecurves:int64)
                                    (val(ecnt:byte)) (s:armstate))`))
              (concl th)
    then
      ACCEPT_TAC(MP (SPECL [`pc:num`; `(ecv:num->int64) j`]
                       S2N_CHV2_CURVE_STATIC)
        (CONJ (ASSUME `pc + 1016080 + 205832 <= 2 EXP 64`)
              (REWRITE_RULE[ASSUME `EL j (s2n_pol_arr (ecurves:int64)
                  (val(ecnt:byte)) (s:armstate)) = (ecv:num->int64) j`] th)))
    else NO_TAC));;


let S2N_CHV2_M_KPCNT_STMT =
  s2n_hsl_ch_mk_lemma []
   [`~(read (memory :> bytes64 (word_add (if override:int64 = word 0 then
     cpolicy:int64 else override) (word 16))) (s:armstate) = word 0)
     ==> read (memory :> bytes8 (word_add (read (memory :> bytes64 (word_add
       (if override:int64 = word 0 then cpolicy:int64 else override) (word
       16))) (s:armstate)) (word 16))) (s:armstate) =
         word 0`];;

let S2N_CHV2_M_KPCNT = prove(S2N_CHV2_M_KPCNT_STMT,
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_rel;
                  s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if is_disj(concl th) &&
       lhand(concl th) = `read (memory :> bytes64 (word_add (if override:int64
         = word 0 then cpolicy:int64 else override) (word 16))) (s:armstate) =
         word 0`
    then DISJ_CASES_THEN2
           (fun a -> CONTR_TAC(MP (NOT_ELIM(ASSUME `~(read (memory :> bytes64
             (word_add (if override:int64 = word 0 then cpolicy:int64 else
             override) (word 16))) (s:armstate) = word 0)`)) a))
           ACCEPT_TAC th
    else NO_TAC));;

let S2N_CHV2_M_X25519_STMT =
  s2n_hsl_ch_mk_lemma []
   [`read (memory :> bytes64 (word(pc + 1048120))) (s:armstate) =
     word(pc + 1017552)`];;
let S2N_CHV2_M_X25519 = prove(S2N_CHV2_M_X25519_STMT,
  s2n_chv2_start [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                  LET_DEF; LET_END_DEF] THEN
  ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
    ~select:(elf_slots_at [1048120]) THEN
  RULE_ASSUM_TAC s2n_chv2_slot_norm THEN
  FIRST_ASSUM(fun th ->
    if concl th = `read (memory :> bytes64 (word (pc + 1048120))) (s:armstate)
                   = word (pc + 1017552)`
    then ACCEPT_TAC th else NO_TAC));;

let S2N_CHV2_VAL_BYTES16 = prove
 (`!(a:int64) (s:armstate).
     val(read (memory :> bytes16 a) s) = read (memory :> bytes(a,2)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES16_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_16] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let S2N_CHV2_BYTES16_FROM = prove
 (`!(a:int64) (s:armstate) (s':armstate).
     read (memory :> bytes(a,2)) s' = read (memory :> bytes(a,2)) s
     ==> read (memory :> bytes16 a) s' = read (memory :> bytes16 a) s`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  ASM_REWRITE_TAC[S2N_CHV2_VAL_BYTES16]);;

(* reads of a region that is in the image, the data segment or the second   *)
(* region, in two states of the callback                                    *)

let S2N_CHV2_SREAD = prove
 (`!pc xa xl xv dv (s:armstate) (s':armstate) (a:int64) n (b:int64).
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s /\
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s' /\
     s2n_cdx_env_gcc13_O2 pc xa xl (a,n) /\ xl < 2 EXP 64
     ==> (contained (b,1) (a,n)
          ==> read (memory :> bytes8 b) s' = read (memory :> bytes8 b) s) /\
         (contained (b,2) (a,n)
          ==> read (memory :> bytes16 b) s' = read (memory :> bytes16 b) s) /\
         (contained (b,8) (a,n)
          ==> read (memory :> bytes64 b) s' = read (memory :> bytes64 b) s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC S2N_CHV2_BYTES8_FROM THEN
    MATCH_MP_TAC S2N_CHV2_ENV_READ THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`;
                          `a:int64`; `n:num`] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC S2N_CHV2_BYTES16_FROM THEN
    MATCH_MP_TAC S2N_CHV2_ENV_READ THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`;
                          `a:int64`; `n:num`] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC S2N_CHV2_BYTES64_FROM THEN
    MATCH_MP_TAC S2N_CHV2_ENV_READ THEN
    MAP_EVERY EXISTS_TAC [`pc:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`;
                          `a:int64`; `n:num`] THEN ASM_REWRITE_TAC[]]);;

let s2n_chv2_kpr_tm =
 `read (memory :> bytes64 (word_add (if override:int64 = word 0 then
        cpolicy:int64 else override) (word 16))) (s:armstate)`;;

let s2n_chv2_sg_extras =
  S2N_CHV2_EXTRA @
  ["nk",`0`; "nc",`val(ecnt:byte)`; "cp",`ecv:num->int64`;
   "cid",`eids:num->int16`;
   "actual",`word(cx DIV 2 EXP (8 * 163)):byte`;
   "mode",`word(cx DIV 2 EXP (8 * 92)):int32`;
   "cv",`word(cx DIV 2 EXP (8 * 161)):byte`;
   "sv",`word(cx DIV 2 EXP (8 * 162)):byte`;
   "config",`config:int64`; "override",`override:int64`;
   "cpolicy",`cpolicy:int64`; "ep",`eccp:int64`;
   "kp",s2n_chv2_kpr_tm;
   "carr",`ecurves:int64`;
   "garr",`read (memory :> bytes64 (word_add
             (read (memory :> bytes64 (word_add (if override:int64 = word 0
                 then cpolicy:int64 else override) (word 16))) (s:armstate))
             (word 24))) s`;
   "oldc",`\j. word(cx DIV 2 EXP (8 * (616 + 8 * j))):int64`;
   "oldk",`\k. word(cx DIV 2 EXP (8 * (872 + 8 * k))):int64`;
   "kg",`\k:num. word 0:int64`; "kid",`\k:num. word 0:int16`;
   "kcv",`\k:num. word 0:int64`; "kkm",`\k:num. word 0:int64`;
   "knid",`\k:num. word 0:int32`];;

let S2N_CHV2_SG_PREP : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let mp lem = s2n_chv2_mp_hh (SPEC_ALL lem) hh in
  let ovr = mp S2N_CHV2_M_OVR in
  let invc = s2n_chv2_find_asm asl (fun c ->
    is_conj c && s2n_chv2_head_is "S2N_KW_INV" (lhand c)) in
  let invth = REWRITE_RULE[S2N_KW_INV; S2N_KW_INV0] (CONJUNCT1 invc) in
  let inv0 = CONJUNCT1 invth in
  let cj = CONJUNCTS inv0 in
  let kemz = find (fun th -> s2n_chv2_head_is "S2N_KT_KEMZ" (concl th)) cj in
  let curs = find (fun th -> s2n_chv2_head_is "S2N_KW_CURS" (concl th)) cj in
  let entry = s2n_chv2_find_asm asl (s2n_chv2_head_is "S2N_KW_ENTRY") in
  let nc4 = CONJUNCT1(REWRITE_RULE[S2N_KW_ENTRY] entry) in
  (S2N_CHV2_CXB 16 8 THEN
   MAP_EVERY ASSUME_TAC [ovr; kemz; REWRITE_RULE[S2N_KW_CURS] curs; nc4])
  (asl,w);;


let S2N_CHV2_ENV_DATA = prove
 (`!pc xa xl (b:int64) m.
     contained (b,m) (word(pc + 1016080),205832)
     ==> s2n_cdx_env_gcc13_O2 pc xa xl (b,m)`,
  REWRITE_TAC[s2n_cdx_env_gcc13_O2] THEN MESON_TAC[]);;

let S2N_CHV2_SG_ENV : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let mp lem = s2n_chv2_mp_hh (SPEC_ALL lem) hh in
  let pol72 = mp S2N_CHV2_M_POL72 in
  let gapkp = mp (S2N_CHV2_GAP_KP ()) in
  let sgenv = mp S2N_CHV2_M_SGENV in
  let curs = s2n_chv2_find_asm asl (fun c ->
    is_forall c &&
    (let b = snd(dest_forall c) in is_imp b && lhand b = `k < 4` &&
     can (find_term (fun t -> t = `ecv:num->int64`)) b)) in
  let nc4 = s2n_chv2_find_asm asl (fun c -> c = `val(ecnt:byte) <= 4`) in
  (DISCH_TAC THEN CONJ_TAC THENL
    [S2N_CHV2_ENV_TAC;
     DISCH_TAC THEN REPEAT CONJ_TAC THENL
      [ACCEPT_TAC pol72;
       ACCEPT_TAC (CONJUNCT1 gapkp);
       ACCEPT_TAC (CONJUNCT2 gapkp);
       ARITH_TAC;
       X_GEN_TAC `k:num` THEN DISCH_TAC THEN
       UNDISCH_TAC `k < 0` THEN ARITH_TAC;
       DISCH_TAC THEN
       (fun (asl',w') ->
         let ne = ASSUME `~(eccp:int64 = word 0)` in
         let sg = MP sgenv ne in
         let jfa = CONJUNCT2 sg in
         (REPEAT CONJ_TAC THENL
           [ACCEPT_TAC (CONJUNCT1 sg);
            ACCEPT_TAC nc4;
            X_GEN_TAC `j:num` THEN DISCH_TAC THEN
            (fun (asl'',w'') ->
              let jl = ASSUME `j < val(ecnt:byte)` in
              let jf = MP (SPEC `j:num` jfa) jl in
              let j4 = MP (SPECL [`j:num`; `val(ecnt:byte)`]
                          (ARITH_RULE `!j n. j < n /\ n <= 4 ==> j < 4`))
                          (CONJ jl nc4) in
              let cj = MP (SPEC `j:num` curs) j4 in
              (REPEAT CONJ_TAC THENL
                [CONV_TAC(DEPTH_CONV BETA_CONV) THEN
                 REWRITE_TAC[S2N_CHV2_WORD64_OF_BYTES] THEN
                 MP_TAC cj THEN MESON_TAC[];
                 ACCEPT_TAC (CONJUNCT1 jf);
                 MATCH_MP_TAC(SPECL [`pc:num`; `config:int64`; `552`;
                    `ecv (j:num):int64`; `2`; `ecv (j:num):int64`; `32`]
                    S2N_CHV2_ENV_SUB) THEN
                 CONJ_TAC THENL
                  [MATCH_MP_TAC S2N_CHV2_CONTAINED_SELF THEN
                   CONV_TAC NUM_REDUCE_CONV;
                   MATCH_MP_TAC S2N_CHV2_ENV_DATA THEN
                   ACCEPT_TAC (CONJUNCT2(CONJUNCT2 jf))]]) (asl'',w''))])
         (asl',w'))]]) (asl,w);;


let S2N_CHV2_SG_STATE : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let ghs = CONJUNCTS hh in
  let mp lem = s2n_chv2_mp_hh (SPEC_ALL lem) hh in
  let x25519 = mp S2N_CHV2_M_X25519 in
  let st0 = mp S2N_CHV2_M_STATE0 in
  let cpol = mp S2N_CHV2_M_CPOL in
  let pol72 = mp S2N_CHV2_M_POL72 in
  let gapkp = mp (S2N_CHV2_GAP_KP ()) in
  let sgenv = mp S2N_CHV2_M_SGENV in
  let kpcnt = mp S2N_CHV2_M_KPCNT in
  let dvf = find (fun th ->
    concl th = `read (memory :> bytes(word(pc + 1016080),205832)) s = dv`)
    ghs in
  let gh46 = find (fun th ->
    concl th = `read (memory :> bytes64
                (word_add (if override = word 0 then cpolicy else override)
                          (word 40))) s = eccp`) ghs in
  let gh45 = find (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(eccp:int64 = word 0)` &&
    is_conj(rand(concl th)) &&
    can (find_term (fun t -> t = `ecurves:int64`)) (concl th)) ghs in
  let kpr = s2n_chv2_kpr_tm in
  (X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
   fun (asl',w') ->
     let st' = s2n_chv2_find_asm asl' (s2n_chv2_head_is
       "s2n_cdx_state_gcc13_O2") in
     let sread a n b k cont env =
       let th = MP (SPECL [`pc:num`; `config:int64`; `552`; `xv:num`; `dv:num`;
                           `s:armstate`; `s':armstate`; a; n; b]
                      S2N_CHV2_SREAD)
                   (end_itlist CONJ [st0; st'; env;
                      EQT_ELIM(NUM_REDUCE_CONV `552 < 2 EXP 64`)]) in
       MP (el k (CONJUNCTS th)) cont in
     let off a k m n =
       MP (SPECL [a; mk_small_numeral k; mk_small_numeral m; mk_small_numeral
         n]
             S2N_CHV2_CONTAINED_OFF)
          (EQT_ELIM(NUM_REDUCE_CONV(mk_conj(mk_binary "<=" (mk_binary "+"
             (mk_small_numeral k,mk_small_numeral m),mk_small_numeral n),
             mk_binary "<" (mk_small_numeral n,`2 EXP 64`))))) in
     let policy = `(if override:int64 = word 0 then cpolicy:int64 else
       override)` in
     let d64 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
       (MP (SPECL [`pc:num`; `config:int64`; `552`; `xv:num`; `dv:num`;
                   `s:armstate`; `s':armstate`; `32040`] S2N_CHV2_STATE_DATA64)
           (CONJ st' (CONJ dvf (EQT_ELIM(NUM_REDUCE_CONV
              `32040 + 8 <= 205832`))))) in
     let c64 = MP (SPECL [`pc:num`; `config:int64`; `xv:num`; `dv:num`;
                          `s':armstate`; `96`] S2N_CHV2_STATE_CFG64)
                  (CONJ st' (EQT_ELIM(NUM_REDUCE_CONV `96 + 8 <= 552`))) in
     let wa a k = mk_comb(mk_comb(`word_add:int64->int64->int64`,a),
                          mk_comb(`word:num->int64`,mk_small_numeral k)) in
     (REPEAT CONJ_TAC THENL
       [ACCEPT_TAC (TRANS d64 x25519);
        DISCH_TAC THEN CONJ_TAC THENL
         [ACCEPT_TAC (TRANS c64 cpol);
          DISCH_TAC THEN CONJ_TAC THENL
           [ACCEPT_TAC (TRANS (sread policy `72` (wa policy 40) 2
                                (off policy 40 8 72) pol72) gh46);
            ACCEPT_TAC (sread policy `72` (wa policy 16) 2
                          (off policy 16 8 72) pol72)]];
        DISCH_TAC THEN
        (fun (asl2,w2) ->
          let ne = ASSUME `~(eccp:int64 = word 0)` in
          let sg = MP sgenv ne in
          let envep = CONJUNCT1 sg and jfa = CONJUNCT2 sg in
          let g45 = CONJUNCTS(MP gh45 ne) in
          let g45a = el 0 g45 and g45b = el 1 g45 and g45c = el 2 g45 in
          (REPEAT CONJ_TAC THENL
            [REWRITE_TAC[WORD_ADD_0; WORD_VAL] THEN
             ACCEPT_TAC (TRANS (REWRITE_RULE[WORD_ADD_0]
                (sread `eccp:int64` `16` (wa `eccp:int64` 0) 0
                   (off `eccp:int64` 0 1 16) envep)) g45a);
             ACCEPT_TAC (TRANS (sread `eccp:int64` `16` (wa `eccp:int64` 8) 2
                                  (off `eccp:int64` 8 8 16) envep) g45b);
             X_GEN_TAC `j:num` THEN DISCH_TAC THEN
             (fun (asl3,w3) ->
               let jl = ASSUME `j < val(ecnt:byte)` in
               let jf = MP (SPEC `j:num` jfa) jl in
               let g45cj = MP (SPEC `j:num` g45c) jl in
               let arrb = wa `ecurves:int64` 0 in
               let ja = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                          `ecurves:int64`),`word(8 * j):int64`) in
               let envarr = CONJUNCT1 jf in
               let envcv = SPECL [`config:int64`; `552`]
                             (MATCH_MP S2N_CHV2_ENV_DATA
                               (CONJUNCT2(CONJUNCT2 jf))) in
               (CONJ_TAC THENL
                 [ACCEPT_TAC (TRANS (sread ja `8` ja 2
                    (MP (SPECL [ja; `8`; `8`] S2N_CHV2_CONTAINED_SELF)
                        (EQT_ELIM(NUM_REDUCE_CONV `8 <= 8 /\ 8 < 2 EXP 64`)))
                    envarr) (CONJUNCT1 g45cj));
                  ACCEPT_TAC (TRANS (sread `ecv (j:num):int64` `32`
                                       `ecv (j:num):int64` 1
                    (MP (SPECL [`ecv (j:num):int64`; `2`; `32`]
                           S2N_CHV2_CONTAINED_SELF)
                        (EQT_ELIM(NUM_REDUCE_CONV `2 <= 32 /\ 32 < 2 EXP 64`)))
                    envcv) (CONJUNCT2 g45cj))]) (asl3,w3))]) (asl2,w2));
        DISCH_TAC THEN REPEAT CONJ_TAC THENL
         [ACCEPT_TAC (TRANS (sread kpr `32` (wa kpr 16) 0
                                (off kpr 16 1 32) (CONJUNCT2 gapkp))
                            (MP kpcnt (CONJUNCT1 gapkp)));
          ACCEPT_TAC (sread kpr `32` (wa kpr 24) 2 (off kpr 24 8 32)
                        (CONJUNCT2 gapkp));
          X_GEN_TAC `k:num` THEN DISCH_TAC THEN
          UNDISCH_TAC `k < 0` THEN ARITH_TAC]]) (asl',w')) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The cases of the types 0 and 1, and the assumed case of the type 2.       *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_SV_E1 : tactic =
  SUBGOAL_THEN `word(cx DIV 2 EXP (8 * 163)):byte = word 34`
    (fun th -> REWRITE_TAC[th; S2N_CHV2_PV34]) THENL
   [REWRITE_TAC[S2N_CHV2_WORD8_OF_BYTES] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;;

let S2N_CHV2_SV_E2 : tactic =
  REWRITE_TAC[S2N_CHV2_WORD8_OF_BYTES] THEN
  ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV;;

let S2N_CHV2_CASE_SV : tactic =
  S2N_CHV2_SV_PREP THEN S2N_CHV2_CXB 16 8 THEN
  S2N_CHV2_USE_TAC S2N_KT_INST_0 s2n_chv2_sv_extras THEN
  REPEAT CONJ_TAC THENL
   [S2N_CHV2_LINK_TAC; S2N_CHV2_SV_E1; S2N_CHV2_SV_E2; S2N_CHV2_SV_E3;
    S2N_CHV2_MODEL_ACCEPT; REFL_TAC; REFL_TAC; REFL_TAC; REFL_TAC; REFL_TAC;
    REFL_TAC; REFL_TAC;
    REWRITE_TAC[S2N_CHV2_WORD64_OF_BYTES] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[S2N_CHV2_WORD64_OF_BYTES] THEN ASM_REWRITE_TAC[];
    REFL_TAC; S2N_CHV2_SV_ENV; S2N_CHV2_SV_STATE];;

let S2N_CHV2_CASE_SG : tactic =
  S2N_CHV2_SG_PREP THEN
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

(* a case that is an assumed lemma of the same shape as the leaf, with the   *)
(* index fixed (the instance lemma of the type is not proved yet)            *)

let S2N_CHV2_CASE_ASSUMED (lem:unit->thm) : tactic = fun (asl,w) ->
  let t = s2n_chv2_leaf_inst (lem ()) asl in
  let t1 = SPECL [`mm:num`; `cx:num`] t in
  let ilt = s2n_chv2_find_asm asl (fun c ->
    try rator(rator c) = `(<):num->num->bool` && lhand c = `2`
    with Failure _ -> false) in
  let reach = s2n_chv2_find_asm asl (s2n_chv2_head_is "s2n_elg_reach_gcc13_O2")
    in
  let pres = s2n_chv2_find_asm asl (fun c ->
    is_neg c && is_eq(dest_neg c) &&
    s2n_chv2_has_sub (string_of_term c) "s2n_elp_pdata") in
  ACCEPT_TAC (MP (MP t1 (CONJ ilt reach)) pres) (asl,w);;

let S2N_CHV2_CASE_KS : tactic =
  S2N_CHV2_CASE_ASSUMED S2N_CHV2_CASE_KS_LEMMA;;

let S2N_CHV2_CBL0_CASE (j:int) : tactic =
  if j = 2 then S2N_CHV2_CASE_KS else
  S2N_CHV2_REWRITE_RECVX THEN
  (if j = 0 then S2N_CHV2_CASE_SV
   else if j = 1 then S2N_CHV2_CASE_SG
   else if j = 3 then S2N_CHV2_CASE_LINK S2N_KT_INST_3
   else if j = 12 then S2N_CHV2_CASE_LINK S2N_KT_INST_12
   else if j = 7 then S2N_CHV2_CASE_EXM S2N_KT_INST_7
   else if j = 8 then S2N_CHV2_CASE_EXM S2N_KT_INST_8
   else if j = 11 then S2N_CHV2_CASE_EXM S2N_KT_INST_11
   else if j = 16 then S2N_CHV2_CASE_EXM S2N_KT_INST_16
   else if j = 18 then S2N_CHV2_CASE_EXM S2N_KT_INST_18
   else if j = 9 then S2N_CHV2_CASE_CFGBIT S2N_KT_INST_9 4 false
   else if j = 10 then S2N_CHV2_CASE_CFGBIT S2N_KT_INST_10 0 true
   else if j = 13 then S2N_CHV2_CASE_RENEG
   else if j = 14 then S2N_CHV2_CASE_COOKIE
   else if j = 6 then S2N_CHV2_CASE_NPN
   else if j = 4 then S2N_CHV2_CASE_SN
   else if j = 5 then S2N_CHV2_CASE_ALPN
   else if j = 15 || j = 17 || j = 19 then S2N_CHV2_CASE_ABSENT j
   else failwith "S2N_CHV2_CBL0_CASE: no such type");;

let S2N_CHV2_CBL0_TAC_WITH (cases:tactic list) : tactic =
  S2N_CHV2_PRELUDE THEN S2N_CHV2_STAGE5 THEN S2N_CHV2_STAGE6 THEN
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

(* ------------------------------------------------------------------------- *)
(* The leaves 0, 1 and 13, and the interface of the lift.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_CBL1 =
  let th = prove(S2N_CHV2_CBL1_STMT, S2N_CHV2_CBL1_TAC) in
  fun () -> th;;

let S2N_CHV2_CBL13 =
  let th = prove(S2N_CHV2_CBL13_STMT, S2N_CHV2_CBL13_TAC) in
  fun () -> th;;

let S2N_CHV2_CBL0 =
  let th = prove(S2N_CHV2_CBL0_STMT,
    S2N_CHV2_CBL0_TAC_WITH (map S2N_CHV2_CBL0_CASE (0--19))) in
  fun () -> th;;

let s2n_chv2_cb_base_hh hh =
  CONJ (CONJUNCT1 hh) (CONJUNCT1(CONJUNCT2 hh));;

(* each lemma is applied at the antecedent that it has (the invariant and    *)
(* the ghost equations, with the map of the configuration for the leaf 13)   *)

let s2n_chv2_cb_apply (lem:unit->thm) (hh:thm) : thm =
  let th = SPEC_ALL (lem ()) in
  try MP th hh
  with Failure _ -> MP th (s2n_chv2_cb_base_hh hh);;

let S2N_HSL_CH_CB =
  let th = prove(S2N_HSL_CH_CB_STMT,
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    (fun (asl,w) ->
      let hh = snd(hd asl) in
      let ls = map (fun lem -> s2n_chv2_cb_apply lem hh)
                [S2N_CHV2_CBL0; S2N_CHV2_CBL1; S2N_CHV2_CBL2;
                 S2N_CHV2_CBL3; S2N_CHV2_CBL4] in
      let kt = CONJUNCTS(s2n_chv2_cb_apply S2N_KT_INST_KT hh) in
      let l13 = s2n_chv2_cb_apply S2N_CHV2_CBL13 hh in
      ACCEPT_TAC (end_itlist CONJ (ls @ kt @ [l13])) (asl,w))) in
  fun () -> th;;
