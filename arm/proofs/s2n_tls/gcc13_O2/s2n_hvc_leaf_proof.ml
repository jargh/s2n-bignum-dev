(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The leaf of the key share callback of the ClientHello chain with the      *)
(* verdicts of the library: S2N_HVC_PROVED, the leaf 0 at the type 2 for the *)
(* summary S2N_KT_RS2 (the statement S2N_HVC_STMT of s2n_chv2_kt_inst_rs2_   *)
(* spec.ml, assumed there as S2N_HVC), from the generalized contract of the  *)
(* callback with the verdicts (s2n_client_key_share_recv_gen_hvc_proof.ml).  *)
(*                                                                           *)
(*  1. THE INSTANCE LEMMA S2N_HVC_INST: the generalized contract with the    *)
(*     relations R and E replaced by the summary RS2 of the type 2 and ES    *)
(*     (S2N_KT_GC_MONO), when the facts about the curves, the verdicts and   *)
(*     the state of the connection that the inclusion of R in RS2 needs are  *)
(*     hypotheses (the hypotheses of the generalized contract and the        *)
(*     equations that tie its parameters to those of the summary). The last  *)
(*     two conjuncts of RS2 at j = 2 (the KEM blobs and the slot of the KEM  *)
(*     key are those of the entry) are the clause of the theorem for the     *)
(*     policy without hybrid groups (nk = 0, a hypothesis of the instance).  *)
(*  2. THE FACTS OF THE ENTRY that the hypotheses need, as ghost extraction  *)
(*     lemmas: the contracts of AWS-LC and of the allocator of the model     *)
(*     with the message carved out, the GOT slots, the curves of the         *)
(*     preferences, the ties of the decoders. Three facts that the landings  *)
(*     D1b-xiv and D1b-xv added to the invariant are proved here from it     *)
(*     (S2N_HVC_GAP_VC: the conjunct s2n_lib_vcs, S2N_HVC_GAP_SSZ: the share *)
(*     sizes of the curves, S2N_HVC_GAP_KEMB: the client's KEM blobs and key *)
(*     slot, the last conjunct of s2n_int_fresh and the shape of the trace   *)
(*     at a ClientHello); the block of the message is not NULL by the last   *)
(*     conjunct of S2N_CHV2_PARSED, which the leaf has as a hypothesis.      *)
(*  3. THE STAGES of the leaves of s2n_chv2_cbl_rs2_proof.ml (the reachable  *)
(*     states of RS2) for the statement with the type i = 2 as a hypothesis. *)
(*  4. THE CASE of the type 2: the instance lemma at the context of the      *)
(*     leaf, the variables that its conclusion does not mention given from   *)
(*     the bytes of the connection at the call (cx) and from the policy, and *)
(*     the 55 hypotheses discharged from the invariant, the state of the     *)
(*     entry and the weak invariant of the loop (S2N_KW_INV2); then the leaf *)
(*     S2N_HVC_PROVED from the one with the type as a variable by            *)
(*     instantiating i.                                                      *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hvc_leaf_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_client_key_share_recv_gen_hvc_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_cbl_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kw_rs2_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_carve_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_hsl_ch_parts_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The generalized contract is monotone in the decoder: a decoder that is a  *)
(* function of another one is kept if the other is.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HVC_ENS_MONO = prove
 (`!(step:A->A->bool) (P:A->bool) Q Q' C.
     (!x. Q x ==> Q' x) ==> (ensures step P Q C ==> ensures step P Q' C)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[]);;

let S2N_HVC_GC_KO_PROJ = prove
 (`!(f:int64) n pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl
    (ko1:num->A) (ko2:num->B) (regions:(int64#num)list)
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) conn cc d
    (R:num->num->num->bool) (E:num->num->num->bool).
     (!m1 m2. ko1 m1 = ko1 m2 ==> ko2 m1 = ko2 m2) /\
     s2n_extension_recv_recv_gcontract_gcc13_O2 f n pc tga mmf msf tlsb ea el
      ev xa xl xv dv ka kl ko1 regions heap_repr live conn cc d R E
     ==> s2n_extension_recv_recv_gcontract_gcc13_O2 f n pc tga mmf msf tlsb
      ea el ev xa xl xv dv ka kl ko2 regions heap_repr live conn cc d R E`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_extension_recv_recv_gcontract_gcc13_O2] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `m:num`;
    `returnaddress:int64`; `stackpointer:int64`] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`stuffer:int64`; `bdata:int64`; `bsize:int32`;
    `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `h:H`;
    `blocks:(int64#num)list`; `cont:int64#num->num`; `m:num`;
    `returnaddress:int64`; `stackpointer:int64`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC S2N_HVC_ENS_MONO THEN
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The bytes that the callback keeps are those outside the ranges of the     *)
(* summary of the type 2.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HVC_KEEPS_SAME = prove
 (`!cc c'. s2n_erg_keeps_gcc13_O2 s2n_cksg_kept_gcc13_O2 cc c'
           ==> S2N_KT_SAME [(648,16); (768,104); (2028,4); (2060,4);
                            (4120,4)] cc c'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_erg_keeps_gcc13_O2; s2n_cksg_kept_gcc13_O2; ALL;
              S2N_KT_SAME; S2N_KT_IN] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `q < 648 \/ (664 <= q /\ q < 768) \/ (872 <= q /\ q < 2028) \/
    (2032 <= q /\ q < 2060) \/ (2064 <= q /\ q < 4120) \/
    (4124 <= q /\ q < 4280)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
  FIRST
   (map (fun (p,l) ->
      MP_TAC(SPECL [`cc:num`; `c':num`; mk_small_numeral p;
                    mk_small_numeral l; `q:num`] S2N_KT_KEEPS_ONE) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; REWRITE_TAC[]])
    [0,648; 664,104; 872,1156; 2032,28; 2064,2056; 4124,156]));;

let S2N_HVC_KEEPS_RANGE = prove
 (`!cc c' p l.
     s2n_erg_keeps_gcc13_O2 s2n_cksg_kept_gcc13_O2 cc c' /\
     S2N_KT_DISJ (p,l) [(648,16); (768,104); (2028,4); (2060,4); (4120,4)] /\
     p + l <= 4280
     ==> s2n_elp_bytes_gcc13_O2 c' p l = s2n_elp_bytes_gcc13_O2 cc p l`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`l:num`; `[(648,16); (768,104); (2028,4); (2060,4); (4120,4)]`;
                `cc:num`; `c':num`; `p:num`] S2N_KT_BYTES_FROM_SAME) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_HVC_KEEPS_SAME THEN ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[]];
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* With no hybrid group (nk = 0) the groups kept are those at the entry.     *)
(* ------------------------------------------------------------------------- *)

let S2N_HVC_KEM0_STEP = prove
 (`!none kg kav kid kcv kkm kcs kpk kslot (ck:int64) (ckm:int64) (ckc:int64)
    (g:int16) (k:byte list) (b:bool).
     s2n_key_share_kem_step_gcc13_O2 none 0 kg kav kid kcv kkm kcs kpk kslot
       (ck,ckm,ckc) (g,k,b) = (ck,ckm,ckc)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_key_share_kem_step_gcc13_O2; s2n_key_share_first_gcc13_O2;
              LET_DEF; LET_END_DEF; LT] THEN
  REWRITE_TAC[]);;

let S2N_HVC_KEM0 = prove
 (`!none kg kav kid kcv kkm kcs kpk kslot (ck:int64) (ckm:int64) (ckc:int64)
    (zl:(int16#byte list#bool)list).
     s2n_key_share_kem_gcc13_O2 none 0 kg kav kid kcv kkm kcs kpk kslot
       (ck,ckm,ckc) zl = (ck,ckm,ckc)`,
  REPEAT GEN_TAC THEN
  SPEC_TAC(`zl:(int16#byte list#bool)list`,
           `zl:(int16#byte list#bool)list`) THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[s2n_key_share_kem_gcc13_O2] THEN
  SUBGOAL_THEN
   `s2n_key_share_kem_step_gcc13_O2 none 0 kg kav kid kcv kkm kcs kpk kslot
      (ck,ckm,ckc) (h:int16#byte list#bool) = (ck,ckm,ckc)` ASSUME_TAC THENL
   [SPEC_TAC(`h:int16#byte list#bool`,`h:int16#byte list#bool`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; S2N_HVC_KEM0_STEP];
    ASM_REWRITE_TAC[]]);;

(* the decoder of AWS-LC's region is kept by the callback *)

let S2N_HVC_KEX_KO = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m ce0 kce0 m' ce kce.
     s2n_ks_recv_kex_gcc13_O2 kv ko m ce0 kce0 m' ce kce ==> ko m' = ko m`,
  REWRITE_TAC[s2n_ks_recv_kex_gcc13_O2] THEN MESON_TAC[]);;

(* the version in effect when the actual version is above 33 *)

let S2N_HVC_PV = prove
 (`!(actual:byte) mode cv sv.
     33 < val actual
     ==> s2n_connection_protocol_version_gcc13_O2 actual mode cv sv = actual`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_connection_protocol_version_gcc13_O2] THEN
  SUBGOAL_THEN `~(actual:byte = word 0)` (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN SUBST_ALL_TAC THEN
  UNDISCH_TAC `33 < val(word 0:byte)` THEN REWRITE_TAC[VAL_WORD_0] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The instance lemma of the type 2: the statement from the theorem of the   *)
(* callback with the verdicts (as s2n_kt_inst_stmt_x of                      *)
(* s2n_chv2_callbacks_proof.ml for the summary RS2): the relations of the    *)
(* theorem replaced by the summary of the type 2 (j = 2) at the bytes cc of  *)
(* the connection, the data of the extension being that of the summary, and  *)
(* the parameters of the theorem that the summary also has (the curves, the  *)
(* key objects, the primitives) given by equations.                          *)
(* ------------------------------------------------------------------------- *)

let s2n_hvc_rs2_conv j =
  let jt = mk_small_numeral j in
  let eqs = map (fun k -> NUM_EQ_CONV (mk_eq(jt, mk_small_numeral k)))
                (0--20) in
  let lt = NUM_LT_CONV (mk_binary "<" (jt, `20`)) in
  REWRITE_CONV (lt :: eqs @ [S2N_KT_RS2; S2N_KT_W]);;

let s2n_hvc_rs2_tm j =
  list_mk_comb(`S2N_KT_RS2`,
    [`mdr:num->int64->num->(byte)list->bool`; `dd:num->byte list`; `nc:num`;
     `cp:num->int64`; `cid:num->int16`; `csz:num->byte`; `cnid:num->int32`;
     `kv:num->int64->kex_obj option`; `ptf:num->byte list->byte list`;
     `P:tls_prims`; mk_small_numeral j; `cx:num`; `m:num`; `c':num`;
     `m':num`]);;

let s2n_hvc_rs2_th = s2n_hvc_rs2_conv 2 (s2n_hvc_rs2_tm 2);;

(* the hypotheses of the instance besides those of the theorem: no hybrid    *)
(* group (nk = 0), at most 4 curves, the parameters of the theorem are those *)
(* of the summary, the slots of the curves of the connection, the verdict    *)
(* of the model, the decoder of the digest states is determined by the       *)
(* decoder of AWS-LC's region, and the hybrid slots of the connection are    *)
(* NULL                                                                      *)

let s2n_hvc_extra =
 `(nk:num) = 0 /\ (nc:num) <= 4 /\ nc = (rs_nc:num) /\
  (cp:num->int64) = (rs_cp:num->int64) /\
  (cid:num->int16) = (rs_cid:num->int16) /\
  (csz:num->byte) = (rs_csz:num->byte) /\
  (cnid:num->int32) = (rs_cnid:num->int32) /\
  (kv:num->int64->kex_obj option) = (rs_kv:num->int64->kex_obj option) /\
  (pt:num->byte list->byte list) = (rs_ptf:num->byte list->byte list) /\
  (cslot:num->int64) = S2N_KT_SLOTS (cc:num) /\
  (V:int16->byte list->bool) =
   (\g k. tls_p_ptv (rs_P:tls_prims) (tls_group_nid g) k) /\
  (!m1 m2. (ko:num->K) m1 = ko m2 ==>
           (rs_mdr:num->int64->num->(byte)list->bool) m1 = rs_mdr m2) /\
  S2N_KT_KEMZ cc`;;

let s2n_hvc_inst_stmt (lifted:thm) (extra:term) : term =
  let vs,body = strip_forall(concl lifted) in
  let ants,con = dest_imp body in
  let f,args = strip_comb con in
  let n = length args in
  let cc = el (n-4) args and d = el (n-3) args in
  let rs = list_mk_comb(`S2N_KT_RS2`,
    [`rs_mdr:num->int64->num->(byte)list->bool`; `rs_dd:num->byte list`;
     `rs_nc:num`; `rs_cp:num->int64`; `rs_cid:num->int16`;
     `rs_csz:num->byte`; `rs_cnid:num->int32`;
     `rs_kv:num->int64->kex_obj option`;
     `rs_ptf:num->byte list->byte list`; `rs_P:tls_prims`; `2`; cc]) in
  let es = list_mk_comb(`S2N_KT_ES`,[`2`; cc]) in
  let con' = list_mk_comb(f, (fst(chop_list (n-2) args)) @ [rs; es]) in
  let link = mk_eq(d,`rs_dd 2:byte list`) in
  let body' = mk_imp(list_mk_conj [link; extra; ants],con') in
  let fvs = frees body' in
  let vs' = filter (fun v -> mem v fvs) vs @
            filter (fun v -> not(mem v vs))
              (sort (fun a b -> fst(dest_var a) <= fst(dest_var b)) fvs) in
  list_mk_forall(vs',body');;

let S2N_HVC_INST_STMT =
  s2n_hvc_inst_stmt S2N_CLIENT_KEY_SHARE_RECV_GEN_HVC_GCC13_O2 s2n_hvc_extra;;

let () = assert (frees S2N_HVC_INST_STMT = []);;

(* ------------------------------------------------------------------------- *)
(* The inclusion of the relation of the theorem in the summary RS2.          *)
(* ------------------------------------------------------------------------- *)

(* the equations of the hypotheses that name a variable of the theorem are   *)
(* used to substitute it                                                     *)

let s2n_hvc_names =
  ["l"; "nk"; "nc"; "cp"; "cid"; "csz"; "cnid"; "kv"; "pt"; "cslot"; "V"];;

let s2n_hvc_subst : tactic =
  REWRITE_TAC[s2n_hvc_rs2_th] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_var(lhs(concl th)) &&
       mem (fst(dest_var(lhs(concl th)))) s2n_hvc_names
    then SUBST_ALL_TAC th else NO_TAC));;

(* the four equations of the fields written by the callback *)

let s2n_hvc_fields_in : tactic =
  FIRST_ASSUM(fun th ->
    if s2n_chv2_head_is "s2n_cksg_fields_gcc13_O2" (concl th)
    then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_cksg_fields_gcc13_O2; S2N_HVC_KEM0;
                                       FST; SND] th)
    else NO_TAC);;

(* the slots of the hybrid groups of the connection after the call: those of *)
(* the entry (zero) as no hybrid group is kept                               *)

let s2n_hvc_kemz_word p =
  MP_TAC(SPECL [`cc:num`; `c':num`; mk_small_numeral p; `8`]
               S2N_HVC_KEEPS_RANGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      CONV_TAC(REWRITE_CONV[S2N_KT_DISJ] THENC NUM_REDUCE_CONV);
      CONV_TAC NUM_REDUCE_CONV];
    DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];;

let s2n_hvc_slot_zero p v =
  let pt = mk_small_numeral p in
  let rd c = list_mk_comb(`s2n_elp_bytes_gcc13_O2`,[c;pt;`8`]) in
  let c1 = mk_eq(rd `c':num`,mk_comb(`val:int64->num`,v)) in
  let c0 = mk_eq(rd `cc:num`,mk_comb(`val:int64->num`,v)) in
  let z = mk_eq(rd `cc:num`,`0`) in
  s2n_hvc_fields_in THEN
  FIRST_ASSUM(MP_TAC o check (fun th -> concl th = c1)) THEN
  FIRST_ASSUM(MP_TAC o check (fun th -> concl th = c0)) THEN
  FIRST_ASSUM(MP_TAC o check (fun th -> concl th = z)) THEN ARITH_TAC;;

let s2n_hvc_kemz : tactic =
  DISCH_THEN(fun th -> STRIP_ASSUME_TAC(REWRITE_RULE[S2N_KT_KEMZ] th)) THEN
  REWRITE_TAC[S2N_KT_KEMZ] THEN
  REPEAT CONJ_TAC THENL
   [s2n_hvc_kemz_word 664; s2n_hvc_kemz_word 672; s2n_hvc_kemz_word 752;
    s2n_hvc_slot_zero 768 `ck0:int64`;
    s2n_hvc_slot_zero 776 `ckm0:int64`;
    s2n_hvc_slot_zero 856 `ckc0:int64`];;

(* the curve of the client and its key, for the shares of the hello *)

let s2n_hvc_isA8 th =
  is_forall(concl th) && can (find_term (fun t -> t = `cc0:int64`)) (concl th)
  && can (find_term (fun t -> t = `s2n_get_key_shares_gcc13_O2`)) (concl th)
  && can (find_term (fun t -> t = `Evp_pkey_public`)) (concl th);;

let s2n_hvc_cc0 : tactic =
  FIRST_ASSUM(fun th ->
    if concl th = `word(s2n_elp_bytes_gcc13_O2 cc 648 8):int64 = word 0`
    then FIRST_ASSUM(fun a32 ->
      if concl a32 = `s2n_elp_bytes_gcc13_O2 cc 648 8 = val(cc0:int64)`
      then ACCEPT_TAC(REWRITE_RULE[a32; WORD_VAL] th) else NO_TAC)
    else NO_TAC);;

(* the shares of the hello are those of the theorem *)

let s2n_hvc_split_ks : tactic =
  X_GEN_TAC `ks':(int16#byte list)list` THEN X_GEN_TAC `r:byte list` THEN
  DISCH_TAC THEN
  FIRST_ASSUM(fun a7 ->
    if concl a7 = `s2n_get_key_shares_gcc13_O2 (rs_dd 2) =
                   SOME(ks:(int16#byte list)list,[]:byte list)` then
      FIRST_ASSUM(fun th ->
        if concl th = `s2n_get_key_shares_gcc13_O2 (rs_dd 2) =
                       SOME(ks':(int16#byte list)list,r:byte list)` then
          STRIP_ASSUME_TAC(REWRITE_RULE[option_INJ; PAIR_EQ]
                             (TRANS (SYM th) a7))
        else NO_TAC)
    else NO_TAC) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try concl th = `ks':(int16#byte list)list = ks` with Failure _ -> false))
  THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    try concl th = `r:byte list = []` with Failure _ -> false));;

let s2n_hvc_B : tactic =
  DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `cc0 = word 0:int64` ASSUME_TAC THENL
   [s2n_hvc_cc0; ALL_TAC] THEN
  s2n_hvc_fields_in THEN
  CONJ_TAC THENL
   [EXISTS_TAC `ks:(int16#byte list)list` THEN ASM_REWRITE_TAC[WORD_VAL];
    s2n_hvc_split_ks THEN REWRITE_TAC[S2N_KT_KEYS] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`ks:(int16#byte list)list`;
                                  `[]:byte list`] o check s2n_hvc_isA8) THEN
    ASM_REWRITE_TAC[]];;

(* a single share after a HelloRetryRequest *)

let s2n_hvc_isA0 th =
  try is_imp(concl th) &&
      rand(concl th) = `LENGTH(ks:(int16#byte list)list) = 1`
  with Failure _ -> false;;

let s2n_hvc_C : tactic =
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1") (LABEL_TAC "p2")) THEN
  s2n_hvc_split_ks THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check s2n_hvc_isA0) THEN
  FIRST_ASSUM(fun a39 ->
    if concl a39 = `s2n_elp_bytes_gcc13_O2 cc 163 1 = val(actual:byte)` then
      FIRST_ASSUM(fun a35 ->
        if concl a35 = `s2n_elp_bytes_gcc13_O2 cc 2028 4 = val(htype:int32)`
        then
          USE_THEN "p1" (fun p1 -> USE_THEN "p2" (fun p2 ->
            let p1' = REWRITE_RULE[a39; WORD_VAL] p1
            and p2' = REWRITE_RULE[a35; WORD_VAL] p2 in
            let pv = MP (SPECL [`actual:byte`; `mode:int32`; `cv:byte`;
                                `sv:byte`] S2N_HVC_PV) p1' in
            REWRITE_TAC[pv] THEN ACCEPT_TAC(CONJ p1' p2')))
        else NO_TAC)
    else NO_TAC);;

(* the handshake type and the early data state: the clauses of the theorem   *)

let s2n_hvc_hrr_split : tactic = fun (asl,w) ->
  let isimp nm th =
    try is_imp(concl th) && s2n_chv2_head_is nm (rand(concl th))
    with Failure _ -> false in
  let hrr = snd(find (fun (_,th) -> isimp "s2n_cksg_hrr_gcc13_O2" th) asl) in
  let keep = snd(find (fun (_,th) -> isimp "s2n_cksgk_keep3_gcc13_O2" th)
                      asl) in
  let cond = lhand(concl hrr) in
  (ASM_CASES_TAC cond THENL
    [STRIP_ASSUME_TAC(REWRITE_RULE[s2n_cksg_hrr_gcc13_O2]
                        (MP hrr (ASSUME cond)));
     STRIP_ASSUME_TAC(REWRITE_RULE[s2n_cksgk_keep3_gcc13_O2]
                        (MP keep (ASSUME (mk_neg cond))))]) (asl,w);;

let s2n_hvc_D : tactic =
  s2n_hvc_hrr_split THEN ASM_REWRITE_TAC[WORD_VAL];;

let s2n_hvc_E : tactic =
  s2n_hvc_hrr_split THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `~(eds:int32 = word 1)` ASSUME_TAC THENL
     [DISCH_THEN SUBST_ALL_TAC THEN
      FIRST_ASSUM(fun th ->
        if concl th = `~(s2n_elp_bytes_gcc13_O2 cc 4120 4 = 1)`
        then MP_TAC th else NO_TAC) THEN
      FIRST_ASSUM(fun th ->
        if concl th = `s2n_elp_bytes_gcc13_O2 cc 4120 4 = val(word 1:int32)`
        then REWRITE_TAC[th] else NO_TAC) THEN
      CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[WORD_VAL];
    DISCH_TAC THEN ASM_REWRITE_TAC[WORD_VAL]];;

(* the KEM blobs and the KEM key slot are those of the entry: the clause of *)
(* the theorem for no hybrid group (nk = 0, substituted by s2n_hvc_subst)    *)

let s2n_hvc_blobs : tactic = FIRST_ASSUM ACCEPT_TAC;;

let s2n_hvc_rtac : tactic =
  s2n_hvc_subst THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF; s2n_cksgk_keys_gcc13_O2;
              s2n_cksg_keys_gcc13_O2] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if s2n_chv2_head_is "s2n_ks_recv_kex_gcc13_O2" (concl th)
    then ASSUME_TAC(MATCH_MP S2N_HVC_KEX_KO th) else NO_TAC) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_HVC_KEEPS_SAME THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM(fun tie ->
      if is_forall(concl tie) &&
         can (find_term (fun t ->
           t = `rs_mdr:num->int64->num->(byte)list->bool`)) (concl tie)
      then MATCH_MP_TAC tie THEN FIRST_ASSUM ACCEPT_TAC else NO_TAC);
    s2n_hvc_kemz;
    s2n_hvc_B; s2n_hvc_C; s2n_hvc_D; s2n_hvc_E;
    s2n_hvc_blobs; s2n_hvc_blobs];;

let S2N_HVC_INST = prove
 (S2N_HVC_INST_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun a ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS a) THEN
    s2n_kt_mono_tac
     (MP (SPEC_ALL S2N_CLIENT_KEY_SHARE_RECV_GEN_HVC_GCC13_O2)
         (CONJUNCT2(CONJUNCT2 a)))
     s2n_hvc_rtac s2n_kt_es_tac));;

(* ------------------------------------------------------------------------- *)
(* The gaps of the invariant that the landing D1b-xiv closes: the conjunct   *)
(* s2n_lib_vcs of the environment of the library (the seven contracts of the *)
(* decoding of a key share with the verdict) and the share sizes of the      *)
(* static curves (the last conjuncts of s2n_lib_static_tab).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HVC_GAP_VC =
  let th = prove(S2N_HVC_GAP_VC_STMT,
    s2n_chv2_start [s2n_lib_vcs; LET_DEF; LET_END_DEF] THEN
    FIRST_ASSUM ACCEPT_TAC) in
  fun () -> th;;

let S2N_HVC_GAP_SSZ =
  let th = prove(S2N_HVC_GAP_SSZ_STMT,
    s2n_chv2_start [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                    s2n_lib_static_tab; LET_DEF; LET_END_DEF] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) in
  fun () -> th;;

(* ------------------------------------------------------------------------- *)
(* S2N_HVC_GAP_KEMB (D1b-xv, item 4): the client's KEM blobs and KEM key     *)
(* slot are zero at the entry of the handler. The last conjunct of           *)
(* s2n_int_fresh has them zero if the messages of the trace and the flight,  *)
(* without the last one, have no ServerHello; at the entry of a ClientHello  *)
(* the flight is empty and the trace has the shape S2N_HCP_MS_SHAPE (empty,  *)
(* or a ClientHello and a HelloRetryRequest), from the view of the trace,    *)
(* the fields of the state and the next event (S2N_HCP_SHAPE_FIELDS of      *)
(* s2n_hsl_ch_parts_proof.ml).                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HVC_RECV_EV_CH = prove
 (`s2n_hsl_recv_ev (word 1:byte) = HandshakeEvent RecvClientHello`,
  REWRITE_TAC[s2n_hsl_recv_ev; tls_msg_client_hello]);;

let S2N_HVC_SHAPE_OF_VIEW = prove
 (`!P cfg (ss:byte list) (tr:tls_ev list) (ri:tls_rec list)
    (ro:tls_rec list) (R:byte list) (rest:byte list) (S:byte list)
    (m:byte list) (conn:int64) (s0:armstate).
    (?st. tls_srv_view P cfg ss tr ri ro R rest S m st F) /\
    s2n_srv_fields_in conn tr s0 /\
    tls_srv_next_event tr (HandshakeEvent RecvClientHello)
    ==> S2N_HCP_TR_SHAPE tr /\ S2N_HCP_MS_SHAPE (tls_ev_msgs tr) /\
        ~tls_sent_sh (tls_ev_msgs tr)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `st:tls_server_state` MP_TAC)
                             STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[tls_srv_view; LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `R0:byte list` (X_CHOOSE_THEN `hb:byte list`
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC S2N_HCP_SHAPE_FIELDS THEN
  MAP_EVERY EXISTS_TAC [`conn:int64`; `st:tls_server_state`;
                        `s0:armstate`] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    try fst(dest_const(fst(strip_comb(concl th)))) = "tls_srv_trace"
    with _ -> false)) THEN
  REWRITE_TAC[TLS_SRV_TRACE_ORDER] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_HVC_DEC_SH_CH = prove
 (`!c:byte list. ~(c = []) /\ HD c = tls_msg_client_hello
     ==> tls_dec_typed tls_msg_server_hello tls_get_server_hello c = NONE`,
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[tls_dec_typed] THEN
  MP_TAC(ISPEC `tls_decode tls_get_handshake c` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `x:byte#byte list` ASSUME_TAC)) THENL
   [ASM_REWRITE_TAC[tls_dec_typed_aux];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `x:byte#byte list` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:byte`
      (X_CHOOSE_THEN `body:byte list` SUBST_ALL_TAC)) THEN
    UNDISCH_TAC `tls_decode tls_get_handshake c = SOME (u,body)` THEN
    REWRITE_TAC[HS_DEC] THEN STRIP_TAC THEN
    UNDISCH_TAC `HD (c:byte list) = tls_msg_client_hello` THEN
    ASM_REWRITE_TAC[tls_handshake; HD] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[tls_dec_typed_aux; tls_msg_client_hello;
                    tls_msg_server_hello] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[]]);;

let S2N_HVC_SENT_SH_BUTLAST = prove
 (`!ms:(byte list)list. S2N_HCP_MS_SHAPE ms ==> ~tls_sent_sh (BUTLAST ms)`,
  GEN_TAC THEN REWRITE_TAC[S2N_HCP_MS_SHAPE] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `c:byte list` (X_CHOOSE_THEN `h:byte list`
      STRIP_ASSUME_TAC))) THENL
   [REWRITE_TAC[BUTLAST; tls_sent_sh; tls_ms_sh; tls_last_dec;
                option_DISTINCT];
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      try fst(dest_var(lhs(concl th))) = "ms" with _ -> false)) THEN
    REWRITE_TAC[BUTLAST_CLAUSES] THEN
    MP_TAC(SPEC `c:byte list` S2N_HVC_DEC_SH_CH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[tls_sent_sh; tls_ms_sh; tls_last_dec; tls_orelse] THEN
    ASM_REWRITE_TAC[tls_orelse; option_DISTINCT]]);;

(* zero bytes of the connection at a state, as zero bytes of its contents *)

let S2N_HVC_BYTES_ZERO = prove
 (`!(conn:int64) (c0e:num) (k:num) (n:num) (s:armstate).
     read (memory :> bytes(conn,4280)) s = c0e /\ k + n <= 4280 /\
     read (memory :> bytes(word_add conn (word k),n)) s = 0
     ==> s2n_elp_bytes_gcc13_O2 c0e k n = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `k:num`; `n:num`;
                `s:armstate`] S2N_KT_G_BYTES_SUB) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> FIRST_X_ASSUM(fun z ->
    ACCEPT_TAC(TRANS (SYM th) z))));;

let S2N_HVC_SLOT_ZERO = prove
 (`!(conn:int64) (c0e:num) (k:num) (s:armstate).
     read (memory :> bytes(conn,4280)) s = c0e /\ k + 8 <= 4280 /\
     read (memory :> bytes64(word_add conn (word k))) s = word 0
     ==> s2n_elp_bytes_gcc13_O2 c0e k 8 = 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`conn:int64`; `k:num`; `word 0:int64`; `s:armstate`]
              S2N_CKSGK_FIELD8) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[VAL_WORD_0]);;

let S2N_HVC_GAP_KEMB_TAC : tactic =
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core;
                  s2n_int_fresh; LET_DEF; LET_END_DEF] THEN
  fun (asl,w) ->
    let fnd p = snd(find (fun (_,th) -> p (concl th)) asl) in
    let hview = fnd (fun c -> is_exists c &&
      can (find_term (fun t -> t = `tls_srv_view`)) c) in
    let hfields = fnd (fun c -> try s2n_chv2_head_is "s2n_srv_fields_in" c
                                with Failure _ -> false) in
    let hne = fnd (fun c -> c = `tls_srv_next_event (tls_g_tr (g:tls_ghost))
                                  (s2n_hsl_recv_ev (word 1))`) in
    let hfl = fnd (fun c -> c = `tls_g_fl (g:tls_ghost) = []`) in
    let hfresh = fnd (fun c -> is_imp c &&
      lhand c = `~tls_sent_sh (BUTLAST (tls_ev_msgs (APPEND
                   (tls_g_tr (g:tls_ghost)) (tls_g_fl g))))`) in
    let hbytes = fnd (fun c -> c = `read (memory :> bytes(conn:int64,4280))
                                      (s:armstate) = (c0e:num)`) in
    let shape = MATCH_MP S2N_HVC_SHAPE_OF_VIEW
      (end_itlist CONJ [hview; hfields;
                        REWRITE_RULE[S2N_HVC_RECV_EV_CH] hne]) in
    let nsh = MATCH_MP S2N_HVC_SENT_SH_BUTLAST (CONJUNCT1(CONJUNCT2 shape)) in
    let prem = EQ_MP (SYM(REWRITE_CONV[hfl; APPEND_NIL]
                            (lhand(concl hfresh)))) nsh in
    let fr = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (MP hfresh prem) in
    let cs = CONJUNCTS fr in
    let pick c = find (fun th -> concl th = c) cs in
    let z784 = MATCH_MP S2N_HVC_BYTES_ZERO
      (end_itlist CONJ [hbytes; EQT_ELIM(NUM_REDUCE_CONV `784 + 72 <= 4280`);
        pick `read (memory :> bytes(word_add (conn:int64) (word 784),72))
                   (s:armstate) = 0`]) in
    let z864 = MATCH_MP S2N_HVC_SLOT_ZERO
      (end_itlist CONJ [hbytes; EQT_ELIM(NUM_REDUCE_CONV `864 + 8 <= 4280`);
        pick `read (memory :> bytes64(word_add (conn:int64) (word 864)))
                   (s:armstate) = word 0`]) in
    ACCEPT_TAC(CONJ z784 z864) (asl,w);;

let S2N_HVC_GAP_KEMB =
  let th = prove(S2N_HVC_GAP_KEMB_STMT, S2N_HVC_GAP_KEMB_TAC) in
  fun () -> th;;

(* ------------------------------------------------------------------------- *)
(* 2. THE FACTS OF THE ENTRY that the case of the type 2 uses, as ghost      *)
(*    extraction lemmas (the invariant and the ghost equations of the entry  *)
(*    as antecedent, as the lemmas S2N_CHV2_M_* of s2n_chv2_cbl_proof.ml).   *)
(* ------------------------------------------------------------------------- *)

(* the contracts of AWS-LC and of the allocator of the small class, for the  *)
(* decoder kko                                                               *)

let S2N_HVC_M_KS_STMT =
  s2n_hsl_ch_mk_lemma []
   [`evp_pkey_new_contract (imp "EVP_PKEY_new") ea el ev 3072 ka kl kv
      (kko:num->M) /\
     evp_pkey_set_type_contract (imp "EVP_PKEY_set_type") ea el ev 3072 ka kl
      kv (kko:num->M) /\
     evp_pkey_set1_tls_encodedpoint_contract
      (imp "EVP_PKEY_set1_tls_encodedpoint") ea el ev 3072 ka kl kv kko pt /\
     evp_pkey_ctx_new_id_contract (imp "EVP_PKEY_CTX_new_id") ea el ev 3072 ka
      kl kv kko /\
     evp_pkey_ctx_init_contract (imp "EVP_PKEY_paramgen_init") ea el ev 3072
      ka kl kv kko /\
     evp_pkey_ctx_set_ec_paramgen_curve_nid_contract
      (imp "EVP_PKEY_CTX_set_ec_paramgen_curve_nid") ea el ev 3072 ka kl kv
      kko /\
     evp_pkey_paramgen_contract (imp "EVP_PKEY_paramgen") ea el ev 3072 ka kl
      kv (kko:num->M) /\
     evp_pkey_ctx_free_contract (imp "EVP_PKEY_CTX_free") ea el ev 3072 ka kl
      kv (kko:num->M) /\
     evp_pkey_free_contract (imp "EVP_PKEY_free") ea el ev 3072 ka kl kv
      (kko:num->M) /\
     malloc_contract_ib (imp "malloc") ea el ev 3072 regions0
      (heap_repr0:H->armstate->bool) (live0:H->(int64#num)list)
      (alloc:H->num->int64#H) /\
     free_contract_ib (imp "free") ea el ev 3072 regions0 heap_repr0 live0
      (free:H->int64->H)`];;

(* the primitives of the invariant *)

let S2N_HVC_M_P_STMT =
  s2n_hsl_ch_mk_lemma []
   [`(P:tls_prims) = s2n_prims_of H SEAL OPEN pub pt dh ptv SIGN dps`];;

(* the ties of the decoders *)

let S2N_HVC_M_TIES_STMT =
  s2n_hsl_ch_mk_lemma []
   [`s2n_lib_ties (mdr:num->int64->num->byte list->bool) (mo:num->K)
      (aeadv:num->int64->(num#byte list)option)
      (blkv:num->int64->num option) (cipv:num->int64->C option) (ao:num->L)
      (kv:num->int64->kex_obj option) (kko:num->M)
      (pkv:num->int64->num option) (scv:num->int64->evp_sign_ctx option)
      (sko:num->N) (xvd:num->int64->x509_obj option) (xo:num->X)
      (dhv:num->int64->bool) (dho:num->D) (rko:num->R) (ro:num->Q)`];;

let () =
  if exists (fun t -> frees t <> [])
       [S2N_HVC_M_KS_STMT; S2N_HVC_M_P_STMT; S2N_HVC_M_TIES_STMT]
  then failwith "s2n_hvc_leaf_proof: free variables in a statement";;

let S2N_HVC_M_TIES = prove(S2N_HVC_M_TIES_STMT,
  s2n_chv2_start [s2n_lib_prims; LET_DEF; LET_END_DEF] THEN
  FIRST_ASSUM ACCEPT_TAC);;

let S2N_HVC_M_P = prove(S2N_HVC_M_P_STMT,
  s2n_chv2_start [LET_DEF; LET_END_DEF] THEN
  FIRST_ASSUM ACCEPT_TAC);;

let S2N_HVC_M_KS = prove(S2N_HVC_M_KS_STMT,
  s2n_chv2_start [s2n_lib_prims; s2n_lib_small; s2n_lib_ks; LET_DEF;
                  LET_END_DEF] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The contracts of malloc and free for the allocator model of the leaf (the *)
(* regions of the connection, the configuration and the block of the message *)
(* carved out): the carved model, the contracts of the carved blocks and the *)
(* old forms of the contracts. The block of the message is not NULL: the     *)
(* last conjunct of S2N_CHV2_PARSED (the allocation succeeded on every path  *)
(* that reaches the callbacks).                                              *)
(* ------------------------------------------------------------------------- *)

let s2n_hvc_blk =
 `FST ((alloc:H->num->int64#H) (h:H) (val(word_sub (wc:int32) (rc:int32))))`;;
let s2n_hvc_bn = `val(word_sub (wc:int32) (rc:int32))`;;
let s2n_hvc_R2 =
 `s2n_hsee_carves [(conn:int64),4280; (config:int64),552]
                  (regions0:(int64#num)list)`;;
let s2n_hvc_H2 =
 `s2n_hsee_carves_repr (heap_repr0:H->armstate->bool)
    (live0:H->(int64#num)list) [conn,4280; config,552]`;;
let s2n_hvc_L2 =
 `s2n_hsee_carves_live (live0:H->(int64#num)list)
    [(conn:int64),4280; (config:int64),552]`;;
let s2n_hvc_R3 =
 `alloc_ib_carve (FST ((alloc:H->num->int64#H) (h:H)
                        (val(word_sub (wc:int32) (rc:int32)))))
    (val(word_sub wc rc))
    (s2n_hsee_carves [(conn:int64),4280; (config:int64),552]
                     (regions0:(int64#num)list))`;;

let S2N_HVC_M_MALLOC_STMT =
  s2n_hsl_ch_mk_lemma []
   [`0 < val(word_sub (wc:int32) (rc:int32)) /\
     ~(FST((alloc:H->num->int64#H) (h:H) (val(word_sub wc rc))) = word 0)
     ==> malloc_contract (imp "malloc") ea el ev 3072
          (alloc_ib_carve (FST (alloc h (val(word_sub wc rc))))
             (val(word_sub wc rc))
             (s2n_hsee_carves [(conn:int64),4280; (config:int64),552]
                              (regions0:(int64#num)list)))
          (alloc_ib_repr
             (s2n_hsee_carves_repr (heap_repr0:H->armstate->bool)
                (live0:H->(int64#num)list) [conn,4280; config,552])
             (s2n_hsee_carves_live live0 [conn,4280; config,552])
             (FST (alloc h (val(word_sub wc rc)))) (val(word_sub wc rc)))
          (alloc_ib_live (s2n_hsee_carves_live live0
                            [conn,4280; config,552])
             (FST (alloc h (val(word_sub wc rc)))))
          alloc /\
         free_contract (imp "free") ea el ev 3072
          (alloc_ib_carve (FST (alloc h (val(word_sub wc rc))))
             (val(word_sub wc rc))
             (s2n_hsee_carves [conn,4280; config,552] regions0))
          (alloc_ib_repr
             (s2n_hsee_carves_repr heap_repr0 live0 [conn,4280; config,552])
             (s2n_hsee_carves_live live0 [conn,4280; config,552])
             (FST (alloc h (val(word_sub wc rc)))) (val(word_sub wc rc)))
          (alloc_ib_live (s2n_hsee_carves_live live0
                            [conn,4280; config,552])
             (FST (alloc h (val(word_sub wc rc)))))
          (free:H->int64->H)`];;

let () = if frees S2N_HVC_M_MALLOC_STMT <> []
         then failwith "s2n_hvc_leaf_proof: free variables in M_MALLOC";;

let S2N_HVC_CARVE_INST =
  SPECL [`regions0:(int64#num)list`; `align:num`;
         `heap_repr0:H->armstate->bool`; `live0:H->(int64#num)list`;
         `alloc:H->num->int64#H`; `free:H->int64->H`;
         `imp "malloc":int64`; `imp "free":int64`; `ea:int64`; `el:num`;
         `ev:num`; `3072`; `conn:int64`; `config:int64`; `h:H`;
         `s:armstate`]
       S2N_HCH_CARVE;;

let s2n_hvc_cm =
  ISPECL [`imp "malloc":int64`; `ea:int64`; `el:num`; `ev:num`; `3072`;
          s2n_hvc_R2; `align:num`; s2n_hvc_H2; s2n_hvc_L2;
          `alloc:H->num->int64#H`; `free:H->int64->H`; s2n_hvc_blk;
          s2n_hvc_bn] S2N_HSEE_CARVE_MALLOC_IB;;

let s2n_hvc_cf =
  ISPECL [`imp "free":int64`; `ea:int64`; `el:num`; `ev:num`; `3072`;
          s2n_hvc_R2; `align:num`; s2n_hvc_H2; s2n_hvc_L2;
          `alloc:H->num->int64#H`; `free:H->int64->H`; s2n_hvc_blk;
          s2n_hvc_bn] S2N_HSEE_CARVE_FREE_IB;;

(* the block of the message is apart from the allocator's code: it lies in a *)
(* region of the allocator (the allocation succeeded)                        *)

let s2n_hvc_nonov_blk =
  MP_TAC(ISPECL [`(FST ((alloc:H->num->int64#H) (h:H)
                         (val(word_sub (wc:int32) (rc:int32)))),
                   val(word_sub (wc:int32) (rc:int32)))`;
                 `(ea:int64,el:num)`; `regions0:(int64#num)list`]
                EX_CONTAINED_NONOVERLAPPING) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [FIRST_ASSUM(fun am ->
        if concl am = `allocator_model (regions0:(int64#num)list) align
                        (heap_repr0:H->armstate->bool)
                        (live0:H->(int64#num)list) alloc free`
        then
          MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2
                   (REWRITE_RULE[allocator_model] am)))) THEN
          DISCH_THEN(MP_TAC o SPECL
           [`h:H`; `s:armstate`; `val(word_sub (wc:int32) (rc:int32))`;
            `FST((alloc:H->num->int64#H) (h:H)
                 (val(word_sub (wc:int32) (rc:int32))))`;
            `SND((alloc:H->num->int64#H) (h:H)
                 (val(word_sub (wc:int32) (rc:int32))))`]) THEN
          REWRITE_TAC[PAIR] THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[]]
        else NO_TAC);
      FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(fun th ->
      ACCEPT_TAC(EQ_MP (ISPECL
        [`FST((alloc:H->num->int64#H) (h:H)
              (val(word_sub (wc:int32) (rc:int32)))):int64`; `ea:int64`;
         `val(word_sub (wc:int32) (rc:int32))`; `el:num`]
        NONOVERLAPPING_SYM) th))];;

let S2N_HVC_M_MALLOC = prove(S2N_HVC_M_MALLOC_STMT,
  s2n_chv2_start (S2N_CHV2_APART_DEFS @
                  [s2n_lib_prims; s2n_lib_small; s2n_lib_ks]) THEN
  STRIP_TAC THEN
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
  MP_TAC S2N_HVC_CARVE_INST THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [s2n_hvc_R2; `align:num`; s2n_hvc_H2; s2n_hvc_L2;
                 `alloc:H->num->int64#H`; `free:H->int64->H`; s2n_hvc_blk;
                 s2n_hvc_bn] ALLOC_IB_MODEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC s2n_hvc_cm THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; s2n_hvc_nonov_blk];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC s2n_hvc_cf THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST [FIRST_ASSUM ACCEPT_TAC; s2n_hvc_nonov_blk];
    ALL_TAC] THEN
  DISCH_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`imp "malloc":int64`; `ea:int64`; `el:num`; `ev:num`;
                   `3072`; s2n_hvc_R3; `align:num`;
                   list_mk_icomb "alloc_ib_repr"
                     [s2n_hvc_H2; s2n_hvc_L2; s2n_hvc_blk; s2n_hvc_bn];
                   list_mk_icomb "alloc_ib_live" [s2n_hvc_L2; s2n_hvc_blk];
                   `alloc:H->num->int64#H`; `free:H->int64->H`]
                  ALLOC_IB_MALLOC_OLD) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC;
    MP_TAC(ISPECL [`imp "free":int64`; `ea:int64`; `el:num`; `ev:num`;
                   `3072`; s2n_hvc_R3; `align:num`;
                   list_mk_icomb "alloc_ib_repr"
                     [s2n_hvc_H2; s2n_hvc_L2; s2n_hvc_blk; s2n_hvc_bn];
                   list_mk_icomb "alloc_ib_live" [s2n_hvc_L2; s2n_hvc_blk];
                   `alloc:H->num->int64#H`; `free:H->int64->H`]
                  ALLOC_IB_FREE_OLD) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The GOT slots and the data that the callback and its callees read.        *)
(* ------------------------------------------------------------------------- *)

let s2n_hvc_got_slots =
  map layout
   ["got_tls_get_addr"; "got_memmove"; "got_memset"; "got_malloc";
    "got_free"; "got_EVP_PKEY_new"; "got_EVP_PKEY_set_type";
    "got_EVP_PKEY_set1_tls_encodedpoint"; "got_EVP_PKEY_CTX_new_id";
    "got_EVP_PKEY_paramgen_init";
    "got_EVP_PKEY_CTX_set_ec_paramgen_curve_nid"; "got_EVP_PKEY_paramgen";
    "got_EVP_PKEY_CTX_free"; "got_EVP_PKEY_free";
    "got_s2n_ecc_curve_x25519"; "got_s2n_ecc_curve_none"];;

let S2N_HVC_M_GOTS_STMT =
  s2n_hsl_ch_mk_lemma []
   [`s2n_ks_recv_gots_gcc13_O2 pc (imp "__tls_get_addr":int64)
       (imp "memmove":int64) (imp "memset":int64) (imp "malloc":int64)
       (imp "free":int64) (imp "EVP_PKEY_new":int64)
       (imp "EVP_PKEY_set_type":int64)
       (imp "EVP_PKEY_set1_tls_encodedpoint":int64)
       (imp "EVP_PKEY_CTX_new_id":int64) (imp "EVP_PKEY_paramgen_init":int64)
       (imp "EVP_PKEY_CTX_set_ec_paramgen_curve_nid":int64)
       (imp "EVP_PKEY_paramgen":int64) (imp "EVP_PKEY_CTX_free":int64)
       (imp "EVP_PKEY_free":int64) (s:armstate)`];;

let () = if frees S2N_HVC_M_GOTS_STMT <> []
         then failwith "s2n_hvc_leaf_proof: free variables in M_GOTS";;

let S2N_HVC_M_GOTS = prove(S2N_HVC_M_GOTS_STMT,
  s2n_chv2_start [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                  s2n_lib_init; LET_DEF; LET_END_DEF] THEN
  ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
    ~select:(elf_slots_at s2n_hvc_got_slots) THEN
  RULE_ASSUM_TAC s2n_chv2_slot_norm THEN
  REWRITE_TAC[s2n_ks_recv_gots_gcc13_O2] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* ------------------------------------------------------------------------- *)
(* The curves of the preferences: the curves are static ones of the image    *)
(* (membership), whose NIDs, group codes and sizes of the points are in the  *)
(* static table, and the verdict of the model for the group is the verdict   *)
(* of the library for the curve.                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_HVC_CURVE_FACTS = prove
 (`!pc (s:armstate) (cu:int64).
    EX (\t. cu = word(pc + FST (t:num#num#num))) s2n_static_curves_gcc13_O2 /\
    ALL (\(a,iana,nid).
          read (memory :> bytes16(word(pc + a +
                  s2n_ecc_named_curve__iana_id))) s = word iana /\
          read (memory :> bytes32(word(pc + a + 4))) s = word nid)
        s2n_static_curves_gcc13_O2 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_x25519 + 16))) s =
    word 32 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp256r1 + 16))) s =
    word 65 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp384r1 + 16))) s =
    word 97 /\
    read (memory :> bytes8(word(pc + data_s2n_ecc_curve_secp521r1 + 16))) s =
    word 133
    ==> (val(read (memory :> bytes32 (word_add cu (word 4))) s) = 948 \/
         val(read (memory :> bytes32 (word_add cu (word 4))) s) = 415 \/
         val(read (memory :> bytes32 (word_add cu (word 4))) s) = 715 \/
         val(read (memory :> bytes32 (word_add cu (word 4))) s) = 716) /\
        tls_nid_share_size
         (val(read (memory :> bytes32 (word_add cu (word 4))) s)) =
        val(read (memory :> bytes8 (word_add cu (word 16))) s) /\
        tls_group_nid (read (memory :> bytes16 cu) s) =
        val(read (memory :> bytes32 (word_add cu (word 4))) s)`,
  let nconv = REWRITE_CONV[GSYM WORD_ADD; GSYM ADD_ASSOC] THENC
              DEPTH_CONV NUM_ADD_CONV in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_static_curves_gcc13_O2; EX; ALL] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[FST] THEN
  STRIP_TAC THENL (replicate
   (FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhs(concl th) = `cu:int64`
      then SUBST_ALL_TAC th else NO_TAC) THEN
    RULE_ASSUM_TAC(CONV_RULE nconv) THEN
    CONV_TAC nconv THEN
    ASM_REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_16; DIMINDEX_32;
                    tls_nid_share_size; tls_group_nid] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN
    REWRITE_TAC[]) 4));;

(* every curve of the preferences is one of the static curves *)

let S2N_HVC_M_CEX_STMT =
  s2n_hsl_ch_mk_lemma []
   [`~(eccp:int64 = word 0)
     ==> !j. j < val(ecnt:byte)
             ==> EX (\t. (ecv:num->int64) j = word(pc + FST (t:num#num#num)))
                    s2n_static_curves_gcc13_O2`];;

let S2N_HVC_M_CEX = prove(S2N_HVC_M_CEX_STMT,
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
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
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
      ACCEPT_TAC(REWRITE_RULE[ASSUME `EL j (s2n_pol_arr (ecurves:int64)
                  (val(ecnt:byte)) (s:armstate)) = (ecv:num->int64) j`] th)
    else NO_TAC));;

(* the group code and NID of the static curves, as read at the entry *)

let S2N_HVC_M_TABC_STMT =
  s2n_hsl_ch_mk_lemma []
   [`ALL (\(a,iana,nid).
          read (memory :> bytes16(word(pc + a +
                  s2n_ecc_named_curve__iana_id))) (s:armstate) = word iana /\
          read (memory :> bytes32(word(pc + a + 4))) s = word nid)
        s2n_static_curves_gcc13_O2`];;

let S2N_HVC_M_TABC = prove(S2N_HVC_M_TABC_STMT,
  s2n_chv2_start [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                  s2n_lib_static_tab; LET_DEF; LET_END_DEF] THEN
  FIRST_ASSUM(fun th ->
    if is_comb(concl th) && s2n_chv2_head_is "ALL" (concl th) &&
       can (find_term (fun t -> t = `s2n_static_curves_gcc13_O2`)) (concl th)
       && can (find_term (fun t -> t = `bytes16`)) (concl th)
    then ACCEPT_TAC th else NO_TAC));;

(* the facts about the curves of the preferences in terms of the ghosts      *)

let S2N_HVC_M_CURVES_STMT =
  s2n_hsl_ch_mk_lemma []
   [`~(eccp:int64 = word 0)
     ==> !j. j < val(ecnt:byte)
             ==> (val((cvnid:num->int32) j) = 948 \/ val(cvnid j) = 415 \/
                  val(cvnid j) = 715 \/ val(cvnid j) = 716) /\
                 tls_nid_share_size (val(cvnid j)) =
                 val((cvsz:num->byte) j) /\
                 tls_group_nid ((eids:num->int16) j) = val(cvnid j)`];;

let () =
  if exists (fun t -> frees t <> [])
       [S2N_HVC_M_CEX_STMT; S2N_HVC_M_TABC_STMT; S2N_HVC_M_CURVES_STMT]
  then failwith "s2n_hvc_leaf_proof: free variables in a statement";;

let S2N_HVC_M_CURVES = prove(S2N_HVC_M_CURVES_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun ante ->
    let cjs = CONJUNCTS ante in
    let cex = MP (SPEC_ALL S2N_HVC_M_CEX) ante in
    let ssz = MP (SPEC_ALL (S2N_HVC_GAP_SSZ ())) ante in
    let tab = MP (SPEC_ALL S2N_HVC_M_TABC) ante in
    let gsn = find (fun th ->
      is_forall(concl th) &&
      (let b = snd(dest_forall(concl th)) in is_imp b &&
       lhand b = `j < val(ecnt:byte)` &&
       can (find_term (fun t -> t = `cvnid:num->int32`)) b)) cjs in
    let gid = find (fun th ->
      is_imp(concl th) && lhand(concl th) = `~(eccp:int64 = word 0)` &&
      is_conj(rand(concl th)) &&
      can (find_term (fun t -> t = `ecurves:int64`)) (concl th)) cjs in
    DISCH_THEN(fun ne ->
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      (fun (asl,w) ->
        let jl = ASSUME `j < val(ecnt:byte)` in
        let ex = MP (SPEC `j:num` (MP cex ne)) jl in
        let g1 = MP (SPEC `j:num` gsn) jl in
        let g2 = MP (SPEC `j:num` (CONJUNCT2(CONJUNCT2(MP gid ne)))) jl in
        let cf = MP (SPECL [`pc:num`; `s:armstate`; `(ecv:num->int64) j`]
                       S2N_HVC_CURVE_FACTS)
                    (end_itlist CONJ (ex :: tab :: CONJUNCTS ssz)) in
        (MP_TAC cf THEN
         REWRITE_TAC[CONJUNCT1 g1; CONJUNCT2 g1; CONJUNCT2 g2]) (asl,w)))));;

(* ------------------------------------------------------------------------- *)
(* Small lemmas on the bytes of the connection and the transfer of reads     *)
(* between two states with the same data segment and second region.          *)
(* ------------------------------------------------------------------------- *)

let S2N_HVC_VW8 = prove
 (`!c k. val(word(s2n_elp_bytes_gcc13_O2 c k 1):byte) =
         s2n_elp_bytes_gcc13_O2 c k 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`c:num`; `k:num`; `1`] S2N_KT_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HVC_VW16 = prove
 (`!c k. val(word(s2n_elp_bytes_gcc13_O2 c k 2):int16) =
         s2n_elp_bytes_gcc13_O2 c k 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`c:num`; `k:num`; `2`] S2N_KT_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HVC_VW32 = prove
 (`!c k. val(word(s2n_elp_bytes_gcc13_O2 c k 4):int32) =
         s2n_elp_bytes_gcc13_O2 c k 4`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`c:num`; `k:num`; `4`] S2N_KT_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HVC_VW64 = prove
 (`!c k. val(word(s2n_elp_bytes_gcc13_O2 c k 8):int64) =
         s2n_elp_bytes_gcc13_O2 c k 8`,
  REPEAT GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`c:num`; `k:num`; `8`] S2N_KT_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_HVC_W0 = prove
 (`!c k. word(s2n_elp_bytes_gcc13_O2 c k 8):int64 = word 0
         ==> s2n_elp_bytes_gcc13_O2 c k 8 = 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[S2N_HVC_VW64; VAL_WORD_0]);;

(* the three blobs of the KEM groups of the client are zero if their 72      *)
(* bytes are                                                                 *)

let S2N_HVC_KEMB_PARTS = prove
 (`!c. s2n_elp_bytes_gcc13_O2 c 784 72 = 0
       ==> s2n_elp_bytes_gcc13_O2 c 784 24 = 0 /\
           s2n_elp_bytes_gcc13_O2 c 808 24 = 0 /\
           s2n_elp_bytes_gcc13_O2 c 832 24 = 0`,
  GEN_TAC THEN
  MP_TAC(SPECL [`c:num`; `784`; `24`; `48`] S2N_KT_BYTES_SPLIT) THEN
  MP_TAC(SPECL [`c:num`; `808`; `24`; `24`] S2N_KT_BYTES_SPLIT) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ADD_EQ_0; MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN
  ARITH_TAC);;

(* the bytes of the connection after the parse that the entry keeps *)

let S2N_HVC_CCX_BYTES = prove
 (`!c0e ccx p l.
     S2N_KT_SAME S2N_CHV2_UNION0 c0e ccx /\
     S2N_KT_DISJ (p,l) S2N_CHV2_UNION0 /\ p + l <= 4280
     ==> s2n_elp_bytes_gcc13_O2 ccx p l = s2n_elp_bytes_gcc13_O2 c0e p l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_BYTES_FROM_SAME THEN
  EXISTS_TAC `S2N_CHV2_UNION0` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* a slot of the data segment in two states that have the same segment *)

let S2N_HVC_XFER64 = prove
 (`!pc xa xl xv dv (s:armstate) (s':armstate) k v.
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s /\
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s' /\ xl < 2 EXP 64 /\
     1016080 <= k /\ k + 8 <= 1221912 /\
     read (memory :> bytes64 (word(pc + k))) s = v
     ==> read (memory :> bytes64 (word(pc + k))) s' = v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`;
                `s:armstate`; `s':armstate`; `k:num`; `8`]
                S2N_CHV2_DATA_READ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_CHV2_BYTES64_FROM) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HVC_XFER8 = prove
 (`!pc xa xl xv dv (s:armstate) (s':armstate) k v.
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s /\
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s' /\ xl < 2 EXP 64 /\
     1016080 <= k /\ k + 1 <= 1221912 /\
     read (memory :> bytes8 (word(pc + k))) s = v
     ==> read (memory :> bytes8 (word(pc + k))) s' = v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`pc:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`;
                `s:armstate`; `s':armstate`; `k:num`; `1`]
                S2N_CHV2_DATA_READ) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_CHV2_BYTES8_FROM) THEN
  ASM_REWRITE_TAC[]);;

let S2N_HVC_GOTS_XFER = prove
 (`!pc xa xl xv dv (s:armstate) (s':armstate) tga mmf msf fm ff pnf stf s1f
    cnf pif scf pgf cff pff.
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s /\
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s' /\ xl < 2 EXP 64 /\
     s2n_ks_recv_gots_gcc13_O2 pc tga mmf msf fm ff pnf stf s1f cnf pif scf
       pgf cff pff s
     ==> s2n_ks_recv_gots_gcc13_O2 pc tga mmf msf fm ff pnf stf s1f cnf pif
           scf pgf cff pff s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `s2n_ks_recv_gots_gcc13_O2 pc tga mmf msf fm ff pnf stf s1f cnf
     pif scf pgf cff pff s` THEN
  REWRITE_TAC[s2n_ks_recv_gots_gcc13_O2] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC S2N_HVC_XFER64; MATCH_MP_TAC S2N_HVC_XFER8] THEN
  EXISTS_TAC `xa:int64` THEN EXISTS_TAC `xl:num` THEN EXISTS_TAC `xv:num` THEN
  EXISTS_TAC `dv:num` THEN EXISTS_TAC `s:armstate` THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV]);;

let S2N_HVC_ENV_EQ = prove
 (`s2n_cksg_env_gcc13_O2 = s2n_cdx_env_gcc13_O2`,
  REWRITE_TAC[FUN_EQ_THM; s2n_cksg_env_gcc13_O2; s2n_cdx_env_gcc13_O2]);;

let S2N_HVC_VAL_BYTES32 = prove
 (`!(a:int64) (s:armstate).
     val(read (memory :> bytes32 a) s) = read (memory :> bytes(a,4)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
              DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[]);;

let S2N_HVC_BYTES32_FROM = prove
 (`!(a:int64) (s:armstate) (s':armstate).
     read (memory :> bytes(a,4)) s' = read (memory :> bytes(a,4)) s
     ==> read (memory :> bytes32 a) s' = read (memory :> bytes32 a) s`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM VAL_EQ] THEN
  ASM_REWRITE_TAC[S2N_HVC_VAL_BYTES32]);;

(* the reads of a region of the environment in two states (the 32-bit case; *)
(* S2N_CHV2_SREAD has the others)                                            *)

let S2N_HVC_SREAD32 = prove
 (`!pc xa xl xv dv (s:armstate) (s':armstate) (a:int64) n (b:int64).
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s /\
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s' /\
     s2n_cdx_env_gcc13_O2 pc xa xl (a,n) /\ xl < 2 EXP 64 /\
     contained (b,4) (a,n)
     ==> read (memory :> bytes32 b) s' = read (memory :> bytes32 b) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC S2N_HVC_BYTES32_FROM THEN
  MATCH_MP_TAC S2N_CHV2_ENV_READ THEN
  MAP_EVERY EXISTS_TAC [`pc:num`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`;
                        `a:int64`; `n:num`] THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* 3. THE STAGES of the leaf: the prelude and the stage 5 of the leaves of   *)
(* s2n_chv2_cbl_rs2_proof.ml (the reachable states of RS2), then the stages  *)
(* 6 and 6B, the length of the message, the allocator model and the split    *)
(* into the 20 types of s2n_chv2_cbl_proof.ml.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HVC_STAGE4 : tactic =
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

let S2N_HVC_PRELUDE =
  S2N_CHV2_STAGE1 THEN S2N_CHV2_STAGE2 THEN S2N_CHV2_STAGE3 THEN
  S2N_HVC_STAGE4;;

let S2N_HVC_STAGE5 : tactic = fun (asl,w) ->
  let parsed = s2n_chv2_find_asm asl (s2n_chv2_head_is "S2N_CHV2_PARSED") in
  let pargs = snd(strip_comb(concl parsed)) in
  let c0e = el 0 pargs and c0 = el 1 pargs in
  let cci_eq = s2n_chv2_find_asm asl (fun c ->
    is_eq c && lhs c = `cci:num`) in
  let ccx_eq = s2n_chv2_find_asm asl (fun c ->
    is_eq c && lhs c = `ccx:num`) in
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

let S2N_HVC_STAGES_TAC (cases:tactic list) : tactic =
  S2N_HVC_PRELUDE THEN S2N_HVC_STAGE5 THEN S2N_CHV2_STAGE6 THEN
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
(* 4. THE CASE of the type 2: the instance lemma S2N_HVC_INST at the         *)
(* context. The values of the variables of the lemma that its conclusion     *)
(* does not mention (the policy and its curves, the bytes of the connection  *)
(* at the call, the contracts of the imports) are given by name.             *)
(* ------------------------------------------------------------------------- *)

let s2n_hvc_extras =
  S2N_CHV2_EXTRA @
  ["nk",`0`; "nc",`val(ecnt:byte)`; "cp",`ecv:num->int64`;
   "cid",`eids:num->int16`; "csz",`cvsz:num->byte`;
   "cnid",`cvnid:num->int32`; "cslot",`S2N_KT_SLOTS cx`;
   "actual",`word(s2n_elp_bytes_gcc13_O2 cx 163 1):byte`;
   "mode",`word(s2n_elp_bytes_gcc13_O2 cx 92 4):int32`;
   "cv",`word(s2n_elp_bytes_gcc13_O2 cx 161 1):byte`;
   "sv",`word(s2n_elp_bytes_gcc13_O2 cx 162 1):byte`;
   "htype",`word(s2n_elp_bytes_gcc13_O2 cx 2028 4):int32`;
   "sm",`word(s2n_elp_bytes_gcc13_O2 cx 2060 4):int32`;
   "eds",`word(s2n_elp_bytes_gcc13_O2 cx 4120 4):int32`;
   "cc0",`word(s2n_elp_bytes_gcc13_O2 cx 648 8):int64`;
   "ck0",`word(s2n_elp_bytes_gcc13_O2 cx 768 8):int64`;
   "ckm0",`word(s2n_elp_bytes_gcc13_O2 cx 776 8):int64`;
   "ckc0",`word(s2n_elp_bytes_gcc13_O2 cx 856 8):int64`;
   "config",`config:int64`; "override",`override:int64`;
   "cpolicy",`cpolicy:int64`; "ep",`eccp:int64`; "kp",s2n_chv2_kpr_tm;
   "carr",`ecurves:int64`;
   "garr",`read (memory :> bytes64 (word_add
             (read (memory :> bytes64 (word_add (if override:int64 = word 0
                 then cpolicy:int64 else override) (word 16))) (s:armstate))
             (word 24))) s`;
   "kg",`\k:num. word 0:int64`; "kid",`\k:num. word 0:int16`;
   "kcv",`\k:num. word 0:int64`; "kkm",`\k:num. word 0:int64`;
   "knid",`\k:num. word 0:int32`; "kfirst",`\k:num. word 0:byte`;
   "kcs",`\k:num. word 0:byte`; "kcnid",`\k:num. word 0:int32`;
   "kpk",`\k:num. word 0:int16`;
   "kslot",`\k:num. word(s2n_elp_bytes_gcc13_O2 cx (872 + 8 * k) 8):int64`;
   "kv",`kv:num->int64->kex_obj option`;
   "pt",`pt:num->byte list->byte list`; "ptv",`ptv:num->byte list->bool`;
   "ssz",`tls_nid_share_size`;
   "V",`\g k. tls_p_ptv (P:tls_prims) (tls_group_nid g) k`;
   "fm",`imp "malloc":int64`; "ff",`imp "free":int64`;
   "pnf",`imp "EVP_PKEY_new":int64`; "stf",`imp "EVP_PKEY_set_type":int64`;
   "s1f",`imp "EVP_PKEY_set1_tls_encodedpoint":int64`;
   "cnf",`imp "EVP_PKEY_CTX_new_id":int64`;
   "pif",`imp "EVP_PKEY_paramgen_init":int64`;
   "scf",`imp "EVP_PKEY_CTX_set_ec_paramgen_curve_nid":int64`;
   "pgf",`imp "EVP_PKEY_paramgen":int64`;
   "cff",`imp "EVP_PKEY_CTX_free":int64`;
   "pff",`imp "EVP_PKEY_free":int64`];;

(* the decoder of the contracts of AWS-LC is kko; the contract of the        *)
(* callback is for the decoder of the chain, a function of it                *)

let s2n_hvc_ko_proj : tactic = fun (asl,w) ->
  let th = INST_TYPE [`:M`,`:A`] S2N_HVC_GC_KO_PROJ in
  (MATCH_MP_TAC th THEN EXISTS_TAC `kko:num->M`) (asl,w);;

(* the facts about the call state: the policy and the allocator, the bytes  *)
(* of the connection at the call (those of the entry, and the KEM blobs and  *)
(* the second word of the curve that the loop of the callbacks has not       *)
(* written)                                                                  *)

let S2N_HVC_PREP : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let mp lem = s2n_chv2_mp_hh (SPEC_ALL lem) hh in
  let ovr = mp S2N_CHV2_M_OVR in
  let invc = s2n_chv2_find_asm asl (fun c ->
    is_conj c && s2n_chv2_head_is "S2N_KW_INV2" (lhand c)) in
  let invth = REWRITE_RULE[S2N_KW_INV2; S2N_KW_INV02] (CONJUNCT1 invc) in
  let cj = CONJUNCTS (CONJUNCT1 invth) in
  let kemz = find (fun th -> s2n_chv2_head_is "S2N_KT_KEMZ" (concl th)) cj in
  let entry = s2n_chv2_find_asm asl (s2n_chv2_head_is "S2N_KW_ENTRY") in
  let ent = CONJUNCTS(REWRITE_RULE[S2N_KW_ENTRY] entry) in
  let nc4 = el 0 ent in
  let w656 = find (fun th ->
    concl th = `word(s2n_elp_bytes_gcc13_O2 ccx 656 8):int64 = word 0`) ent in
  let z656 = MATCH_MP S2N_HVC_W0 w656 in
  let c648 = find (fun th ->
    try rand(concl th) =
      `s2n_elp_bytes_gcc13_O2 cx 648 16 = s2n_elp_bytes_gcc13_O2 ccx 648 16`
    with Failure _ -> false) cj in
  let c648' =
    if is_imp(concl c648)
    then MP c648 (EQT_ELIM(NUM_REDUCE_CONV(lhand(concl c648)))) else c648 in
  let sp = MATCH_MP S2N_KT_648_SPLIT c648' in
  let f656 = TRANS (CONJUNCT2 sp) z656 in
  let gapk = mp (S2N_HVC_GAP_KEMB ()) in
  let same0 = s2n_chv2_find_asm asl (fun c ->
    c = `S2N_KT_SAME S2N_CHV2_UNION0 c0e ccx`) in
  let ccxb p l =
    let pt = mk_small_numeral p and lt = mk_small_numeral l in
    let dj = prove(mk_comb(mk_comb(`S2N_KT_DISJ`,mk_pair(pt,lt)),
                           `S2N_CHV2_UNION0`),
                   REWRITE_TAC[S2N_CHV2_UNION0; APPEND; S2N_KT_DISJ] THEN
                   CONV_TAC NUM_REDUCE_CONV) in
    let le = EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<="
               (mk_binary "+" (pt,lt),`4280`))) in
    MP (SPECL [`c0e:num`; `ccx:num`; pt; lt] S2N_HVC_CCX_BYTES)
       (end_itlist CONJ [same0; dj; le]) in
  let e784 = TRANS (ccxb 784 72) (CONJUNCT1 gapk) in
  let e864 = TRANS (ccxb 864 8) (CONJUNCT2 gapk) in
  let hyp = s2n_chv2_find_asm asl (s2n_chv2_head_is "S2N_KW_HYP") in
  let reach = s2n_chv2_find_asm asl (fun c ->
    s2n_chv2_head_is "s2n_elg_reach_gcc13_O2" c &&
    can (find_term (fun t -> is_const t && fst(dest_const t) = "S2N_KT_RS2"))
        c) in
  let kemb = MATCH_MP S2N_KW_KEMB2
    (end_itlist CONJ [hyp; EQT_ELIM(NUM_REDUCE_CONV `2 <= 2`); e784; e864;
                      reach]) in
  (S2N_CHV2_CXB 16 8 THEN
   MAP_EVERY ASSUME_TAC
     [ovr; kemz; nc4; f656; CONJUNCT1 kemb; CONJUNCT2 kemb]) (asl,w);;

(* the tie of the decoders *)

let S2N_HVC_TIE_KO : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let ties = s2n_chv2_mp_hh (SPEC_ALL S2N_HVC_M_TIES) hh in
  ACCEPT_TAC (CONJUNCT2(MATCH_MP S2N_HSL_CH_KO_TIES ties)) (asl,w);;

let S2N_HVC_TIE_MDR : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let ties = s2n_chv2_mp_hh (SPEC_ALL S2N_HVC_M_TIES) hh in
  let kc = el 2 (CONJUNCTS(REWRITE_RULE[s2n_lib_ties] ties)) in
  (MP_TAC kc THEN MESON_TAC[]) (asl,w);;

let S2N_HVC_KEMZ : tactic = fun (asl,w) ->
  let invc = s2n_chv2_find_asm asl (fun c ->
    is_conj c && s2n_chv2_head_is "S2N_KW_INV2" (lhand c)) in
  let invth = REWRITE_RULE[S2N_KW_INV2; S2N_KW_INV02] (CONJUNCT1 invc) in
  let kemz = find (fun th -> s2n_chv2_head_is "S2N_KT_KEMZ" (concl th))
                  (CONJUNCTS (CONJUNCT1 invth)) in
  ACCEPT_TAC kemz (asl,w);;

(* the k-th contract of AWS-LC (generic) *)

let S2N_HVC_KS (k:int) : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let ks = s2n_chv2_mp_hh (SPEC_ALL S2N_HVC_M_KS) hh in
  ACCEPT_TAC (el k (CONJUNCTS ks)) (asl,w);;

(* the k-th contract of AWS-LC with the verdict *)

let S2N_HVC_VC (k:int) : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let vc = s2n_chv2_mp_hh (SPEC_ALL (S2N_HVC_GAP_VC ())) hh in
  ACCEPT_TAC (el k (CONJUNCTS(REWRITE_RULE[s2n_lib_vc] vc))) (asl,w);;

(* the contracts of the allocator of the model with the message carved out *)

let S2N_HVC_MALLOC (k:int) : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let th = s2n_chv2_mp_hh (SPEC_ALL S2N_HVC_M_MALLOC) hh in
  let npos = s2n_chv2_find_asm asl (fun c ->
    c = `0 < val(word_sub (wc:int32) (rc:int32))`) in
  let parsed = s2n_chv2_find_asm asl (s2n_chv2_head_is "S2N_CHV2_PARSED") in
  let want =
   `~(FST((alloc:H->num->int64#H) (h:H) (val(word_sub (wc:int32) (rc:int32))))
      = word 0)` in
  let md = find (fun th -> concl th = want)
                (CONJUNCTS(REWRITE_RULE[S2N_CHV2_PARSED] parsed)) in
  ACCEPT_TAC (el k (CONJUNCTS (MP th (CONJ npos md)))) (asl,w);;

(* a word made of bytes has the value of the bytes *)

let S2N_HVC_VWTAC : tactic =
  REWRITE_TAC[S2N_HVC_VW8; S2N_HVC_VW16; S2N_HVC_VW32; S2N_HVC_VW64];;

(* the bytes of the configuration and of the policy at the call *)

let S2N_HVC_CONFIG : tactic = fun (asl,w) ->
  let a23 = s2n_chv2_find_asm asl (fun c ->
    c = `s2n_elp_bytes_gcc13_O2 cx 8 8 = s2n_elp_bytes_gcc13_O2 c0e 8 8`) in
  let a18 = s2n_chv2_find_asm asl (fun c ->
    c = `word(s2n_elp_bytes_gcc13_O2 c0e 8 8):int64 = config`) in
  (REWRITE_TAC[a23] THEN SUBST1_TAC (SYM a18) THEN
   REWRITE_TAC[S2N_HVC_VW64]) (asl,w);;

let S2N_HVC_OVERRIDE : tactic = fun (asl,w) ->
  let cxb = s2n_chv2_find_asm asl (fun c ->
    c = `s2n_elp_bytes_gcc13_O2 cx 16 8 = s2n_elp_bytes_gcc13_O2 c0e 16 8`) in
  let ovr = s2n_chv2_find_asm asl (fun c ->
    c = `word(s2n_elp_bytes_gcc13_O2 c0e 16 8):int64 = override`) in
  (REWRITE_TAC[cxb] THEN SUBST1_TAC (SYM ovr) THEN
   REWRITE_TAC[S2N_HVC_VW64]) (asl,w);;

let S2N_HVC_BYTES_FACT (c:term) : tactic =
  FIRST_ASSUM(fun th -> if concl th = c then ACCEPT_TAC th else NO_TAC);;

let S2N_HVC_KEMBLOB (p:int) : tactic = fun (asl,w) ->
  let f784 = s2n_chv2_find_asm asl (fun c ->
    c = `s2n_elp_bytes_gcc13_O2 cx 784 72 = 0`) in
  let parts = CONJUNCTS(MATCH_MP S2N_HVC_KEMB_PARTS f784) in
  let k = if p = 784 then 0 else if p = 808 then 1 else 2 in
  ACCEPT_TAC (el k parts) (asl,w);;

let S2N_HVC_SLOTS : tactic =
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_KT_SLOTS] THEN S2N_HVC_VWTAC;;

let S2N_HVC_KSLOTS : tactic =
  GEN_TAC THEN DISCH_TAC THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN S2N_HVC_VWTAC;;

(* the tactics of the 53 first conjuncts of the antecedent of the instance   *)
(* lemma (the 54th and the 55th are the environment and the state)           *)

let s2n_hvc_case_tacs1 : tactic list =
 [S2N_CHV2_LINK_TAC;
  REFL_TAC;
  FIRST_ASSUM ACCEPT_TAC;
  REFL_TAC; REFL_TAC; REFL_TAC; REFL_TAC; REFL_TAC; REFL_TAC; REFL_TAC;
  REFL_TAC;
  S2N_CHV2_LINK_TAC;
  S2N_HVC_TIE_MDR;
  S2N_HVC_KEMZ;
  S2N_CHV2_MODEL_ACCEPT] @
  map S2N_HVC_KS (0--7) @
  map S2N_HVC_VC (0--6) @
 [S2N_HVC_KS 8;
  S2N_HVC_MALLOC 0;
  S2N_HVC_MALLOC 1;
  S2N_HVC_CONFIG;
  S2N_HVC_OVERRIDE] @
  map (fun k -> S2N_HVC_VWTAC) (0--7) @
 [S2N_HVC_BYTES_FACT `s2n_elp_bytes_gcc13_O2 cx 656 8 = 0`;
  S2N_HVC_VWTAC; S2N_HVC_VWTAC;
  S2N_HVC_KEMBLOB 784; S2N_HVC_KEMBLOB 808; S2N_HVC_KEMBLOB 832;
  S2N_HVC_VWTAC;
  S2N_HVC_BYTES_FACT `s2n_elp_bytes_gcc13_O2 cx 864 8 = 0`;
  S2N_HVC_SLOTS; S2N_HVC_KSLOTS];;

(* the conjunct of the antecedent of the instance for the configuration:    *)
(* it lies in the second region                                              *)

let S2N_HVC_ENV_TAC : tactic =
  REWRITE_TAC[s2n_cdx_env_gcc13_O2] THEN DISJ2_TAC THEN DISJ2_TAC THEN
  FIRST [MATCH_MP_TAC S2N_CHV2_CONTAINED_SELF THEN
         CONV_TAC NUM_REDUCE_CONV THEN NO_TAC;
         MATCH_MP_TAC S2N_CHV2_CONTAINED_OFF THEN
         CONV_TAC NUM_REDUCE_CONV THEN NO_TAC];;

(* the environment of the structures that the callback reads: the regions of *)
(* the configuration, the policy, its curves and its KEM preferences, with   *)
(* the facts about the curves                                                *)

let S2N_HVC_ENV : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let mp lem = s2n_chv2_mp_hh (SPEC_ALL lem) hh in
  let pol72 = mp S2N_CHV2_M_POL72 in
  let gapkp = mp (S2N_CHV2_GAP_KP ()) in
  let sgenv = mp S2N_CHV2_M_SGENV in
  let curves = mp S2N_HVC_M_CURVES in
  let pm = mp S2N_HVC_M_P in
  let nc4 = s2n_chv2_find_asm asl (fun c -> c = `val(ecnt:byte) <= 4`) in
  (REWRITE_TAC[S2N_HVC_ENV_EQ] THEN DISCH_TAC THEN CONJ_TAC THENL
    [S2N_HVC_ENV_TAC;
     DISCH_TAC THEN REPEAT CONJ_TAC THENL
      [ACCEPT_TAC (CONJUNCT1 gapkp);
       ACCEPT_TAC pol72;
       ACCEPT_TAC (CONJUNCT2 gapkp);
       ARITH_TAC;
       X_GEN_TAC `k:num` THEN DISCH_TAC THEN UNDISCH_TAC `k < 0` THEN
       ARITH_TAC;
       DISCH_TAC THEN
       (fun (asl',w') ->
         let ne = ASSUME `~(eccp:int64 = word 0)` in
         let sg = MP sgenv ne in
         let jfa = CONJUNCT2 sg in
         let cva = MP curves ne in
         (REPEAT CONJ_TAC THENL
           [ACCEPT_TAC (CONJUNCT1 sg);
            ACCEPT_TAC nc4;
            X_GEN_TAC `j:num` THEN DISCH_TAC THEN
            (fun (asl'',w'') ->
              let jl = ASSUME `j < val(ecnt:byte)` in
              let jf = MP (SPEC `j:num` jfa) jl in
              (CONJ_TAC THENL
                [ACCEPT_TAC (CONJUNCT1(CONJUNCT2 jf));
                 CONJ_TAC THENL
                  [ACCEPT_TAC (CONJUNCT1 jf);
                   MATCH_MP_TAC S2N_CHV2_ENV_DATA THEN
                   ACCEPT_TAC (CONJUNCT2(CONJUNCT2 jf))]]) (asl'',w''));
            X_GEN_TAC `j:num` THEN DISCH_TAC THEN
            (fun (asl'',w'') ->
              let jl = ASSUME `j < val(ecnt:byte)` in
              let cj = MP (SPEC `j:num` cva) jl in
              (CONJ_TAC THENL
                [ACCEPT_TAC (CONJUNCT1 cj);
                 ACCEPT_TAC (CONJUNCT1(CONJUNCT2 cj))]) (asl'',w''));
            X_GEN_TAC `j:num` THEN X_GEN_TAC `k:byte list` THEN STRIP_TAC THEN
            (fun (asl'',w'') ->
              let jl = ASSUME `j < val(ecnt:byte)` in
              let cj = MP (SPEC `j:num` cva) jl in
              let c2 = CONJUNCT1(CONJUNCT2 cj)
              and c3 = CONJUNCT2(CONJUNCT2 cj) in
              (CONV_TAC(DEPTH_CONV BETA_CONV) THEN
               REWRITE_TAC[pm; s2n_prims_of; tls_p_ptv] THEN
               CONV_TAC(DEPTH_CONV BETA_CONV) THEN
               ASM_REWRITE_TAC[c2; c3]) (asl'',w''));
            X_GEN_TAC `j:num` THEN X_GEN_TAC `j':num` THEN STRIP_TAC THEN
            UNDISCH_TAC `j' < 0` THEN ARITH_TAC]) (asl',w'))]]) (asl,w);;

(* the states in which the callback runs: the image, the data segment and    *)
(* the second region are as in the state of the entry, and so are the        *)
(* structures that it reads                                                  *)

let S2N_HVC_STATE : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let ghs = CONJUNCTS hh in
  let mp lem = s2n_chv2_mp_hh (SPEC_ALL lem) hh in
  let st0 = mp S2N_CHV2_M_STATE0 in
  let gots = mp S2N_HVC_M_GOTS in
  let cpol = mp S2N_CHV2_M_CPOL in
  let pol72 = mp S2N_CHV2_M_POL72 in
  let gapkp = mp (S2N_CHV2_GAP_KP ()) in
  let sgenv = mp S2N_CHV2_M_SGENV in
  let kpcnt = mp S2N_CHV2_M_KPCNT in
  let gh46 = find (fun th ->
    concl th = `read (memory :> bytes64
                (word_add (if override = word 0 then cpolicy else override)
                          (word 40))) s = eccp`) ghs in
  let gh45 = find (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(eccp:int64 = word 0)` &&
    is_conj(rand(concl th)) &&
    can (find_term (fun t -> t = `ecurves:int64`)) (concl th)) ghs in
  let gcv = find (fun th ->
    is_forall(concl th) &&
    (let b = snd(dest_forall(concl th)) in is_imp b &&
     lhand b = `j < val(ecnt:byte)` &&
     can (find_term (fun t -> t = `cvnid:num->int32`)) b)) ghs in
  let kpr = s2n_chv2_kpr_tm in
  (X_GEN_TAC `s':armstate` THEN STRIP_TAC THEN
   SUBGOAL_THEN `s2n_cdx_state_gcc13_O2 pc (config:int64) 552 xv dv
                  (s':armstate)` ASSUME_TAC THENL
    [REWRITE_TAC[s2n_cdx_state_gcc13_O2] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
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
     let sread32 a n b cont env =
       MP (SPECL [`pc:num`; `config:int64`; `552`; `xv:num`; `dv:num`;
                  `s:armstate`; `s':armstate`; a; n; b] S2N_HVC_SREAD32)
          (end_itlist CONJ [st0; st'; env;
             EQT_ELIM(NUM_REDUCE_CONV `552 < 2 EXP 64`); cont]) in
     let off a k m n =
       MP (SPECL [a; mk_small_numeral k; mk_small_numeral m;
                  mk_small_numeral n] S2N_CHV2_CONTAINED_OFF)
          (EQT_ELIM(NUM_REDUCE_CONV(mk_conj(mk_binary "<=" (mk_binary "+"
             (mk_small_numeral k,mk_small_numeral m),mk_small_numeral n),
             mk_binary "<" (mk_small_numeral n,`2 EXP 64`))))) in
     let policy = `(if override:int64 = word 0 then cpolicy:int64 else
       override)` in
     let c64 = MP (SPECL [`pc:num`; `config:int64`; `xv:num`; `dv:num`;
                          `s':armstate`; `96`] S2N_CHV2_STATE_CFG64)
                  (CONJ st' (EQT_ELIM(NUM_REDUCE_CONV `96 + 8 <= 552`))) in
     let wa a k = mk_comb(mk_comb(`word_add:int64->int64->int64`,a),
                          mk_comb(`word:num->int64`,mk_small_numeral k)) in
     (REPEAT CONJ_TAC THENL
       [ACCEPT_TAC (MATCH_MP S2N_HVC_GOTS_XFER
          (end_itlist CONJ [st0; st'; EQT_ELIM(NUM_REDUCE_CONV
             `552 < 2 EXP 64`); gots]));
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
               let gcvj = MP (SPEC `j:num` gcv) jl in
               let ja = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                          `ecurves:int64`),`word(8 * j):int64`) in
               let ecvj = `ecv (j:num):int64` in
               let envarr = CONJUNCT1 jf in
               let envcv = SPECL [`config:int64`; `552`]
                             (MATCH_MP S2N_CHV2_ENV_DATA
                               (CONJUNCT2(CONJUNCT2 jf))) in
               (REPEAT CONJ_TAC THENL
                 [ACCEPT_TAC (TRANS (sread ja `8` ja 2
                    (MP (SPECL [ja; `8`; `8`] S2N_CHV2_CONTAINED_SELF)
                        (EQT_ELIM(NUM_REDUCE_CONV `8 <= 8 /\ 8 < 2 EXP 64`)))
                    envarr) (CONJUNCT1 g45cj));
                  ACCEPT_TAC (TRANS (sread ecvj `32` ecvj 1
                    (MP (SPECL [ecvj; `2`; `32`] S2N_CHV2_CONTAINED_SELF)
                        (EQT_ELIM(NUM_REDUCE_CONV
                          `2 <= 32 /\ 32 < 2 EXP 64`)))
                    envcv) (CONJUNCT2 g45cj));
                  ACCEPT_TAC (TRANS (sread32 ecvj `32` (wa ecvj 4)
                    (off ecvj 4 4 32) envcv) (CONJUNCT2 gcvj));
                  ACCEPT_TAC (TRANS (sread ecvj `32` (wa ecvj 16) 0
                    (off ecvj 16 1 32) envcv) (CONJUNCT1 gcvj))])
                (asl3,w3))]) (asl2,w2));
        DISCH_TAC THEN REPEAT CONJ_TAC THENL
         [ACCEPT_TAC (TRANS (sread kpr `32` (wa kpr 16) 0
                                (off kpr 16 1 32) (CONJUNCT2 gapkp))
                            (MP kpcnt (CONJUNCT1 gapkp)));
          ACCEPT_TAC (sread kpr `32` (wa kpr 24) 2 (off kpr 24 8 32)
                        (CONJUNCT2 gapkp));
          X_GEN_TAC `k:num` THEN DISCH_TAC THEN
          UNDISCH_TAC `k < 0` THEN ARITH_TAC]]) (asl',w')) (asl,w);;

(* ------------------------------------------------------------------------- *)
(* The case of the type 2 and the leaf.                                      *)
(* ------------------------------------------------------------------------- *)

(* a type other than 2 contradicts the hypothesis i = 2 *)

let S2N_HVC_NOT2 (j:int) : tactic =
  let eq = mk_eq(mk_small_numeral j,`2`) in
  FIRST_ASSUM(fun th ->
    if concl th = eq then CONTR_TAC(EQ_MP (NUM_EQ_CONV eq) th) else NO_TAC);;

let S2N_HVC_CASE : tactic =
  S2N_CHV2_REWRITE_RECVX THEN s2n_hvc_ko_proj THEN CONJ_TAC THENL
   [S2N_HVC_TIE_KO;
    S2N_HVC_PREP THEN S2N_CHV2_USE_TAC S2N_HVC_INST s2n_hvc_extras THEN
    REPEAT CONJ_TAC THENL
     (s2n_hvc_case_tacs1 @ [S2N_HVC_ENV; S2N_HVC_STATE])];;

let S2N_HVC_I2 = prove(S2N_HVC_I2_STMT,
  S2N_HVC_STAGES_TAC
    (map (fun j -> if j = 2 then S2N_HVC_CASE else S2N_HVC_NOT2 j) (0--19)));;

(* the leaf 0 at the type 2, from the statement with the type as a variable *)

let S2N_HVC_PROVED = prove(S2N_HVC_STMT,
  REPEAT GEN_TAC THEN DISCH_THEN(fun hh ->
    let i2 = MP (SPEC_ALL S2N_HVC_I2) hh in
    REPEAT GEN_TAC THEN DISCH_THEN(fun dec ->
      let i2a = MATCH_MP i2 dec in
      REPEAT GEN_TAC THEN DISCH_THEN(fun parsed ->
        let i2b = MATCH_MP i2a parsed in
        REPEAT GEN_TAC THEN DISCH_THEN(fun eqs ->
          let i2c = MATCH_MP i2b eqs in
          X_GEN_TAC `mm:num` THEN X_GEN_TAC `cx:num` THEN
          DISCH_THEN(fun c ->
            ACCEPT_TAC (MP (SPECL [`2`; `mm:num`; `cx:num`] i2c)
                           (CONJ (REFL `2`) c))))))));;
