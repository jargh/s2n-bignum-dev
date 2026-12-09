(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proofs of the lemmas of s2n_chv2_callbacks_spec.ml and the callback       *)
(* interface of the lift of the ClientHello (S2N_HSL_CH_CB of                *)
(* s2n_hsl_ch_ghosts_spec.ml).                                               *)
(*                                                                           *)
(* THE INSTANCES. The generalized contract of the receive callbacks          *)
(* (s2n_extension_recv_recv_gcontract_gcc13_O2) has two relations, R of the  *)
(* success (from the bytes c of the connection and the state m of AWS-LC to  *)
(* the final ones) and E of the failure. The lemmas of the callbacks of      *)
(* s2n_contracts_discharged_recvgen.ml and _cdx.ml say what each callback    *)
(* does exactly. The summaries S2N_KT_RS and S2N_KT_ES of                    *)
(* s2n_chv2_kt_spec.ml are weaker relations that the K/T lemma needs (the    *)
(* bytes outside the written ranges are kept and a few facts about the       *)
(* bytes written). The generalized contract is monotone in R and E           *)
(* (S2N_KT_GC_MONO), so each instance S2N_KT_INST_<j> is the lifted lemma of *)
(* the callback of the type j with the exact relations replaced by the       *)
(* summaries, and its proof is the inclusion of the exact relation in the    *)
(* summary: the summary of the type j is S2N_KT_RS .. j cx. The facts that   *)
(* the inclusion needs besides the antecedent of the lifted lemma are        *)
(* antecedents of the instance (the link of the data with the summary        *)
(* table, the connection of the first byte of the server name with the       *)
(* hello for the type 4).                                                    *)
(*                                                                           *)
(* THE IF_MISSING FUNCTIONS. The leaf-shaped instances S2N_KT_IM_LEAF_*      *)
(* have the form of the leaf 1 of the interface for the function of the type *)
(* (noop, error, early data, psk, renegotiation, quic) with the region and   *)
(* the outcome of the tables S2N_KT_WO, S2N_KT_WL, S2N_KT_MB, S2N_KT_MW and  *)
(* S2N_KT_MERR; the first four come from the narrow lemmas of                *)
(* s2n_contracts_discharged_*.ml lifted by S2N_CHV2_IM_LIFT of               *)
(* s2n_chv2_im_proof.ml, the last two from the lemmas of that file.          *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_callbacks_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_gaps_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_kt_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_recvgen.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_cdx.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_1.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_4.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_contracts_discharged_kexrecv.ml";;
needs
  "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_process_server_name_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_ticket_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_im_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The generalized contract is monotone in the relations R and E.            *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_ENS_MONO = prove
 (`!(step:A->A->bool) (P:A->bool) Q Q' C.
     (!x. Q x ==> Q' x) ==> (ensures step P Q C ==> ensures step P Q' C)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
  EXISTS_TAC `Q:A->bool` THEN ASM_REWRITE_TAC[]);;

(* monotonicity of the generalized contract in R and E *)

let S2N_KT_GC_MONO = prove
 (`!(f:int64) n pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K)
    (regions:(int64#num)list) (heap_repr:H->armstate->bool)
    (live:H->(int64#num)list) conn cc d
    (R0:num->num->num->bool) (E0:num->num->num->bool)
    (R1:num->num->num->bool) (E1:num->num->num->bool).
     s2n_extension_recv_recv_gcontract_gcc13_O2 f n pc tga mmf msf tlsb ea el
      ev xa xl xv dv ka kl ko regions heap_repr live conn cc d R0 E0 /\
     (!m c' m'. R0 m c' m' ==> R1 m c' m') /\
     (!m e m'. E0 m e m' ==> E1 m e m')
     ==> s2n_extension_recv_recv_gcontract_gcc13_O2 f n pc tga mmf msf tlsb
      ea el ev xa xl xv dv ka kl ko regions heap_repr live conn cc d R1 E1`,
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
  MATCH_MP_TAC S2N_KT_ENS_MONO THEN
  X_GEN_TAC `s:armstate` THEN BETA_TAC THEN
  ASM_MESON_TAC[]);;

(* put of the bytes that are already there *)

let S2N_KT_PUT_ID = prove
 (`!c k l. s2n_elp_put_gcc13_O2 c k l (s2n_elp_bytes_gcc13_O2 c k l) = c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_elp_put_gcc13_O2; s2n_elp_bytes_gcc13_O2] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN
  ABBREV_TAC `A = 2 EXP (8 * k)` THEN ABBREV_TAC `B = 2 EXP (8 * l)` THEN
  SUBGOAL_THEN `~(A = 0) /\ ~(B = 0)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A"; "B"] THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[MOD_MOD_REFL] THEN
  SUBGOAL_THEN `c DIV (A * B) = (c DIV A) DIV B` SUBST1_TAC THENL
   [ASM_SIMP_TAC[DIV_DIV]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:num`; `A:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c DIV A`; `B:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `q0 = c DIV A` THEN ABBREV_TAC `r1 = c MOD A` THEN
  ABBREV_TAC `r2 = q0 MOD B` THEN ABBREV_TAC `q = q0 DIV B` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `q0:num`
                          then ASSUME_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `c:num`
                          then ASSUME_TAC th else NO_TAC) THEN
  SUBGOAL_THEN `c = A * q0 + r1` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `q0 = B * q + r2` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  MAP_EVERY SPEC_TAC [(`q:num`,`q:num`); (`r2:num`,`r2:num`);
                      (`r1:num`,`r1:num`); (`q0:num`,`q0:num`);
                      (`c:num`,`c:num`)] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_RING);;

(* ------------------------------------------------------------------------- *)
(* The first word of the connection: the bytes of a put that keep the        *)
(* bits of the mask.                                                         *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_W3_SAME = prove
 (`!c (w':int32).
     word_subword w' (24,8):byte =
     word_subword (word(s2n_elp_bytes_gcc13_O2 c 0 4):int32) (24,8)
     ==> S2N_KT_SAME [(0,3)] c (s2n_elp_put_gcc13_O2 c 0 4 (val w'))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_KT_SAME; S2N_KT_IN] THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `q = 3` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`s2n_elp_put_gcc13_O2 c 0 4 (val(w':int32))`; `0`; `4`;
                  `3`; `1`] S2N_KT_BYTES_SUB) THEN
    MP_TAC(SPECL [`c:num`; `0`; `4`; `3`; `1`] S2N_KT_BYTES_SUB) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_KT_BYTES_PUT)] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`c:num`; `0`; `4`; `val(w':int32)`]
      (CONJUNCT2(CONJUNCT2 S2N_KT_BYTES_PUT))) THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o AP_TERM `val:byte->num`) THEN
    REWRITE_TAC[VAL_WORD_SUBWORD; DIMINDEX_8; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN `val(w':int32) MOD 4294967296 = val w'` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `w':int32` VAL_BOUND) THEN
      REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `s2n_elp_bytes_gcc13_O2 c 0 4 MOD 4294967296 =
                  s2n_elp_bytes_gcc13_O2 c 0 4` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN
      MP_TAC(SPECL [`c:num`; `0`; `4`] S2N_KT_BYTES_BOUND) THEN
      CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:num`; `0`; `4`; `val(w':int32)`; `q:num`; `1`]
    (CONJUNCT1(CONJUNCT2 S2N_KT_BYTES_PUT))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let S2N_KT_W3_WORD = prove
 (`!c (w':int32).
     word_and w' (word S2N_CHV2_WORD_KEEP) =
     word_and (word(s2n_elp_bytes_gcc13_O2 c 0 4):int32)
              (word S2N_CHV2_WORD_KEEP)
     ==> S2N_KT_WORD (s2n_elp_put_gcc13_O2 c 0 4 (val w')) = S2N_KT_WORD c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_KT_WORD] THEN
  MP_TAC(SPECL [`c:num`; `0`; `4`; `val(w':int32)`]
    (CONJUNCT2(CONJUNCT2 S2N_KT_BYTES_PUT))) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  SUBGOAL_THEN `val(w':int32) MOD 4294967296 = val w'` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `w':int32` VAL_BOUND) THEN
    REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[WORD_VAL] THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* the error relation of the narrow lemmas is within ES *)

let S2N_KT_ES_FROM = prove
 (`!(b:bool) (err:num) j c. (!m e m'. ~b /\ e = err /\ m' = m
                                      ==> S2N_KT_ES j c m e m')`,
  REWRITE_TAC[S2N_KT_ES] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* From the lifted lemmas to the summaries: the tools, and the extended      *)
(* master secret (18).                                                       *)
(* ------------------------------------------------------------------------- *)

let s2n_kt_rs_conv j =
  let jt = mk_small_numeral j in
  let eqs = map (fun k -> NUM_EQ_CONV (mk_eq(jt, mk_small_numeral k)))
                (0--20) in
  let lt = NUM_LT_CONV (mk_binary "<" (jt, `20`)) in
  REWRITE_CONV (lt :: eqs @ [S2N_KT_RS; S2N_KT_W]);;

let s2n_kt_rs_tm j =
  list_mk_comb(`S2N_KT_RS`,
    [`mdr:num->int64->num->(byte)list->bool`; `dd:num->byte list`; `nc:num`;
     `cp:num->int64`; `cid:num->int16`; `csz:num->byte`; `cnid:num->int32`;
     `kv:num->int64->kex_obj option`; `ptf:num->byte list->byte list`;
     mk_small_numeral j; `cx:num`; `m:num`; `c':num`; `m':num`]);;

let s2n_kt_rs_th j = s2n_kt_rs_conv j (s2n_kt_rs_tm j);;

(* from the lifted lemma th (the allocator model assumed): the goal is the   *)
(* contract with the relations R1 E1; rtac proves the inclusion of R0 and    *)
(* etac that of E0 (after BETA)                                              *)

let s2n_kt_mono_tac (th:thm) (rtac:tactic) (etac:tactic) : tactic =
  let args = snd(strip_comb(concl th)) in
  let n = length args in
  let r0 = el (n-2) args and e0 = el (n-1) args in
  MATCH_MP_TAC S2N_KT_GC_MONO THEN
  EXISTS_TAC r0 THEN EXISTS_TAC e0 THEN
  CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN rtac;
    REPEAT GEN_TAC THEN CONV_TAC(DEPTH_CONV BETA_CONV) THEN etac];;

let s2n_kt_es_tac : tactic =
  REWRITE_TAC[S2N_KT_ES] THEN MESON_TAC[];;

(* EMS: type 18 *)

let S2N_KT_INST_18 = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) regions
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) conn cx
    (d:byte list) mdr dd nc cp cid csz cnid kv ptf.
     (?align alloc free. allocator_model regions align heap_repr live alloc
                                        free)
     ==> s2n_extension_recv_recv_gcontract_gcc13_O2 (word(pc + 265936)) 65536
          pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr
          live conn cx d
          (S2N_KT_RS mdr dd nc cp cid csz cnid kv ptf 18 cx)
          (S2N_KT_ES 18 cx)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `align:num` (X_CHOOSE_THEN
    `alloc:H->num->int64#H` (X_CHOOSE_THEN `free:H->int64->H`
    ASSUME_TAC))) THEN
  W(fun (asl,w) ->
    let th = MP (SPECL [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `conn:int64`; `cx:num`;
        `d:byte list`; `xa:int64`; `xl:num`; `xv:num`; `dv:num`; `ka:int64`;
        `kl:num`; `ko:num->K`; `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`]
        S2N_RG_CLIENT_EMS_RECV) (ASSUME(concl(snd(hd(filter (fun (_,t) ->
          try fst(dest_const(fst(strip_comb(concl t)))) = "allocator_model"
          with _ -> false) asl))))) in
    s2n_kt_mono_tac th
      (REWRITE_TAC[s2n_kt_rs_th 18] THEN REPEAT STRIP_TAC THEN
       ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
        [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_KT_W3_SAME THEN
         CONV_TAC WORD_BLAST;
         MATCH_MP_TAC S2N_KT_W3_WORD THEN
         REWRITE_TAC[S2N_CHV2_WORD_KEEP] THEN CONV_TAC WORD_BLAST])
      s2n_kt_es_tac));;

(* ------------------------------------------------------------------------- *)
(* The callbacks that read nothing outside the connection: 11, 7, 8, 16.     *)
(* ------------------------------------------------------------------------- *)

let s2n_kt_rg_stmt (j:int) (f:int) =
  parse_term (Printf.sprintf
 "!pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl (ko:num->K) regions
    (heap_repr:H->armstate->bool) (live:H->(int64#num)list) conn cx
    (d:byte list) mdr dd nc cp cid csz cnid kv ptf.
     (?align alloc free. allocator_model regions align heap_repr live alloc
                                        free)
     ==> s2n_extension_recv_recv_gcontract_gcc13_O2 (word(pc + %d)) 65536
          pc tga mmf msf tlsb ea el ev xa xl xv dv ka kl ko regions heap_repr
          live conn cx d
          (S2N_KT_RS mdr dd nc cp cid csz cnid kv ptf %d cx)
          (S2N_KT_ES %d cx)" f j j);;

(* the lifted lemma is applied at the variables of the statement; the      *)
(* variables of the lemma that the statement has not (err ...) stay free   *)

let s2n_kt_rg_prove (j:int) (lifted:thm) (rtac:tactic) : thm =
  let th0 = SPEC_ALL lifted in
  let ant,con = dest_imp(concl th0) in
  let f = dest_small_numeral(rand(rand(el 0 (snd(strip_comb con))))) in
  let stmt = s2n_kt_rg_stmt j f in
  prove(stmt,
   REPEAT GEN_TAC THEN
   DISCH_THEN(X_CHOOSE_THEN `align:num` (X_CHOOSE_THEN
     `alloc:H->num->int64#H` (X_CHOOSE_THEN `free:H->int64->H`
     ASSUME_TAC))) THEN
   W(fun (asl,w) ->
     let vs = fst(strip_forall(concl lifted)) in
     let names = map (fun v -> fst(dest_var v)) vs in
     let sub = map (fun v ->
       let n = fst(dest_var v) in
       let n' = if n = "cc" then "cx" else n in
       let cands = filter (fun t -> is_var t && fst(dest_var t) = n') (frees w
         @ [`align:num`; `alloc:H->num->int64#H`; `free:H->int64->H`]) in
       (match cands with
          t::_ -> (t,v)
        | [] -> (v,v))) vs in
     let th1 = INST sub th0 in
     let model = snd(find (fun (_,t) ->
        try fst(dest_const(fst(strip_comb(concl t)))) = "allocator_model"
        with _ -> false) asl) in
     let th2 = MP th1 model in
     s2n_kt_mono_tac th2 rtac s2n_kt_es_tac));;

let s2n_kt_rtac_fw (j:int) : tactic =
  REWRITE_TAC[s2n_kt_rs_th j] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_KT_W3_SAME THEN CONV_TAC WORD_BLAST;
    MATCH_MP_TAC S2N_KT_W3_WORD THEN
    REWRITE_TAC[S2N_CHV2_WORD_KEEP] THEN CONV_TAC WORD_BLAST];;

let s2n_kt_rtac_put (j:int) : tactic =
  REWRITE_TAC[s2n_kt_rs_th j] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_KT_SAME_PUT];;


let S2N_KT_INST_11 =
  s2n_kt_rg_prove 11 S2N_RG_EC_POINT_FORMAT_RECV (s2n_kt_rtac_fw 11);;
let S2N_KT_INST_7 =
  s2n_kt_rg_prove 7 S2N_RG_CLIENT_CERT_STATUS_REQUEST_RECV
    (s2n_kt_rtac_put 7);;
let S2N_KT_INST_8 =
  s2n_kt_rg_prove 8 S2N_RG_CLIENT_SCT_LIST_RECV (s2n_kt_rtac_put 8);;
let S2N_KT_INST_16 =
  s2n_kt_rg_prove 16 S2N_RG_PSK_KEY_EXCHANGE_MODES_RECV (s2n_kt_rtac_put 16);;

(* ------------------------------------------------------------------------- *)
(* The generators of the instances of the lifted lemmas that have            *)
(* antecedents of their own.                                                 *)
(* ------------------------------------------------------------------------- *)

let s2n_kt_inst_stmt (j:int) (lifted:thm) : term =
  let vs,body = strip_forall(concl lifted) in
  let ants,con = dest_imp body in
  let f,args = strip_comb con in
  let n = length args in
  let cc = el (n-4) args in
  let rs = list_mk_comb(`S2N_KT_RS`,
    [`rs_mdr:num->int64->num->(byte)list->bool`;
     `rs_dd:num->byte list`; `rs_nc:num`; `rs_cp:num->int64`;
     `rs_cid:num->int16`; `rs_csz:num->byte`; `rs_cnid:num->int32`;
     `rs_kv:num->int64->kex_obj option`;
     `rs_ptf:num->byte list->byte list`; mk_small_numeral j; cc]) in
  let es = list_mk_comb(`S2N_KT_ES`,[mk_small_numeral j; cc]) in
  let con' = list_mk_comb(f, (fst(chop_list (n-2) args)) @ [rs; es]) in
  let body' = mk_imp(ants,con') in
  let fvs = frees body' in
  let vs' = filter (fun v -> mem v fvs) vs @
            filter (fun v -> not(mem v vs))
              (sort (fun a b -> fst(dest_var a) <= fst(dest_var b)) fvs) in
  list_mk_forall(vs',body');;

let s2n_kt_inst_prove (j:int) (lifted:thm) (rtac:tactic) : thm =
  let stmt = s2n_kt_inst_stmt j lifted in
  let _,body = strip_forall stmt in
  let ants,_ = dest_imp body in
  let th0 = SPEC_ALL lifted in
  prove(stmt,
   REPEAT GEN_TAC THEN
   DISCH_THEN(fun a ->
     MAP_EVERY ASSUME_TAC (CONJUNCTS a) THEN
     s2n_kt_mono_tac (MP th0 a) rtac s2n_kt_es_tac));;

let S2N_KT_VAL_WORD_BYTES4 = prove
 (`!c. val(word(s2n_elp_bytes_gcc13_O2 c 0 4):int32) =
       s2n_elp_bytes_gcc13_O2 c 0 4`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`c:num`; `0`; `4`] S2N_KT_BYTES_BOUND) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

(* the three shapes of the inclusion *)

let s2n_kt_rtac_id (j:int) : tactic =
  REWRITE_TAC[s2n_kt_rs_th j] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[S2N_KT_PUT_ID; S2N_KT_SAME_REFL];;

let s2n_kt_rtac_fwc (j:int) : tactic =
  REWRITE_TAC[s2n_kt_rs_th j] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_KT_W3_SAME THEN CONV_TAC WORD_BLAST;
      MATCH_MP_TAC S2N_KT_W3_WORD THEN
      REWRITE_TAC[S2N_CHV2_WORD_KEEP] THEN CONV_TAC WORD_BLAST];
    ASM_REWRITE_TAC[S2N_KT_PUT_ID; S2N_KT_SAME_REFL; S2N_KT_VAL_WORD_BYTES4]];;

let s2n_kt_rtac_reneg (j:int) : tactic =
  REWRITE_TAC[s2n_kt_rs_th j] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  ASM_REWRITE_TAC[s2n_client_renegotiation_recv_word_gcc13_O2] THEN
  COND_CASES_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC S2N_KT_W3_SAME THEN CONV_TAC WORD_BLAST;
      MATCH_MP_TAC S2N_KT_W3_WORD THEN
      REWRITE_TAC[S2N_CHV2_WORD_KEEP] THEN CONV_TAC WORD_BLAST];
    ASM_REWRITE_TAC[S2N_KT_PUT_ID; S2N_KT_SAME_REFL; S2N_KT_VAL_WORD_BYTES4]];;

(* the data of the callback is that of the table of the summary *)

let s2n_kt_inst_stmt_l (j:int) (lifted:thm) : term =
  let st = s2n_kt_inst_stmt j lifted in
  let vs,body = strip_forall st in
  let ants,con = dest_imp body in
  let args = snd(strip_comb con) in
  let n = length args in
  let d = el (n-3) args in
  let link = mk_eq(d,mk_comb(`rs_dd:num->byte list`,mk_small_numeral j)) in
  list_mk_forall(vs,mk_imp(mk_conj(link,ants),con));;

let s2n_kt_inst_prove_l (j:int) (lifted:thm) (rtac:tactic) : thm =
  let stmt = s2n_kt_inst_stmt_l j lifted in
  let th0 = SPEC_ALL lifted in
  prove(stmt,
   REPEAT GEN_TAC THEN
   DISCH_THEN(fun a ->
     MAP_EVERY ASSUME_TAC (CONJUNCTS a) THEN
     s2n_kt_mono_tac (MP th0 (CONJUNCT2 a)) rtac s2n_kt_es_tac));;

(* ------------------------------------------------------------------------- *)
(* The bytes of a put and the digits of a list of 16-bit words.              *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_PUT_BYTES_IN = prove
 (`!c k l v a m. a + m <= l
       ==> s2n_elp_bytes_gcc13_O2 (s2n_elp_put_gcc13_O2 c k l v) (k + a) m =
           (v DIV 2 EXP (8 * a)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`s2n_elp_put_gcc13_O2 c k l v`; `k:num`; `l:num`; `a:num`;
                `m:num`] S2N_KT_BYTES_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CONJUNCT2(CONJUNCT2 S2N_KT_BYTES_PUT)] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `2 EXP (8 * l) = 2 EXP (8 * a) * 2 EXP (8 * (l - a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_MOD; MOD_MOD_EXP_MIN; EXP_EQ_0; ARITH_EQ] THEN
  SUBGOAL_THEN `MIN (8 * (l - a)) (8 * m) = 8 * m` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REFL_TAC]);;

let S2N_KT_WL16_DIGIT = prove
 (`!(ss:int16 list) i. i < LENGTH ss
       ==> (num_of_wordlist ss DIV 2 EXP (16 * i)) MOD 2 EXP 16 =
           val(EL i ss)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[LENGTH; LT]; ALL_TAC] THEN
  REWRITE_TAC[LENGTH] THEN
  X_GEN_TAC `i:num` THEN
  STRUCT_CASES_TAC(SPEC `i:num` num_CASES) THENL
   [DISCH_TAC THEN
    REWRITE_TAC[MULT_CLAUSES; EXP; DIV_1; EL; HD] THEN
    MP_TAC(ISPECL [`h:int16`; `t:int16 list`] NUM_OF_WORDLIST_MOD) THEN
    REWRITE_TAC[DIMINDEX_16];
    REWRITE_TAC[LT_SUC] THEN DISCH_TAC THEN
    REWRITE_TAC[EL; TL; ARITH_RULE `16 * SUC n = 16 + 16 * n`; EXP_ADD] THEN
    REWRITE_TAC[GSYM DIV_DIV] THEN
    MP_TAC(ISPECL [`h:int16`; `t:int16 list`] NUM_OF_WORDLIST_DIV) THEN
    REWRITE_TAC[DIMINDEX_16] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[]]);;

(* the new contents of the list of signature schemes *)

let S2N_KT_SSL_FACTS = prove
 (`!lv (ss:int16 list). LENGTH ss <= 128
     ==> s2n_sig_scheme_list_bytes_gcc13_O2 lv ss DIV 2 EXP 2048 =
         LENGTH ss /\
         (!i. i < LENGTH ss
              ==> (s2n_sig_scheme_list_bytes_gcc13_O2 lv ss DIV
                   2 EXP (16 * i)) MOD 2 EXP 16 = val(EL i ss))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_sig_scheme_list_bytes_gcc13_O2] THEN
  ABBREV_TAC `L = LENGTH(ss:int16 list)` THEN
  ABBREV_TAC `Y = (lv DIV 2 EXP (16 * L)) MOD 2 EXP (8 * (256 - 2 * L))` THEN
  ABBREV_TAC `n1 = num_of_wordlist (ss:int16 list)` THEN
  SUBGOAL_THEN `n1 < 2 EXP (16 * L)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `ss:int16 list` NUM_OF_WORDLIST_BOUND_LENGTH) THEN
    REWRITE_TAC[DIMINDEX_16] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `Y < 2 EXP (8 * (256 - 2 * L))` ASSUME_TAC THENL
   [EXPAND_TAC "Y" THEN REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP 2048 = 2 EXP (16 * L) * 2 EXP (8 * (256 - 2 * L))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `n1 + 2 EXP (16 * L) * Y < 2 EXP 2048` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(ARITH_RULE
     `n < P /\ P * (y + 1) <= P * Q ==> n + P * y < P * Q`) THEN
    ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `8 * 256 = 2048`] THEN
  ABBREV_TAC `B = 2 EXP 2048` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC DIV_UNIQ THEN
    EXISTS_TAC `n1 + 2 EXP (16 * L) * Y` THEN CONJ_TAC THENL
     [ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `2 EXP (16 * L) = 2 EXP (16 * i) * 2 EXP (16 * (L - i))`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `B = 2 EXP (16 * L) * 2 EXP (8 * (256 - 2 * L))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `n1 + 2 EXP (16 * L) * Y + B * L =
    n1 + 2 EXP (16 * i) *
    (2 EXP (16 * (L - i)) * (Y + 2 EXP (8 * (256 - 2 * L)) * L))`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_RING;
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ] THEN
  SUBGOAL_THEN `2 EXP (16 * (L - i)) = 2 EXP 16 * 2 EXP (16 * (L - i - 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN
  FIRST_ASSUM(fun th -> if is_eq(concl th) && rhs(concl th) = `n1:num`
                        then SUBST1_TAC(SYM th) else NO_TAC) THEN
  MATCH_MP_TAC S2N_KT_WL16_DIGIT THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The signature algorithms (3).                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_SA_NEW = prove
 (`!c d (ss0:int16 list) r0.
     s2n_get_sig_scheme_list_gcc13_O2 d = SOME(SOME ss0,r0) /\
     ~(LENGTH d < 2)
     ==> s2n_elp_put_gcc13_O2 c 1156 257
          (s2n_cd5_sa_region_gcc13_O2 d (s2n_elp_bytes_gcc13_O2 c 1156 257)) =
         s2n_elp_put_gcc13_O2 c 1156 257
          (s2n_sig_scheme_list_bytes_gcc13_O2
            (s2n_elp_bytes_gcc13_O2 c 1156 257) ss0) /\
         LENGTH ss0 <= 128`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dec") ASSUME_TAC) THEN
  MP_TAC(SPECL [`d:byte list`; `ss0:int16 list`; `r0:byte list`]
    S2N_GET_SIG_SCHEME_LIST_GCC13_O2_STORED) THEN
  USE_THEN "dec" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_cd5_sa_region_gcc13_O2] THEN
  USE_THEN "dec" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[S2N_CD5_THE; FST; option_DISTINCT]);;

(* the bytes of the new region *)

let S2N_KT_SA_BYTES = prove
 (`!c (ss0:int16 list).
     LENGTH ss0 <= 128
     ==> s2n_elp_bytes_gcc13_O2
          (s2n_elp_put_gcc13_O2 c 1156 257
            (s2n_sig_scheme_list_bytes_gcc13_O2
              (s2n_elp_bytes_gcc13_O2 c 1156 257) ss0)) 1412 1 =
         LENGTH ss0 /\
         (!i. i < LENGTH ss0
              ==> s2n_elp_bytes_gcc13_O2
                   (s2n_elp_put_gcc13_O2 c 1156 257
                     (s2n_sig_scheme_list_bytes_gcc13_O2
                       (s2n_elp_bytes_gcc13_O2 c 1156 257) ss0))
                   (1156 + 2 * i) 2 = val(EL i ss0))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`s2n_elp_bytes_gcc13_O2 c 1156 257`; `ss0:int16 list`]
    S2N_KT_SSL_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`c:num`; `1156`; `257`;
      `s2n_sig_scheme_list_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 c 1156 257)
                                          ss0`; `256`; `1`]
      S2N_KT_PUT_BYTES_IN) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `1156 + 256 = 1412`;
                ARITH_RULE `8 * 256 = 2048`; ARITH_RULE `8 * 1 = 8`] THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `LENGTH(ss0:int16 list) MOD 256 = LENGTH ss0`
    (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:num`; `1156`; `257`;
      `s2n_sig_scheme_list_bytes_gcc13_O2 (s2n_elp_bytes_gcc13_O2 c 1156 257)
                                          ss0`; `2 * i`; `2`]
      S2N_KT_PUT_BYTES_IN) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `8 * (2 * i) = 16 * i`; ARITH_RULE `8 * 2 = 16`]]);;

let S2N_KT_SA_FACTS = prove
 (`!c d.
     ~(LENGTH d < 2) /\ ~(s2n_get_sig_scheme_list_gcc13_O2 d = NONE)
     ==> (s2n_elp_bytes_gcc13_O2 c 1412 1 <= 128
          ==> s2n_elp_bytes_gcc13_O2
               (s2n_elp_put_gcc13_O2 c 1156 257
                 (s2n_cd5_sa_region_gcc13_O2 d
                   (s2n_elp_bytes_gcc13_O2 c 1156 257))) 1412 1 <= 128) /\
         (!ss r. s2n_get_sig_scheme_list_gcc13_O2 d = SOME(SOME ss,r)
                 ==> S2N_KT_SIGS ss
                      (s2n_elp_put_gcc13_O2 c 1156 257
                        (s2n_cd5_sa_region_gcc13_O2 d
                          (s2n_elp_bytes_gcc13_O2 c 1156 257))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "nn")) THEN
  MP_TAC(ISPEC `s2n_get_sig_scheme_list_gcc13_O2 d` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th ->
      USE_THEN "nn" (fun nn -> CONTR_TAC(MP (NOT_ELIM nn) th)))
    (X_CHOOSE_THEN `x:(int16 list)option#byte list` (LABEL_TAC "dx"))) THEN
  MP_TAC(ISPEC `x:(int16 list)option#byte list` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `so:(int16 list)option` (X_CHOOSE_THEN
    `r0:byte list` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `so:(int16 list)option` (cases "option")) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `ss0:int16 list` SUBST_ALL_TAC)) THENL
   [REWRITE_TAC[s2n_cd5_sa_region_gcc13_O2] THEN
    USE_THEN "dx" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[S2N_CD5_THE; FST; option_DISTINCT; S2N_KT_PUT_ID;
                option_INJ; PAIR_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:num`; `d:byte list`; `ss0:int16 list`; `r0:byte list`]
    S2N_KT_SA_NEW) THEN
  ANTS_TAC THENL [CONJ_TAC THENL [USE_THEN "dx" ACCEPT_TAC; FIRST_ASSUM
    ACCEPT_TAC]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`c:num`; `ss0:int16 list`] S2N_KT_SA_BYTES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`ss:int16 list`; `r:byte list`] THEN
    USE_THEN "dx" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[option_INJ; PAIR_EQ] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      type_of(lhs(concl th)) = `:int16 list`)) THEN
    REWRITE_TAC[S2N_KT_SIGS] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "val")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[WORD_VAL]]);;

let s2n_kt_split_assumptions : tactic =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
    else NO_TAC));;

let s2n_kt_rtac_sa : tactic =
  REWRITE_TAC[s2n_kt_rs_th 3] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  s2n_kt_split_assumptions THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `d:byte list`
                          then SUBST_ALL_TAC th else NO_TAC) THEN
  MP_TAC(SPECL [`cc:num`; `rs_dd 3:byte list`] S2N_KT_SA_FACTS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_KT_SAME_PUT];;

(* ------------------------------------------------------------------------- *)
(* The server name (4): the process function on the bytes.                   *)
(* ------------------------------------------------------------------------- *)

let s2n_kt_cases (v:term) (nm:string) : tactic =
  DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN (mk_var(nm,`:num`)) SUBST_ALL_TAC)
    (SPEC v num_CASES);;

let S2N_KT_EL_SUB_LIST = prove
 (`!(l:A list) m n i. i < n /\ m + n <= LENGTH l
                      ==> EL i (SUB_LIST(m,n) l) = EL (m + i) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH] THENL
   [REPEAT STRIP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN s2n_kt_cases `m:num` "m1" THENL
   [X_GEN_TAC `n:num` THEN s2n_kt_cases `n:num` "n1" THENL
     [REPEAT STRIP_TAC THEN ASM_ARITH_TAC;
      X_GEN_TAC `i:num` THEN s2n_kt_cases `i:num` "i1" THENL
       [REWRITE_TAC[SUB_LIST; EL; HD; ADD_CLAUSES];
        STRIP_TAC THEN
        REWRITE_TAC[SUB_LIST; EL; TL; ADD_CLAUSES] THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `n1:num`; `i1:num`]) THEN
        ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[ADD_CLAUSES]]]];
    MAP_EVERY X_GEN_TAC [`n:num`; `i:num`] THEN STRIP_TAC THEN
    REWRITE_TAC[SUB_LIST; ADD_CLAUSES; EL; TL] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m1:num`; `n:num`; `i:num`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]]);;

let S2N_KT_GSN_NONNIL = prove
 (`!d h r. s2n_get_server_name_gcc13_O2 d = SOME(h,r) ==> ~(d = [])`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_GET_SERVER_NAME_GCC13_O2_SOME] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `LENGTH:byte list->num`) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH_TLS_UINT; LENGTH] THEN ARITH_TAC);;

let S2N_KT_PSN_LENGTH = prove
 (`!sn d. LENGTH sn = 256
          ==> LENGTH(s2n_extension_process_server_name_gcc13_O2 sn d) = 256`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_extension_process_server_name_gcc13_O2] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `s2n_get_server_name_gcc13_O2 d` (cases "option")) THEN
  REWRITE_TAC[EXISTS_PAIR_THM] THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC
   (X_CHOOSE_THEN `h:byte list` (X_CHOOSE_THEN `r:byte list`
      SUBST1_TAC))) THEN
  ASM_REWRITE_TAC[s2n_extension_process_server_name_set_gcc13_O2] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_SUB_LIST] THEN
  ASM_ARITH_TAC);;

let S2N_KT_APPEND_EL = prove
 (`!(h:byte list) (sn:byte list).
     LENGTH sn = 256 /\ LENGTH h < 256
     ==> EL 255 (APPEND h (SUB_LIST(LENGTH h,256 - LENGTH h) sn)) =
         EL 255 sn`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EL_APPEND] THEN
  SUBGOAL_THEN `~(255 < LENGTH(h:byte list))` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`sn:byte list`; `LENGTH(h:byte list)`;
                `256 - LENGTH(h:byte list)`; `255 - LENGTH(h:byte list)`]
    S2N_KT_EL_SUB_LIST) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let S2N_KT_PSN_CASES = prove
 (`!(sn:byte list) d.
     (!h r. HD sn = word 0 /\ s2n_get_server_name_gcc13_O2 d = SOME(h,r) /\
            ~(h = []) /\ LENGTH h < 256
            ==> s2n_extension_process_server_name_gcc13_O2 sn d =
                APPEND h (SUB_LIST(LENGTH h,256 - LENGTH h) sn)) /\
     (~(HD sn = word 0 /\
        ?h r. s2n_get_server_name_gcc13_O2 d = SOME(h,r) /\ ~(h = []) /\
              LENGTH h < 256)
      ==> s2n_extension_process_server_name_gcc13_O2 sn d = sn)`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[s2n_extension_process_server_name_gcc13_O2;
                    s2n_extension_process_server_name_set_gcc13_O2];
    DISCH_TAC THEN
    REWRITE_TAC[s2n_extension_process_server_name_gcc13_O2] THEN
    COND_CASES_TAC THENL [ALL_TAC; REWRITE_TAC[]] THEN
    MP_TAC(ISPEC `s2n_get_server_name_gcc13_O2 d` (cases "option")) THEN
    REWRITE_TAC[EXISTS_PAIR_THM] THEN
    DISCH_THEN(DISJ_CASES_THEN2 (LABEL_TAC "g")
      (X_CHOOSE_THEN `h:byte list` (X_CHOOSE_THEN `r:byte list`
        (LABEL_TAC "g")))) THENL
     [USE_THEN "g" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[s2n_extension_process_server_name_set_gcc13_O2];
      USE_THEN "g" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[s2n_extension_process_server_name_set_gcc13_O2] THEN
      COND_CASES_TAC THENL [ASM_MESON_TAC[]; REFL_TAC]]]);;

let S2N_KT_PSN_FACTS = prove
 (`!(sn:byte list) d.
     LENGTH sn = 256
     ==> (EL 255 sn = word 0
          ==> EL 255 (s2n_extension_process_server_name_gcc13_O2 sn d) =
              word 0) /\
         (~(HD(s2n_extension_process_server_name_gcc13_O2 sn d) = word 0)
          ==> ~(HD sn = word 0) \/ ~(d = [])) /\
         (!h r. s2n_get_server_name_gcc13_O2 d = SOME(h,r) /\ ~(h = []) /\
                LENGTH h < 256 /\ (HD sn = word 0 \/ HD sn = HD h)
                ==> HD(s2n_extension_process_server_name_gcc13_O2 sn d) =
                    HD h) /\
         (~(?h r. s2n_get_server_name_gcc13_O2 d = SOME(h,r) /\ ~(h = []) /\
                  LENGTH h < 256)
          ==> HD(s2n_extension_process_server_name_gcc13_O2 sn d) = HD sn)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`sn:byte list`; `d:byte list`] S2N_KT_PSN_CASES) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "b")) THEN
  MP_TAC(SPEC `d:byte list` S2N_KT_GSN_NONNIL) THEN
  DISCH_THEN(LABEL_TAC "nn") THEN
  ABBREV_TAC `N = s2n_extension_process_server_name_gcc13_O2 sn d` THEN
  ASM_CASES_TAC `HD(sn:byte list) = word 0 /\
    ?h r. s2n_get_server_name_gcc13_O2 d = SOME(h,r) /\ ~(h = []) /\
          LENGTH h < 256` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `h:byte list` (X_CHOOSE_THEN `r:byte list`
        STRIP_ASSUME_TAC))) THEN
    REMOVE_THEN "a" (MP_TAC o SPECL [`h:byte list`; `r:byte list`]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST_ALL_TAC] THEN
    REMOVE_THEN "b" (K ALL_TAC) THEN
    MP_TAC(SPECL [`h:byte list`; `sn:byte list`] S2N_KT_APPEND_EL) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    REMOVE_THEN "nn" (MP_TAC o SPECL [`h:byte list`; `r:byte list`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_TAC THEN DISJ2_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC [`h1:byte list`; `r1:byte list`] THEN
      DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
      SUBGOAL_THEN `h1:byte list = h` SUBST_ALL_TAC THENL
       [UNDISCH_TAC `s2n_get_server_name_gcc13_O2 d = SOME(h1:byte list,r1)`
         THEN
        ASM_REWRITE_TAC[option_INJ; PAIR_EQ] THEN MESON_TAC[];
        REWRITE_TAC[HD_APPEND] THEN ASM_REWRITE_TAC[]];
      DISCH_TAC THEN
      SUBGOAL_THEN `?h1:byte list r1. s2n_get_server_name_gcc13_O2 d =
                      SOME(h1,r1) /\ ~(h1 = []) /\ LENGTH h1 < 256`
       (fun ex -> FIRST_X_ASSUM(fun th ->
          if is_neg(concl th) && is_exists(rand(concl th))
          then CONTR_TAC(MP (NOT_ELIM th) ex) else NO_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`h:byte list`; `r:byte list`] THEN
      ASM_REWRITE_TAC[]];
    REMOVE_THEN "b" MP_TAC THEN ANTS_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST_ALL_TAC] THEN
    REMOVE_THEN "a" (K ALL_TAC) THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[];
      DISCH_TAC THEN DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      ASM_MESON_TAC[];
      REWRITE_TAC[]]]);;

let S2N_KT_BYTE_EQ = prove
 (`!x y. x < 256 /\ y < 256 ==> (word x:byte = word y <=> x = y)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(MP_TAC o AP_TERM `val:byte->num`) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[MOD_LT];
    DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;

let S2N_KT_BYTE_LT = prove
 (`!c p. s2n_elp_bytes_gcc13_O2 c p 1 < 256`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`c:num`; `p:num`; `1`] S2N_KT_BYTES_BOUND)
    THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_KT_NUM_OF_BYTES = prove
 (`!c p l. num_of_bytelist(bytelist_of_num l (s2n_elp_bytes_gcc13_O2 c p l)) =
           s2n_elp_bytes_gcc13_O2 c p l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NUM_OF_BYTELIST_OF_NUM] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`c:num`; `p:num`; `l:num`] S2N_KT_BYTES_BOUND) THEN
  REWRITE_TAC[EXP_MULT; ARITH_RULE `2 EXP 8 = 256`] THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP 8`; GSYM EXP_MULT]);;

let S2N_KT_BYTE_OF_BYTES = prove
 (`!c p l k. k < l
      ==> word(s2n_elp_bytes_gcc13_O2 c (p + k) 1):byte =
          EL k (bytelist_of_num l (s2n_elp_bytes_gcc13_O2 c p l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`bytelist_of_num l (s2n_elp_bytes_gcc13_O2 c p l)`; `k:num`]
    S2N_KT_EL_BYTELIST) THEN
  REWRITE_TAC[LENGTH_BYTELIST_OF_NUM; S2N_KT_NUM_OF_BYTES] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`c:num`; `p:num`; `l:num`; `k:num`] S2N_KT_BYTES_IDX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let S2N_KT_BYTE_OF_PUT = prove
 (`!c (L:byte list) p k. LENGTH L = 256 /\ k < 256
      ==> word(s2n_elp_bytes_gcc13_O2
                (s2n_elp_put_gcc13_O2 c p 256 (num_of_bytelist L)) (p + k)
                  1):byte =
          EL k L`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:num`; `p:num`; `256`; `num_of_bytelist(L:byte list)`;
                `k:num`; `1`] S2N_KT_PUT_BYTES_IN) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`L:byte list`; `k:num`] S2N_KT_EL_BYTELIST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN REFL_TAC);;


let S2N_KT_BYTE_IFF0 = prove
 (`!x (b:byte). x < 256 /\ word x = b ==> (x = 0 <=> b = word 0)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`x:num`; `0`] S2N_KT_BYTE_EQ) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 256`] THEN MESON_TAC[]);;

let S2N_KT_BYTE_IFF2 = prove
 (`!x y (a:byte) (b:byte). x < 256 /\ y < 256 /\ word x = a /\ word y = b
                          ==> (x = y <=> a = b)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MP_TAC(SPECL [`x:num`; `y:num`] S2N_KT_BYTE_EQ) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_KT_SN_FACTS_TAC =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `sn = bytelist_of_num 256 (s2n_elp_bytes_gcc13_O2 c 2128 256)`
    THEN
  ABBREV_TAC `N = s2n_extension_process_server_name_gcc13_O2 sn d` THEN
  SUBGOAL_THEN `LENGTH(sn:byte list) = 256` ASSUME_TAC THENL
   [EXPAND_TAC "sn" THEN REWRITE_TAC[LENGTH_BYTELIST_OF_NUM]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(N:byte list) = 256` ASSUME_TAC THENL
   [EXPAND_TAC "N" THEN MATCH_MP_TAC S2N_KT_PSN_LENGTH THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`sn:byte list`; `d:byte list`] S2N_KT_PSN_FACTS) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if rand(concl th) = `N:byte list` &&
       is_comb(lhs(concl th)) && not(is_var(lhs(concl th)))
    then REWRITE_TAC[th] else NO_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "p1") (CONJUNCTS_THEN2 (LABEL_TAC "p2")
    (CONJUNCTS_THEN2 (LABEL_TAC "p3") (LABEL_TAC "p4")))) THEN
  SUBGOAL_THEN `word(s2n_elp_bytes_gcc13_O2 c 2128 1):byte = HD sn`
    (LABEL_TAC "ha0") THENL
   [MP_TAC(SPECL [`c:num`; `2128`; `256`; `0`] S2N_KT_BYTE_OF_BYTES) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; EL]; ALL_TAC] THEN
  SUBGOAL_THEN `word(s2n_elp_bytes_gcc13_O2 c 2383 1):byte = EL 255 sn`
    (LABEL_TAC "ha255") THENL
   [MP_TAC(SPECL [`c:num`; `2128`; `256`; `255`] S2N_KT_BYTE_OF_BYTES) THEN
    ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `word(s2n_elp_bytes_gcc13_O2 c' 2128 1):byte = HD N`
    (LABEL_TAC "hb0") THENL
   [MP_TAC(SPECL [`c:num`; `N:byte list`; `2128`; `0`] S2N_KT_BYTE_OF_PUT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; EL]; ALL_TAC] THEN
  SUBGOAL_THEN `word(s2n_elp_bytes_gcc13_O2 c' 2383 1):byte = EL 255 N`
    (LABEL_TAC "hb255") THENL
   [MP_TAC(SPECL [`c:num`; `N:byte list`; `2128`; `255`] S2N_KT_BYTE_OF_PUT)
     THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY (fun (c,p) -> MP_TAC(SPECL [c; p] S2N_KT_BYTE_LT))
    [(`c':num`,`2383`); (`c':num`,`2128`); (`c:num`,`2383`); (`c:num`,`2128`)]
      THEN
  DISCH_THEN(LABEL_TAC "lt1") THEN DISCH_THEN(LABEL_TAC "lt2") THEN
  DISCH_THEN(LABEL_TAC "lt3") THEN DISCH_THEN(LABEL_TAC "lt4") THEN
  REMOVE_THEN "lt1" (fun lt1 -> REMOVE_THEN "lt2" (fun lt2 ->
  REMOVE_THEN "lt3" (fun lt3 -> REMOVE_THEN "lt4" (fun lt4 ->
  REMOVE_THEN "ha0" (fun ha0 -> REMOVE_THEN "ha255" (fun ha255 ->
  REMOVE_THEN "hb0" (fun hb0 -> REMOVE_THEN "hb255" (fun hb255 ->
    let n0 = MP (ISPECL [`s2n_elp_bytes_gcc13_O2 c 2128 1`; `HD(sn:byte list)`]
                  S2N_KT_BYTE_IFF0) (CONJ lt1 ha0)
    and m0 = MP (ISPECL [`s2n_elp_bytes_gcc13_O2 c 2383 1`;
                         `EL 255 (sn:byte list)`] S2N_KT_BYTE_IFF0)
                (CONJ lt2 ha255)
    and n1 = MP (ISPECL [`s2n_elp_bytes_gcc13_O2 c' 2128 1`; `HD(N:byte list)`]
                  S2N_KT_BYTE_IFF0) (CONJ lt3 hb0)
    and m1 = MP (ISPECL [`s2n_elp_bytes_gcc13_O2 c' 2383 1`;
                         `EL 255 (N:byte list)`] S2N_KT_BYTE_IFF0)
                (CONJ lt4 hb255)
    and e2 = MP (ISPECL [`s2n_elp_bytes_gcc13_O2 c' 2128 1`;
                         `s2n_elp_bytes_gcc13_O2 c 2128 1`; `HD(N:byte list)`;
                         `HD(sn:byte list)`] S2N_KT_BYTE_IFF2)
                (end_itlist CONJ [lt3; lt1; hb0; ha0]) in
    REWRITE_TAC[ha0; hb0; n0; n1; m0; m1; e2] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC))))))));;

let S2N_KT_SN_FACTS = prove
 (`!c d c'.
     c' = s2n_elp_put_gcc13_O2 c 2128 256
           (num_of_bytelist(s2n_extension_process_server_name_gcc13_O2
             (bytelist_of_num 256 (s2n_elp_bytes_gcc13_O2 c 2128 256)) d))
     ==> (s2n_elp_bytes_gcc13_O2 c 2383 1 = 0
          ==> s2n_elp_bytes_gcc13_O2 c' 2383 1 = 0) /\
         (~(s2n_elp_bytes_gcc13_O2 c' 2128 1 = 0)
          ==> ~(s2n_elp_bytes_gcc13_O2 c 2128 1 = 0) \/ ~(d = [])) /\
         (!h r. s2n_get_server_name_gcc13_O2 d = SOME(h,r) /\ ~(h = []) /\
                LENGTH h < 256 /\
                (s2n_elp_bytes_gcc13_O2 c 2128 1 = 0 \/
                 word(s2n_elp_bytes_gcc13_O2 c 2128 1):byte = HD h)
                ==> word(s2n_elp_bytes_gcc13_O2 c' 2128 1):byte = HD h) /\
         (~(?h r. s2n_get_server_name_gcc13_O2 d = SOME(h,r) /\ ~(h = []) /\
                  LENGTH h < 256)
          ==> s2n_elp_bytes_gcc13_O2 c' 2128 1 =
              s2n_elp_bytes_gcc13_O2 c 2128 1)`,
  S2N_KT_SN_FACTS_TAC);;

(* the instance generator with an extra antecedent *)

let s2n_kt_inst_stmt_x (j:int) (lifted:thm) (extra:term) : term =
  let st = s2n_kt_inst_stmt j lifted in
  let vs,body = strip_forall st in
  let ants,con = dest_imp body in
  let args = snd(strip_comb con) in
  let n = length args in
  let d = el (n-3) args in
  let link = mk_eq(d,mk_comb(`rs_dd:num->byte list`,mk_small_numeral j)) in
  list_mk_forall(vs,mk_imp(list_mk_conj [link; extra; ants],con));;

let s2n_kt_inst_prove_x (j:int) (lifted:thm) (extra:term) (rtac:tactic) : thm =
  let stmt = s2n_kt_inst_stmt_x j lifted extra in
  let th0 = SPEC_ALL lifted in
  prove(stmt,
   REPEAT GEN_TAC THEN
   DISCH_THEN(fun a ->
     MAP_EVERY ASSUME_TAC (CONJUNCTS a) THEN
     s2n_kt_mono_tac (MP th0 (CONJUNCT2(CONJUNCT2 a))) rtac s2n_kt_es_tac));;


let s2n_kt_extra_sn = `~(s2n_elp_bytes_gcc13_O2 cc 2128 1 = 0)
      ==> (!h r. s2n_get_server_name_gcc13_O2 d = SOME(h,r) /\ ~(h = []) /\
                 LENGTH h < 256
                 ==> word(s2n_elp_bytes_gcc13_O2 cc 2128 1):byte = HD h)`;;

let s2n_kt_rtac_sn : tactic =
  REWRITE_TAC[s2n_kt_rs_th 4] THEN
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
    let tie = snd(find (fun (_,th) -> is_imp(concl th) &&
                        lhand(concl th) =
                        `~(s2n_elp_bytes_gcc13_O2 cc 2128 1 = 0)`) asl) in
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
        ASM_CASES_TAC `s2n_elp_bytes_gcc13_O2 cc 2128 1 = 0` THENL
         [DISJ1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
          DISJ2_TAC THEN
          MP_TAC(SPECL [`h:byte list`; `r:byte list`]
            (MP tie (ASSUME `~(s2n_elp_bytes_gcc13_O2 cc 2128 1 = 0)`))) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
            DISCH_THEN ACCEPT_TAC]];
        DISCH_THEN ACCEPT_TAC];
      ACCEPT_TAC fd]);;

let S2N_KT_INST_4 =
  s2n_kt_inst_prove_x 4 S2N_RG_CLIENT_SERVER_NAME_RECV s2n_kt_extra_sn
    s2n_kt_rtac_sn;;

(* ------------------------------------------------------------------------- *)
(* The pq kem (12) and the session ticket (10).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_KEEPS_ONE = prove
 (`!c c' p l q.
     s2n_elp_bytes_gcc13_O2 c' p l = s2n_elp_bytes_gcc13_O2 c p l /\
     p <= q /\ q < p + l
     ==> s2n_elp_bytes_gcc13_O2 c' q 1 = s2n_elp_bytes_gcc13_O2 c q 1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q = p + (q - p)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:num`; `p:num`; `l:num`; `q - p`] S2N_KT_BYTES_IDX) THEN
  MP_TAC(SPECL [`c':num`; `p:num`; `l:num`; `q - p`] S2N_KT_BYTES_IDX) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_KT_SAME_PQK = prove
 (`!c c'. s2n_erg_keeps_gcc13_O2 [(0,1008); (1020,3260)] c c'
          ==> S2N_KT_SAME [(1008,12)] c c'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_erg_keeps_gcc13_O2; ALL; S2N_KT_SAME; S2N_KT_IN] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "k1") (LABEL_TAC "k2")) THEN
  X_GEN_TAC `q:num` THEN STRIP_TAC THEN
  ASM_CASES_TAC `q < 1008` THENL
   [MP_TAC(SPECL [`c:num`; `c':num`; `0`; `1008`; `q:num`] S2N_KT_KEEPS_ONE)
     THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; REWRITE_TAC[]];
    MP_TAC(SPECL [`c:num`; `c':num`; `1020`; `3260`; `q:num`]
      S2N_KT_KEEPS_ONE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; REWRITE_TAC[]]]);;

let s2n_kt_has_const (nm:string) (th:thm) =
  can (find_term (fun t -> is_const t && fst(dest_const t) = nm)) (concl th);;

let s2n_kt_rtac_pqk : tactic =
  REWRITE_TAC[s2n_kt_rs_th 12] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  FIRST_X_ASSUM(fun th ->
    if s2n_kt_has_const "s2n_rg_pqk_rel_gcc13_O2" th
    then STRIP_ASSUME_TAC(REWRITE_RULE[s2n_rg_pqk_rel_gcc13_O2] th)
    else NO_TAC) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC S2N_KT_SAME_PQK THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[]];;

let S2N_KT_INST_12 =
  s2n_kt_inst_prove_l 12 S2N_RG_PQK s2n_kt_rtac_pqk;;

let S2N_CDXG_CLIENT_SESSION_TICKET_RECV =
  S2N_CDX_LIFT S2N_CDX_CLIENT_SESSION_TICKET_RECV;;

let S2N_KT_INST_10 =
  s2n_kt_inst_prove_l 10 S2N_CDXG_CLIENT_SESSION_TICKET_RECV
    (s2n_kt_rtac_id 10);;

(* ------------------------------------------------------------------------- *)
(* The max fragment length (9), the cookie (14), the next protocol           *)
(* negotiation (6), the renegotiation info (13) and the signature            *)
(* algorithms (3).                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_INST_9 =
  s2n_kt_inst_prove 9 S2N_CDXG_CLIENT_MAX_FRAG_LEN_RECV (s2n_kt_rtac_id 9);;
let S2N_KT_INST_14 =
  s2n_kt_inst_prove 14 S2N_CDXG_CLIENT_COOKIE_RECV (s2n_kt_rtac_id 14);;
let S2N_KT_INST_6 =
  s2n_kt_inst_prove 6 S2N_CDXG_CLIENT_NPN_RECV (s2n_kt_rtac_fwc 6);;
let S2N_KT_INST_13 =
  s2n_kt_inst_prove 13 S2N_CDXG_CLIENT_RENEGOTIATION_RECV
    (s2n_kt_rtac_reneg 13);;
let S2N_KT_INST_3 =
  s2n_kt_inst_prove_l 3 S2N_RG_CLIENT_SIGNATURE_ALGORITHMS_RECV
    s2n_kt_rtac_sa;;

(* ------------------------------------------------------------------------- *)
(* The if_missing functions: the instances of the leaf 1.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_KT_IM_NOOP_TH = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cc wa wl cw err.
     s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
      (word(pc + s2n_extension_noop_if_missing)) 256 pc tga mmf msf tlsb ea el
      ev xa xl xv dv conn cc wa wl cw T cw err`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_CHV2_IM_LIFT THEN
  MATCH_ACCEPT_TAC S2N_PSN_IF_MISSING);;

let S2N_KT_IM_ERR_TH = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cc wa wl cw.
     s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
      (word(pc + s2n_extension_error_if_missing)) 256 pc tga mmf msf tlsb ea
      el ev xa xl xv dv conn cc wa wl cw F cw S2N_ERR_MISSING_EXTENSION`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_CHV2_IM_LIFT THEN
  MATCH_ACCEPT_TAC S2N_KR_EXTENSION_ERROR_IF_MISSING);;

let S2N_KT_IM_PSK_TH = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cc wa wl cw.
     s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
      (word(pc + s2n_client_psk_is_missing)) 256 pc tga mmf msf tlsb ea el ev
      xa xl xv dv conn cc wa wl cw
      (~(word(cc DIV 2 EXP (8 * s2n_connection__early_data_state)):int32 =
         word 1))
      cw S2N_ERR_UNSUPPORTED_EXTENSION`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_CHV2_IM_LIFT THEN
  MATCH_ACCEPT_TAC S2N_CD1_CLIENT_PSK_IS_MISSING);;

let S2N_KT_IM_EDI_TH = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cc cw.
     s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
      (word(pc + s2n_client_early_data_indication_is_missing)) 256 pc tga mmf
      msf tlsb ea el ev xa xl xv dv conn cc
      (word_add conn (word s2n_connection__early_data_state)) 4 cw
      (cw = 0 \/ cw = 2 \/ cw = 4)
      (if cw = 0 then 2 else cw)
      S2N_ERR_INVALID_EARLY_DATA_STATE`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC S2N_CHV2_IM_LIFT THEN
  MATCH_ACCEPT_TAC S2N_CD4_CLIENT_EARLY_DATA_INDICATION_IS_MISSING);;

(* the facts about the bytes of an empty range *)

let S2N_KT_BYTES_EMPTY = prove
 (`!c p. s2n_elp_bytes_gcc13_O2 c p 0 = 0`,
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MULT_CLAUSES; EXP; MOD_1]);;

(* the leaf-shaped instances *)

let S2N_KT_IM_LEAF_NOOP = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cx j.
     (j < 13 \/ j = 16 \/ j = 18)
     ==> s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
          (word(pc + s2n_extension_noop_if_missing)) 256 pc tga mmf msf tlsb
          ea el ev xa xl xv dv conn cx
          (word_add conn (word(S2N_KT_WO j))) (S2N_KT_WL j)
          (s2n_elp_bytes_gcc13_O2 cx (S2N_KT_WO j) (S2N_KT_WL j))
          (S2N_KT_MB j cx) (S2N_KT_MW j cx) (S2N_KT_MERR j cx)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(j = 13) /\ ~(j = 14) /\ ~(j = 17) /\ ~(j = 19)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[S2N_KT_MB; S2N_KT_MW; S2N_KT_MERR] THEN
  MATCH_ACCEPT_TAC(SPEC_ALL S2N_KT_IM_NOOP_TH));;

let S2N_KT_IM_LEAF_ERR = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cx.
     s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
      (word(pc + s2n_extension_error_if_missing)) 256 pc tga mmf msf tlsb
      ea el ev xa xl xv dv conn cx
      (word_add conn (word(S2N_KT_WO 14))) (S2N_KT_WL 14)
      (s2n_elp_bytes_gcc13_O2 cx (S2N_KT_WO 14) (S2N_KT_WL 14))
      (S2N_KT_MB 14 cx) (S2N_KT_MW 14 cx) (S2N_KT_MERR 14 cx)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_KT_MB; S2N_KT_MW; S2N_KT_MERR] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_ACCEPT_TAC(SPEC_ALL S2N_KT_IM_ERR_TH));;

let S2N_KT_IM_LEAF_PSK = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cx.
     s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
      (word(pc + s2n_client_psk_is_missing)) 256 pc tga mmf msf tlsb
      ea el ev xa xl xv dv conn cx
      (word_add conn (word(S2N_KT_WO 19))) (S2N_KT_WL 19)
      (s2n_elp_bytes_gcc13_O2 cx (S2N_KT_WO 19) (S2N_KT_WL 19))
      (S2N_KT_MB 19 cx) (S2N_KT_MW 19 cx) (S2N_KT_MERR 19 cx)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_KT_MB; S2N_KT_MW; S2N_KT_MERR; S2N_KT_WO; S2N_KT_WL;
              ARITH_EQ] THEN
  MATCH_ACCEPT_TAC(SPEC_ALL S2N_KT_IM_PSK_TH));;

let S2N_KT_IM_LEAF_EDI = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cx.
     s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
      (word(pc + s2n_client_early_data_indication_is_missing)) 256 pc tga mmf
      msf tlsb ea el ev xa xl xv dv conn cx
      (word_add conn (word(S2N_KT_WO 17))) (S2N_KT_WL 17)
      (s2n_elp_bytes_gcc13_O2 cx (S2N_KT_WO 17) (S2N_KT_WL 17))
      (S2N_KT_MB 17 cx) (S2N_KT_MW 17 cx) (S2N_KT_MERR 17 cx)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[S2N_KT_MB; S2N_KT_MW; S2N_KT_MERR; S2N_KT_WO; S2N_KT_WL] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  MATCH_ACCEPT_TAC(SPEC_ALL S2N_KT_IM_EDI_TH));;

(* the leaf-shaped instances of the two *)

let S2N_KT_IM_LEAF_RENEG = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cx.
     ~bit s2n_connection__handshake__renegotiation_bit
        (word(cx DIV 2 EXP (8 * s2n_connection__handshake__renegotiation))
         :byte)
     ==> s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
          (word(pc + s2n_client_renegotiation_if_missing)) 256 pc tga mmf msf
          tlsb ea el ev xa xl xv dv conn cx
          (word_add conn (word(S2N_KT_WO 13))) (S2N_KT_WL 13)
          (s2n_elp_bytes_gcc13_O2 cx (S2N_KT_WO 13) (S2N_KT_WL 13))
          (S2N_KT_MB 13 cx) (S2N_KT_MW 13 cx) (S2N_KT_MERR 13 cx)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_KT_MB; S2N_KT_MW; S2N_KT_MERR; S2N_KT_WO; S2N_KT_WL;
              ARITH_EQ] THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; MULT_CLAUSES; EXP; DIV_1] THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(SPECL [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
                  `xl:num`; `xv:num`; `dv:num`; `conn:int64`; `cx:num`;
                  `cx MOD 2 EXP 32`; `0`] S2N_CHV2_IM_RENEG)) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_KT_IM_LEAF_QUIC = prove
 (`!pc tga mmf msf tlsb ea el ev xa xl xv dv conn cx config fflags.
     word(cx DIV 2 EXP (8 * s2n_connection__config)) = config:int64 /\
     ~(config = word 0) /\
     contained (config,s2n_config_size) (xa,xl) /\
     (!s. read (memory :> bytes(xa,xl)) s = xv
          ==> read (memory :> bytes8 config) s = (fflags:byte)) /\
     ~bit 2 (word cx:byte) /\ ~bit 1 fflags
     ==> s2n_extension_is_missing_if_missing_gcontract_gcc13_O2
          (word(pc + s2n_quic_transport_params_if_missing)) 256 pc tga mmf
          msf tlsb ea el ev xa xl xv dv conn cx
          (word_add conn (word(S2N_KT_WO 15))) (S2N_KT_WL 15)
          (s2n_elp_bytes_gcc13_O2 cx (S2N_KT_WO 15) (S2N_KT_WL 15))
          (S2N_KT_MB 15 cx) (S2N_KT_MW 15 cx) (S2N_KT_MERR 15 cx)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[S2N_KT_MB; S2N_KT_MW; S2N_KT_MERR; S2N_KT_WO; S2N_KT_WL;
              ARITH_EQ] THEN
  MP_TAC(SPECL [`pc:num`; `tga:int64`; `mmf:int64`; `msf:int64`;
                `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `xa:int64`;
                `xl:num`; `xv:num`; `dv:num`; `conn:int64`; `cx:num`;
                `word_add conn (word 0):int64`; `0`;
                `s2n_elp_bytes_gcc13_O2 cx 0 0`; `0`; `config:int64`;
                `fflags:byte`] S2N_CHV2_IM_QUIC) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The regions of the if_missing functions (the leaves 2, 3 and 4).          *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_WLEAF2 = prove
 (`!j. S2N_KT_WO j + S2N_KT_WL j <= 4280`,
  GEN_TAC THEN REWRITE_TAC[S2N_KT_WO; S2N_KT_WL] THEN
  MAP_EVERY ASM_CASES_TAC [`j = 17`; `j = 13`] THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC);;

let S2N_CHV2_WLEAF3 = prove
 (`!j. S2N_KT_WO j + S2N_KT_WL j <= 80 \/ 80 + 9 <= S2N_KT_WO j`,
  GEN_TAC THEN REWRITE_TAC[S2N_KT_WO; S2N_KT_WL] THEN
  MAP_EVERY ASM_CASES_TAC [`j = 17`; `j = 13`] THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC);;

let S2N_CHV2_WLEAF4 = prove
 (`!j. S2N_KT_WO j + S2N_KT_WL j <= 2808 \/ 2808 + 704 <= S2N_KT_WO j`,
  GEN_TAC THEN REWRITE_TAC[S2N_KT_WO; S2N_KT_WL] THEN
  MAP_EVERY ASM_CASES_TAC [`j = 17`; `j = 13`] THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* The lemmas of the leaves 2, 3 and 4.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_CBL2 =
  let th = prove(S2N_CHV2_CBL2_STMT,
    REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
    MATCH_ACCEPT_TAC S2N_CHV2_WLEAF2) in
  fun () -> th;;

let S2N_CHV2_CBL3 =
  let th = prove(S2N_CHV2_CBL3_STMT,
    REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
    MATCH_ACCEPT_TAC S2N_CHV2_WLEAF3) in
  fun () -> th;;

let S2N_CHV2_CBL4 =
  let th = prove(S2N_CHV2_CBL4_STMT,
    REPEAT(GEN_TAC ORELSE DISCH_TAC) THEN
    MATCH_ACCEPT_TAC S2N_CHV2_WLEAF4) in
  fun () -> th;;
