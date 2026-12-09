(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* The facts about the entry of the handler of the ClientHello and the tools *)
(* that the proofs of the leaves 0 (the receive callbacks of the 20 types),  *)
(* 1 (their if_missing functions) and 13 (the key exchange callbacks of the  *)
(* suites of the policy) of S2N_HSL_CH_CB use (package C2 of the chain). A   *)
(* fact is a lemma in the form of the ghost extraction lemmas of             *)
(* s2n_hsl_ch_ghosts_spec.ml (the invariant and the ghost equations of the   *)
(* entry as antecedent), proved from the invariant by S2N_KT_G_START or      *)
(* s2n_chv2_start (the second adds the facts about the types of the          *)
(* extensions, S2N_HSL_CH_KT_FACTS); the stages of the proofs of the leaves  *)
(* are tactics that introduce the context of a call of the loop over the 20  *)
(* types (its reachable state, with the weak invariant of the K/T lemma) and *)
(* derive the facts that the instances of the callbacks need.                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_callbacks_proof.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_cbl_gaps_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_chv2_kt_inst_pres_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* The start of the facts lemmas: the invariant and the ghost equations at   *)
(* the entry, with the facts of the types of the extensions.                 *)
(* ------------------------------------------------------------------------- *)

let s2n_chv2_slot_norm th =
  if can (find_term (fun t -> match t with
        Comb(Comb(Const("word_add",_),Comb(Const("word",_),pcv)),
             Comb(Const("word",_),k)) -> pcv = `pc:num` && is_numeral k
      | _ -> false)) (concl th)
  then REWRITE_RULE[GSYM WORD_ADD] th else th;;

let s2n_chv2_has_sub (s:string) (sub:string) =
  let n = String.length s and m = String.length sub in
  let rec go i = i + m <= n && (String.sub s i m = sub || go (i+1)) in go 0;;

let S2N_CHV2_NORM_CONV = DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV);;

(* the addresses of the structures of the 20 types and the relocated         *)
(* targets of their receive and if_missing functions                         *)

let s2n_chv2_reloc_pairs =
  let th = SPEC_ALL s2n_srv_env_relocated in
  mapfilter (fun p ->
    let a,v = dest_pair p in
    (Num.int_of_num(dest_numeral(rand(rand a))),
     Num.int_of_num(dest_numeral(rand(rand v)))))
    (dest_list (rand(concl th)));;

let s2n_chv2_extt_addrs =
  map (fun t -> Num.int_of_num(dest_numeral(fst(dest_pair t))))
      (dest_list (rand(concl(SPEC_ALL S2N_KT_EXTT))));;

let s2n_chv2_recv_t =
  map (fun a -> assoc (a+16) s2n_chv2_reloc_pairs) s2n_chv2_extt_addrs;;
let s2n_chv2_miss_t =
  map (fun a -> assoc (a+32) s2n_chv2_reloc_pairs) s2n_chv2_extt_addrs;;

let s2n_chv2_slot_offs =
  setify(flat(map (fun a -> [a+16; a+32]) s2n_chv2_extt_addrs));;

(* the start tactic of the lemmas that use the facts about the types: as     *)
(* S2N_KT_G_START with S2N_HSL_CH_KT_FACTS among the assumptions             *)

let s2n_chv2_start defs =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun ante ->
    STRIP_ASSUME_TAC(MATCH_MP (SPEC_ALL(S2N_HSL_CH_KT_FACTS())) ante) THEN
    MP_TAC ante) THEN
  REWRITE_TAC([S2N_HSL_CH_INV; s2n_srv_env_hyp; s2n_srv_env_lib;
               s2n_srv_env_stack] @ defs) THEN
  S2N_KT_G_STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[WORD_ADD_0]) THEN
  S2N_KT_G_RESOLVE_CONN THEN S2N_KT_G_GHNORM_TAC;;

(* ------------------------------------------------------------------------- *)
(* The relocated pointers of the callbacks of the 20 types: the receive      *)
(* function and the if_missing function of the type j are the ones that the  *)
(* loader relocates in the structure of the type.                            *)
(* ------------------------------------------------------------------------- *)

let s2n_chv2_mk_numlist (l:int list) : term =
  mk_list(map mk_small_numeral l, `:num`);;

let S2N_CHV2_M_RELOC_STMT =
  let rl = s2n_chv2_mk_numlist s2n_chv2_recv_t
  and ml = s2n_chv2_mk_numlist s2n_chv2_miss_t in
  let concl = subst [rl,`rl:num list`; ml,`ml:num list`]
   `!j. j < n
        ==> (recvx:num->int64) j = word(pc + EL j (rl:num list)) /\
            (mfn:num->int64) j = word(pc + EL j (ml:num list))` in
  s2n_hsl_ch_mk_lemma [] [concl];;

let S2N_CHV2_RELOC_STEP = prove
 (`!(s:armstate) (tys:num->int64) (recvx:num->int64) (mfn:num->int64)
    (arr:int64) pc D j a t1 t2.
     read (memory :> bytes64 (word_add arr (word (8 * j)))) s = tys j /\
     read (memory :> bytes64 (word_add (tys j) (word 16))) s = recvx j /\
     read (memory :> bytes64 (word_add (tys j) (word 32))) s = mfn j /\
     arr = word (pc + D) /\
     read (memory :> bytes64 (word (pc + (D + 8 * j)))) s = word (pc + a) /\
     read (memory :> bytes64 (word (pc + (a + 16)))) s = word (pc + t1) /\
     read (memory :> bytes64 (word (pc + (a + 32)))) s = word (pc + t2)
     ==> recvx j = word (pc + t1) /\ mfn j = word (pc + t2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `word_add (word (pc + D):int64) (word (8 * j)) = word (pc + (D + 8 * j))`
  ASSUME_TAC THENL [REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `word_add (word (pc + a):int64) (word 16) = word (pc + (a + 16))`
  ASSUME_TAC THENL [REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `word_add (word (pc + a):int64) (word 32) = word (pc + (a + 32))`
  ASSUME_TAC THENL [REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `arr:int64`)) THEN
  SUBGOAL_THEN `(tys:num->int64) j = word (pc + a)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `read (memory :> bytes64 (word_add (word (pc + D):int64)
                       (word (8 * j)))) s = (tys:num->int64) j`
      then MP_TAC(SYM th) else NO_TAC) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(fun th ->
      if concl th = `read (memory :> bytes64 (word_add ((tys:num->int64) j)
                       (word 16))) s = (recvx:num->int64) j`
      then MP_TAC(SYM th) else NO_TAC) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(fun th ->
      if concl th = `read (memory :> bytes64 (word_add ((tys:num->int64) j)
                       (word 32))) s = (mfn:num->int64) j`
      then MP_TAC(SYM th) else NO_TAC) THEN
    ASM_REWRITE_TAC[]]);;

let S2N_CHV2_RELOC_CASE : tactic = fun (asl,w) ->
  let k = rand(lhs w) in
  let kn = dest_small_numeral k in
  let ak = el kn s2n_chv2_extt_addrs in
  let t1 = mk_small_numeral(el kn s2n_chv2_recv_t)
  and t2 = mk_small_numeral(el kn s2n_chv2_miss_t) in
  let gh = snd(find (fun (_,th) -> let c = concl th in
     is_forall c && free_in `recvx:num->int64` c) asl) in
  let lr = snd(find (fun (_,th) -> let c = concl th in
     is_forall c && s2n_chv2_has_sub (string_of_term c) "S2N_KT_EXTT") asl) in
  let arreq = snd(find (fun (_,th) ->
     concl th = `(arr:int64) = word (pc + 1028416)`) asl) in
  let lt = EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<" (k,`20`))) in
  let norm = CONV_RULE S2N_CHV2_NORM_CONV in
  let ghk = map norm (CONJUNCTS(MP (SPEC k gh) lt)) in
  let lrk = CONV_RULE(DEPTH_CONV(EL_CONV ORELSEC NUM_ADD_CONV ORELSEC
                                 NUM_MULT_CONV))
              (REWRITE_RULE[S2N_KT_EXTT] (MP (SPEC k lr) lt)) in
  let lrk = norm (REWRITE_RULE[FST] lrk) in
  let slot off t = subst [mk_small_numeral off,`off:num`; t,`t:num`]
    `read (memory :> bytes64 (word (pc + off))) s = word (pc + t)` in
  let find_slot off t =
    let tm = slot off t in
    snd(find (fun (_,th) -> concl th = tm) asl) in
  let s16 = find_slot (ak + 16) t1 and s32 = find_slot (ak + 32) t2 in
  let th0 = ISPECL [`s:armstate`; `tys:num->int64`; `recvx:num->int64`;
                    `mfn:num->int64`; `arr:int64`; `pc:num`; `1028416`; k;
                    mk_small_numeral ak; t1; t2] S2N_CHV2_RELOC_STEP in
  let th1 = norm th0 in
  let ant = end_itlist CONJ [el 0 ghk; el 4 ghk; el 5 ghk; arreq; lrk;
                             s16; s32] in
  let th2 = MP th1 ant in
  ACCEPT_TAC (if lhs w = mk_comb(`recvx:num->int64`,k) then CONJUNCT1 th2
              else CONJUNCT2 th2) (asl,w);;

let S2N_CHV2_M_RELOC =
  let th = prove(S2N_CHV2_M_RELOC_STMT,
    s2n_chv2_start [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                    LET_DEF; LET_END_DEF] THEN
    ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
      ~select:(elf_slots_at (1048888 :: s2n_chv2_slot_offs)) THEN
    RULE_ASSUM_TAC s2n_chv2_slot_norm THEN
    RULE_ASSUM_TAC(CONV_RULE S2N_CHV2_NORM_CONV) THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `S2N_KT_STATIC_CH pc s`
      then ASSUME_TAC(CONJUNCT1(CONV_RULE S2N_CHV2_NORM_CONV
             (REWRITE_RULE[S2N_KT_STATIC_CH] th)))
      else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `S2N_KT_LIST_RELOC pc s`
      then MAP_EVERY ASSUME_TAC (CONJUNCTS(CONV_RULE S2N_CHV2_NORM_CONV
             (REWRITE_RULE[S2N_KT_LIST_RELOC] th)))
      else NO_TAC) THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `val (read (memory :> bytes8 (word (pc + 1048896))) s)
                      = n`
      then MP_TAC th else NO_TAC) THEN
    FIRST_ASSUM(fun th ->
      if concl th = `read (memory :> bytes8 (word (pc + 1048896))) s =
                     word 20`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `(arr:int64) = word (pc + 1028416)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(fun th ->
        if concl th = `read (memory :> bytes64 (word (pc + 1048888))) s =
                       (arr:int64)`
        then MP_TAC(SYM th) else NO_TAC) THEN
      FIRST_ASSUM(fun th ->
        if concl th = `read (memory :> bytes64 (word (pc + 1048888))) s =
                       word (pc + 1028416)`
        then REWRITE_TAC[th] else NO_TAC);
      ALL_TAC] THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(DEPTH_CONV EL_CONV) THEN
    REPEAT CONJ_TAC THEN S2N_CHV2_RELOC_CASE) in
  th;;

(* ------------------------------------------------------------------------- *)
(* The prelude of the proofs of the leaves of the callbacks: the leaf lemma  *)
(* of the K/T lemmas at the context of the leaf, and the facts of the        *)
(* reachable state.                                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_M_ECCP_STMT =
  s2n_hsl_ch_mk_lemma [] [`~(eccp:int64 = word 0)`];;
let S2N_CHV2_M_ECCP = prove(S2N_CHV2_M_ECCP_STMT,
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_rel;
                  LET_DEF; LET_END_DEF] THEN
  FIRST_ASSUM ACCEPT_TAC);;

let s2n_chv2_find_asm (asl:(string*thm) list) (p:term -> bool) =
  snd(find (fun (_,th) -> p(concl th)) asl);;

let s2n_chv2_head_is (nm:string) (c:term) =
  try fst(dest_const(fst(strip_comb c))) = nm with Failure _ -> false;;

let s2n_chv2_hh (asl:(string*thm) list) : thm =
  s2n_chv2_find_asm asl (fun c ->
    try fst(dest_const(fst(strip_comb(lhand c)))) = "S2N_HSL_CH_INV"
    with Failure _ -> false);;

(* a leaf-shaped lemma (hh ==> !hv.. hrest. decode ==> !c0. PARSED ==>      *)
(* !cci ccx pt. eqs ==> ..) at the context of the leaf                       *)

let s2n_chv2_leaf_args = [`hv:int16`; `hr:byte list`; `hsid:byte list`;
                          `hcs:int16 list`; `hcm:byte list`;
                          `hes:tls_exts option`; `hrest:byte list`];;

let s2n_chv2_leaf_inst (lem:thm) (asl:(string*thm) list) : thm =
  let hh = s2n_chv2_hh asl in
  let t1 = MP (SPEC_ALL lem) hh in
  let t2 = SPECL s2n_chv2_leaf_args t1 in
  let dec = s2n_chv2_find_asm asl (fun c ->
    try lhand c = `s2n_get_client_hello_gcc13_O2 (l:byte list)` && is_eq c
    with Failure _ -> false) in
  let t3 = MP t2 dec in
  let t4 = SPEC `c0:num` t3 in
  let par = s2n_chv2_find_asm asl (s2n_chv2_head_is "S2N_CHV2_PARSED") in
  let t5 = MP t4 par in
  let e1 = s2n_chv2_find_asm asl (fun c -> is_eq c && lhand c = `cci:num`) in
  let e2 = s2n_chv2_find_asm asl (fun c -> is_eq c && lhand c = `ccx:num`) in
  let e3 = s2n_chv2_find_asm asl (fun c ->
    is_eq c && rand c = `s2n_elp_bytes_gcc13_O2 ccx 2808 704`) in
  let ptv = lhand(concl e3) in
  let t6 = SPECL [`cci:num`; `ccx:num`; ptv] t5 in
  MP t6 (end_itlist CONJ [e1;e2;e3]);;

(* the introduction of a leaf lemma of the callbacks: the variables of the   *)
(* statement, the invariant, the hello, the parsed connection, the stores,   *)
(* the call i with its reachable state, and its antecedent                   *)

let S2N_CHV2_STAGE1 : tactic =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `c0:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  X_GEN_TAC `i:num` THEN X_GEN_TAC `mm:num` THEN X_GEN_TAC `cx:num` THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN DISCH_TAC;;

(* a fact of the form hh ==> P (a mini lemma) at the goal *)
let s2n_chv2_mp_hh_tac (lem:thm) : tactic =
  fun (asl,w) -> ASSUME_TAC (MP (SPEC_ALL lem) (s2n_chv2_hh asl)) (asl,w);;

(* the hypotheses of the weak K/T lemmas at the goal, unfolded *)
let S2N_CHV2_STAGE2 : tactic =
  s2n_chv2_mp_hh_tac S2N_CHV2_M_ECCP THEN
  fun (asl,w) ->
    let kw = s2n_chv2_leaf_inst (S2N_KT_INST_KWHYP ()) asl in
    let ne = s2n_chv2_find_asm asl (fun c -> c = `~(eccp:int64 = word 0)`) in
    ASSUME_TAC (MP kw ne) (asl,w);;

let S2N_CHV2_STAGE3 : tactic =
  fun (asl,w) ->
    let kwh = s2n_chv2_find_asm asl (s2n_chv2_head_is "S2N_KW_HYP") in
    let unf = REWRITE_RULE[S2N_KW_HYP; S2N_KT_STATIC] kwh in
    MAP_EVERY ASSUME_TAC (CONJUNCTS unf) (asl,w);;

(* the invariant of the weak lemma at the state of the call *)
let S2N_CHV2_STAGE4 : tactic =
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
      `pt:num->byte list->byte list`; ptv; `n:num`;
      `iana:num->int16`; `resp:num->byte`; `minv:num->int16`;
      `i:num`; `m:num`; `mm:num`; `cx:num`] S2N_KW_REACH in
    ASSUME_TAC (MP th (end_itlist CONJ [kwh; ile; reach])) (asl,w);;

let S2N_CHV2_PRELUDE =
  S2N_CHV2_STAGE1 THEN S2N_CHV2_STAGE2 THEN S2N_CHV2_STAGE3 THEN
  S2N_CHV2_STAGE4;;

(* ------------------------------------------------------------------------- *)
(* Reads of the connection as bytes of its contents c0e at the entry.        *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_READ8 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 1 <= n
     ==> read (memory :> bytes8 (word_add a (word k))) s =
         word(s2n_elp_bytes_gcc13_O2 d k 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `d:num`; `k:num`; `1`; `s:armstate`]
    S2N_KT_G_BYTES_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `word_add (a:int64) (word k)` S2N_KT_G_VAL_BYTE8) THEN
  DISCH_THEN(MP_TAC o SPEC `s:armstate`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHV2_READ8_0 = prove
 (`!(a:int64) n d s.
     read (memory :> bytes(a,n)) s = d /\ 1 <= n
     ==> read (memory :> bytes8 a) s = word(s2n_elp_bytes_gcc13_O2 d 0 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `d:num`; `0`; `s:armstate`]
    S2N_CHV2_READ8) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_ARITH_TAC);;

let S2N_CHV2_READ64 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
     ==> read (memory :> bytes64 (word_add a (word k))) s =
         word(s2n_elp_bytes_gcc13_O2 d k 8)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `d:num`; `k:num`; `s:armstate`]
    S2N_KT_READ64) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  AP_TERM_TAC THEN REWRITE_TAC[ARITH_RULE `64 = 8 * 8`] THEN
  REWRITE_TAC[MOD_MOD_REFL]);;

(* the facts of the quic if_missing function about the connection and the    *)
(* configuration, at the entry                                               *)

let S2N_CHV2_M_QUIC_STMT =
  s2n_hsl_ch_mk_lemma []
   [`~(config:int64 = word 0)`;
    `word(s2n_elp_bytes_gcc13_O2 c0e 8 8):int64 = config`;
    `~bit 2 (word(s2n_elp_bytes_gcc13_O2 c0e 0 1):byte)`;
    `~bit 1 (fflags:byte)`];;

let S2N_CHV2_M_QUIC = prove(S2N_CHV2_M_QUIC_STMT,
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_rel;
                  s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `8`; `s:armstate`]
      S2N_CHV2_READ64) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    FIRST_ASSUM(fun gh ->
      if concl gh = `read (memory :> bytes64 (word_add conn (word 8))) s =
                     (config:int64)`
      then (fun g -> MP_TAC gh g) else NO_TAC) THEN
    MESON_TAC[];
    MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `s:armstate`]
      S2N_CHV2_READ8_0) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN(fun th ->
      FIRST_ASSUM(fun a ->
        if concl a = `~bit 2 (read (memory :> bytes8 conn) s)`
        then ACCEPT_TAC(REWRITE_RULE[th] a) else NO_TAC));
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The bytes of the connection at a reachable state, from those at the entry *)
(* of the handler: the bytes outside the ranges that the parse, the two      *)
(* stores and the callbacks write are those of the entry c0e.                *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_UNION = new_definition
 `S2N_CHV2_UNION : (num#num)list =
    APPEND [(128,34);(1896,4);(2752,840)]
     (APPEND [(162,2);(600,8)] S2N_KT_WALL)`;;

let S2N_CHV2_SAME_UNION = prove
 (`!c0e c0 ccx cx.
     S2N_KT_SAME [(128,34);(1896,4);(2752,840)] c0e c0 /\
     S2N_KT_SAME [(162,2);(600,8)] c0 ccx /\
     S2N_KT_SAME S2N_KT_WALL ccx cx
     ==> S2N_KT_SAME S2N_CHV2_UNION c0e cx`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_UNION] THEN
  MATCH_MP_TAC S2N_KT_SAME_TRANS THEN
  EXISTS_TAC `c0:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_KT_SAME_TRANS THEN
  EXISTS_TAC `ccx:num` THEN ASM_REWRITE_TAC[]);;

let S2N_CHV2_CX_BYTES = prove
 (`!c0e cx p l.
     S2N_KT_SAME S2N_CHV2_UNION c0e cx /\
     S2N_KT_DISJ (p,l) S2N_CHV2_UNION /\ p + l <= 4280
     ==> s2n_elp_bytes_gcc13_O2 cx p l = s2n_elp_bytes_gcc13_O2 c0e p l`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_KT_BYTES_FROM_SAME THEN
  EXISTS_TAC `S2N_CHV2_UNION` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let S2N_CHV2_WORD8_OF_BYTES = prove
 (`!c k. word(c DIV 2 EXP (8 * k)):byte = word(s2n_elp_bytes_gcc13_O2 c k 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8; MULT_CLAUSES] THEN
  AP_TERM_TAC THEN REWRITE_TAC[MOD_MOD_REFL]);;

let S2N_CHV2_WORD64_OF_BYTES = prove
 (`!c k. word(c DIV 2 EXP (8 * k)):int64 =
         word(s2n_elp_bytes_gcc13_O2 c k 8)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  ONCE_REWRITE_TAC[GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_64] THEN
  AP_TERM_TAC THEN REWRITE_TAC[ARITH_RULE `64 = 8 * 8`; MOD_MOD_REFL]);;

(* the bit 2 of the byte and of the word of the connection *)

let S2N_CHV2_BIT2_BYTE_WORD = prove
 (`!n. bit 2 (word n:byte) <=> bit 2 (word n:int32)`,
  REWRITE_TAC[BIT_WORD; DIMINDEX_8; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHV2_WORD32_BYTES0 = prove
 (`!c. word(s2n_elp_bytes_gcc13_O2 c 0 4):int32 = word c`,
  GEN_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[EXP; DIV_1; MULT_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  GEN_REWRITE_TAC (RAND_CONV) [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHV2_WORD8_BYTES0 = prove
 (`!c. word(s2n_elp_bytes_gcc13_O2 c 0 1):byte = word c`,
  GEN_TAC THEN REWRITE_TAC[s2n_elp_bytes_gcc13_O2] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[EXP; DIV_1; MULT_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  GEN_REWRITE_TAC (RAND_CONV) [GSYM WORD_MOD_SIZE] THEN
  REWRITE_TAC[DIMINDEX_8] THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHV2_BIT2_KEEP = prove
 (`!a b:int32. word_and a (word S2N_CHV2_WORD_KEEP) =
               word_and b (word S2N_CHV2_WORD_KEEP)
               ==> (bit 2 a <=> bit 2 b)`,
  let l1 = WORD_BLAST
   `!a:int32. bit 2 (word_and a (word 4294897639)) <=> bit 2 a` in
  REWRITE_TAC[S2N_CHV2_WORD_KEEP] THEN REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM l1] THEN ASM_REWRITE_TAC[]);;

let S2N_CHV2_UNION0 = new_definition
 `S2N_CHV2_UNION0 : (num#num)list =
    APPEND [(128,34);(1896,4);(2752,840)] [(162,2);(600,8)]`;;

let S2N_CHV2_SAME_UNION0 = prove
 (`!c0e c0 ccx.
     S2N_KT_SAME [(128,34);(1896,4);(2752,840)] c0e c0 /\
     S2N_KT_SAME [(162,2);(600,8)] c0 ccx
     ==> S2N_KT_SAME S2N_CHV2_UNION0 c0e ccx`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_CHV2_UNION0] THEN
  MATCH_MP_TAC S2N_KT_SAME_TRANS THEN
  EXISTS_TAC `c0:num` THEN ASM_REWRITE_TAC[]);;

let S2N_CHV2_WORD32_EQ = prove
 (`!x y. s2n_elp_bytes_gcc13_O2 x 0 4 = s2n_elp_bytes_gcc13_O2 y 0 4
         ==> word x:int32 = word y`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM(SPEC `x:num` S2N_CHV2_WORD32_BYTES0)] THEN
  ONCE_REWRITE_TAC[GSYM(SPEC `y:num` S2N_CHV2_WORD32_BYTES0)] THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHV2_QUIC_BIT = prove
 (`!c0e ccx cx.
     S2N_KT_SAME S2N_CHV2_UNION0 c0e ccx /\
     S2N_KT_WORD cx = S2N_KT_WORD ccx /\
     ~bit 2 (word(s2n_elp_bytes_gcc13_O2 c0e 0 1):byte)
     ==> ~bit 2 (word cx:byte)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `s2n_elp_bytes_gcc13_O2 ccx 0 4 = s2n_elp_bytes_gcc13_O2 c0e 0 4`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KT_BYTES_FROM_SAME THEN
    EXISTS_TAC `S2N_CHV2_UNION0` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[S2N_CHV2_UNION0; APPEND; S2N_KT_DISJ] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> ASSUME_TAC(MATCH_MP S2N_CHV2_WORD32_EQ th)) THEN
  MP_TAC(SPECL [`word(s2n_elp_bytes_gcc13_O2 cx 0 4):int32`;
                `word(s2n_elp_bytes_gcc13_O2 ccx 0 4):int32`]
    S2N_CHV2_BIT2_KEEP) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `S2N_KT_WORD cx = S2N_KT_WORD ccx` THEN
    REWRITE_TAC[S2N_KT_WORD]; ALL_TAC] THEN
  REWRITE_TAC[S2N_CHV2_WORD32_BYTES0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_CHV2_WORD8_BYTES0]) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_CHV2_BIT2_BYTE_WORD]) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The state of the call: the equalities of the connection of the reachable  *)
(* state with that of the entry.                                             *)
(* ------------------------------------------------------------------------- *)

let s2n_chv2_tm_of (th:thm) = concl th;;

let S2N_CHV2_STAGE5 : tactic = fun (asl,w) ->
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
    is_conj c && s2n_chv2_head_is "S2N_KW_INV" (lhand c)) in
  let invth = REWRITE_RULE[S2N_KW_INV; S2N_KW_INV0] (CONJUNCT1 invc) in
  let inv0 = CONJUNCT1 invth in
  let same_wall = CONJUNCT1 inv0 and wkeep = CONJUNCT1(CONJUNCT2 inv0) in
  let same_u = MP (SPECL [c0e; c0; `ccx:num`; `cx:num`] S2N_CHV2_SAME_UNION)
                  (CONJ same_c0 (CONJ same_ccx same_wall)) in
  let same_e = MP (SPECL [c0e; c0; `ccx:num`] S2N_CHV2_SAME_UNION0)
                  (CONJ same_c0 same_ccx) in
  MAP_EVERY ASSUME_TAC [same_u; same_e; wkeep] (asl,w);;

(* i is one of the 20 types, and its relocated pointers *)

let S2N_CHV2_I20 = prove
 (`!i. i < 20
       ==> i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/
           i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/ i = 11 \/ i = 12 \/ i = 13 \/
           i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18 \/ i = 19`,
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* The if_missing functions: the leaf 1 (CBL1).                              *)
(* ------------------------------------------------------------------------- *)

let s2n_chv2_disj_tac =
  REWRITE_TAC[S2N_CHV2_UNION; S2N_KT_WALL; APPEND; S2N_KT_DISJ] THEN
  CONV_TAC NUM_REDUCE_CONV;;

(* the bytes (p,l) of cx are those of c0e (they are outside every range that *)
(* the parse, the stores and the callbacks write)                            *)

let S2N_CHV2_CXB (p:int) (l:int) : tactic =
  let pt = mk_small_numeral p and lt = mk_small_numeral l in
  SUBGOAL_THEN
   (subst [pt,`p:num`; lt,`l:num`]
     `s2n_elp_bytes_gcc13_O2 cx p l = s2n_elp_bytes_gcc13_O2 c0e p l`)
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CHV2_CX_BYTES THEN CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [s2n_chv2_disj_tac; CONV_TAC NUM_REDUCE_CONV];
    ALL_TAC];;

let S2N_CHV2_CBL1_RENEG : tactic =
  S2N_CHV2_CXB 2056 1 THEN
  fun (asl,w) ->
    let hh = s2n_chv2_hh asl in
    let gap = MP (SPEC_ALL (S2N_CHV2_GAP_RENEG ())) hh in
    (REWRITE_TAC[S2N_CHV2_WORD8_OF_BYTES] THEN ASM_REWRITE_TAC[] THEN
     ACCEPT_TAC gap) (asl,w);;

let S2N_CHV2_CBL1_QUIC : tactic =
  S2N_CHV2_CXB 8 8 THEN
  fun (asl,w) ->
    let hh = s2n_chv2_hh asl in
    let mq = CONJUNCTS(MP (SPEC_ALL S2N_CHV2_M_QUIC) hh) in
    let nz = el 0 mq and wd = el 1 mq and b2 = el 2 mq and q1 = el 3 mq in
    let same_e = s2n_chv2_find_asm asl (fun c ->
      c = `S2N_KT_SAME S2N_CHV2_UNION0 c0e ccx`) in
    let wk = s2n_chv2_find_asm asl (fun c -> c = `S2N_KT_WORD cx = S2N_KT_WORD
      ccx`) in
    let qb = MP (SPECL [`c0e:num`; `ccx:num`; `cx:num`] S2N_CHV2_QUIC_BIT)
                (CONJ same_e (CONJ wk b2)) in
    let ghs = CONJUNCTS hh in
    let rg = find (fun th ->
      concl th = `read (memory :> bytes (config,552)) s = xv`) ghs in
    let rf = find (fun th ->
      concl th = `read (memory :> bytes8 config) s = fflags`) ghs in
    let f0 = MATCH_MP S2N_CHV2_READ8_0 (CONJ rg (EQT_ELIM(NUM_REDUCE_CONV `1 <=
      552`))) in
    (* fflags = word(bytes xv 0 1) *)
    let fl = TRANS (SYM rf) f0 in
    (MATCH_MP_TAC S2N_KT_IM_LEAF_QUIC THEN
    MAP_EVERY EXISTS_TAC [`config:int64`; `fflags:byte`] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[S2N_CHV2_WORD64_OF_BYTES] THEN ASM_REWRITE_TAC[] THEN
      ACCEPT_TAC wd;
      ACCEPT_TAC nz;
      REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES;
                  LE_REFL];
      X_GEN_TAC `s':armstate` THEN DISCH_TAC THEN
      MP_TAC(MATCH_MP S2N_CHV2_READ8_0
        (CONJ (ASSUME `read (memory :> bytes (config:int64,552)) s' = xv`)
              (EQT_ELIM(NUM_REDUCE_CONV `1 <= 552`)))) THEN
      REWRITE_TAC[fl];
      ACCEPT_TAC qb;
      ACCEPT_TAC q1]) (asl,w);;

let S2N_CHV2_MFN_REWRITE : tactic =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && (match lhs c with
                     Comb(Var("mfn",_),_) -> true | _ -> false)
    then REWRITE_TAC[th] else NO_TAC);;

let S2N_CHV2_CBL1_CASE (j:int) : tactic =
  S2N_CHV2_MFN_REWRITE THEN
  (if j = 13 then MATCH_MP_TAC S2N_KT_IM_LEAF_RENEG THEN S2N_CHV2_CBL1_RENEG
   else if j = 14 then MATCH_ACCEPT_TAC S2N_KT_IM_LEAF_ERR
   else if j = 15 then S2N_CHV2_CBL1_QUIC
   else if j = 17 then MATCH_ACCEPT_TAC S2N_KT_IM_LEAF_EDI
   else if j = 19 then MATCH_ACCEPT_TAC S2N_KT_IM_LEAF_PSK
   else MATCH_MP_TAC S2N_KT_IM_LEAF_NOOP THEN CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHV2_CBL1_TAC_WITH (cases:tactic list) : tactic =
  S2N_CHV2_PRELUDE THEN S2N_CHV2_STAGE5 THEN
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

let S2N_CHV2_CBL1_TAC : tactic =
  S2N_CHV2_CBL1_TAC_WITH (map S2N_CHV2_CBL1_CASE (0--19));;

(* ------------------------------------------------------------------------- *)
(* The key exchange callbacks of the suites of the policy (the leaf 13).     *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n))
  ["data_s2n_ecdhe"; "data_s2n_tls13_kex"; "s2n_check_ecdhe";
   "s2n_check_tls13"; "s2n_kex_configure_noop";
   "s2n_cipher_suite__key_exchange_alg"];;

let s2n_chv2_kex_slots =
  [layout "data_s2n_ecdhe" + 24; layout "data_s2n_ecdhe" + 32;
   layout "data_s2n_tls13_kex" + 24; layout "data_s2n_tls13_kex" + 32];;

let S2N_CHV2_M_KEX_STMT =
  s2n_hsl_ch_mk_lemma []
   [`!i. i < val (ncs:int16)
         ==> ((s2n_sca_kex_gcc13_O2 ((csv:num->num) i) =
               word(pc + data_s2n_ecdhe) /\
               (fs:num->int64) i = word(pc + s2n_check_ecdhe)) \/
              (s2n_sca_kex_gcc13_O2 (csv i) = word(pc + data_s2n_tls13_kex) /\
               fs i = word(pc + s2n_check_tls13))) /\
             (fc:num->int64) i = word(pc + s2n_kex_configure_noop)`];;

let S2N_CHV2_ALL_ARR_EL = prove
 (`!(P:int64->bool) a n s i.
     ALL P (s2n_pol_arr a n s) /\ i < n
     ==> P (read (memory :> bytes64 (word_add a (word (8 * i)))) s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`P:int64->bool`; `s2n_pol_arr (a:int64) n s`] ALL_MEM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC
    `EL i (s2n_pol_arr (a:int64) n s)`) THEN
  SUBGOAL_THEN `MEM (EL i (s2n_pol_arr (a:int64) n s)) (s2n_pol_arr a n s)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEM_EL THEN
    ASM_REWRITE_TAC[CONJUNCT1(SPEC_ALL S2N_KT_POL_ARR)];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`n:num`; `a:int64`; `s:armstate`] S2N_KT_POL_ARR) THEN
  DISCH_THEN(MP_TAC o SPEC `i:num` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_CHV2_SCA_FIELD64 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 8 <= n
     ==> word(s2n_sca_field_gcc13_O2 d k 8):int64 =
         read (memory :> bytes64(word_add a (word k))) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `d:num`; `k:num`; `s:armstate`]
    S2N_CHV2_READ64) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[s2n_sca_field_gcc13_O2; s2n_elp_bytes_gcc13_O2]);;

let S2N_CHV2_SCA_W0 = prove
 (`~((word 0:byte) = word 30)`, CONV_TAC(DEPTH_CONV WORD_RED_CONV));;
let S2N_CHV2_EFFV_W0 = prove
 (`!csv svv i. s2n_sca_effv_gcc13_O2 (word 0) csv svv i = csv i`,
  REWRITE_TAC[s2n_sca_effv_gcc13_O2; S2N_CHV2_SCA_W0]);;

let S2N_CHV2_PC_NZ = prove
 (`!pc k. 0 < k /\ pc + k < 2 EXP 64 ==> ~(word(pc + k):int64 = word 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:int64->num` o check (fun th ->
    is_eq(concl th) && type_of(lhand(concl th)) = `:int64`)) THEN
  REWRITE_TAC[VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
  MP_TAC(SPECL [`pc + k`; `2 EXP 64`] MOD_LT) THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let s2n_chv2_fold th =
  CONV_RULE S2N_CHV2_NORM_CONV (REWRITE_RULE[GSYM WORD_ADD; GSYM ADD_ASSOC]
    th);;

let S2N_CHV2_KEX_I : tactic = fun (asl,w) ->
  let fc c = snd(find (fun (_,th) -> concl th = c) asl) in
  let lt = fc `i < val (ncs:int16)` in
  let gh = snd(find (fun (_,th) ->
      let c = concl th in
      is_forall c &&
      (let v,b = dest_forall c in
       is_imp b && is_conj(snd(dest_imp b)) &&
       (let h = lhand(snd(dest_imp b)) in
        is_eq h && rand h = mk_comb(`cs:num->int64`,v)))) asl) in
  let ghi = CONJUNCTS(MP (SPEC `i:num` gh) lt) in
  let cs_i = el 0 ghi and csv_i = el 1 ghi and kexf = el 3 ghi in
  let kexf' = REWRITE_RULE[S2N_CHV2_EFFV_W0] kexf in
  let slist = fc `s2n_pol_suite_list conn s =
                  s2n_pol_arr suites (val (ncs:int16)) s` in
  let eco = fc `s2n_pol_ecdhe_only pc conn s` in
  let eco' = REWRITE_RULE[s2n_pol_ecdhe_only; slist] eco in
  let ecoi = BETA_RULE(MATCH_MP S2N_CHV2_ALL_ARR_EL (CONJ eco' lt)) in
  let ecoi' = REWRITE_RULE[cs_i] ecoi in
  let fld = MP (SPECL [`(cs:num->int64) i`; `104`; `(csv:num->num) i`; `32`;
                       `s:armstate`] S2N_CHV2_SCA_FIELD64)
               (CONJ csv_i (EQT_ELIM(NUM_REDUCE_CONV `32 + 8 <= 104`))) in
  let kdef = REWRITE_CONV[s2n_sca_kex_gcc13_O2]
               `s2n_sca_kex_gcc13_O2 ((csv:num->num) i)` in
  let kex_rd = TRANS kdef fld in
  let pcb = fc `pc + 1221912 <= 2 EXP 64` in
  let nzk (k:int) =
    let kt = mk_small_numeral k in
    let t = mk_binary "<" (mk_binary "+" (`pc:num`,kt),`2 EXP 64`) in
    MP (SPECL [`pc:num`; kt] S2N_CHV2_PC_NZ)
       (CONJ (EQT_ELIM(NUM_REDUCE_CONV(mk_binary "<" (`0`,kt))))
             (MP (ARITH_RULE(mk_imp(`pc + 1221912 <= 2 EXP 64`,t))) pcb)) in
  let mk_case thx ebase =
    let kex_eq = TRANS kex_rd thx in
    let nz = REWRITE_RULE[GSYM kex_eq] (nzk ebase) in
    let kf = MP kexf' nz in
    let kf' = s2n_chv2_fold (REWRITE_RULE[kex_eq] kf) in
    (kex_eq, CONJUNCT1 kf', CONJUNCT2 kf') in
  let slot off t =
    subst [mk_small_numeral off,`off:num`; mk_small_numeral t,`t:num`]
      `read (memory :> bytes64 (word (pc + off))) s = word (pc + t)` in
  let getslot off t = fc (slot off t) in
  let eb = layout "data_s2n_ecdhe" and tb = layout "data_s2n_tls13_kex" in
  let ce = layout "s2n_check_ecdhe" and ct = layout "s2n_check_tls13"
  and cn = layout "s2n_kex_configure_noop" in
  let (d1,d2) = dest_disj (lhand w) in
  let finish (kex_eq,g1,g2) off24 off32 chk =
    let fs_eq = TRANS (SYM g1) (getslot off24 chk)
    and fc_eq = TRANS (SYM g2) (getslot off32 cn) in
    (CONJ kex_eq fs_eq, fc_eq) in
  (DISJ_CASES_THEN2
     (fun thA ->
       fun g ->
         let (c1,fcq) = finish (mk_case thA eb) (eb+24) (eb+32) ce in
         ACCEPT_TAC (CONJ (DISJ1 c1 d2) fcq) g)
     (fun thB ->
       fun g ->
         let (c2,fcq) = finish (mk_case thB tb) (tb+24) (tb+32) ct in
         ACCEPT_TAC (CONJ (DISJ2 d1 c2) fcq) g)
     ecoi') (asl,w);;

let S2N_CHV2_M_KEX = prove(S2N_CHV2_M_KEX_STMT,
  s2n_chv2_start [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_env;
                  s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  ELF_RELOCATED_TAC ~defs:[s2n_srv_env_relocated]
    ~select:(elf_slots_at s2n_chv2_kex_slots) THEN
  RULE_ASSUM_TAC s2n_chv2_slot_norm THEN
  RULE_ASSUM_TAC(CONV_RULE S2N_CHV2_NORM_CONV) THEN
  SUBGOAL_THEN `s2n_pol_suite_list conn s =
                s2n_pol_arr suites (val (ncs:int16)) s` ASSUME_TAC THENL
   [REWRITE_TAC[s2n_pol_suite_list; s2n_pol_cp; s2n_policy_of; LET_DEF;
                LET_END_DEF] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN S2N_CHV2_KEX_I);;

(* ------------------------------------------------------------------------- *)
(* The contracts of the key exchange callbacks of the suites: for any        *)
(* contents c1 and c2, any region (xa,0) and any suites whose key exchange   *)
(* is that of ECDHE or of TLS 1.3 and whose callbacks are those of the       *)
(* library for them.                                                         *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n)) ["S2N_TLS12"];;

let S2N_CHV2_K8_GEN = prove
 (`!pc tga tlsb ea el ev xa conn c1 c2 nn (kex:num->int64) (fs:num->int64)
    (fc:num->int64) (eff:num->int64) (effv:num->num).
     (!i. i < nn
          ==> ((kex i = word(pc + data_s2n_ecdhe) /\
                fs i = word(pc + s2n_check_ecdhe)) \/
               (kex i = word(pc + data_s2n_tls13_kex) /\
                fs i = word(pc + s2n_check_tls13))) /\
              fc i = word(pc + s2n_kex_configure_noop))
     ==> ?(r:num->int32) (b:num->byte) (cr:num->int32).
          !i. i < nn
              ==> (~(kex i = word 0) /\ ~(fs i = word 0)
                   ==> s2n_kex_supported_callback_contract_gcc13_O2 (fs i)
                        512 pc tga tlsb ea el ev (eff i) (effv i) conn c1 c2
                        xa 0 0 (r i) (b i)) /\
                  (~(kex i = word 0) /\ ~(fc i = word 0)
                   ==> s2n_kex_configure_callback_contract_gcc13_O2 (fc i)
                        512 pc tga tlsb ea el ev (eff i) (effv i) conn c1 c2
                        xa 0 0 (cr i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `\i:num. word 0:int32` THEN
  EXISTS_TAC `\i:num. if (kex:num->int64) i = word((pc:num) + data_s2n_ecdhe)
    /\
                         (fs:num->int64) i = word(pc + s2n_check_ecdhe)
                      then (if word((c1:num) DIV 2 EXP (8 * 596)):int64 = word
                        0
                            then word 0 else word 1):byte
                      else (if S2N_TLS12 <
                               val(s2n_connection_protocol_version_gcc13_O2
                                    (word(c1 DIV 2 EXP (8 * 159)))
                                    (word(c1 DIV 2 EXP (8 * 88)))
                                    (word(c1 DIV 2 EXP (8 * 157)))
                                    (word(c1 DIV 2 EXP (8 * 158))))
                            then word 1 else word 0):byte` THEN
  EXISTS_TAC `\i:num. word 0:int32` THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "dj") (LABEL_TAC "fcn")) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN CONJ_TAC THENL
   [DISCH_THEN(K ALL_TAC) THEN
    ASM_CASES_TAC `(kex:num->int64) (i:num) = word((pc:num) + data_s2n_ecdhe)
      /\
                   (fs:num->int64) i = word(pc + s2n_check_ecdhe)` THENL
     [ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC S2N_KR_CHECK_ECDHE;
      ASM_REWRITE_TAC[] THEN
      USE_THEN "dj" (DISJ_CASES_THEN2
        (fun a -> FIRST_X_ASSUM(fun na ->
           if is_neg(concl na) && dest_neg(concl na) = concl a
           then CONTR_TAC(MP (NOT_ELIM na) a) else NO_TAC))
        (fun q -> ASM_REWRITE_TAC[q] THEN MATCH_ACCEPT_TAC
          S2N_KR_CHECK_TLS13))];
    DISCH_THEN(K ALL_TAC) THEN
    ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC S2N_KR_KEX_CONFIGURE_NOOP]);;

(* ------------------------------------------------------------------------- *)
(* The key exchange callbacks of the suites of the policy: the leaf 13.      *)
(* ------------------------------------------------------------------------- *)

let s2n_chv2_cb_base_hh hh =
  CONJ (CONJUNCT1 hh) (CONJUNCT1(CONJUNCT2 hh));;

(* as s2n_chv2_leaf_inst, with the invariant given *)
let s2n_chv2_leaf_inst_hh (lem:thm) (hh:thm) (asl:(string*thm) list) : thm =
  let t1 = MP (SPEC_ALL lem) hh in
  let t2 = SPECL s2n_chv2_leaf_args t1 in
  let dec = s2n_chv2_find_asm asl (fun c ->
    try lhand c = `s2n_get_client_hello_gcc13_O2 (l:byte list)` && is_eq c
    with Failure _ -> false) in
  let t3 = MP t2 dec in
  let t4 = SPEC `c0:num` t3 in
  let par = s2n_chv2_find_asm asl (s2n_chv2_head_is "S2N_CHV2_PARSED") in
  let t5 = MP t4 par in
  let e1 = s2n_chv2_find_asm asl (fun c -> is_eq c && lhand c = `cci:num`) in
  let e2 = s2n_chv2_find_asm asl (fun c -> is_eq c && lhand c = `ccx:num`) in
  let e3 = s2n_chv2_find_asm asl (fun c ->
    is_eq c && rand c = `s2n_elp_bytes_gcc13_O2 ccx 2808 704`) in
  let ptv = lhand(concl e3) in
  let t6 = SPECL [`cci:num`; `ccx:num`; ptv] t5 in
  MP t6 (end_itlist CONJ [e1;e2;e3]);;

let S2N_CHV2_STAGE1_13 : tactic =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  X_GEN_TAC `c0:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  DISCH_TAC THEN
  X_GEN_TAC `m':num` THEN X_GEN_TAC `ccp:num` THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS);;

let S2N_CHV2_EFFV_ID = prove
 (`!(av:byte) (csv:num->num) i. s2n_sca_effv_gcc13_O2 av csv csv i = csv i`,
  REWRITE_TAC[s2n_sca_effv_gcc13_O2; COND_ID]);;

let S2N_CHV2_CBL13_TAC : tactic =
  S2N_CHV2_STAGE1_13 THEN
  REWRITE_TAC[S2N_CHV2_EFFV_ID] THEN
  (fun (asl,w) ->
    let hh = s2n_chv2_hh asl in
    let hhb = s2n_chv2_cb_base_hh hh in
    let kex = MP (SPEC_ALL S2N_CHV2_M_KEX) hhb in
    let app = find_term (fun t ->
      is_comb t &&
      (try fst(dest_const(fst(strip_comb t))) =
             "s2n_kex_supported_callback_contract_gcc13_O2"
       with Failure _ -> false) &&
      length(snd(strip_comb t)) = 18) w in
    let args = snd(strip_comb app) in
    let nn = `val (ncs:int16)` in
    let kexf = `\i:num. s2n_sca_kex_gcc13_O2 ((csv:num->num) i)` in
    let fsf = `fs:num->int64` and fcf = `fc:num->int64` in
    let efff = `\i:num. s2n_sca_eff_gcc13_O2 (vact:byte) (cs:num->int64)
                          (csv:num->num) i` in
    let effvf = `\i:num. (csv:num->num) i` in
    let inst = BETA_RULE(ISPECL [el 2 args; el 3 args; el 4 args; el 5 args;
        el 6 args; el 7 args; el 13 args; el 10 args; el 11 args; el 12 args;
        nn; kexf; fsf; fcf; efff; effvf] S2N_CHV2_K8_GEN) in
    let res = MP inst kex in
    (X_CHOOSE_THEN `r8:num->int32` (X_CHOOSE_THEN `b8:num->byte`
       (X_CHOOSE_THEN `cr8:num->int32` ASSUME_TAC)) res THEN
     MAP_EVERY EXISTS_TAC [`r8:num->int32`; `b8:num->byte`;
                           `cr8:num->int32`] THEN
     DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC) (asl,w));;

(* ------------------------------------------------------------------------- *)
(* The model of the allocator for the callbacks: the model of the entry with *)
(* the connection and the configuration carved out (the group B04), with the *)
(* block of the message carved out too (regions2 of the chain).              *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_ALL_SUB = prove
 (`!(A:int64#num) (W:int64#num) (L:(int64#num)list).
     contained A W /\ ALL (nonoverlapping W) L
     ==> ALL (nonoverlapping A) L`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`FST(W:int64#num)`; `SND(W:int64#num)`;
                   `FST(h:int64#num)`; `SND(h:int64#num)`;
                   `FST(A:int64#num)`; `SND(A:int64#num)`;
                   `FST(h:int64#num)`; `SND(h:int64#num)`]
                  NONOVERLAPPING_SUBREGIONS) THEN
     REWRITE_TAC[PAIR; CONTAINED_REFL] THEN
     DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_CHV2_P0_SUB = prove
 (`contained (word 0:int64,1) (word 0:int64,4096)`,
  REWRITE_TAC[CONTAINED_QFREE; WORD_SUB_REFL; VAL_WORD_0; DIMINDEX_64] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CHV2_CARVE_INST =
  SPECL [`regions0:(int64#num)list`; `align:num`;
         `heap_repr0:H->armstate->bool`; `live0:H->(int64#num)list`;
         `alloc:H->num->int64#H`; `free:H->int64->H`;
         `imp "malloc":int64`; `imp "free":int64`; `ea:int64`; `el:num`;
         `ev:num`; `sk:num`; `conn:int64`; `config:int64`; `h:H`;
         `s:armstate`]
       S2N_HCH_CARVE;;

let S2N_CHV2_APART_DEFS =
  [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_srv_int_core; s2n_int_heap;
   s2n_srv_heap; s2n_srv_apart_fixed; s2n_srv_apart_stack; ALLPAIRS;
   LET_DEF; LET_END_DEF];;

let S2N_CHV2_M_MODEL_STMT =
  s2n_hsl_ch_mk_lemma []
   [`0 < val(word_sub (wc:int32) (rc:int32))
     ==> allocator_model
          (alloc_ib_carve (FST ((alloc:H->num->int64#H) (h:H)
                                 (val(word_sub wc rc))))
             (val(word_sub wc rc))
             (s2n_hsee_carves [(conn:int64),4280; (config:int64),552]
                              (regions0:(int64#num)list)))
          (align:num)
          (alloc_ib_repr
             (s2n_hsee_carves_repr (heap_repr0:H->armstate->bool)
                (live0:H->(int64#num)list) [conn,4280; config,552])
             (s2n_hsee_carves_live live0 [conn,4280; config,552])
             (FST (alloc h (val(word_sub wc rc)))) (val(word_sub wc rc)))
          (alloc_ib_live (s2n_hsee_carves_live live0
                            [conn,4280; config,552])
             (FST (alloc h (val(word_sub wc rc)))))
          alloc (free:H->int64->H)`];;

let S2N_CHV2_M_MODEL = prove(S2N_CHV2_M_MODEL_STMT,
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
  STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s2n_hsee_carves [(conn:int64),4280; (config:int64),552]
                    (regions0:(int64#num)list)`;
                 `align:num`;
                 `s2n_hsee_carves_repr (heap_repr0:H->armstate->bool)
                    (live0:H->(int64#num)list) [conn,4280; config,552]`;
                 `s2n_hsee_carves_live (live0:H->(int64#num)list)
                   [(conn:int64),4280; (config:int64),552]`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`;
                 `FST ((alloc:H->num->int64#H) (h:H) (val(word_sub (wc:int32)
                   (rc:int32))))`;
                 `val(word_sub (wc:int32) (rc:int32))`] ALLOC_IB_MODEL) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN ACCEPT_TAC);;

let S2N_CHV2_M_NPOS_STMT =
  s2n_hsl_ch_mk_lemma [] [`0 < val(word_sub (wc:int32) (rc:int32))`];;

(* ------------------------------------------------------------------------- *)
(* The receive callbacks of the types: the leaf 0 (CBL0).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_HELLO_NONEMPTY = prove
 (`!l ch rest. s2n_get_client_hello_gcc13_O2 l = SOME(ch,rest) ==> ~(l = [])`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `s2n_get_client_hello_gcc13_O2 l =
               SOME(ch:tls_client_hello,rest:byte list)` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[s2n_get_client_hello_gcc13_O2; tls_get_u16] THEN
  REWRITE_TAC[tls_get_bytes; LENGTH; ARITH_RULE `~(2 <= 0)`; COND_CLAUSES;
              tls_bind; distinctness "option"]);;

(* a lemma whose antecedent is the invariant and the ghost equations (with  *)
(* the map of the configuration or without it)                               *)
let s2n_chv2_mp_hh (th:thm) (hh:thm) : thm =
  try MP th hh with Failure _ -> MP th (s2n_chv2_cb_base_hh hh);;

let S2N_CHV2_M_CONN_STMT =
  s2n_hsl_ch_mk_lemma [] [`~(conn:int64 = word 0)`];;
let S2N_CHV2_M_CONN = prove(S2N_CHV2_M_CONN_STMT,
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; LET_DEF;
                  LET_END_DEF] THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* an instance lemma (with the allocator model and the facts as antecedent)  *)
(* at the goal: the variables of the lemma that the conclusion does not      *)
(* mention are given by extra                                                *)

let S2N_CHV2_USE (th:thm) (extra:(string*term) list) (goal:term) : thm =
  let th0 = SPEC_ALL th in
  let _,con0 = dest_imp(concl th0) in
  let (_,_,tyi) = term_match [] con0 goal in
  let th1 = INST_TYPE tyi th0 in
  let _,con1 = dest_imp(concl th1) in
  let (_,tmj,_) = term_match [] con1 goal in
  let fvs = frees(concl th1) in
  let ex = map (fun (n,t) -> (t, find (fun v -> fst(dest_var v) = n) fvs))
               extra in
  INST (tmj @ ex) th1;;

(* the allocator model of the message carved out, and the length of the     *)
(* message                                                                   *)

let S2N_CHV2_NPOS_TAC : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let ne_conn = s2n_chv2_mp_hh (SPEC_ALL S2N_CHV2_M_CONN) hh in
  let bl0 = find (fun th -> match concl th with
      Comb(Comb(Const("==>",_),_),
           Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
        Comb(Comb(Const(":>",_),_),Comb(Const("bytelist",_),_))),_)),
        Var("l",_))) -> true | _ -> false) (CONJUNCTS hh) in
  let bl = MP bl0 ne_conn in
  let len = CONJUNCT1(REWRITE_RULE[READ_BYTELIST_EQ_BYTES] bl) in
  let dec = s2n_chv2_find_asm asl (fun c ->
    try lhand c = `s2n_get_client_hello_gcc13_O2 (l:byte list)` && is_eq c
    with Failure _ -> false) in
  let ne = MATCH_MP S2N_CHV2_HELLO_NONEMPTY dec in
  (SUBGOAL_THEN `0 < val(word_sub (wc:int32) (rc:int32))` ASSUME_TAC THENL
    [MP_TAC ne THEN REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN MP_TAC len THEN
     ARITH_TAC;
     ALL_TAC]) (asl,w);;

let S2N_CHV2_MODEL_FACT : tactic = fun (asl,w) ->
  let hh = s2n_chv2_hh asl in
  let npos = s2n_chv2_find_asm asl (fun c ->
    c = `0 < val(word_sub (wc:int32) (rc:int32))`) in
  let mdl = MP (s2n_chv2_mp_hh (SPEC_ALL S2N_CHV2_M_MODEL) hh) npos in
  ASSUME_TAC mdl (asl,w);;

let S2N_CHV2_REWRITE_RECVX : tactic =
  FIRST_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && (match lhs c with
                     Comb(Var("recvx",_),_) -> true | _ -> false)
    then REWRITE_TAC[th] else NO_TAC);;

(* the instance lemma of the type j: the antecedents are the link of the     *)
(* data with the table of the summary and the allocator model                *)

let S2N_CHV2_EXTRA = ["align",`align:num`; "alloc",`alloc:H->num->int64#H`;
                      "free",`free:H->int64->H`];;

let S2N_CHV2_USE_TAC (th:thm) (extra:(string*term) list) : tactic =
  fun (asl,w) -> MATCH_MP_TAC (S2N_CHV2_USE th extra w) (asl,w);;

let S2N_CHV2_LINK_TAC : tactic =
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN REFL_TAC;;

let S2N_CHV2_MODEL_ACCEPT : tactic =
  FIRST_ASSUM(fun th ->
    if (try fst(dest_const(fst(strip_comb(concl th)))) = "allocator_model"
        with Failure _ -> false) then ACCEPT_TAC th else NO_TAC);;


(* ------------------------------------------------------------------------- *)
(* Reads of the second region and of the data segment in the states of the   *)
(* callbacks (the states that have the contents xv and dv).                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CHV2_READ32 = prove
 (`!(a:int64) n d k s.
     read (memory :> bytes(a,n)) s = d /\ k + 4 <= n
     ==> read (memory :> bytes32 (word_add a (word k))) s =
         word(s2n_elp_bytes_gcc13_O2 d k 4)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `d:num`; `k:num`; `4`; `s:armstate`]
    S2N_KT_G_BYTES_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`word_add (a:int64) (word k)`; `s:armstate`]
    (INST_TYPE [`:32`,`:N`] (GEN_ALL(REWRITE_RULE[]
      (SPEC_ALL(prove(`!(a:int64) s. val(read (memory :> bytes32 a) s) =
                       read (memory :> bytes(a,4)) s`,
        REWRITE_TAC[READ_COMPONENT_COMPOSE; BYTES32_WBYTES; VAL_READ_WBYTES;
                    DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[]))))))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM WORD_VAL] THEN ASM_REWRITE_TAC[]);;

let S2N_CHV2_STATE_REGION = prove
 (`!pc xa xl xv dv s.
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s
     ==> read (memory :> bytes(xa,xl)) s = xv /\
         read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s =
           dv`,
  REWRITE_TAC[s2n_cdx_state_gcc13_O2] THEN MESON_TAC[]);;

let S2N_CHV2_STATE_CFG32_0 = prove
 (`!pc (config:int64) xv dv s.
     s2n_cdx_state_gcc13_O2 pc config 552 xv dv s
     ==> read (memory :> bytes32 config) s =
         word(s2n_elp_bytes_gcc13_O2 xv 0 4)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP S2N_CHV2_STATE_REGION) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`config:int64`; `552`; `xv:num`; `0`; `s:armstate`]
    S2N_CHV2_READ32) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN
  DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC);;

let S2N_CHV2_STATE_CFG64 = prove
 (`!pc (config:int64) xv dv s k.
     s2n_cdx_state_gcc13_O2 pc config 552 xv dv s /\ k + 8 <= 552
     ==> read (memory :> bytes64 (word_add config (word k))) s =
         word(s2n_elp_bytes_gcc13_O2 xv k 8)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP S2N_CHV2_STATE_REGION) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`config:int64`; `552`; `xv:num`; `k:num`; `s:armstate`]
    S2N_CHV2_READ64) THEN
  ASM_REWRITE_TAC[]);;

let S2N_CHV2_STATE_CFG32 = prove
 (`!pc (config:int64) xv dv s k.
     s2n_cdx_state_gcc13_O2 pc config 552 xv dv s /\ k + 4 <= 552
     ==> read (memory :> bytes32 (word_add config (word k))) s =
         word(s2n_elp_bytes_gcc13_O2 xv k 4)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP S2N_CHV2_STATE_REGION) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`config:int64`; `552`; `xv:num`; `k:num`; `s:armstate`]
    S2N_CHV2_READ32) THEN
  ASM_REWRITE_TAC[]);;

(* a byte of the data segment of the library in two states with the same    *)
(* contents dv                                                              *)

let S2N_CHV2_STATE_DATA8 = prove
 (`!pc xa xl xv dv s s' k.
     s2n_cdx_state_gcc13_O2 pc xa xl xv dv s' /\
     read (memory :> bytes(word(pc + libs2n_data),libs2n_data_size)) s = dv /\
     k + 1 <= libs2n_data_size
     ==> read (memory :> bytes8 (word(pc + (libs2n_data + k)))) s' =
         read (memory :> bytes8 (word(pc + (libs2n_data + k)))) s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `word(pc + (libs2n_data + k)):int64 =
    word_add (word(pc + libs2n_data)) (word k)`
  SUBST1_TAC THENL [REWRITE_TAC[GSYM WORD_ADD; ADD_ASSOC]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP S2N_CHV2_STATE_REGION) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`word(pc + libs2n_data):int64`; `libs2n_data_size:num`;
    `dv:num`;
                `k:num`; `s:armstate`] S2N_CHV2_READ8) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`word(pc + libs2n_data):int64`; `libs2n_data_size:num`;
    `dv:num`;
                `k:num`; `s':armstate`] S2N_CHV2_READ8) THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Facts of the configuration and the connection at the entry that the       *)
(* callbacks read: the flags of the configuration (no tickets, no maximum    *)
(* fragment length), the sizes of the protocols of the connection and of the *)
(* cookie (empty).                                                           *)
(* ------------------------------------------------------------------------- *)

let () = List.iter (fun n -> ignore(layout n))
  ["s2n_connection__cookie__data"; "s2n_connection__cookie__size";
   "s2n_connection__application_protocols_overridden__size"];;

let S2N_CHV2_M_CFG_STMT =
  s2n_hsl_ch_mk_lemma []
   [`~bit 0 (fflags:byte)`; `~bit 4 (fflags:byte)`;
    `word(s2n_elp_bytes_gcc13_O2 c0e
          s2n_connection__application_protocols_overridden__size 4):int32 =
     word 0`;
    `word(s2n_elp_bytes_gcc13_O2 c0e s2n_connection__cookie__data 8):int64 =
     word 0`;
    `word(s2n_elp_bytes_gcc13_O2 c0e s2n_connection__cookie__size 4):int32 =
     word 0`];;

let S2N_CHV2_M_CFG = prove(S2N_CHV2_M_CFG_STMT,
  S2N_KT_G_START [s2n_srv_inv_pend_in; s2n_srv_mem_in; s2n_cfg_rel;
                  s2n_cfg_ok; LET_DEF; LET_END_DEF] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `4048`; `s:armstate`]
      S2N_CHV2_READ32) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(fun a ->
      if concl a = `read (memory :> bytes32 (word_add conn
          (word 4048))) s = word 0` then ACCEPT_TAC(TRANS (SYM th) a)
      else NO_TAC));
    MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `4064`; `s:armstate`]
      S2N_CHV2_READ64) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(fun a ->
      if concl a = `read (memory :> bytes64 (word_add conn
          (word 4064))) s = word 0` then ACCEPT_TAC(TRANS (SYM th) a)
      else NO_TAC));
    MP_TAC(SPECL [`conn:int64`; `4280`; `c0e:num`; `4072`; `s:armstate`]
      S2N_CHV2_READ32) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC];
                    ALL_TAC] THEN
    DISCH_THEN(fun th -> FIRST_X_ASSUM(fun a ->
      if concl a = `read (memory :> bytes32 (word_add conn
          (word 4072))) s = word 0` then ACCEPT_TAC(TRANS (SYM th) a)
      else NO_TAC))]);;
