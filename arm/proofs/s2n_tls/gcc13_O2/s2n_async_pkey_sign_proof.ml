(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_async_pkey_sign_spec.ml: the cases of the     *)
(* size of the signatures and of the allocation are split before the         *)
(* simulation, and those of the signing and of the callback after their      *)
(* calls. The heap is handled with the tactics of utils/alloc_call.ml as in  *)
(* s2n_ecc_evp_compute_shared_secret_proof.ml (whose helpers these are       *)
(* copies of): s2n_alloc and s2n_free through the heap, s2n_pkey_size,       *)
(* s2n_pkey_sign and the callback s2n_tls13_write_signature (with its        *)
(* outcomes merged and its frame made unconditional) as plain calls of the   *)
(* image, outside the owned regions.                                         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_async_pkey_sign_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_ASYNC_PKEY_SIGN_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_async_pkey_sign"];;

(* ------------------------------------------------------------------------- *)
(* The 32-bit arguments of a call, from the 64-bit registers (as in          *)
(* s2n_ecc_evp_compute_shared_secret_proof.ml), without the double zero      *)
(* extensions of the copies through 64-bit registers.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_APS_WREGS_TAC sv =
  let regs = [`X0`,`W0`; `X1`,`W1`; `X2`,`W2`; `X3`,`W3`] in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    let c = concl th in
    try
      let l,r = dest_eq c in
      let rc,s = dest_comb l in
      if s <> sv then fail() else
      let x = rand rc in
      let w = assoc x regs in
      let t =
        match r with
          Comb(Const("word_zx",_),t) when type_of t = `:int32` -> t
        | Comb(Const("word",_),n) when is_numeral n ->
            mk_comb(`word:num->int32`,n)
        | _ -> fail() in
      let t = rhs(concl(REWRITE_CONV[WORD_ZX_ZX_32_64] t)) in
      let goal = mk_eq(list_mk_comb(`read:(armstate,int32)component->
                                     armstate->int32`,[w;sv]),t) in
      SUBGOAL_THEN goal ASSUME_TAC THENL
       [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        REWRITE_TAC[th; WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
        ALL_TAC]
    with Failure _ -> ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The frame with stack regions at symbolic offsets, in the tactics of       *)
(* utils/alloc_call.ml (ALLOC_SUBSUMED_TAC, ALLOC_REBASE_TAC and             *)
(* ALLOC_FINAL_STATE_TAC, copied with that leaf).                            *)
(* ------------------------------------------------------------------------- *)

let S2N_APS_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let t = list_mk_icomb "word_sub" [a;b] in
        let fvs = filter (fun v -> type_of v = `:int64` || type_of v = `:num`)
                    (frees t) in
        let t0 = subst (map (fun v -> (if type_of v = `:num` then `0`
                                       else `word 0:int64`),v) fvs) t in
        let dth = DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV) t0 in
        let d = rand(rhs(concl dth)) in
        let eth = prove(mk_eq(t,mk_comb(`word:num->int64`,d)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ARITH_TAC
    | _ -> failwith "S2N_APS_CONTAINED_TAC");;

(* The region (word_sub sp (word 208),208) of the callback inside the stack  *)
(* region of the callees, and its containment for the frame                  *)

let S2N_APS_WS_INSIDE = prove
 (`!(sp:int64) sk.
     sk + 224 <= 2 EXP 64
     ==> contained (word_sub sp (word 208),208)
                   (word_sub sp (word(sk + 224)),sk + 224)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_sub sp (word 208)) (word_sub sp (word(sk + 224))):int64 =
    word(sk + 16)`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(sk + 16) MOD 2 EXP 64 = sk + 16` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `sk + 224 <= 2 EXP 64` THEN
    ARITH_TAC;
    ARITH_TAC]);;

let S2N_APS_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_APS_CONTAINED_TAC ORELSE
     (W(fun (asl,w) ->
        MATCH_MP_TAC CONTAINED_TRANS THEN
        MAP_EVERY EXISTS_TAC
        [`word_sub stackpointer (word(sk + 224)):int64`; `sk + 224`] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC S2N_APS_WS_INSIDE THEN
          UNDISCH_TAC `(sk + 224) + 176 <= 2 EXP 64` THEN ARITH_TAC;
          S2N_APS_CONTAINED_TAC]))) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_APS_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_APS_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_APS_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_APS_ALLOC_SUBSUMED_TAC idem_th) in
    let tc_th = MATCH_MP SUBSUMED_FOR_SEQ
                  (CONJ idem_th (CONJ (sub t) (sub c))) in
    let seq_th = MATCH_MP SEQ_INTRO (CONJ tr_th c_th) in
    let fth = MP (SPECL [sb; sv'] (REWRITE_RULE[subsumed] tc_th)) seq_th in
    let lth = BETA_RULE(ISPECL [step; mk_abs(sp,q); f; sb; sv']
                               EVENTUALLY_REBASE) in
    (MATCH_MP_TAC lth THEN
     CONJ_TAC THENL [ACCEPT_TAC fth; ALL_TAC] THEN
     CONJ_TAC THENL [ACCEPT_TAC idem_th; ALL_TAC] THEN
     REPEAT(FIRST_X_ASSUM(K ALL_TAC o check
       (fun th -> concl th = concl tr_th)))) gl;;

let S2N_APS_ALLOC_FINAL_STATE_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_APS_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees inside the stack region.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_APS_SUB_NONOV = prove
 (`(!a n b m c k.
      contained (b,m) (a:int64,n) /\ nonoverlapping (a,n) (c:int64,k)
      ==> nonoverlapping (b,m) (c,k)) /\
   (!a n b m l:(int64#num)list.
      contained (b,m) (a:int64,n) /\ ALL (nonoverlapping (a,n)) l
      ==> ALL (nonoverlapping (b,m)) l)`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(a:int64,n:num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN ASM_MESON_TAC[]]);;

let S2N_APS_SUBREGION_WITH_TAC cth (a,n) =
  let r1,r2 = CONJ_PAIR S2N_APS_SUB_NONOV in
  let reg = mk_pair(a,n) in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    match concl th with
      Comb(Comb(Const("nonoverlapping",_),r),_) when r = reg ->
        ASSUME_TAC(MATCH_MP r1 (CONJ cth th))
    | Comb(Comb(Const("nonoverlapping",_),_),r) when r = reg ->
        ASSUME_TAC(ONCE_REWRITE_RULE[NONOVERLAPPING_SYM]
          (MATCH_MP r1 (CONJ cth (ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th))))
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_)
        when r = reg ->
        ASSUME_TAC(MATCH_MP r2 (CONJ cth th))
    | _ -> ALL_TAC) ths);;

let S2N_APS_SUBREGION_TAC (b,m) (a,n) d =
  let cth = prove
   (list_mk_comb(`contained:int64#num->int64#num->bool`,
                 [mk_pair(b,m); mk_pair(a,n)]),
    MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    SUBGOAL_THEN (mk_eq(list_mk_icomb "word_sub" [b;a],
                        mk_comb(`word:num->int64`,mk_small_numeral d)))
     SUBST1_TAC THENL
     [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC) in
  S2N_APS_SUBREGION_WITH_TAC cth (a,n);;

(* ------------------------------------------------------------------------- *)
(* The fields of the blob on the stack in the postconditions of the callees  *)
(* (word_add (word_add stackpointer (word 96)) (word 8)) in the form of the  *)
(* loads (word_add stackpointer (word 104)).                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_APS_SP_ADDR_CONV =
  let th = prove
   (`!x:int64 a b. word_add (word_add x (word a)) (word b) =
                   word_add x (word(a + b))`,
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_add",_),
                Comb(Comb(Const("word_add",_),(Var("stackpointer",_) as x)),
                     Comb(Const("word",_),a))),
           Comb(Const("word",_),b))
        when is_numeral a && is_numeral b ->
        CONV_RULE(RAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))
          (ISPECL [x;a;b] th)
    | _ -> failwith "S2N_APS_SP_ADDR_CONV";;

let S2N_APS_SP_NORM_TAC =
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_APS_SP_ADDR_CONV));;

(* A disjunction about the state sv among the assumptions: the cases.       *)

let S2N_APS_STATE_CASES_TAC sv =
  TRY(FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o
        check (fun th -> is_disj(concl th) && vfree_in sv (concl th))));;

(* The stack region of the statement, (word_sub sp (word sk),sk + k), which  *)
(* ALLOC_STACK_TAC splits when it is the first region of a nonoverlapping.   *)

let S2N_APS_IS_STACK tm =
  can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm;;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml.          *)
(* ------------------------------------------------------------------------- *)

let S2N_APS_FRAME_SPLIT_CONV =
  let mem_tm = `memory:(armstate,int64->byte)component` in
  let rec leaves tm =
    match tm with
      Comb(Comb(Const(",,",_),a),b) -> a::leaves b
    | _ -> [tm] in
  let rec spine k tm =
    if k = 1 then REFL tm else
    let l,t = dest_binop seq_armstate tm in
    let th = spine (k - 1) t in
    let r,s = dest_binop seq_armstate (rhs(concl th)) in
    TRANS (AP_TERM (mk_comb(seq_armstate,l)) th)
          (ISPECL [l;r;s] SEQ_ASSOC) in
  let canon = REWRITE_CONV[MAP; MAYCHANGE; SEQ_ID; GSYM SEQ_ASSOC] in
  fun tm ->
    let rec split n l =
      match l with
        h::t -> if free_in mem_tm h then n,l else split (n + 1) t
      | [] -> failwith "FRAME_SPLIT_CONV: no memory in the frame" in
    let n,suf = split 0 (leaves tm) in
    if n = 0 then failwith "FRAME_SPLIT_CONV: no registers" else
    let th_split = spine n tm in
    let s = rand(rhs(concl th_split)) in
    let m = match suf with
        [d] -> d
      | [Comb(Const("MAYCHANGE",_),l1);
         Comb(Const("MAYCHANGE",_) as mc,
              Comb(Comb(Const("MAP",_),_) as mf,rl))] ->
          let bs = map (fun c -> rand(rand c)) (dest_list l1) in
          mk_comb(mc,mk_comb(mf,itlist mk_cons bs rl))
      | _ -> failwith "FRAME_SPLIT_CONV: unexpected memory part" in
    let th_m = if m = s then REFL s else TRANS (canon s) (SYM(canon m)) in
    TRANS th_split (AP_TERM (rator(rhs(concl th_split))) th_m);;

let S2N_APS_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_APS_FRAME_SPLIT_CONV tm in
  let r,m = dest_binop seq_armstate (rhs(concl sth)) in
  let uth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] r in
  let r' = rhs(concl uth) in
  let rr' =
    prove(mk_eq(mk_binop seq_armstate r' r',r'),MAYCHANGE_IDEMPOT_TAC) in
  let rr = SUBS[SYM uth] rr' in
  let mm = ISPEC (rand(rand m)) MAYCHANGE_REGIONS_IDEMPOT in
  let sw = SYM(SUBS[SYM uth] (REGIONS_SWAP_RULE r' m)) in
  let th = SUBS[SYM sth]
    (MATCH_MP SEQ_IDEMPOT_SPLIT (CONJ rr (CONJ mm sw))) in
  alloc_frame_idempot_cache := (tm,th)::(!alloc_frame_idempot_cache); th;;

let S2N_APS_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_APS_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_APS_FINAL_TAC sv =
  S2N_APS_IDEMPOT_TAC THEN S2N_APS_ALLOC_FINAL_STATE_TAC sv;;

let S2N_APS_STACK_BOUND = prove
 (`!(sp:int64) sk k a n.
     nonoverlapping (word_sub sp (word sk),sk + k) (a,n) /\ ~(n = 0)
     ==> sk + k <= 2 EXP 64`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `sk + k = 0` THEN
  ASM_REWRITE_TAC[LE_0] THEN
  MP_TAC(ISPECL [`2 EXP 64`; `val(word_sub sp (word sk):int64)`;
                 `sk + k:num`; `val(a:int64)`; `n:num`]
                NONOVERLAPPING_IMP_SMALL_2) THEN
  ASM_REWRITE_TAC[GSYM DIMINDEX_64; GSYM nonoverlapping] THEN
  REWRITE_TAC[DIMINDEX_64] THEN ASM_ARITH_TAC);;

let S2N_APS_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_sub (word_add x (word a)) (word y)`,
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
  fun tm ->
    match tm with
      Comb(Comb(Const("word_sub",_),
                Comb(Comb(Const("word_add",_),x),Comb(Const("word",_),c))),
           Comb(Const("word",_),Comb(Comb(Const("+",_),y),k)))
        when is_numeral c && is_numeral k && type_of x = `:int64` ->
        let cn = dest_numeral c and kn = dest_numeral k in
        if cn </ kn then failwith "STACK_NORM_CONV" else
        if cn =/ kn then ISPECL [x; k; y] ALLOC_STACK_OFFSET else
        let th = ISPECL [x; mk_numeral(cn -/ kn); k; y] lemma in
        CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV NUM_ADD_CONV)))) th
    | _ -> failwith "STACK_NORM_CONV";;

let S2N_APS_SNAPSHOT_TAC sv =
  fun (asl,w as gl) ->
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(b,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),Comb(_,b')))),_) ->
          s = sv && b' = b
      | _ -> false) asl) in
    let model_th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true
      | _ -> false) asl) in
    let hr = el 2 (snd(strip_comb(concl model_th)))
    and lv = el 3 (snd(strip_comb(concl model_th))) in
    let hth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(hr',_),s) -> hr' = hr && s = sv
      | _ -> false) asl) in
    let blocks = rand(concl ath) in
    let lth =
      if is_comb blocks && rator blocks = lv &&
         rand blocks = rand(rator(concl hth))
      then [CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model_th hth))]
      else [] in
    let sth = PURE_ONCE_REWRITE_RULE[GSYM alloc_snapshot] (CONJ hth ath) in
    (REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
     ASSUME_TAC sth THEN MAP_EVERY ASSUME_TAC lth) gl;;

let S2N_APS_HSIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   ASM_MESON_TAC[] ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

let S2N_APS_SUB_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_APS_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_APS_STACK_NORM_CONV THENC
                       ONCE_DEPTH_CONV S2N_APS_SP_ADDR_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_APS_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_APS_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_APS_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* The fields of a blob whose 24 bytes are 0, from the three zero stores.    *)
(* ------------------------------------------------------------------------- *)

let S2N_APS_BYTES64 = prove
 (`!(b:int64) s. read (memory :> bytes64(word_add b (word 8))) s =
     word_join (read (memory :> bytes32(word_add b (word 12))) s)
               (read (memory :> bytes32(word_add b (word 8))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_add b (word 8)) (word 4):int64 = word_add b (word 12)`]);;

let S2N_APS_BYTES8_64 = prove
 (`!(a:int64) s.
     read (memory :> bytes8 a) s = word_zx (read (memory :> bytes64 a) s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM VAL_EQ] THEN
  REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_8] THEN
  REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64; MOD_MOD_EXP_MIN] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP (8 * 1)`; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_APS_JOIN_0 = prove
 (`!(a:int32) (c:int32). word 0:int64 = word_join a c <=>
                         a = word 0 /\ c = word 0`,
  CONV_TAC WORD_BLAST);;

let S2N_APS_ZERO_BLOB = prove
 (`!(b:int64) s.
     read (memory :> bytes64 b) s = word 0 /\
     read (memory :> bytes64(word_add b (word 8))) s = word 0 /\
     read (memory :> bytes64(word_add b (word 16))) s = word 0
     ==> read (memory :> bytes32(word_add b (word 8))) s = word 0 /\
         read (memory :> bytes32(word_add b (word 12))) s = word 0 /\
         read (memory :> bytes8(word_add b (word 16))) s = word 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b:int64`; `s:armstate`] S2N_APS_BYTES64) THEN
  MP_TAC(SPECL [`word_add b (word 16):int64`; `s:armstate`]
               S2N_APS_BYTES8_64) THEN
  ASM_REWRITE_TAC[WORD_ZX_0; S2N_APS_JOIN_0] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Small facts: the address of the callback is not NULL; slots of the frame  *)
(* are not NULL; the length of the signature as a 32-bit word.               *)
(* ------------------------------------------------------------------------- *)

let S2N_APS_PC_NZ k =
  let n = mk_numeral(power_num (Num.num_of_int 2) (Num.num_of_int 64) -/
                     Num.num_of_int k) in
  let kt = mk_small_numeral k in
  let tm = mk_imp(`aligned 4096 (word pc:int64)`,
    mk_neg(mk_eq(mk_comb(`word:num->int64`,
                         mk_binop `(+):num->num->num` `pc:num` kt),
                 `word 0:int64`))) in
  prove(tm,
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN (mk_eq(`word pc:int64`,mk_comb(`word:num->int64`,n)))
     ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
      REWRITE_TAC[WORD_ADD] THEN
      DISCH_THEN(MP_TAC o AP_TERM (mk_abs(`x:int64`,
        mk_comb(mk_comb(`word_sub:int64->int64->int64`,`x:int64`),
                mk_comb(`word:num->int64`,kt))))) THEN
      REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
      REWRITE_TAC[WORD_RULE `word_sub (word_add x y) y:int64 = x`] THEN
      DISCH_THEN ACCEPT_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
      rator(concl th) = `aligned 4096:int64->bool`)) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[aligned; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV DIVIDES_CONV) THEN REWRITE_TAC[]);;

let S2N_APS_NZ = prove
 (`!(sp:int64) i k.
     i < k /\ nonoverlapping (sp,k) (word 0,1)
     ==> ~(word_add sp (word i) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (word_add sp (word i):int64,1) (word 0,1)`
   MP_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(sp:int64,k:num)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
      REWRITE_TAC[WORD_RULE `word_sub (word_add sp (word i)) sp:int64 =
                             word i`] THEN
      MP_TAC(REWRITE_RULE[LE_REFL]
       (ISPECL [`i:num`; `i:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
      ASM_ARITH_TAC;
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    ONCE_REWRITE_TAC[TAUT `(p ==> ~q) <=> (q ==> ~p)`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES; nonoverlapping_modulo;
                VAL_WORD_0; NOT_FORALL_THM; NOT_IMP] THEN
    MAP_EVERY EXISTS_TAC [`0`; `0`] THEN
    REWRITE_TAC[ADD_CLAUSES; CONG_REFL] THEN ARITH_TAC]);;

let S2N_APS_VAL_LEN = prove
 (`!l (x:int32). l <= val x ==> val(word l:int32) = l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The callback s2n_tls13_write_signature with its outcomes merged (0 with   *)
(* the vector written, which fits the stuffer, or -1) and an unconditional   *)
(* frame.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_APS_WS_COR = prove
 (`!conn sig sd ssz sg bdata bsize wc hwm fl pc returnaddress stackpointer
    tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(conn = word 0) /\ val conn + s2n_connection_size <= 2 EXP 64 /\
     ~(sig = word 0) /\ LENGTH sg = val ssz /\
     val wc <= val bsize /\
     (val bsize < val wc + 2 + val ssz ==> ~bit 1 fl) /\
     val bdata + val bsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 208),208))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_add conn (word s2n_connection__handshake__io),
                          40))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size; ea,el;
          bdata,val bsize; sig,12; sd,val ssz] /\
     ALL (nonoverlapping (bdata,val bsize))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size; ea,el;
          sig,12] /\
     ALL (nonoverlapping (sig,12))
         [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (sd,val ssz))
         [word_sub stackpointer (word 208),208; tlsb,libs2n_tls_size;
          bdata,val bsize]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_tls13_write_signature) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\ read X1 s = sig /\
               read (memory :> bytes64 sig) s = sd /\
               read (memory :> bytes32(word_add sig (word 8))) s = ssz /\
               read (memory :> bytes(sd,val ssz)) s = num_of_bytelist sg /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__handshake__io__blob__data))) s =
               bdata /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__blob__size))) s =
               bsize /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__write_cursor))) s =
               wc /\
               read (memory :> bytes32(word_add conn
                      (word s2n_connection__handshake__io__high_water_mark)))
                    s = hwm /\
               read (memory :> bytes8(word_add conn
                      (word s2n_connection__handshake__io__growable))) s =
               fl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               ((read X0 s = word 0 /\ val wc + 2 + val ssz <= val bsize /\
                 read (memory :> bytes32(word_add conn
                        (word s2n_connection__handshake__io__write_cursor)))
                      s = word(val wc + 2 + val ssz) /\
                 read (memory :> bytes32(word_add conn (word
                        s2n_connection__handshake__io__high_water_mark)))
                      s = word(MAX (val hwm) (val wc + 2 + val ssz)) /\
                 read (memory :> bytelist(word_add bdata (word(val wc)),
                                          2 + val ssz)) s =
                 tls_vector 2 sg) \/
                read X0 s = word 0xffffffff))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 208),208);
                      memory :> bytes(word_add conn (word
                        s2n_connection__handshake__io__write_cursor),8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add bdata (word(val wc)),
                                      val bsize - val wc)])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`hwm:int32`; `returnaddress:int64`] o
    MATCH_MP S2N_TLS13_WRITE_SIGNATURE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC ENSURES_PRECONDITION_THM THEN
    EXISTS_TAC (rand(rator(rator(concl th)))) THEN CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES];
      MATCH_MP_TAC ENSURES_POSTCONDITION_THM_GEN THEN
      MAP_EVERY EXISTS_TAC [rand(concl th); rand(rator(concl th))] THEN
      REWRITE_TAC[th]]) THEN
  CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN REPEAT COND_CASES_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[GSYM subsumed; ETA_AX;
                MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
    COND_CASES_TAC THEN SUBSUMED_MAYCHANGE_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The handlers of the calls.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_APS_SIM th =
  S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_ASYNC_PKEY_SIGN_GCC13_O2_EXEC, th);;

let S2N_APS_SIZE_TAC k =
  S2N_APS_SIM S2N_PKEY_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   [`pkey:int64`; `word_add stackpointer (word 92):int64`;
    `word(pc + s2n_pkey_evp_size):int64`; `epk:int64`; `k:num`; `m:num`;
    `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `psf:int64`;
    `sk:num`; `ka:int64`; `kl:num`; `pkv:num->int64->num option`;
    `ksz:num->int32`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_APS_ALLOC_TAC k =
  S2N_APS_WREGS_TAC (mk_var("s"^string_of_int(k-1),`:armstate`)) THEN
  S2N_APS_SUB_TAC
   (S2N_ASYNC_PKEY_SIGN_GCC13_O2_EXEC,
    S2N_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`word_add stackpointer (word 96):int64`; `(ksz:num->int32) k`; `h:H`;
    `cont:int64#num->num`; `p:int64`; `h1:H`; `pc:num`; `read X30 s`;
    `read SP s`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k THEN
  S2N_APS_SP_NORM_TAC THEN
  W(fun (asl,w) ->
    try
      let nz = snd(find (fun (_,th) -> concl th = `~(p:int64 = word 0)`)
                        asl) in
      ALLOC_RESULT_TAC
       `(alloc:H->num->int64#H) h (val((ksz:num->int32) k)) = (p,h1)` THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MP nz o check (fun th ->
        is_imp(concl th) && lhand(concl th) = concl nz)) THEN
      ALLOC_BLOCK_NONOVERLAPPING_TAC
       `EX (contained (p,val((ksz:num->int32) k)))
           (regions:(int64#num)list)`
    with Failure _ -> ALL_TAC);;

let S2N_APS_SIGN_TAC k =
  S2N_APS_WREGS_TAC (mk_var("s"^string_of_int(k-1),`:armstate`)) THEN
  S2N_APS_SIM
   (REWRITE_RULE[s2n_hash_state_gcc13_O2]
      S2N_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`pkey:int64`; `word_zx(x1:int64):int32`; `st:int64`;
    `word_add stackpointer (word 96):int64`;
    `word(pc + s2n_pkey_evp_sign):int64`; `epk:int64`; `k:num`;
    `ctx:int64`; `alg:num`; `bs:byte list`; `p:int64`;
    `(ksz:num->int32) k`; `fips:byte`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`;
    `SIGN:evp_sign_ctx->byte list->num->byte list`;
    `dps:num->int32#int32`; `m:num`; `pc:num`; `read X30 s`; `read SP s`;
    `tga:int64`; `cnf:int64`; `cff:int64`; `sif:int64`; `sgf:int64`;
    `smf:int64`; `spf:int64`; `slf:int64`; `mpf:int64`; `dsf:int64`;
    `mdf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `pkv:num->int64->num option`;
    `scv:num->int64->evp_sign_ctx option`; `mpc:num->int64->int64`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k THEN
  S2N_APS_SP_NORM_TAC THEN
  (* the existentials and the cases of the postcondition, unless the       *)
  (* simulation has already stripped and split them                        *)
  TRY(FIRST_X_ASSUM(X_CHOOSE_THEN `m1:num` STRIP_ASSUME_TAC o
    check (fun th -> is_exists(concl th) &&
                     fst(dest_var(fst(dest_exists(concl th)))) = "m'"))) THEN
  S2N_APS_STATE_CASES_TAC (mk_var("s"^string_of_int k,`:armstate`)) THEN
  TRY(FIRST_X_ASSUM(X_CHOOSE_THEN `sg:byte list`
        (X_CHOOSE_THEN `rnd:num` STRIP_ASSUME_TAC) o
        check (fun th ->
          is_exists(concl th) &&
          fst(dest_var(fst(dest_exists(concl th)))) = "sg"))) THEN
  (* sg = SIGN ... as SIGN ... = sg, which keeps sg in the rewrites *)
  TRY(FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
        is_eq(concl th) && lhs(concl th) = `sg:byte list`))) THEN
  TRY(SUBGOAL_THEN
       `val(bsize:int32) < val(wc:int32) + 2 + LENGTH(sg:byte list)
        ==> ~bit 1 (fl:byte)` ASSUME_TAC THENL
       [DISCH_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
          is_imp(concl th) && rand(concl th) = `~bit 1 (fl:byte)`)) THEN
        UNDISCH_TAC `LENGTH(sg:byte list) <= val((ksz:num->int32) k)` THEN
        UNDISCH_TAC
         `val(bsize:int32) < val(wc:int32) + 2 + LENGTH(sg:byte list)` THEN
        ARITH_TAC;
        ALL_TAC]) THEN
  TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[READ_BYTELIST_EQ_BYTES] o
        check (fun th -> match concl th with
          Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
            Comb(Comb(Const(":>",_),_),Comb(Const("bytelist",_),_))),_)),_)
            -> true
        | _ -> false)) THEN
      MP_TAC(SPECL [`LENGTH(sg:byte list)`; `(ksz:num->int32) k`]
                   S2N_APS_VAL_LEN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC);;

let S2N_APS_CALLBACK_TAC k =
  S2N_APS_SIM S2N_APS_WS_COR
   [`conn:int64`; `word_add stackpointer (word 96):int64`; `p:int64`;
    `word(LENGTH(sg:byte list)):int32`; `sg:byte list`; `bdata:int64`;
    `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`;
    `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k THEN
  S2N_APS_SP_NORM_TAC THEN
  S2N_APS_STATE_CASES_TAC (mk_var("s"^string_of_int k,`:armstate`)) THEN
  (* the vector as bytes, which the steps keep *)
  TRY(FIRST_X_ASSUM(STRIP_ASSUME_TAC o
        REWRITE_RULE[READ_BYTELIST_EQ_BYTES; LENGTH_TLS_VECTOR] o
        check (fun th -> match concl th with
          Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
            Comb(Comb(Const(":>",_),_),Comb(Const("bytelist",_),_))),_)),_)
            -> true
        | _ -> false)));;

(* s2n_free of the blob: empty after a failure of s2n_pkey_size or of the   *)
(* allocation, otherwise the block p of ksz k bytes                          *)

let S2N_APS_FREE_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  let fr = S2N_APS_SUB_TAC
   (S2N_ASYNC_PKEY_SIGN_GCC13_O2_EXEC,
    S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  in
  let common =
   [`pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
    `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] in
  W(fun (asl,w) ->
    let has t = exists (fun (_,th) -> concl th = t) asl in
    if has `ival((ksz:num->int32) k) <= &0` || has `p:int64 = word 0` then
      let hh = if has `p:int64 = word 0` then `h1:H` else `h:H` in
      TRY(MP_TAC(SPECL [`word_add stackpointer (word 96):int64`; s]
                   S2N_APS_ZERO_BLOB) THEN
          ANTS_TAC THENL
           [REPEAT CONJ_TAC THEN
            CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
            REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
            CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN ASM_REWRITE_TAC[] THEN
            NO_TAC;
            STRIP_TAC]) THEN
      S2N_APS_SP_NORM_TAC THEN
      fr ([`word_add stackpointer (word 96):int64`; `word 0:int64`;
           `word 0:int32`; `word 0:int32`; `word 0:byte`; hh;
           `cont:int64#num->num`; hh] @ common) k
    else
      let sz = rhs(concl(snd(find (fun (_,th) ->
        is_eq(concl th) &&
        lhs(concl th) = vsubst [s,`s:armstate`]
         `read (memory :> bytes32(word_add stackpointer (word 104))) s`)
        asl))) in
      ABBREV_TAC(mk_eq(`g16:byte`,vsubst [s,`s:armstate`]
        `read (memory :> bytes8(word_add stackpointer (word 112))) s`)) THEN
      fr ([`word_add stackpointer (word 96):int64`; `p:int64`; sz;
           `(ksz:num->int32) k`; `g16:byte`; `h1:H`; `cont:int64#num->num`;
           `(free:H->int64->H) h1 p`] @ common) k);;

let S2N_APS_RUN_TAC =
  S2N_RUN_TAC (S2N_ASYNC_PKEY_SIGN_GCC13_O2_EXEC,
   [layout "s2n_pkey_size", S2N_APS_SIZE_TAC;
    layout "s2n_alloc", S2N_APS_ALLOC_TAC;
    layout "s2n_pkey_sign", S2N_APS_SIGN_TAC;
    layout "s2n_tls13_write_signature", S2N_APS_CALLBACK_TAC;
    layout "s2n_free", S2N_APS_FREE_TAC]);;

(* The simulation to the return: S2N_APS_RUN_TAC, and at a branch that it   *)
(* could not resolve, S2N_PC_TAC with VAL_EQ_0 (the NULL tests of pointers  *)
(* that the case facts say are not NULL) and WORD_ZX_ZX_32_64 (the test of   *)
(* bit 13 of the first word of the config).                                  *)

let S2N_APS_PCV asl w =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  rhs(concl(snd(find (fun (_,th) ->
    is_eq(concl th) && lhand(concl th) = pct) asl)));;

let rec S2N_APS_GO_TAC gl =
  (S2N_APS_RUN_TAC THEN
   W(fun (asl,w) ->
     if is_cond(S2N_APS_PCV asl w) then
       S2N_PC_TAC [VAL_EQ_0; WORD_ZX_ZX_32_64] THEN
       W(fun (asl,w) ->
         if is_cond(S2N_APS_PCV asl w)
         then failwith "S2N_APS_GO_TAC: unresolved branch"
         else S2N_APS_GO_TAC)
     else ALL_TAC)) gl;;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the frame, then the contents of AWS-LC's region and    *)
(* the state of the allocator at the end as the witnesses.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_APS_POST_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let mv = rhs(concl(snd(find (fun (_,th) ->
      is_eq(concl th) &&
      lhs(concl th) = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,sv))
      asl))) in
    let hv = hd(mapfilter (fun (_,th) -> match concl th with
                  Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),
                                 _),_),_) -> hh
                | _ -> fail()) asl) in
    S2N_APS_FINAL_TAC sv THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN
    TRY(MAP_EVERY EXISTS_TAC [mv; hv]) THEN
    ASM_REWRITE_TAC[EVP_SIGN_FRAME_REFL] THEN
    CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    TRY DISJ1_TAC THEN
    TRY(MAP_EVERY EXISTS_TAC [`sg:byte list`; `rnd:num`] THEN
        ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES; LENGTH_TLS_VECTOR]));;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_ASYNC_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ASYNC_PKEY_SIGN_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let path =
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
    ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
    ALLOC_PRESERVED_TAC "x23_init" `X23` THEN
    ALLOC_PRESERVED_TAC "x24_init" `X24` THEN
    ALLOC_PRESERVED_TAC "x25_init" `X25` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_APS_SNAPSHOT_TAC `s0:armstate` THEN
    S2N_WARG_TAC `sig_alg:int32` `x1:int64` THEN
    S2N_APS_GO_TAC THEN S2N_APS_POST_TAC in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `sig_alg:int32`; `st:int64`; `config:int64`;
    `cfw:int32`; `cak:int64`; `pkey:int64`; `epk:int64`; `k:num`;
    `ctx:int64`; `alg:num`; `bs:byte list`; `fips:byte`; `mds:num->int64`;
    `H:num->byte list->byte list`; `HL:num->num`;
    `SIGN:evp_sign_ctx->byte list->num->byte list`;
    `dps:num->int32#int32`; `m:num`; `h:H`; `cont:int64#num->num`;
    `p:int64`; `h1:H`; `bdata:int64`; `bsize:int32`; `wc:int32`;
    `hwm:int32`; `fl:byte`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 176 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `msf:int64`; `mmf:int64`; `tga:int64`; `psf:int64`; `cnf:int64`;
    `cff:int64`; `sif:int64`; `sgf:int64`; `smf:int64`; `spf:int64`;
    `slf:int64`; `mpf:int64`; `dsf:int64`; `mdf:int64`; `szf:int64`;
    `fnf:int64`; `xff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `pkv:num->int64->num option`; `ksz:num->int32`;
    `scv:num->int64->evp_sign_ctx option`; `mpc:num->int64->int64`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 400 = (sk + 224) + 176`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS;
              s2n_hash_state_gcc13_O2] THEN
  DISCH_THEN(fun th ->
    let rec first k rest acc =
      if k = 0 then acc,rest else
      let c,rest' = CONJ_PAIR rest in first (k - 1) rest' (acc @ [c]) in
    let fs,rest = first 7 th [] in
    MAP_EVERY ASSUME_TAC fs THEN
    S2N_TLS_CONTRACTS_TAC (el 6 fs) THEN STRIP_ASSUME_TAC rest) THEN
  RULE_ASSUM_TAC(fun th -> match concl th with
      Comb(Comb(Const("nonoverlapping",_),_),r) when S2N_APS_IS_STACK r ->
        ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th
    | _ -> th) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 176):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 224) + 176 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_APS_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
  S2N_APS_SUBREGION_TAC
   (`word_sub stackpointer (word(sk + 48)):int64`, `sk + 48`)
   (`word_sub stackpointer (word(sk + 224)):int64`, `sk + 224`) 176 THEN
  S2N_APS_SUBREGION_TAC
   (`word_sub stackpointer (word(sk + 176)):int64`, `sk + 176`)
   (`word_sub stackpointer (word(sk + 224)):int64`, `sk + 224`) 48 THEN
  S2N_APS_SUBREGION_TAC
   (`word_sub stackpointer (word(sk + 80)):int64`, `sk + 80`)
   (`word_sub stackpointer (word(sk + 224)):int64`, `sk + 224`) 144 THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`] S2N_APS_WS_INSIDE) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  FIRST_ASSUM(fun cth ->
    if is_comb(concl cth) &&
       fst(strip_comb(concl cth)) = `contained:int64#num->int64#num->bool`
    then S2N_APS_SUBREGION_WITH_TAC cth
          (`word_sub stackpointer (word(sk + 224)):int64`, `sk + 224`)
    else NO_TAC) THEN
  MAP_EVERY (fun i ->
    MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral i; `176`]
                 S2N_APS_NZ) THEN
    ANTS_TAC THENL [CONJ_TAC THENL [ARITH_TAC; NONOVERLAPPING_TAC];
                    DISCH_TAC])
   [92; 96] THEN
  MAP_EVERY (fun f ->
    MP_TAC(S2N_APS_PC_NZ (layout f)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC)
   ["s2n_tls13_write_signature"; "s2n_pkey_evp_size"; "s2n_pkey_evp_sign"]
  THEN
  (* the separations in the arithmetic form, which keeps the steps fast *)
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  (* The cases of the size of the signatures and of the allocation *)
  ASM_CASES_TAC `ival((ksz:num->int32) k) <= &0` THENL [path; ALL_TAC] THEN
  SUBGOAL_THEN `~((ksz:num->int32) k = word 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ival((ksz:num->int32) k) <= &0)` THEN
    ASM_REWRITE_TAC[IVAL_WORD_0; INT_LE_REFL];
    ALL_TAC] THEN
  ASM_CASES_TAC `p:int64 = word 0` THEN path);;
