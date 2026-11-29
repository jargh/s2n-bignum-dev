(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_handshake_hashes_free_spec.ml: the error      *)
(* report for a NULL pointer, the call of s2n_free_object with no block, and *)
(* the eight calls of s2n_hash_free followed by that of s2n_free_object. The *)
(* calls through the heap are handled with the tactics of                    *)
(* utils/alloc_call.ml as in s2n_stuffer_free_proof.ml (the helpers are      *)
(* copies of those there), except that the snapshot of the allocator at the  *)
(* start is kept across the frees of the states, which write inside the live *)
(* block of the hashes (S2N_HHFR_SNAPSHOT_FRAME_TAC). The initial relations  *)
(* of the contexts are carried over the frames of the frees before theirs    *)
(* (S2N_HHFR_RELS_TAC), and the frames are composed into a frame of the      *)
(* eight contexts.                                                           *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_handshake_hashes_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_HANDSHAKE_HASHES_FREE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_handshake_hashes_free"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_stuffer_free_proof.ml (FRAME_SPLIT_CONV, FRAME_IDEMPOT_RULE,    *)
(* IDEMPOT_TAC, FINAL_TAC, STACK_BOUND, STACK_NORM_CONV, SNAPSHOT_TAC,       *)
(* SIDE_TAC and SUB_TAC are copies of the helpers there, SUB_TAC with       *)
(* S2N_HHFR_SNAPSHOT_UPDATE_TAC).                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HHFR_FRAME_SPLIT_CONV =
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

let S2N_HHFR_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_HHFR_FRAME_SPLIT_CONV tm in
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

let S2N_HHFR_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_HHFR_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_HHFR_FINAL_TAC sv =
  S2N_HHFR_IDEMPOT_TAC THEN ALLOC_FINAL_STATE_TAC sv;;

let S2N_HHFR_STACK_BOUND = prove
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

(* word_sub (word_add x (word c)) (word(y + k)) for numerals c >= k, as      *)
(* word_sub (word_add x (word(c - k))) (word y) or word_sub x (word y)       *)

let S2N_HHFR_STACK_NORM_CONV =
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

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_HHFR_SNAPSHOT_TAC sv =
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

(* The conditions of the theorem of a callee                                 *)

let S2N_HHFR_SIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   ASM_MESON_TAC[] ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* ------------------------------------------------------------------------- *)
(* Keeping the snapshot of the allocator across the frees of the states,     *)
(* which write ranges inside the live block of the hashes (not a block that  *)
(* the snapshot records): ALLOC_SNAPSHOT_FRAME_TAC and                       *)
(* ALLOC_SNAPSHOT_UPDATE_TAC of utils/alloc_call.ml, with a write to a range *)
(* inside a live block (b,n), MEM (b,n) (live h) being an assumption, taken  *)
(* as a write to the whole block.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HHFR_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg))
  and assigns c =
    mk_icomb(`ASSIGNS:(armstate,num)component->armstate->armstate->bool`,
             c) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let th1 = INSTANTIATE (term_match [] pat snap) th0 in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let hh = rand(rator(rator(rator snap))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let lv = rand(rator(rator(concl model_th))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let live_blocks = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("MEM",_),bn),Comb(lv',h')) when lv' = lv && h' = hh ->
          bn
      | _ -> failwith "live") asl in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let block_tac rg =
      FIRST (map (fun bn ->
        MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
        EXISTS_TAC (assigns(bytes_comp bn)) THEN
        REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
         [MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
          MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
          REWRITE_TAC[GSYM contained] THEN ALLOC_CONTAINED_TAC;
          MATCH_MP_TAC mem_th THEN DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN
          NO_TAC]) live_blocks) in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               ((if c = bytes_comp rg
                 then MATCH_MP_TAC mem_th THEN mem_side_tac
                 else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                      EXISTS_TAC (assigns(bytes_comp rg)) THEN
                      REWRITE_TAC[ETA_AX] THEN
                      CONJ_TAC THENL
                       [SUBSUMED_ASSIGNS_TAC;
                        MATCH_MP_TAC mem_th THEN mem_side_tac]) ORELSE
                block_tac rg) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "S2N_HHFR_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_HHFR_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_HHFR_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_HHFR_SUB_TAC (execth,subth) =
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
    S2N_HHFR_IDEMPOT_TAC THEN
    S2N_HHFR_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_HHFR_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_HHFR_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_HHFR_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;



(* ------------------------------------------------------------------------- *)
(* Steps with S2N_RUN_TAC until the return, resolving the branches that it   *)
(* stops at by rewriting the PC with ths and the assumptions and reducing    *)
(* the words and numbers in it.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HHFR_PC_COND (asl,w) =
  let pct = mk_comb(`read PC:armstate->int64`,rand w) in
  try let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                                       lhand(concl th) = pct) asl) in
      is_cond(rhs(concl th))
  with Failure _ -> false;;

let S2N_HHFR_PC_TAC ths =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    ASM_REWRITE_TAC ths THEN
    CONV_TAC(ONCE_DEPTH_CONV WORD_REDUCE_CONV THENC NUM_REDUCE_CONV) THEN
    ASM_REWRITE_TAC ths THEN DISCH_TAC);;

let S2N_HHFR_RUN_TAC run ths =
  let is_ev w =
    try fst(dest_const(fst(strip_comb w))) = "eventually"
    with Failure _ -> false in
  let rec tac g =
    (run THEN
     (fun (asl,w as g) ->
        if is_ev w && S2N_HHFR_PC_COND g then
          (S2N_HHFR_PC_TAC ths THEN
           (fun g' -> if S2N_HHFR_PC_COND g' then ALL_TAC g'
                      else tac g')) g
        else ALL_TAC g)) g in
  tac;;

(* ------------------------------------------------------------------------- *)
(* A callee's theorem with some of its variables (by name) instantiated and  *)
(* the arithmetic on numerals in it reduced: val (word k), comparisons and   *)
(* sums.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_HHFR_REDUCE_CONV =
  let val_word tm =
    match tm with
      Comb(Const("val",_),Comb(Const("word",_),n)) when is_numeral n ->
        WORD_REDUCE_CONV tm
    | Comb(Const("word_zx",_),Comb(Const("word",_),n)) when is_numeral n ->
        WORD_REDUCE_CONV tm
    | Comb(Comb(Const("=",_),Comb(Const("word",_),m)),Comb(Const("word",_),n))
        when is_numeral m && is_numeral n -> WORD_REDUCE_CONV tm
    | _ -> failwith "val_word" in
  DEPTH_CONV(val_word ORELSEC NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC
             NUM_LE_CONV ORELSEC NUM_SUB_CONV ORELSEC NUM_MULT_CONV ORELSEC
             NUM_ADD_CONV);;

let S2N_HHFR_SPEC_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = map (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  let th1 = INST inst (SPEC_ALL th) in
  let th2 = REWRITE_RULE[] (CONV_RULE S2N_HHFR_REDUCE_CONV th1) in
  GENL rest th2;;


(* The fact read Wn s = word_zx v, simplified, from read Xn s = v for the    *)
(* current state s, for a 32-bit argument in Wn.                             *)

let S2N_HHFR_WFACT_TAC n =
  W(fun (asl,w) ->
    let s = rand w in
    let xc = mk_const("X"^string_of_int n,[])
    and wc = mk_const("W"^string_of_int n,[]) in
    let xr = list_mk_icomb "read" [xc; s] in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = xr)
                      asl) in
    let wr = list_mk_icomb "read" [wc; s] in
    let wth = (REWRITE_CONV[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                            READ_ZEROTOP_32] THENC REWRITE_CONV[th]) wr in
    ASSUME_TAC(CONV_RULE(RAND_CONV(REWRITE_CONV[WORD_ZX_ZX_32_64] THENC
                                   TRY_CONV WORD_REDUCE_CONV)) wth));;

(* The relations that the contexts other than the one a call works on keep   *)
(* (EVP_MD_CTX_FRAME_OTHER), from the inequalities of the contexts.          *)

let S2N_HHFR_RELS_TAC =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let is_frame th =
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;_;_;_]) -> true | _ -> false
    and is_rel th =
      match strip_comb(concl th) with
        (Var("mdr",_),[_;_;_;_]) -> true | _ -> false in
    let frames = filter is_frame ths and rels = filter is_rel ths in
    let neqs = filter (fun th -> is_neg(concl th) &&
                                 is_eq(dest_neg(concl th))) ths in
    let ne q p =
      try find (fun th -> dest_neg(concl th) = mk_eq(q,p)) neqs
      with Failure _ ->
        let th = find (fun th -> dest_neg(concl th) = mk_eq(p,q)) neqs in
        CONV_RULE(RAND_CONV SYM_CONV) th in
    let one fr r =
      let [_;_;m;p;m'] = snd(strip_comb(concl fr)) in
      let [mm;q;_;_] = snd(strip_comb(concl r)) in
      if mm <> m then failwith "one" else
      MATCH_MP EVP_MD_CTX_FRAME_OTHER (CONJ fr (CONJ (ne q p) r)) in
    let news = List.concat
      (map (fun fr -> mapfilter (fun r -> one fr r) rels) frames) in
    let news' = filter (fun th ->
      not(exists (fun t -> concl t = concl th) ths)) news in
    MAP_EVERY ASSUME_TAC news');;


(* ------------------------------------------------------------------------- *)
(* S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml, with the arguments given by   *)
(* the names of the callee's variables (so that variables that its           *)
(* specialization removes need no care), reporting the conditions of the     *)
(* callee that it cannot prove (it fails then).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_HHFR_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let side_tac =
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           NONOVERLAPPING_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           W(fun (_,w) ->
             print_string "S2N_HHFR_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_HHFR_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_HHFR_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_HHFR_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    W(fun (_,w) ->
      if is_imp w && is_imp(lhand w) then ANTS_TAC THENL [side_tac; ALL_TAC]
      else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
           (W(fun (_,w) ->
              print_string "S2N_HHFR_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_HHFR_SIM_TAC: a precondition left")));;


(* The same with only the sums of offsets in the callee's theorem gathered  *)
(* (not NORMALIZE_RELATIVE_ADDRESS_CONV), for a callee whose stack window is *)
(* word_sub (word_add stackpointer (word k)) (word sk) (from                 *)
(* S2N_HHFR_STACK_NORM_CONV).                                                *)

let S2N_HHFR_SIM2_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let side_tac =
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           NONOVERLAPPING_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           W(fun (_,w) ->
             print_string "S2N_HHFR_SIM2_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_HHFR_SIM2_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_HHFR_SIM2_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_HHFR_SIM2_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    W(fun (_,w) ->
      if is_imp w && is_imp(lhand w) then ANTS_TAC THENL [side_tac; ALL_TAC]
      else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
                       DEPTH_CONV NUM_ADD_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
           (W(fun (_,w) ->
              print_string "S2N_HHFR_SIM2_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_HHFR_SIM2_TAC: a precondition left")));;


(* The theorem of a callee for the stack pointer word_add stackpointer       *)
(* (word k), with its stack region (word_sub stackpointer (word sk),sk + k)  *)

let S2N_HHFR_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;


(* The addresses of the fields of states in the form hs + k                  *)

let S2N_HHFR_ADDR_RULE =
  CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
            DEPTH_CONV NUM_ADD_CONV THENC REWRITE_CONV[WORD_ADD_0]);;


(* ------------------------------------------------------------------------- *)
(* The frames of the calls on single contexts as frames of the eight         *)
(* contexts of the hashes, composed from m on.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_HHFR_HHFRAME_TAC m0 =
  let ps = `s2n_handshake_hashes_ctxs_gcc13_O2 ctx` in
  let memth p = EQT_ELIM(REWRITE_CONV[MEM; s2n_handshake_hashes_ctxs_gcc13_O2]
                  (mk_icomb(mk_icomb(`MEM:int64->int64 list->bool`,p),ps))) in
  W(fun (asl,w) ->
    let ths = map snd asl in
    let evps = filter (fun th ->
      match strip_comb(concl th) with
        (Const("evp_md_ctx_frame",_),[_;_;m;p;m']) -> m <> m' | _ -> false)
      ths in
    let hhs = mapfilter (fun th ->
      let [_;_;_;p;_] = snd(strip_comb(concl th)) in
      MATCH_MP S2N_HANDSHAKE_HASHES_FRAME_EVP (CONJ th (memth p))) evps in
    let hh0 = filter (fun th ->
      match strip_comb(concl th) with
        (Const("s2n_handshake_hashes_frame_gcc13_O2",_),[_;_;m;p;m']) ->
          m <> m' && p = ps
      | _ -> false) ths in
    let refl = ISPECL [`mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                       m0; ps] S2N_HANDSHAKE_HASHES_FRAME_REFL in
    let ends th = let l = snd(strip_comb(concl th)) in (el 2 l, el 4 l) in
    let rec close acc =
      let news = List.concat (map (fun a -> mapfilter (fun b ->
        let (x,y) = ends a and (y',z) = ends b in
        if y = y' && x = m0 &&
           not(exists (fun c -> ends c = (x,z)) acc)
        then MATCH_MP S2N_HANDSHAKE_HASHES_FRAME_TRANS (CONJ a b)
        else failwith "close") acc) acc) in
      if news = [] then acc else close (acc @ news) in
    MAP_EVERY (fun th ->
      ASSUME_TAC th THEN
      ASSUME_TAC(REWRITE_RULE[s2n_handshake_hashes_ctxs_gcc13_O2] th))
     (close (refl::hhs @ hh0)));;


(* ------------------------------------------------------------------------- *)
(* Lemmas about the allocator: the live blocks after free h p and that they  *)
(* are in the owned regions (as in s2n_stuffer_free_proof.ml), that a live   *)
(* block is apart from the other live blocks, and that a range inside a     *)
(* range contained in an owned region is contained in it.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_HHFR_LIVE_FREE = prove
 (`!regions align heap_repr live alloc free (h:H) s p.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (p = word 0 \/ ?n. MEM (p,n) (live h))
     ==> live(free h p) = FILTER (\(q,n). ~(q = p)) (live h) /\
         ALL (\b. EX (contained b) regions) (live(free h p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(live:H->(int64#num)list) (free (h:H) (p:int64)) =
    FILTER (\(q,n). ~(q = p)) (live h)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
      CONJUNCT2 o REWRITE_RULE[allocator_model]) THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[ALL_FILTER] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match []
        `ALL (\b. EX (contained b) (regions:(int64#num)list))
             (l:(int64#num)list)`) (concl th))) THEN
    MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]]);;

let S2N_HHFR_PAIRWISE_MEM = prove
 (`!(R:A->A->bool) l x y.
     PAIRWISE R l /\ MEM x l /\ MEM y l /\ ~(x = y) ==> R x y \/ R y x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; PAIRWISE] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_HHFR_LIVE_APART = prove
 (`!regions align heap_repr live alloc free (h:H) s p n.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h)
     ==> ALL (nonoverlapping (p,n)) (FILTER (\(q,m). ~(q = p)) (live h))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; MEM_FILTER] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nonoverlapping:int64#num->int64#num->bool`;
                 `(live:H->(int64#num)list) h`; `(p:int64,n:num)`;
                 `(q:int64,m:num)`] S2N_HHFR_PAIRWISE_MEM) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_HHFR_EX_CONTAINED_SUB = prove
 (`!(p:int64) n k m regions.
     EX (contained (p,n)) regions /\ k + m <= n
     ==> EX (contained (word_add p (word k),m)) regions`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `EX (contained (p:int64,n)) regions` THEN
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:int64` (X_CHOOSE_THEN `l:num`
    STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`c:int64`; `l:num`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTAINED_TRANS THEN
  MAP_EVERY EXISTS_TAC [`p:int64`; `n:num`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE `word_sub (word_add p (word k)) p:int64 = word k`] THEN
  MP_TAC(REWRITE_RULE[LE_REFL]
    (ISPECL [`k:num`; `k:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
  ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The pointers of the image that the code tests for NULL: word(pc + k) for  *)
(* a numeral k that is not a multiple of 4096 (as in                         *)
(* s2n_hash_reset_proof.ml).                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_HHFR_PC_NZ k =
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

(* Offsets into the block of the hashes are not NULL                         *)

let S2N_HHFR_NZ = prove
 (`!(hs:int64) n k. ~(hs = word 0) /\ val hs + n <= 2 EXP 64 /\ k < n
                    ==> ~(word_add hs (word k) = word 0)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(hs:int64) + k) MOD 2 EXP 64 = val hs + k`
   SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* A call of s2n_hash_free on the state at the address in X0 (p + 56 * (a - *)
(* 1) for the algorithm a from 1 to 7, p + 440 for the workspace), with its  *)
(* implementation and its context, then the initial relations of the other   *)
(* contexts carried over its frame.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_HHFR_HF_TAC ex k =
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let th = CONV_RULE S2N_HHFR_REDUCE_CONV (S2N_HHFR_ADDR_RULE
             (CONV_RULE(ONCE_DEPTH_CONV S2N_HHFR_STACK_NORM_CONV)
               (S2N_HHFR_REBASE 112
                 S2N_HASH_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT))) in
  W(fun (asl,w) ->
    let sv = rand w in
    let st = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = list_mk_icomb "read" [`X0`; sv]) asl))) in
    let off = if st = `p:int64` then 0
              else dest_small_numeral(rand(rand st)) in
    let j = if off = 440 then 0 else off / 56 + 1 in
    let ctxj = mk_comb(`ctx:num->int64`,mk_small_numeral j) in
    S2N_HHFR_SIM2_TAC (lth, ex, th)
     ["st", st; "impl", `word(pc + data_s2n_evp_hash):int64`;
      "ctx", ctxj; "m", `read (memory :> bytes(ka,kl)) s`; "pc", `pc:num`;
      "returnaddress", `read X30 s`; "stackpointer", `stackpointer:int64`;
      "tga", `tga:int64`; "fcf", `fcf:int64`; "sk", `sk:num`;
      "ka", `ka:int64`; "kl", `kl:num`;
      "mdr", `mdr:num->int64->num->byte list->bool`; "ko", `ko:num->K`;
      "tlsb", `tlsb:int64`; "ea", `ea:int64`; "el", `el:num`;
      "ev", `ev:num`] k THEN
    S2N_HHFR_RELS_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof. With WORD_FORALL_OFFSET_TAC the stack pointer at the entry is  *)
(* stackpointer + 144, and the callees are called with stackpointer + 112.   *)
(* On the path that frees the block, the facts of the states (their          *)
(* implementations and contexts) are taken from the live predicate at the    *)
(* start, with the ranges that the frees write inside the block, so that the *)
(* snapshot of the allocator is kept across them.                            *)
(* ------------------------------------------------------------------------- *)

let S2N_HANDSHAKE_HASHES_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_HANDSHAKE_HASHES_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_HANDSHAKE_HASHES_FREE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let fo = S2N_HHFR_SUB_TAC (ex,
    S2N_HHFR_SPEC_RULE ["size", `word 496:int32`; "ini", `word 1:byte`]
      S2N_FREE_OBJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let drive hh' dt =
    let run = S2N_RUN_TAC (ex,
      [layout "s2n_calculate_stacktrace",
       (fun k -> cs [`pc:num`; `read X30 s`] k);
       layout "s2n_hash_free", S2N_HHFR_HF_TAC ex;
       layout "s2n_free_object",
       (fun k -> S2N_HHFR_WFACT_TAC 1 THEN
                 fo [`hp:int64`; dt; `h:H`; `cont:int64#num->num`;
                     hh'; `pc:num`; `read X30 s`; `read SP s`;
                     `regions:(int64#num)list`; `align:num`;
                     `heap_repr:H->armstate->bool`;
                     `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                     `free:H->int64->H`; `ff:int64`; `sk:num`; `tga:int64`;
                     `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                     `ev:num`] k)]) in
    S2N_HHFR_RUN_TAC run [VAL_EQ_0] in
  let state ths =
    FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && lhs(concl th) = `h':H`) o REWRITE_RULE ths) in
  let prep =
    ALLOC_STACK_TAC THEN
    SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 144):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `sk + 144 <= 2 EXP 64` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HHFR_STACK_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC in
  let final =
    S2N_HHFR_HHFRAME_TAC `m:num` THEN
    W(fun (asl,w) -> S2N_HHFR_FINAL_TAC (rand w)) THEN
    ASM_REWRITE_TAC[] THEN
    TRY(REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                    UNWIND_THM2] THEN ASM_REWRITE_TAC[]) in
  MAP_EVERY X_GEN_TAC
   [`hp:int64`; `p:int64`; `ctx:num->int64`; `h:H`; `cont:int64#num->num`;
    `h':H`; `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 144 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `fcf:int64`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  CONV_TAC S2N_HHFR_REDUCE_CONV THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let fcfc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC msc THEN ASSUME_TAC fcfc THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  (* A NULL pointer to the hashes: the error report *)
  ASM_CASES_TAC `hp:int64 = word 0` THENL
   [state[ASSUME `hp:int64 = word 0`] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    prep THEN S2N_HHFR_SNAPSHOT_TAC `s0:armstate` THEN
    drive `h:H` `p:int64` THEN final;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(hp:int64 = word 0)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(hp:int64 = word 0)`)) THEN
  REWRITE_TAC[ASSUME `~(hp:int64 = word 0)`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  (* No hashes: s2n_free_object does nothing *)
  ASM_CASES_TAC `p:int64 = word 0` THENL
   [state[ASSUME `p:int64 = word 0`] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    prep THEN S2N_HHFR_SNAPSHOT_TAC `s0:armstate` THEN
    drive `h:H` `word 0:int64` THEN final;
    ALL_TAC] THEN
  (* The hashes: their states freed, then the block *)
  state[ASSUME `~(hp:int64 = word 0)`; ASSUME `~(p:int64 = word 0)`] THEN
  REWRITE_TAC[ASSUME `~(p:int64 = word 0)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(p:int64 = word 0)`)) THEN
  REWRITE_TAC[ASSUME `~(p:int64 = word 0)`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) &&
    lhand(concl th) = `~(hp:int64 = word 0) /\ ~(p:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY (fun k ->
    SUBGOAL_THEN (subst [mk_small_numeral k,`k:num`]
                   `~(word_add p (word k):int64 = word 0)`) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_HHFR_NZ THEN EXISTS_TAC `496` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC])
   [56; 112; 168; 224; 280; 336; 440] THEN
  MP_TAC(S2N_HHFR_PC_NZ 1017680) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  prep THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `p:int64`] S2N_HHFR_LIVE_FREE) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) ASSUME_TAC)] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `p:int64`; `496`]
               S2N_HHFR_LIVE_APART) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `EX (contained (p:int64,496)) regions` ASSUME_TAC THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
    ASM_REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC `EX (contained (p:int64,496)) regions` THEN
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`p:int64`; `496`; mk_small_numeral k; `32`;
                  `regions:(int64#num)list`] S2N_HHFR_EX_CONTAINED_SUB) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
    REWRITE_TAC[] THEN DISCH_TAC)
   [8; 64; 120; 176; 232; 288; 344; 448] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o S2N_HHFR_ADDR_RULE o
    REWRITE_RULE[s2n_handshake_hashes_live_gcc13_O2;
                 s2n_handshake_hash_live_gcc13_O2;
                 s2n_handshake_hashes_ctxs_gcc13_O2; PAIRWISE; ALL] o
    check (fun th -> match strip_comb(concl th) with
             (Const("s2n_handshake_hashes_live_gcc13_O2",_),_) -> true
           | _ -> false)) THEN
  S2N_HHFR_SNAPSHOT_TAC `s0:armstate` THEN
  drive `(free:H->int64->H) h p` `p:int64` THEN final);;
