(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_new_spec.ml. The connection is a   *)
(* new block of the allocator, which the callees after s2n_alloc write, so,  *)
(* as in s2n_connection_free_proof.ml, the function is proved in two parts:  *)
(*                                                                           *)
(*  - S2N_CN_PHASE: the code from the call of s2n_blob_zero to the merge     *)
(*    point before the epilogue, for any allocator model in which the        *)
(*    connection's block is apart from the owned regions, with the           *)
(*    theorems of the callees as they stand (the heap-aware ones through the *)
(*    tactics of utils/alloc_call.ml, copied below with the prefix of this   *)
(*    file from s2n_connection_free_proof.ml);                               *)
(*  - the theorem: the prologue and the call of s2n_alloc in the model of    *)
(*    the caller (whose contracts are those of utils/alloc_inblock.ml), then *)
(*    S2N_CN_PHASE in the model with the new block carved out                *)
(*    (ALLOC_IB_MODEL, ALLOC_IB_MALLOC_CARVE, ALLOC_IB_FREE_CARVE), and the  *)
(*    epilogue.                                                              *)
(*                                                                           *)
(* s2n_fetch_default_config and its two leaf callees are small enough to be  *)
(* proved here from the code (S2N_CN_FETCH_DEFAULT_CONFIG). The blocks that  *)
(* s2n_prf_new and s2n_handshake_hashes_new allocate must be kept through    *)
(* the later heap calls: their contents are passed to those calls in the     *)
(* function s2n_cn_upd cont (p,n) v, which extends cont to the new block.    *)
(*                                                                           *)
(* The contract of EVP_PKEY_free, which s2n_connection_wipe_keys calls, has  *)
(* its own other-decoder kko, apart from the ko of the digest contracts: the *)
(* statements as first committed gave both one ko, tied to kv, and so could  *)
(* hold only in a library with no key object (EVP_PKEY_free of a live key    *)
(* changes kv and keeps ko). S2N_CN_PHASE has the hypotheses of the theorem; *)
(* only the call of the wipe (S2N_CN_WIPE_TAC) passes kko.                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_new_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_CONNECTION_NEW_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_connection_new"; "s2n_fetch_default_config";
                         "s2n_use_default_tls13_config";
                         "s2n_is_in_fips_mode"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_connection_free_proof.ml (copies of the helpers there, with the *)
(* prefix of this file).                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_FRAME_SPLIT_CONV =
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

let S2N_CN_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_CN_FRAME_SPLIT_CONV tm in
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

let S2N_CN_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_CN_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_CN_STACK_BOUND = prove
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

let S2N_CN_STACK_NORM_CONV =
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

let S2N_CN_SNAPSHOT_TAC sv =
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

let S2N_CN_SIDE_TAC =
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
   (ASM_SIMP_TAC[ALL] THEN NO_TAC) ORELSE
   (DISCH_TAC THEN ASM_SIMP_TAC[ALL] THEN NO_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* ------------------------------------------------------------------------- *)
(* Frames: a store of a word is a store of its bytes                         *)
(* (S2N_CN_ASSIGNS_MEMORY_BYTES), so that MAYCHANGE_REGIONS_SUBSUMED         *)
(* applies; S2N_CN_SUBSUMED_TAC and S2N_CN_REBASE_TAC are                    *)
(* ALLOC_SUBSUMED_TAC and ALLOC_REBASE_TAC of utils/alloc_call.ml with that  *)
(* case; then the snapshot of the allocator across the stores of the         *)
(* function and the calls (S2N_CN_SUB_TAC: the call of the function of       *)
(* subth after the bl at step n - 1, with the arguments ilist of subth, in   *)
(* which s is the state before the call; unlike the original, the addresses  *)
(* in the callee's precondition and postcondition are normalized).           *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_ASSIGNS_COMPOSE_EQ = prove
 (`!(c:(A,B)component) (d1:(B,C)component) (d2:(B,D)component).
     ASSIGNS d1 = ASSIGNS d2 ==> ASSIGNS (c :> d1) = ASSIGNS (c :> d2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS_THM] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`s:A`; `s':A`] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `y:C` (SUBST1_TAC o SYM)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`read (c:(A,B)component) s`;
      `write (d1:(B,C)component) y (read (c:(A,B)component) s)`]);
    DISCH_THEN(X_CHOOSE_THEN `y:D` (SUBST1_TAC o SYM)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`read (c:(A,B)component) s`;
      `write (d2:(B,D)component) (y:D) (read (c:(A,B)component) s)`])] THEN
  REWRITE_TAC[] THEN MESON_TAC[]);;

let S2N_CN_ASSIGNS_MEMORY_BYTES = prove
 (`(!a:int64. ASSIGNS (memory :> bytes64 a) =
              ASSIGNS (memory :> bytes(a,8))) /\
   (!a:int64. ASSIGNS (memory :> bytes32 a) =
              ASSIGNS (memory :> bytes(a,4))) /\
   (!a:int64. ASSIGNS (memory :> bytes128 a) =
              ASSIGNS (memory :> bytes(a,16)))`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC S2N_CN_ASSIGNS_COMPOSE_EQ THEN
  REWRITE_TAC[ASSIGNS_BYTES64; ASSIGNS_BYTES32; ASSIGNS_BYTES128]);;

let S2N_CN_SUBSUMED_LEAF_TAC =
  ALLOC_SUBSUMED_LEAF_TAC ORELSE
  (GEN_REWRITE_TAC LAND_CONV [S2N_CN_ASSIGNS_MEMORY_BYTES] THEN
   ALLOC_SUBSUMED_LEAF_TAC);;

let S2N_CN_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_CN_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CN_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_CN_SUBSUMED_TAC idem_th) in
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

let S2N_CN_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let th1 = INSTANTIATE (term_match [] pat snap) th0 in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let mem_leaf_tac =
      MATCH_MP_TAC mem_th THEN mem_side_tac in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then mem_leaf_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL [SUBSUMED_ASSIGNS_TAC; mem_leaf_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "S2N_CN_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_CN_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_CN_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_CN_FINAL_STATE_TAC sv =
  S2N_CN_IDEMPOT_TAC THEN
  S2N_CN_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_CN_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

let S2N_CN_SUB_HOOK_TAC (pre:tactic) (execth,subth) =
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
    S2N_CN_IDEMPOT_TAC THEN
    S2N_CN_SNAPSHOT_UPDATE_TAC sv THEN pre THEN
    W(fun (asl,w) ->
      let is_live_eq th =
        is_eq(concl th) &&
        (match lhs(concl th) with
           Comb(Var("live",_),_) -> true | _ -> false) in
      let th1 = REWRITE_RULE
                 (filter (fun th -> not(is_contract th) &&
                                    not(is_live_eq th)) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_CN_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_CN_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(RATOR_CONV
      (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_CN_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_CN_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_CN_SUB_TAC = S2N_CN_SUB_HOOK_TAC ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml, with the addresses relative   *)
(* to registers normalized in the precondition and postcondition but not in  *)
(* the frame, so that the stack region keeps the form that the frame of the  *)
(* caller contains (ALLOC_CONTAINED_TAC); copied from                        *)
(* s2n_connection_wipe_all_keyshares_proof.ml, with the stack window of the  *)
(* callee put in one of the forms that ALLOC_CONTAINED_TAC accepts first     *)
(* (S2N_CN_WSUB_CONV, S2N_CN_STACK_NORM_CONV).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_WSUB_CONV tm =
  match tm with
    Comb(Comb(Const("word_sub",_),Comb(Comb(Const("word_add",_),x),
         Comb(Const("word",_),a))),Comb(Const("word",_),b))
      when is_numeral a && is_numeral b &&
           dest_numeral b <=/ dest_numeral a ->
      let c = mk_numeral(dest_numeral a -/ dest_numeral b) in
      let tm' = mk_binop `word_add:int64->int64->int64` x
                  (mk_comb(`word:num->int64`,c)) in
      prove(mk_eq(tm,tm'),CONV_TAC WORD_RULE)
  | _ -> failwith "S2N_CN_WSUB_CONV";;

let S2N_CN_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      CONV_RULE(ONCE_DEPTH_CONV S2N_CN_STACK_NORM_CONV)
       (CONV_RULE(ONCE_DEPTH_CONV S2N_CN_WSUB_CONV) (SPECL ilist subth)) in
    ASSUM_LIST(fun ths ->
      MP_TAC(REWRITE_RULE[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES]
        (REWRITE_RULE(ths @ [C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                     MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                     MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                     MODIFIABLE_UPPER_SIMD_REGS; fst execth])
          (TWEAK_PC_OFFSET subth_specl)))) THEN
    TRY(ANTS_TAC THENL
     [CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
      TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
      (NONOVERLAPPING_TAC ORELSE
       DISJ1_TAC THEN NONOVERLAPPING_TAC ORELSE
       DISJ2_TAC THEN NONOVERLAPPING_TAC ORELSE
       (ASM_REWRITE_TAC[] THEN NO_TAC));
      ALL_TAC]) THEN
    CONV_TAC(LAND_CONV(RATOR_CONV
      (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV))) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (CONJ_TAC THENL [FIRST_X_ASSUM MATCH_ACCEPT_TAC; ALL_TAC])) ORELSE
          (PRINT_GOAL_TAC THEN FAIL_TAC
            "S2N_CN_SIM_TAC: could not discharge the precondition"));;

(* ------------------------------------------------------------------------- *)
(* Bytes of a range inside a larger one.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_BYTES_SUB = prove
 (`!(a:int64) n k l s s'.
     k + l <= n /\
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytes(word_add a (word k),l)) s' =
         read (memory :> bytes(word_add a (word k),l)) s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t:armstate. read (memory :> bytes(word_add a (word k),l)) t =
                read (memory :> bytes(a,n)) t DIV 2 EXP (8 * k) MOD
                2 EXP (8 * l)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_CN_SAME_PREFIX = prove
 (`!(a:int64) n m c s s'.
     read (memory :> bytes(a,n)) s' = c /\
     read (memory :> bytes(a,n)) s = c /\ m <= n
     ==> read (memory :> bytes(a,m)) s' = read (memory :> bytes(a,m)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `0`; `m:num`] S2N_CN_BYTES_SUB) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Zero bytes (copies of the lemmas of s2n_prf_new_proof.ml).                *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_ZERO_SUB = prove
 (`!(a:int64) n k m s.
     read (memory :> bytes(a,n)) s = 0 /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s = 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`a:int64`; `n:num`; `k:num`; `read memory s`]
                READ_BYTES_DIV) THEN
  ASM_REWRITE_TAC[DIV_0] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`word_add a (word k):int64`; `n - k:num`; `m:num`;
                 `read memory s`] READ_BYTES_MOD) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[MOD_0] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` SUBST1_TAC THENL
   [ASM_ARITH_TAC; MESON_TAC[]]);;

let S2N_CN_ZERO_WORDS = prove
 (`(!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 8 <= n
      ==> read (memory :> bytes64(word_add a (word k))) s = word 0) /\
   (!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 4 <= n
      ==> read (memory :> bytes32(word_add a (word k))) s = word 0) /\
   (!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 2 <= n
      ==> read (memory :> bytes16(word_add a (word k))) s = word 0) /\
   (!(a:int64) n k s.
      read (memory :> bytes(a,n)) s = 0 /\ k + 1 <= n
      ==> read (memory :> bytes8(word_add a (word k))) s = word 0)`,
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o MATCH_MP S2N_CN_ZERO_SUB) THEN
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; READ_COMPONENT_COMPOSE;
              asword; through; read] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_fetch_default_config, with its leaf callees s2n_use_default_tls13_    *)
(* config and s2n_is_in_fips_mode: it returns the default configuration of   *)
(* s2n_cn_default_config_gcc13_O2 for the two flag bytes, using 16 bytes of  *)
(* stack.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_FETCH_DEFAULT_CONFIG_STMT =
 `!t13 fips pc returnaddress stackpointer.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     ALL (nonoverlapping (word_sub stackpointer (word 16),16))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_fetch_default_config) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read (memory :> bytes8
                      (word(pc + data_s2n_use_default_tls13_config_flag))) s =
               t13 /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips)
          (\s. read PC s = returnaddress /\
               read X0 s = s2n_cn_default_config_gcc13_O2 pc t13 fips)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 16),16)])`;;

let S2N_CN_BIT0_ZX = prove
 (`!x:M word. bit 0 (word_zx x:N word) <=> bit 0 x`,
  REWRITE_TAC[BIT_WORD_ZX; ARITH_RULE `0 < n <=> 1 <= n`; DIMINDEX_GE_1]);;

let S2N_CN_AND1_ZERO = prove
 (`!x:int64. word_and x (word 1) = word 0 <=> ~bit 0 x`,
  GEN_TAC THEN BITBLAST_TAC);;

let S2N_CN_FETCH_DEFAULT_CONFIG = prove
 (S2N_CN_FETCH_DEFAULT_CONFIG_STMT,
  let ex = S2N_CONNECTION_NEW_GCC13_O2_EXEC in
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ALL; MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  STRIP_TAC THEN
  ENSURES_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_EXISTING_PRESERVED_TAC `X30` THEN
  ENSURES_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  ARM_STEPS_TAC ex (1--3) THEN
  ARM_STEPS_TAC ex [4] THEN S2N_ADRP_TAC THEN
  ARM_STEPS_TAC ex (5--6) THEN
  ASM_CASES_TAC `bit 0 (t13:byte)` THEN ARM_STEPS_TAC ex [7] THEN
  S2N_PC_TAC [S2N_CN_BIT0_ZX] THENL
   [(*** The TLS 1.3 default configuration ***)
    ARM_STEPS_TAC ex [8] THEN ARM_STEPS_TAC ex [9] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (10--11) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[s2n_cn_default_config_gcc13_O2] THEN CONV_TAC WORD_RULE;
    (*** s2n_is_in_fips_mode decides between the other two ***)
    ARM_STEPS_TAC ex [8] THEN ARM_STEPS_TAC ex [9] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (10--12) THEN
    ARM_STEPS_TAC ex [13] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex (14--19) THEN ENSURES_FINAL_STATE_TAC THEN
    ASM_REWRITE_TAC[s2n_cn_default_config_gcc13_O2; VAL_EQ_0;
                    S2N_CN_AND1_ZERO; S2N_CN_BIT0_ZX] THEN
    ASM_CASES_TAC `bit 0 (fips:byte)` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC WORD_RULE]);;

(* ------------------------------------------------------------------------- *)
(* Values of components at a state, and the 32-bit argument registers W1 and *)
(* W2 from X1 and X2 at the state sv (as in s2n_connection_free_proof.ml).   *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_VALUE asl c sv =
  let l = mk_comb(c,sv) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let S2N_CN_STATE k = mk_var("s"^string_of_int(k-1),`:armstate`);;

let S2N_CN_WREG_TAC pat xreg sv =
  W(fun (asl,_) ->
    let x = S2N_CN_VALUE asl xreg sv in
    let tm = vsubst [sv,`s:armstate`; x,`x:int64`] pat in
    SUBGOAL_THEN tm (ASSUME_TAC o CONV_RULE(RAND_CONV WORD_REDUCE_CONV))
    THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32];
      ALL_TAC]);;

let S2N_CN_W1_TAC = S2N_CN_WREG_TAC `read W1 s = word_zx (x:int64):int32`
                                    `read X1`;;

let S2N_CN_W2_TAC = S2N_CN_WREG_TAC `read W2 s = word_zx (x:int64):int32`
                                    `read X2`;;

(* ------------------------------------------------------------------------- *)
(* The code from the call of s2n_blob_zero (offset 48 of the function, after *)
(* s2n_alloc has given the connection's block conn, which the blob of the    *)
(* frame at offset 56 of the stack frame describes) to the merge point       *)
(* before the epilogue (offset 324, where X19 is the result), for any        *)
(* allocator model in which the connection is apart from the owned regions.  *)
(* The stack region covers the callees' windows (sk + 1664 bytes below the   *)
(* stack pointer) and the frame of 80 bytes; the five saved registers in     *)
(* the frame are kept (restated in the postcondition).                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_PHASE_STMT =
 `!conn mode t13 fips clk cctx fr frl h cont mds (H:num->byte list->byte list)
   HL m pc stackpointer x29v retv x19v x20v x21v regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff sk tga msf mmf mcf nwf
   fcf rsf dif mdf duf szf fnf xof cpf ccf mlf zf cff aff xnf snf xcf xpf x9f
   pkf dff ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
   (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
   (cipv:num->int64->C option) (ao:num->L) (xv:num->int64->x509_obj option)
   (xo:num->K) (kv:num->int64->kex_obj option) (dhv:num->int64->bool)
   (dho:num->K) tlsb ea el ev (kko:num->K) cgf.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     memcpy_contract mcf ea el ev /\
     evp_md_ctx_new_contract nwf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_reset_contract rsf ea el ev sk ka kl mdr ko /\
     evp_digestinit_ex_contract dif ea el ev sk ka kl mdr ko mds /\
     evp_md_ctx_md_contract mdf ea el ev sk ka kl mdr mds /\
     evp_digestupdate_contract duf ea el ev sk ka kl mdr ko /\
     evp_md_ctx_size_contract szf ea el ev sk ka kl mdr HL /\
     evp_digestfinal_ex_contract fnf ea el ev sk ka kl mdr ko H HL /\
     evp_digestfinalxof_contract xof ea el ev sk ka kl mdr ko H HL /\
     evp_md_ctx_copy_ex_contract cpf ea el ev sk ka kl mdr ko /\
     evp_cipher_ctx_new_contract ccf ea el ev sk ka kl aeadv blkv cipv ao /\
     openssl_malloc_contract mlf ea el ev sk ka kl aeadv blkv cipv ao /\
     evp_aead_ctx_zero_contract zf ea el ev sk ka kl aeadv blkv cipv ao /\
     evp_cipher_ctx_free_contract cff ea el ev sk ka kl aeadv blkv cipv ao /\
     evp_aead_ctx_free_contract aff ea el ev sk ka kl aeadv blkv cipv ao /\
     x509_store_ctx_new_contract xnf ea el ev sk ka kl xv xo /\
     openssl_sk_new_null_contract snf ea el ev sk ka kl xv xo /\
     x509_store_ctx_free_contract xcf ea el ev sk ka kl xv xo /\
     openssl_sk_pop_free_ex_contract xpf ea el ev sk ka kl xv xo pc x9f /\
     evp_pkey_free_contract pkf ea el ev sk ka kl kv kko /\
     dh_free_contract dff ea el ev sk ka kl dhv dho /\
     s2n_timer_clock_contract_gcc13_O2 clk 256 pc ea el ev fr frl cctx cgf /\
     (!m1 m2. ko m1 = ko m2
              ==> xv m1 = xv m2 /\ dhv m1 = dhv m2 /\
                  aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. kko m1 = kko m2
              ==> xv m1 = xv m2 /\ dhv m1 = dhv m2 /\ mdr m1 = mdr m2 /\
                  aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. xo m1 = xo m2
              ==> kv m1 = kv m2 /\ dhv m1 = dhv m2 /\ mdr m1 = mdr m2 /\
                  aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. dho m1 = dho m2
              ==> kv m1 = kv m2 /\ xv m1 = xv m2 /\ mdr m1 = mdr m2 /\
                  aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ao m1 = ao m2
              ==> mdr m1 = mdr m2 /\ xv m1 = xv m2 /\ kv m1 = kv m2 /\
                  dhv m1 = dhv m2) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; fr,frl;
       word_sub stackpointer (word(sk + 1664)),sk + 1744]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 1664)),sk + 1744))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; fr,frl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl; fr,frl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       fr,frl] /\
     ALL (nonoverlapping (fr,frl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; fr,frl;
       word_sub stackpointer (word(sk + 1664)),sk + 1744]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_new + 48) /\
               read SP s = stackpointer /\
               read X20 s = word_add stackpointer (word 56) /\
               read W21 s = mode /\
               read (memory :> bytes64 stackpointer) s = x29v /\
               read (memory :> bytes64(word_add stackpointer (word 8))) s =
               retv /\
               read (memory :> bytes64(word_add stackpointer (word 16))) s =
               x19v /\
               read (memory :> bytes64(word_add stackpointer (word 24))) s =
               x20v /\
               read (memory :> bytes64(word_add stackpointer (word 32))) s =
               x21v /\
               read (memory :> bytes64(word_add stackpointer (word 56))) s =
               conn /\
               read (memory :> bytes32(word_add stackpointer (word 64))) s =
               word 4280 /\
               read (memory :> bytes32(word_add stackpointer (word 68))) s =
               word 4280 /\
               read (memory :> bytes8
                      (word(pc + data_s2n_use_default_tls13_config_flag))) s =
               t13 /\
               read (memory :> bytes8(word(pc + data_s2n_fips_mode_enabled)))
                    s = fips /\
               read (memory :> bytes64(word_add
                      (s2n_cn_default_config_gcc13_O2 pc t13 fips)
                      (word s2n_config__monotonic_clock))) s = clk /\
               read (memory :> bytes64(word_add
                      (s2n_cn_default_config_gcc13_O2 pc t13 fips)
                      (word s2n_config__monotonic_clock_ctx))) s = cctx /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_memcpy))) s = mcf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_new))) s =
               nwf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_reset))) s =
               rsf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestInit_ex))) s =
               dif /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_md))) s =
               mdf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestUpdate))) s =
               duf /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_size))) s =
               szf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinal_ex))) s =
               fnf /\
               read (memory :> bytes64(word(pc + got_EVP_DigestFinalXOF))) s =
               xof /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_copy_ex))) s =
               cpf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_new))) s =
               ccf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_malloc))) s =
               mlf /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_zero))) s =
               zf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_free))) s =
               aff /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_new))) s =
               xnf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_new_null))) s =
               snf /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_free))) s =
               xcf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_pop_free_ex)))
                    s = xpf /\
               read (memory :> bytes64(word(pc + got_globdat_X509_free))) s =
               x9f /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pkf /\
               read (memory :> bytes64(word(pc + got_DH_free))) s = dff /\
               read (memory :> bytes64(word(pc + got_clock_gettime))) s =
               cgf /\
               read (memory :> bytes64(word(pc + got_s2n_null_cipher_suite)))
                 s = word(pc + data_s2n_null_cipher_suite) /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__init))) s =
               word(pc + s2n_evp_hash_init) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__update))) s =
               word(pc + s2n_evp_hash_update) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__digest))) s =
               word(pc + s2n_evp_hash_digest) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__copy))) s =
               word(pc + s2n_evp_hash_copy) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__reset))) s =
               word(pc + s2n_evp_hash_reset) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes(word(pc + data_s2n_evp_mds),72)) s =
               s2n_evp_mds_gcc13_O2 mds /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = word(pc + s2n_connection_new + 324) /\
               read SP s = stackpointer /\
               read (memory :> bytes64 stackpointer) s = x29v /\
               read (memory :> bytes64(word_add stackpointer (word 8))) s =
               retv /\
               read (memory :> bytes64(word_add stackpointer (word 16))) s =
               x19v /\
               read (memory :> bytes64(word_add stackpointer (word 24))) s =
               x20v /\
               read (memory :> bytes64(word_add stackpointer (word 32))) s =
               x21v /\
               (?h'. heap_repr h' s /\
                     (!b. MEM b (live h) ==> MEM b (live h')) /\
                     ALL (\blk. read (memory :> bytes blk) s = cont blk)
                         (live h) /\
                     (read X19 s = word 0 \/
                      read X19 s = conn /\
                      read (memory :> bytes32(word_add conn
                             (word s2n_connection__mode))) s = mode /\
                      (?p1 p2.
                         read (memory :> bytes64(word_add conn
                                (word s2n_connection__prf_space))) s = p1 /\
                         MEM (p1,s2n_prf_working_space_size) (live h') /\
                         read (memory :> bytes64(word_add conn
                                (word s2n_connection__handshake__hashes))) s =
                         p2 /\
                         MEM (p2,s2n_handshake_hashes_size) (live h')))))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X30] ,,
           MAYCHANGE [memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl); memory :> bytes(fr,frl);
                      memory :> bytes(word_sub stackpointer (word(sk + 1664)),
                                      sk + 1744)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* Lemmas for the proof of S2N_CN_PHASE.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_LEN = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC;;

let S2N_CN_EX = S2N_CONNECTION_NEW_GCC13_O2_EXEC;;

let S2N_CN_NZ = prove
 (`!p:int64 n k. nonoverlapping (p,n) (word 0,1) /\ k < n
                 ==> ~(word_add p (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_CN_NZ_TAC conn ks =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [conn; `4280`; mk_small_numeral k] S2N_CN_NZ) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC) ks;;

(* The default configuration lies in the writable data of the library        *)

let S2N_CN_CONFIG_CONTAINED = prove
 (`!pc t13 fips.
     contained (s2n_cn_default_config_gcc13_O2 pc t13 fips,s2n_config_size)
               (word(pc + libs2n_data),libs2n_data_size)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cn_default_config_gcc13_O2] THEN
  REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
  MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word (pc + a)) (word (pc + b)):int64 =
    word_sub (word a) (word b)`] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN ARITH_TAC);;

let S2N_CN_CONTAINED_ALL = prove
 (`!(x:int64#num) z l.
     contained x z /\ ALL (nonoverlapping z) l ==> ALL (nonoverlapping x) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  X_GEN_TAC `r:int64#num` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC `z:int64#num` THEN
  ASM_SIMP_TAC[] THEN
  SUBST1_TAC(SYM(ISPEC `r:int64#num` PAIR)) THEN
  SUBST1_TAC(SYM(ISPEC `z:int64#num` PAIR)) THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN REWRITE_TAC[PAIR] THEN
  ASM_SIMP_TAC[]);;

(* The fields of a blob from its 24 bytes (as in s2n_connection_free_proof)  *)

let S2N_CN_BLOB_FIELDS = prove
 (`!(a:int64) v s.
     read (memory :> bytes(a,24)) s = v
     ==> read (memory :> bytes64 a) s = s2n_blobv_data v /\
         read (memory :> bytes32(word_add a (word 8))) s = s2n_blobv_size v /\
         read (memory :> bytes32(word_add a (word 12))) s =
         s2n_blobv_alloc v /\
         read (memory :> bytes8(word_add a (word 16))) s = s2n_blobv_flags v`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_blobv_data; s2n_blobv_size; s2n_blobv_alloc;
              s2n_blobv_flags] THEN
  REWRITE_TAC[bytes64; bytes32; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8) /\
                          2 EXP 96 = 2 EXP (8 * 12) /\
                          2 EXP 128 = 2 EXP (8 * 16) /\
                          2 EXP 32 = 2 EXP (8 * 4) /\
                          2 EXP 8 = 2 EXP (8 * 1)`] THEN
  REWRITE_TAC[READ_BYTES_DIV; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_CN_FLAGS_BIT = prove
 (`!(a:int64) s f.
     read (memory :> bytes8 a) s = f /\ ~bit 0 (read (memory :> bytes8 a) s)
     ==> ~bit 0 f`,
  MESON_TAC[]);;

let S2N_CN_VAL4280 = prove
 (`val(word 4280:int32) = 4280`,
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONV_TAC NUM_REDUCE_CONV);;

(* The contents of the live blocks with the contents v of a block (p,n)      *)

let s2n_cn_upd = new_definition
 `s2n_cn_upd (cont:int64#num->num) (bk:int64#num) (v:num) (b:int64#num) =
    if b = bk then v else cont b`;;

let S2N_CN_ALL_UPD = prove
 (`!(cont:int64#num->num) p n v l (s:armstate).
     ALL (\blk. read (memory :> bytes blk) s = cont blk) l /\
     ALL (\(q,m). ~(q = p)) l
     ==> ALL (\blk. read (memory :> bytes blk) s = s2n_cn_upd cont (p,n) v blk)
             l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[s2n_cn_upd; PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

let S2N_CN_UPD_BACK = prove
 (`!(cont:int64#num->num) p n v l (s:armstate).
     ALL (\blk. read (memory :> bytes blk) s = s2n_cn_upd cont (p,n) v blk)
         l /\
     ALL (\(q,m). ~(q = p)) l
     ==> ALL (\blk. read (memory :> bytes blk) s = cont blk) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[s2n_cn_upd; PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

let S2N_CN_UPD_SPLIT = prove
 (`!(cont:int64#num->num) p n v l (s:armstate).
     ALL (\blk. read (memory :> bytes blk) s = s2n_cn_upd cont (p,n) v blk)
         (CONS (p,n) l) /\
     ALL (\(q,m). ~(q = p)) l
     ==> read (memory :> bytes(p,n)) s = v /\
         ALL (\blk. read (memory :> bytes blk) s = cont blk) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th))) THEN
    REWRITE_TAC[s2n_cn_upd];
    MATCH_MP_TAC S2N_CN_UPD_BACK THEN
    MAP_EVERY EXISTS_TAC [`p:int64`; `n:num`; `v:num`] THEN
    ASM_REWRITE_TAC[]]);;

let S2N_CN_ALL_UPD2 = prove
 (`!(cont:int64#num->num) p1 n1 v1 p2 n2 v2 l (s:armstate).
     ALL (\blk. read (memory :> bytes blk) s = cont blk) l /\
     ALL (\(q,m). ~(q = p1)) l /\ ALL (\(q,m). ~(q = p2)) l /\
     read (memory :> bytes(p1,n1)) s = v1 /\
     read (memory :> bytes(p2,n2)) s = v2 /\ ~(p1 = p2)
     ==> ALL (\blk. read (memory :> bytes blk) s =
                    s2n_cn_upd (s2n_cn_upd cont (p1,n1) v1) (p2,n2) v2 blk)
             (CONS (p2,n2) (CONS (p1,n1) l))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; MEM] THEN
  REWRITE_TAC[s2n_cn_upd; PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

let S2N_CN_WIPE_CONT = prove
 (`!(cont:int64#num->num) (p1:int64) (p2:int64) v1 v2 l (s:armstate).
     ALL (\blk. read (memory :> bytes blk) s =
                s2n_cn_upd (s2n_cn_upd cont (p1,560) v1) (p2,496) v2 blk)
         (FILTER (\(q,n). ~(q = p1) /\ ~(q = p2))
                 (CONS (p2,496) (CONS (p1,560) l))) /\
     ALL (\(q,m). ~(q = p1)) l /\ ALL (\(q,m). ~(q = p2)) l
     ==> ALL (\blk. read (memory :> bytes blk) s = cont blk) l`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER; FORALL_PAIR_THM; MEM] THEN
  REWRITE_TAC[s2n_cn_upd; PAIR_EQ] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

(* The HMAC state of the PRF space and the handshake hashes depend only on   *)
(* the bytes of their blocks and on the relations of their contexts          *)

let S2N_CN_SUBREAD = prove
 (`!(a:int64) n k l s s'.
     read (memory :> bytes(a,n)) s = read (memory :> bytes(a,n)) s' /\
     k + l <= n
     ==> read (memory :> bytes(word_add a (word k),l)) s =
         read (memory :> bytes(word_add a (word k),l)) s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. read (memory :> bytes(word_add a (word k),l)) t =
        (read (memory :> bytes(a,n)) t DIV 2 EXP (8 * k)) MOD 2 EXP (8 * l)`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  GEN_TAC THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_CN_READ_AS_BYTES = prove
 (`(!(x:int64) s. read (memory :> bytes64 x) s =
                  word(read (memory :> bytes(x,8)) s)) /\
   (!(x:int64) s. read (memory :> bytes32 x) s =
                  word(read (memory :> bytes(x,4)) s)) /\
   (!(x:int64) s. read (memory :> bytes16 x) s =
                  word(read (memory :> bytes(x,2)) s)) /\
   (!(x:int64) s. read (memory :> bytes8 x) s =
                  word(read (memory :> bytes(x,1)) s))`,
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE]);;

let S2N_CN_HMAC_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m st ictx ikctx octx
    okctx alg key msg s s'.
     read (memory :> bytes(st,240)) s = read (memory :> bytes(st,240)) s'
     ==> (s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key msg s <=>
          s2n_hmac_state_gcc13_O2 pc mds mdr H m st ictx ikctx octx okctx alg
            key msg s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k l. k + l <= 240
          ==> read (memory :> bytes(word_add st (word k),l)) s =
              read (memory :> bytes(word_add st (word k),l)) s'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CN_SUBREAD THEN
    EXISTS_TAC `240` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[WORD_ADD_0; ARITH] o
    SPECL [`0`; `4`]) THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2; s2n_hash_state_gcc13_O2] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  REWRITE_TAC[S2N_CN_READ_AS_BYTES] THEN
  ASM_SIMP_TAC[ARITH]);;

let S2N_CN_HASH_FRAME = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m st ctx alg ready bs
    s s'.
     read (memory :> bytes(st,40)) s = read (memory :> bytes(st,40)) s'
     ==> (s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s <=>
          s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s')`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k l. k + l <= 40
          ==> read (memory :> bytes(word_add st (word k),l)) s =
              read (memory :> bytes(word_add st (word k),l)) s'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CN_SUBREAD THEN
    EXISTS_TAC `40` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[WORD_ADD_0; ARITH] o
    SPECL [`0`; `8`]) THEN DISCH_TAC THEN
  REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  REWRITE_TAC[S2N_CN_READ_AS_BYTES] THEN
  ASM_SIMP_TAC[ARITH]);;

let S2N_CN_HASH_MDR = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m m' st ctx alg ready bs
    s.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s /\
     (!a bs. mdr m ctx a bs ==> mdr m' ctx a bs)
     ==> s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg ready bs s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hash_state_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
  POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let S2N_CN_CTXS_MDR = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m m' st c1 c2 c3 c4 s.
     s2n_hmac_ctxs_gcc13_O2 pc mdr m st c1 c2 c3 c4 s /\
     (!q a bs. MEM q [c1;c2;c3;c4] /\ mdr m q a bs ==> mdr m' q a bs)
     ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m' st c1 c2 c3 c4 s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2; MEM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let S2N_CN_HMAC_MDR = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m m' st c1 c2 c3 c4 alg
    key msg s.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st c1 c2 c3 c4 alg key msg s /\
     (!q a bs. MEM q [c1;c2;c3;c4] /\ mdr m q a bs ==> mdr m' q a bs)
     ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m' st c1 c2 c3 c4 alg key msg s`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC S2N_CN_CTXS_MDR THEN EXISTS_TAC `m:num` THEN
      ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(EXISTS_TAC `r:bool`) THEN
  MATCH_MP_TAC S2N_CN_HASH_MDR THEN EXISTS_TAC `m:num` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC th THEN REWRITE_TAC[MEM] THEN MESON_TAC[]));;

let S2N_CN_HMAC_MOVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) H m m' st c1 c2 c3 c4 alg
    key msg s s'.
     s2n_hmac_state_gcc13_O2 pc mds mdr H m st c1 c2 c3 c4 alg key msg s /\
     read (memory :> bytes(st,240)) s' = read (memory :> bytes(st,240)) s /\
     (!q a bs. MEM q [c1;c2;c3;c4] /\ mdr m q a bs ==> mdr m' q a bs)
     ==> s2n_hmac_state_gcc13_O2 pc mds mdr H m' st c1 c2 c3 c4 alg key msg
           s'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CN_HMAC_MDR THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_CN_HMAC_FRAME) THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]));;

let S2N_CN_HASH_MOVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m m' st ctx alg ready bs
    s s'.
     s2n_hash_state_gcc13_O2 pc mds mdr m st ctx alg ready bs s /\
     read (memory :> bytes(st,40)) s' = read (memory :> bytes(st,40)) s /\
     (!a bs. mdr m ctx a bs ==> mdr m' ctx a bs)
     ==> s2n_hash_state_gcc13_O2 pc mds mdr m' st ctx alg ready bs s'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CN_HASH_MDR THEN
  EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_CN_HASH_FRAME) THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]));;

let S2N_CN_HASHES_MOVE = prove
 (`!pc mds (mdr:num->int64->num->byte list->bool) m m' hs ctx bss wa wr s s'.
     s2n_handshake_hashes_gcc13_O2 pc mds mdr m hs ctx bss wa wr s /\
     read (memory :> bytes(hs,496)) s' = read (memory :> bytes(hs,496)) s /\
     (!i a bs. i <= 7 /\ mdr m (ctx i) a bs ==> mdr m' (ctx i) a bs)
     ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr m' hs ctx bss wa wr s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_handshake_hashes_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!k. k + 40 <= 496
        ==> read (memory :> bytes(word_add hs (word k),40)) s' =
            read (memory :> bytes(word_add hs (word k),40)) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CN_SUBREAD THEN
    EXISTS_TAC `496` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_CN_HASH_MOVE THEN
  EXISTS_TAC `m:num` THEN EXISTS_TAC `s:armstate` THEN
  ASM_SIMP_TAC[ARITH] THEN
  REPEAT GEN_TAC THEN
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th ORELSE
    (MP_TAC th THEN ASM_SIMP_TAC[ARITH] THEN NO_TAC)) THEN
  ASM_SIMP_TAC[ARITH]);;

let S2N_CN_FRESH_NOTMEM = prove
 (`!(mdr:num->int64->num->byte list->bool) m ctx c.
     (!i a bs. i <= 7 ==> ~mdr m (ctx i) a bs) /\ mdr m c 0 []
     ==> ~MEM c (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)`,
  REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2; MEM] THEN
  MESON_TAC[ARITH_RULE `0 <= 7 /\ 1 <= 7 /\ 2 <= 7 /\ 3 <= 7 /\ 4 <= 7 /\
                        5 <= 7 /\ 6 <= 7 /\ 7 <= 7`]);;

let S2N_CN_OR3_MEM = prove
 (`!(a:A) x y z. a = x \/ a = y \/ a = z <=> MEM a [x;y;z]`,
  REWRITE_TAC[MEM]);;

(* ------------------------------------------------------------------------- *)
(* The callees of S2N_CN_PHASE, specialized, and their handlers. The calls   *)
(* are steps k of the simulation (the bl being step k - 1).                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_BZ_TH =
  let th = SPECL [`b:int64`; `conn:int64`; `word 4280:int32`;
                  `word 4280:int32`]
             (REWRITE_RULE[S2N_CN_LEN]
               S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  GENL [`b:int64`; `conn:int64`]
   (REWRITE_RULE[S2N_CN_VAL4280; ARITH_RULE `MAX 4280 4280 = 4280`] th);;

let S2N_CN_BZ_TAC k =
  S2N_CN_SIM_TAC (S2N_CN_LEN, S2N_CN_EX, S2N_CN_BZ_TH)
   [`word_add stackpointer (word 1720):int64`; `conn:int64`; `pc:num`;
    `word(pc + 0x5dd78):int64`; `word_add stackpointer (word 1664):int64`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   k;;

let S2N_CN_FDC_TAC k =
  S2N_CN_SIM_TAC (S2N_CN_LEN, S2N_CN_EX, S2N_CN_FETCH_DEFAULT_CONFIG)
   [`t13:byte`; `fips:byte`; `pc:num`; `word(pc + 0x5dd84):int64`;
    `word_add stackpointer (word 1664):int64`] k;;

let S2N_CN_SC_TH =
  REWRITE_RULE[TAUT `(a:int64 = word 0) \/ p <=> ~(a = word 0) ==> p`]
    S2N_CN_SET_CONFIG_FRESH;;

let S2N_CN_SC_TAC k =
  S2N_CN_SIM_TAC (S2N_CN_LEN, S2N_CN_EX, S2N_CN_SC_TH)
   [`conn:int64`; `cfg:int64`; `word 0:int32`; `word 0:int32`;
    `word 0:int16`; `m:num`; `pc:num`; `word(pc + 0x5dd90):int64`;
    `word_add stackpointer (word 1664):int64`; `xnf:int64`; `snf:int64`;
    `xcf:int64`; `xpf:int64`; `x9f:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `xv:num->int64->x509_obj option`; `xo:num->K`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_CN_BI_TAC k =
  let sv = S2N_CN_STATE k in
  S2N_CN_W2_TAC sv THEN
  W(fun (asl,w) ->
    let d = S2N_CN_VALUE asl `read X1` sv
    and sz = S2N_CN_VALUE asl `read W2` sv
    and ra = S2N_CN_VALUE asl `read X30` sv in
    S2N_CN_SIM_TAC (S2N_CN_LEN, S2N_CN_EX,
                    S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`word_add stackpointer (word 1720):int64`; d; sz; `pc:num`; ra;
      `word_add stackpointer (word 1664):int64`; `tga:int64`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] k);;

(* the fields of the blob bv (the 24 bytes at stackpointer + 1720) at sv     *)

let S2N_CN_BLOBV_TAC bv sv =
  let rd = mk_comb(`read (memory :> bytes(word_add stackpointer (word 1720),
                                         24))`, sv) in
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = rd then
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
               (MATCH_MP S2N_CN_BLOB_FIELDS th)) else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    let eqs = CONJUNCTS th in
    let fl = last eqs in
    MAP_EVERY (ASSUME_TAC o SYM) (butlast eqs) THEN
    W(fun (asl,w) ->
      let bth = snd(find (fun (_,t) ->
        concl t = mk_neg(mk_comb(`bit 0:byte->bool`,lhand(concl fl)))) asl) in
      ASSUME_TAC(MATCH_MP S2N_CN_FLAGS_BIT (CONJ fl bth))));;

(* s2n_stuffer_init of the stuffer at conn + off from the blob of the frame  *)
(* (its 24 bytes abbreviated as bv); the flags byte of the stuffer after the *)
(* call is abbreviated as fv, so that its bits are pure facts                *)

let S2N_CN_SI_TAC bv fv off k =
  let sv = S2N_CN_STATE k and sv' = S2N_CN_STATE (k + 1) in
  let rd = mk_comb(`read (memory :> bytes(word_add stackpointer (word 1720),
                                         24))`, sv) in
  let frd = vsubst [sv',`s:armstate`; mk_small_numeral(off + 36),`n:num`]
              `read (memory :> bytes8(word_add conn (word n))) s` in
  ABBREV_TAC(mk_eq(bv,rd)) THEN S2N_CN_BLOBV_TAC bv sv THEN
  W(fun (asl,w) ->
    let st = S2N_CN_VALUE asl `read X0` sv
    and ra = S2N_CN_VALUE asl `read X30` sv in
    S2N_CN_SIM_TAC (S2N_CN_LEN, S2N_CN_EX,
                    S2N_STUFFER_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [st; `word_add stackpointer (word 1720):int64`; bv; `pc:num`; ra;
      `word_add stackpointer (word 1664):int64`; `tga:int64`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] k) THEN
  ABBREV_TAC(mk_eq(fv,frd));;

(* After a heap call at sv whose post gives the contents of live blocks as   *)
(* s2n_cn_upd cont (p,n) v: the contents of (p,n) and of the other blocks    *)

let S2N_CN_UNPACK_TAC sv =
  W(fun (asl,w) ->
    let is_upd tm = match tm with
        Comb(Comb(Comb(Comb(Const("s2n_cn_upd",_),_),_),_),_) -> true
      | _ -> false in
    let ath = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),
                  Abs(_,Comb(Comb(Const("=",_),
                    Comb(Comb(Const("read",_),_),s)),r))),_) ->
          s = sv && is_upd r
      | _ -> false) asl) in
    let hx = rand(concl ath) in
    let leq = snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = hx)
                       asl) in
    let ath' = REWRITE_RULE[leq] ath in
    let partial = MATCH_MP (REWRITE_RULE[IMP_CONJ] S2N_CN_UPD_SPLIT) ath' in
    let res = tryfind (fun (_,th) -> MATCH_MP partial th) asl in
    STRIP_ASSUME_TAC res) THEN
  S2N_CN_SNAPSHOT_TAC sv;;

(* The block (p,n) in the owned regions is apart from what the code writes   *)

let S2N_CN_BLOCK_APART_TAC p n =
  MAP_EVERY (fun y ->
    SUBGOAL_THEN (list_mk_icomb "nonoverlapping" [mk_pair(p,n); y]) MP_TAC
    THENL
     [MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      NO_TAC;
      REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN DISCH_TAC])
   [`(conn:int64,4280)`; `(tlsb:int64,36)`; `(ka:int64,kl:num)`;
    `(fr:int64,frl:num)`;
    `(word_sub stackpointer (word sk):int64,sk + 1744)`];;

let S2N_CN_PN_TH =
  CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
    S2N_PRF_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_CN_PN_TAC k =
  S2N_CN_SUB_HOOK_TAC (ALLOC_RESULT_TAC `alloc (h:H) 560 = (p1:int64,h2:H)`)
   (S2N_CN_EX, S2N_CN_PN_TH)
   [`conn:int64`; `word 0:int64`; `h:H`; `cont:int64#num->num`; `p1:int64`;
    `h2:H`; `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `m':num`; `pc:num`; `word(pc + 0x5ddf8):int64`;
    `word_add stackpointer (word 1664):int64`; `regions:(int64#num)list`;
    `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `nwf:int64`;
    `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`;
    `xof:int64`; `cpf:int64`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

(* After s2n_prf_new succeeded: the PRF space p1 apart from what the code    *)
(* writes, and its HMAC state frozen to its bytes pv1 at s42                 *)

let S2N_CN_POST_PN_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(p1:int64 = word 0)`
    then STRIP_ASSUME_TAC(MP th (ASSUME `~(p1:int64 = word 0)`))
    else NO_TAC) THEN
  S2N_CN_BLOCK_APART_TAC `p1:int64` `560` THEN
  ABBREV_TAC `pv1 = read (memory :> bytes(p1:int64,560)) s42` THEN
  SUBGOAL_THEN
   `!mm s'. (!q a bs. MEM q [ictx;ikctx;octx;okctx] /\
                      (mdr:num->int64->num->byte list->bool) m'' q a bs
                      ==> mdr mm q a bs) /\
            read (memory :> bytes(p1:int64,560)) s' = pv1
            ==> s2n_hmac_state_gcc13_O2 pc mds mdr H mm p1 ictx ikctx octx
                  okctx 0 [] [] s'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CN_HMAC_MOVE THEN
    MAP_EVERY EXISTS_TAC [`m'':num`; `s42:armstate`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_CN_SAME_PREFIX THEN
    MAP_EVERY EXISTS_TAC [`560`; `pv1:num`] THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC;
    ALL_TAC];;

let S2N_CN_HN_TH =
  REWRITE_RULE[S2N_CN_OR3_MEM]
   (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
     S2N_HANDSHAKE_HASHES_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_CN_HN_PRE_TAC sv =
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
    `ALL (\blk. read (memory :> bytes blk) s =
                s2n_cn_upd cont (p1:int64,560) pv1 blk) (live (h2:H))`)
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ALL] THEN CONJ_TAC THENL
     [REWRITE_TAC[s2n_cn_upd] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC S2N_CN_ALL_UPD THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ALLOC_RESULT_TAC `alloc (h2:H) 496 = (p2:int64,h3:H)`;;

let S2N_CN_HN_TAC k =
  S2N_CN_SUB_HOOK_TAC (S2N_CN_HN_PRE_TAC (S2N_CN_STATE k))
   (S2N_CN_EX, S2N_CN_HN_TH)
   [`word_add conn (word 1912):int64`; `word 0:int64`; `h2:H`;
    `s2n_cn_upd cont (p1,560) pv1`; `p2:int64`; `h3:H`; `mds:num->int64`;
    `m'':num`; `pc:num`; `word(pc + 0x5de04):int64`;
    `word_add stackpointer (word 1664):int64`; `regions:(int64#num)list`;
    `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `nwf:int64`;
    `dif:int64`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k THEN
  S2N_CN_UNPACK_TAC (S2N_CN_STATE (k + 1));;

(* After s2n_handshake_hashes_new succeeded: the hashes p2 apart from what   *)
(* the code writes, their state frozen to their bytes pv2 at s46, and the    *)
(* contexts of the PRF space keeping their relations in AWS-LC's region m''' *)

let S2N_CN_POST_HN_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(p2:int64 = word 0)`
    then STRIP_ASSUME_TAC(MP th (ASSUME `~(p2:int64 = word 0)`))
    else NO_TAC) THEN
  SUBGOAL_THEN
   `~(p1:int64 = p2) /\
    ALL (\(q,m:num). ~(q = p2:int64)) ((live:H->(int64#num)list) h)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th ->
      aconv (concl th)
       `ALL (\(q,m:num). ~(q = p2:int64)) ((live:H->(int64#num)list) h2)`))
    THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && lhs(concl th) = `(live:H->(int64#num)list) h2`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REWRITE_TAC[ALL] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_CN_BLOCK_APART_TAC `p2:int64` `496` THEN
  ABBREV_TAC `pv2 = read (memory :> bytes(p2:int64,496)) s46` THEN
  SUBGOAL_THEN
   `!mm s'. (!i a bs. i <= 7 /\
                      (mdr:num->int64->num->byte list->bool) m'''
                        (ctx' i) a bs
                      ==> mdr mm (ctx' i) a bs) /\
            read (memory :> bytes(p2:int64,496)) s' = pv2
            ==> s2n_handshake_hashes_gcc13_O2 pc mds mdr mm p2 ctx' (\a. []) 0
                  T s'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CN_HASHES_MOVE THEN
    MAP_EVERY EXISTS_TAC [`m''':num`; `s46:armstate`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `s2n_hmac_state_gcc13_O2 pc mds mdr H m'' p1 ictx ikctx octx okctx 0 [] []
      s46`
  MP_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "s2n_hmac_state_gcc13_O2")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[s2n_hmac_state_gcc13_O2; s2n_hmac_keyed_gcc13_O2;
              s2n_hmac_ctxs_gcc13_O2] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC
     (filter (fun c -> is_comb(concl c) &&
                       (match fst(strip_comb(concl c)) with
                          Var("mdr",_) -> true | _ -> false))
             (CONJUNCTS th))) THEN
  MAP_EVERY (fun c ->
    MP_TAC(SPECL [`mdr:num->int64->num->byte list->bool`; `m'':num`;
                  `ctx':num->int64`; c] S2N_CN_FRESH_NOTMEM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`ictx:int64`; `ikctx:int64`; `octx:int64`; `okctx:int64`] THEN
  SUBGOAL_THEN
   `!q a bs. MEM q [ictx;ikctx;octx;okctx] /\
             (mdr:num->int64->num->byte list->bool) m'' q a bs
             ==> mdr m''' q a bs`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o
      REWRITE_RULE[s2n_handshake_hashes_frame_gcc13_O2] o
      check (fun th -> is_comb(concl th) &&
        (match fst(strip_comb(concl th)) with
           Const("s2n_handshake_hashes_frame_gcc13_O2",_) -> true
         | _ -> false))) THEN
    REWRITE_TAC[MEM] THEN
    W(fun (asl,w) ->
      let nm = filter (fun th -> is_neg(concl th) &&
                 free_in `s2n_handshake_hashes_ctxs_gcc13_O2 ctx'` (concl th))
                 (map snd asl) in
      MESON_TAC nm);
    ALL_TAC];;

(* The contents of the live blocks with those of the PRF space and the       *)
(* handshake hashes, at sv                                                   *)

let S2N_CN_CONT3_TAC sv =
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
    `ALL (\blk. read (memory :> bytes blk) s =
                s2n_cn_upd (s2n_cn_upd cont (p1:int64,560) pv1) (p2:int64,496)
                  pv2 blk) (live (h3:H))`)
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_CN_ALL_UPD2 THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_CN_GA_TH =
  GEN `st:int64`
   (REWRITE_RULE[VAL_WORD_0]
     (SPECL [`st:int64`; `word 0:int32`]
       (REWRITE_RULE[S2N_CN_LEN]
         S2N_STUFFER_GROWABLE_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)));;

(* s2n_stuffer_growable_alloc(st, 0), with alloc h3 0 = (pg,hg) (introduced  *)
(* before the first of the three calls; no block is allocated)               *)

let S2N_CN_GA_INTRO_TAC =
  MP_TAC(ISPEC `alloc (h3:H) 0:int64#H` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `pg:int64` (X_CHOOSE_THEN `hg:H` ASSUME_TAC));;

let S2N_CN_GA_TAC k =
  let pg = `pg:int64` and hg = `hg:H` in
  let sv = S2N_CN_STATE k in
  let pre = S2N_CN_W1_TAC sv THEN S2N_CN_CONT3_TAC sv in
  W(fun (asl,w) ->
    let st = S2N_CN_VALUE asl `read X0` sv
    and ra = S2N_CN_VALUE asl `read X30` sv in
    S2N_CN_SUB_HOOK_TAC pre (S2N_CN_EX, S2N_CN_GA_TH)
     [st; `h3:H`; `s2n_cn_upd (s2n_cn_upd cont (p1,560) pv1) (p2,496) pv2`;
      pg; hg; `pc:num`; ra; `word_add stackpointer (word 1664):int64`;
      `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
      `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
      `fm:int64`; `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`;
      `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k) THEN
  S2N_CN_UNPACK_TAC (S2N_CN_STATE (k + 1)) THEN
  S2N_CN_UNPACK_TAC (S2N_CN_STATE (k + 1));;

let S2N_CN_TS_TAC k =
  S2N_CN_SIM_TAC (S2N_CN_LEN, S2N_CN_EX,
                  S2N_TIMER_START_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`cfg:int64`; `word_add conn (word 104):int64`; `clk:int64`; `cctx:int64`;
    `pc:num`; `word(pc + 0x5de70):int64`;
    `word_add stackpointer (word 1664):int64`; `tga:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `fr:int64`; `frl:num`; `cgf:int64`] k;;

let S2N_CN_WIPE_TH = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) S2N_CN_WIPE_FRESH;;

let S2N_CN_WIPE_PRE_TAC sv =
  S2N_CN_CONT3_TAC sv THEN
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
    `s2n_hmac_state_gcc13_O2 pc mds mdr (H:num->byte list->byte list) m''' p1
       ictx ikctx octx okctx 0 [] [] s`) ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "s2n_hmac_state_gcc13_O2")) (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
    `s2n_handshake_hashes_gcc13_O2 pc mds mdr m''' p2 ctx' (\a. []) 0 T s`)
  ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
             fst(dest_const t) = "s2n_handshake_hashes_gcc13_O2")) (concl th)))
    THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `MEM (p1:int64,560) (live (h3:H)) /\ MEM (p2:int64,496) (live h3)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[MEM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(ctx = word 0 \/
     (xv:num->int64->x509_obj option) m''' ctx = SOME X509_store_ctx) /\
    (ch = word 0 \/ ?n. xv m''' ch = SOME(X509_cert_stack n))`
  (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THENL
   [SUBGOAL_THEN `(xv:num->int64->x509_obj option) m''' = xv m'`
     (fun th -> REWRITE_TAC[th]) THENL
     [SUBGOAL_THEN `(ko:num->K) m''' = ko m'` ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
          (match fst(strip_comb(concl th)) with
             Const("s2n_hmac_frame",_) -> true | _ -> false))) THEN
        FIRST_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
          (match fst(strip_comb(concl th)) with
             Const("s2n_handshake_hashes_frame_gcc13_O2",_) -> true
           | _ -> false))) THEN
        REWRITE_TAC[s2n_hmac_frame; s2n_handshake_hashes_frame_gcc13_O2] THEN
        MESON_TAC[];
        ALL_TAC] THEN
      FIRST_ASSUM(fun th ->
        if is_forall(concl th) &&
           (match snd(strip_forall(concl th)) with
              Comb(Comb(Const("==>",_),Comb(Comb(Const("=",_),
                     Comb(Var("ko",_),_)),_)),_) -> true
            | _ -> false)
        then MP_TAC(SPECL [`m''':num`; `m':num`] th) else NO_TAC) THEN
      ANTS_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(ACCEPT_TAC o CONJUNCT1)];
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(ctx:int64 = word 0)`)) THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(ch:int64 = word 0)`)) THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  MAP_EVERY (fun k ->
    SUBGOAL_THEN (vsubst [sv,`s:armstate`]
      (mk_comb(mk_comb(`s2n_cn_empty_growable_gcc13_O2`,
                       mk_comb(`word_add (conn:int64)`,
                               mk_comb(`word:num->int64`,mk_small_numeral k))),
               `s:armstate`)))
    ASSUME_TAC THENL
     [REWRITE_TAC[s2n_cn_empty_growable_gcc13_O2] THEN
      CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) [1672; 1752; 1872];;

let S2N_CN_WIPE_TAC k =
  let sv = S2N_CN_STATE k in
  S2N_CN_SUB_HOOK_TAC (S2N_CN_WIPE_PRE_TAC sv) (S2N_CN_EX, S2N_CN_WIPE_TH)
   [`conn:int64`; `cfg:int64`; `word_zx (x21:int64):int32`; `fl:int32`;
    `ctx:int64`; `ch:int64`; `p1:int64`; `ictx:int64`; `ikctx:int64`;
    `octx:int64`; `okctx:int64`; `p2:int64`; `ctx':num->int64`; `ab:num`;
    `hb:num`; `tb:num`; `mds:num->int64`; `H:num->byte list->byte list`;
    `HL:num->num`; `m''':num`; `h3:H`;
    `s2n_cn_upd (s2n_cn_upd cont (p1,560) pv1) (p2,496) pv2`; `pc:num`;
    `word(pc + 0x5de7c):int64`; `word_add stackpointer (word 1664):int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `fm:int64`; `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`;
    `mcf:int64`; `nwf:int64`; `fcf:int64`; `rsf:int64`; `dif:int64`;
    `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`; `xof:int64`;
    `cpf:int64`; `ccf:int64`; `mlf:int64`; `zf:int64`; `cff:int64`;
    `aff:int64`; `xnf:int64`; `snf:int64`; `xcf:int64`; `xpf:int64`;
    `x9f:int64`; `pkf:int64`; `dff:int64`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `aeadv:num->int64->(num#byte list)option`; `blkv:num->int64->num option`;
    `cipv:num->int64->C option`; `ao:num->L`;
    `xv:num->int64->x509_obj option`; `xo:num->K`;
    `kv:num->int64->kex_obj option`; `dhv:num->int64->bool`; `dho:num->K`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`; `kko:num->K`] k;;

(* After s2n_connection_wipe: the contents of the blocks of h at sv          *)

let S2N_CN_POST_WIPE_TAC sv =
  W(fun (asl,w) ->
    let leqs = filter (fun th -> is_eq(concl th) && is_comb(lhs(concl th)) &&
                 (match fst(strip_comb(lhs(concl th))) with
                    Var("live",_) -> true | _ -> false)) (map snd asl) in
    let th = REWRITE_RULE (map GSYM leqs)
              (ISPECL [`cont:int64#num->num`; `p1:int64`; `p2:int64`;
                       `pv1:num`; `pv2:num`;
                       `(live:H->(int64#num)list) h`; sv]
                      S2N_CN_WIPE_CONT) in
    let th' = REWRITE_RULE[IMP_CONJ] th in
    let r1 = tryfind (fun (_,a) -> MATCH_MP th' a) asl in
    let r2 = tryfind (fun (_,a) -> MATCH_MP r1 a) asl in
    let r3 = tryfind (fun (_,a) -> MATCH_MP r2 a) asl in
    ASSUME_TAC r3) THEN
  S2N_CN_SNAPSHOT_TAC sv;;

(* The ends of the paths at the merge point (offset 324, pc + 384644)        *)

let S2N_CN_SNAP_HEAP asl =
  let th = snd(find (is_alloc_snapshot o concl o snd) asl) in
  rand(rator(rator(rator(concl th))));;

let S2N_CN_HEAP_FACTS asl =
  filter (fun th -> let c = concl th in
     (is_eq c && is_comb(lhs c) &&
      (match fst(strip_comb(lhs c)) with Var("live",_) -> true
                                      | _ -> false)) ||
     (match c with
        Comb(Comb(Const("MEM",_),_),_) -> true | _ -> false) ||
     (is_forall c &&
      (match snd(strip_forall c) with
         Comb(Comb(Const("==>",_),Comb(Comb(Const("MEM",_),_),_)),_) -> true
       | _ -> false))) (map snd asl);;

let S2N_CN_ERR_END_TAC =
  W(fun (asl,w) -> S2N_CN_FINAL_STATE_TAC (rand w)) THEN
  ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) -> EXISTS_TAC (S2N_CN_SNAP_HEAP asl)) THEN
  ASM_REWRITE_TAC[MEM] THEN
  W(fun (asl,w) -> MESON_TAC(MEM::S2N_CN_HEAP_FACTS asl));;

let S2N_CN_OK_END_TAC =
  W(fun (asl,w) -> S2N_CN_FINAL_STATE_TAC (rand w)) THEN
  ASM_REWRITE_TAC[] THEN EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let facts = MEM::S2N_CN_HEAP_FACTS asl in
    REPEAT CONJ_TAC THEN TRY(MESON_TAC facts) THEN
    MAP_EVERY EXISTS_TAC [`p1:int64`; `p2:int64`] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC facts);;

let S2N_CN_ERR_PATH_TAC =
  let target = `word (pc + 384644):int64` in
  let rec go n (asl,w as g) =
    let sv = rand w in
    let pcv = S2N_CN_VALUE asl `read PC` sv in
    if pcv = target then S2N_CN_ERR_END_TAC g
    else if n = 0 then failwith "S2N_CN_ERR_PATH_TAC" else
    let nm = fst(dest_var sv) in
    let k = int_of_string(String.sub nm 1 (String.length nm - 1)) + 1 in
    (ARM_STEPS_TAC S2N_CN_EX [k] THEN go (n - 1)) g in
  go 2;;

(* The error path after a callee failed (the result -1 in X0), if it is one  *)

let S2N_CN_ERRS_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Comb(Const("eventually",_),_),_),sv) ->
        let x0 = try Some(S2N_CN_VALUE asl `read X0` sv)
                 with Failure _ -> None in
        if x0 = Some `word 4294967295:int64` then S2N_CN_ERR_PATH_TAC
        else ALL_TAC
    | _ -> ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The preparation of S2N_CN_PHASE.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_PHASE_INTRO_TAC =
  let vs = fst(strip_forall S2N_CN_PHASE_STMT) in
  let rec split l = match l with
      [] -> [],[]
    | v::t -> if fst(dest_var v) = "stackpointer" then [],l
              else let a,b = split t in v::a,b in
  let pre,post = split vs in
  MAP_EVERY X_GEN_TAC pre THEN WORD_FORALL_OFFSET_TAC 1664 THEN
  MAP_EVERY X_GEN_TAC post THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

let S2N_CN_PHASE_PREP_TAC =
  let cfg_eq th =
    is_eq(concl th) &&
    lhs(concl th) = `s2n_cn_default_config_gcc13_O2 pc t13 fips` in
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1664):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 1744 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CN_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(conn:int64 = word 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `4280`; `0`] S2N_CN_NZ) THEN
    ASM_REWRITE_TAC[WORD_ADD_0; ARITH];
    ALL_TAC] THEN
  S2N_CN_NZ_TAC `conn:int64`
   [104; 1608; 1624; 1632; 1672; 1752; 1808; 1816; 1872; 1912; 3856;
    4000] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `1744`; `1720`] S2N_CN_NZ) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `nonoverlapping (word pc:int64,libs2n_size:num)
                   (word(pc + libs2n_data),libs2n_data_size:num)`
  ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  MAP_EVERY (fun x ->
    SUBGOAL_THEN x ASSUME_TAC THENL
     [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `(word(pc + libs2n_data):int64,libs2n_data_size:num)` THEN
      FIRST_ASSUM(fun th ->
        if cfg_eq th then REWRITE_TAC[GSYM th] else NO_TAC) THEN
      REWRITE_TAC[S2N_CN_CONFIG_CONTAINED] THEN ASM_REWRITE_TAC[] THEN
      NO_TAC;
      ALL_TAC])
   [`nonoverlapping (cfg:int64,552) (word pc:int64,libs2n_size:num)`;
    `nonoverlapping (cfg:int64,552)
                    (word_sub stackpointer (word sk):int64,sk + 1744)`;
    `nonoverlapping (cfg:int64,552) (conn:int64,4280)`;
    `nonoverlapping (cfg:int64,552) (tlsb:int64,36)`;
    `nonoverlapping (cfg:int64,552) (ka:int64,kl:num)`] THEN
  SUBGOAL_THEN `ALL (nonoverlapping (cfg:int64,552)) regions` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CN_CONTAINED_ALL THEN
    EXISTS_TAC `(word(pc + libs2n_data):int64,libs2n_data_size:num)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      if cfg_eq th then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    REWRITE_TAC[S2N_CN_CONFIG_CONTAINED];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]);;

let S2N_CN_PHASE_INIT_TAC =
  GHOST_INTRO_TAC `x21:int64` `read X21` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN `mode:int32 = word_zx(x21:int64)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `read W21 s0`)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_CN_SNAPSHOT_TAC `s0:armstate`;;

(* The zero bytes of the connection after s2n_blob_zero, in the pieces that  *)
(* the callees need                                                          *)

let S2N_CN_ZERO_PIECES_TAC sv =
  let w64,w32,w16,w8 = match CONJUNCTS S2N_CN_ZERO_WORDS with
      [a;b;c;d] -> a,b,c,d | _ -> failwith "S2N_CN_ZERO_PIECES_TAC" in
  let piece th k n =
    MP_TAC(SPECL ([`conn:int64`; `4280`; mk_small_numeral k] @
                  (if n = 0 then [] else [mk_small_numeral n]) @ [sv]) th) THEN
    ASM_REWRITE_TAC[ARITH; WORD_ADD_0] THEN DISCH_TAC in
  MAP_EVERY (fun (k,n) -> piece S2N_CN_ZERO_SUB k n)
   [0,92; 96,1940; 2040,24; 2066,2214; 168,16; 592,560; 1552,32; 1712,40;
    2648,128; 3648,120; 3792,64; 4040,72; 4128,24; 4160,40] THEN
  MAP_EVERY (fun k -> piece w64 k 0) [1608; 1912] THEN
  MAP_EVERY (fun k -> piece w32 k 0) [92; 2036] THEN
  piece w16 2064 0;;

(* ------------------------------------------------------------------------- *)
(* The proof of S2N_CN_PHASE: each call that can fail splits the goal and    *)
(* the error paths (result -1) are closed at once (S2N_CN_ERRS_TAC).         *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_PHASE_TAC =
  S2N_CN_PHASE_INTRO_TAC THEN
  ABBREV_TAC `cfg = s2n_cn_default_config_gcc13_O2 pc t13 fips` THEN
  S2N_CN_PHASE_PREP_TAC THEN S2N_CN_PHASE_INIT_TAC THEN
  (*** s2n_blob_zero, s2n_fetch_default_config, s2n_connection_set_config ***)
  ARM_STEPS_TAC S2N_CN_EX (1--2) THEN S2N_CN_BZ_TAC 3 THEN
  S2N_CN_ZERO_PIECES_TAC `s3:armstate` THEN
  ARM_STEPS_TAC S2N_CN_EX (4--6) THEN S2N_CN_FDC_TAC 7 THEN
  ARM_STEPS_TAC S2N_CN_EX (8--10) THEN
  S2N_CN_SC_TAC 11 THEN S2N_CN_ERRS_TAC THEN
  (*** the stuffers alert_in and client_ticket_to_decrypt ***)
  ARM_STEPS_TAC S2N_CN_EX (12--19) THEN S2N_CN_BI_TAC 20 THEN
  ARM_STEPS_TAC S2N_CN_EX (21--24) THEN
  S2N_CN_SI_TAC `ab:num` `fa:byte` 1816 25 THEN
  ARM_STEPS_TAC S2N_CN_EX (26--32) THEN S2N_CN_BI_TAC 33 THEN
  ARM_STEPS_TAC S2N_CN_EX (34--37) THEN
  S2N_CN_SI_TAC `tb:num` `ft:byte` 4000 38 THEN
  ARM_STEPS_TAC S2N_CN_EX (39--41) THEN
  (*** s2n_prf_new ***)
  MP_TAC(ISPEC `alloc (h:H) 560:int64#H` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `p1:int64` (X_CHOOSE_THEN `h2:H` ASSUME_TAC)) THEN
  ASM_CASES_TAC `p1:int64 = word 0` THEN
  S2N_CN_PN_TAC 42 THEN S2N_CN_ERRS_TAC THEN
  S2N_CN_POST_PN_TAC THEN
  (*** s2n_handshake_hashes_new ***)
  ARM_STEPS_TAC S2N_CN_EX (43--45) THEN
  MP_TAC(ISPEC `alloc (h2:H) 496:int64#H` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `p2:int64` (X_CHOOSE_THEN `h3:H` ASSUME_TAC)) THEN
  ASM_CASES_TAC `p2:int64 = word 0` THEN
  S2N_CN_HN_TAC 46 THEN S2N_CN_ERRS_TAC THEN
  S2N_CN_POST_HN_TAC THEN
  (*** the stuffer header_in ***)
  ARM_STEPS_TAC S2N_CN_EX (47--53) THEN S2N_CN_BI_TAC 54 THEN
  ARM_STEPS_TAC S2N_CN_EX (55--58) THEN
  S2N_CN_SI_TAC `hb:num` `fh:byte` 1632 59 THEN
  (*** the growable stuffers out, buffer_in and handshake.io ***)
  ARM_STEPS_TAC S2N_CN_EX (60--63) THEN S2N_CN_GA_INTRO_TAC THEN
  S2N_CN_GA_TAC 64 THEN
  ARM_STEPS_TAC S2N_CN_EX (65--68) THEN S2N_CN_GA_TAC 69 THEN
  ARM_STEPS_TAC S2N_CN_EX (70--73) THEN S2N_CN_GA_TAC 74 THEN
  (*** s2n_timer_start and s2n_connection_wipe ***)
  ARM_STEPS_TAC S2N_CN_EX (75--78) THEN
  S2N_CN_TS_TAC 79 THEN S2N_CN_ERRS_TAC THEN
  ARM_STEPS_TAC S2N_CN_EX (80--82) THEN
  S2N_CN_WIPE_TAC 83 THEN S2N_CN_POST_WIPE_TAC `s83:armstate` THEN
  S2N_CN_ERRS_TAC THEN
  ARM_STEPS_TAC S2N_CN_EX [84] THEN S2N_CN_OK_END_TAC;;

let S2N_CN_PHASE = prove(S2N_CN_PHASE_STMT, S2N_CN_PHASE_TAC);;

(* ------------------------------------------------------------------------- *)
(* The theorem: the prologue and s2n_alloc in the model of the caller, then  *)
(* S2N_CN_PHASE in the model with the connection's block carved out.         *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_POS = ARITH_RULE `0 < 4280`;;

let S2N_CN_W4280_NZ = prove
 (`~(word 4280:int32 = word 0)`,
  CONV_TAC(RAND_CONV WORD_REDUCE_CONV) THEN REWRITE_TAC[]);;

let S2N_CN_ALLOC_TH =
  GEN `b:int64`
   (REWRITE_RULE[S2N_CN_VAL4280; S2N_CN_W4280_NZ]
     (SPECL [`b:int64`; `word 4280:int32`]
       (REWRITE_RULE[S2N_CN_LEN]
          S2N_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)));;

let S2N_CN_MAYCHANGE_M5 = prove
 (`!a1 a2 a3 a4 a5 (L:(int64#num)list).
     MAYCHANGE [memory :> bytes a1; memory :> bytes a2; memory :> bytes a3;
                memory :> bytes a4; memory :> bytes a5] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) L) =
     MAYCHANGE (MAP (\r. memory :> bytes r)
                    (CONS a1 (CONS a2 (CONS a3 (CONS a4 (CONS a5 L))))))`,
  REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; SEQ_ASSOC]);;

let S2N_CN_MAYCHANGE_M4 = prove
 (`!a1 a2 a3 a4 (L:(int64#num)list).
     MAYCHANGE [memory :> bytes a1; memory :> bytes a2; memory :> bytes a3;
                memory :> bytes a4] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) L) =
     MAYCHANGE (MAP (\r. memory :> bytes r)
                    (CONS a1 (CONS a2 (CONS a3 (CONS a4 L)))))`,
  REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; SEQ_ASSOC]);;

(* The frame of S2N_CN_PHASE in the carved model inside that of the regions  *)

let S2N_CN_FRAME_WIDEN = prove
 (`!conn (regions:(int64#num)list) tlsb ka kl fr frl (sp:int64) sk.
     ALL (nonoverlapping (word 0,1)) regions /\
     EX (contained (conn,4280)) regions /\ val conn + 4280 <= 2 EXP 64
     ==> (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
          MAYCHANGE [X19; X30] ,,
          MAYCHANGE [memory :> bytes(conn,4280);
                     memory :> bytes(tlsb,36); memory :> bytes(ka,kl);
                     memory :> bytes(fr,frl);
                     memory :> bytes(word_sub sp (word sk),sk + 1744)] ,,
          MAYCHANGE (MAP (\r. memory :> bytes r)
                         (alloc_ib_carve conn 4280 regions)))
         subsumed
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
          MAYCHANGE [X19; X30] ,,
          MAYCHANGE [memory :> bytes(tlsb,36); memory :> bytes(ka,kl);
                     memory :> bytes(fr,frl);
                     memory :> bytes(word_sub sp (word sk),sk + 1744)] ,,
          MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[S2N_CN_MAYCHANGE_M5; S2N_CN_MAYCHANGE_M4] THEN
  REWRITE_TAC[SEQ_ASSOC] THEN
  REWRITE_TAC[subsumed] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ALLOC_IB_FRAME_WEAKEN THEN
  FIRST_X_ASSUM(fun th ->
    EXISTS_TAC (rand(rand(rand(rator(rator(concl th)))))) THEN
    ASSUME_TAC th) THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN REWRITE_TAC[EX] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT DISJ2_TAC THENL
   [MATCH_MP_TAC ALLOC_IB_EX_CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`conn:int64`; `4280`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC ALLOC_IB_EX_CARVE_REGIONS THEN
    MAP_EVERY EXISTS_TAC [`conn:int64`; `4280`] THEN
    ASM_REWRITE_TAC[S2N_CN_POS]]);;

(* S2N_CN_PHASE in the model with the connection's block carved out          *)

let S2N_CN_PHASEC =
  CONV_RULE(RAND_CONV(RATOR_CONV
    (ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV THENC
     DEPTH_CONV NUM_ADD_CONV)))
  (REWRITE_RULE[ALLOC_STACK_OFFSET]
   (INST [`alloc_ib_carve conn 4280 regions:(int64#num)list`,
          `regions:(int64#num)list`;
          `alloc_ib_repr (heap_repr:H->armstate->bool) live conn 4280`,
          `heap_repr:H->armstate->bool`;
          `alloc_ib_live (live:H->(int64#num)list) conn`,
          `live:H->(int64#num)list`;
          `word_add stackpointer (word 1664):int64`,
          `stackpointer:int64`;
          `x19_init:int64`, `x19v:int64`; `x20_init:int64`, `x20v:int64`;
          `x21_init:int64`, `x21v:int64`; `x29_init:int64`, `x29v:int64`;
          `returnaddress:int64`, `retv:int64`]
     (SPEC_ALL S2N_CN_PHASE)));;

let S2N_CN_LIVE_CARVE = prove
 (`!(live:H->(int64#num)list) h h1 p n.
     live h1 = CONS (p,n) (live h) /\ ALL (\(q,m). ~(q = p)) (live h)
     ==> alloc_ib_live live p h1 = live h`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[alloc_ib_live; FILTER] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC FILTER_ALL THEN ASM_REWRITE_TAC[]);;

let S2N_CN_MEM_CARVE = prove
 (`!(live:H->(int64#num)list) p h b.
     MEM b (alloc_ib_live live p h) ==> MEM b (live h)`,
  REWRITE_TAC[alloc_ib_live; MEM_FILTER] THEN MESON_TAC[]);;

let S2N_CN_WZX_ZX = prove
 (`!x:int64. word_zx(word_zx(word_zx x:int32):int64):int32 = word_zx x`,
  GEN_TAC THEN SIMP_TAC[WORD_ZX_ZX; DIMINDEX_32; DIMINDEX_64; ARITH]);;

let S2N_CN_MAIN_INTRO_TAC =
  let vs = fst(strip_forall
                S2N_CONNECTION_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT) in
  let rec split l = match l with
      [] -> [],[]
    | v::t -> if fst(dest_var v) = "stackpointer" then [],l
              else let a,b = split t in v::a,b in
  let pre,post = split vs in
  let is_allpairs th = match concl th with
      Comb(Comb(Comb(Const("ALLPAIRS",_),_),_),_) -> true | _ -> false in
  MAP_EVERY X_GEN_TAC pre THEN WORD_FORALL_OFFSET_TAC 1744 THEN
  MAP_EVERY X_GEN_TAC post THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ALLPAIRS; ALL] o
              check is_allpairs) THEN
  W(fun (asl,w) -> MAP_EVERY (fun (_,th) -> match concl th with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),
           Comb(Comb(Const("CONS",_),_),_)) ->
        STRIP_ASSUME_TAC(REWRITE_RULE[ALL] th)
    | _ -> ALL_TAC) asl);;

let S2N_CN_MAIN_PREP_TAC =
  let cfg_eq th =
    is_eq(concl th) &&
    lhs(concl th) = `s2n_cn_default_config_gcc13_O2 pc t13 fips` in
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1744):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 1744 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CN_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `1744`; `1720`] S2N_CN_NZ) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `malloc_contract fm ea el ev sk regions (heap_repr:H->armstate->bool) live
      alloc /\
    free_contract ff ea el ev sk regions heap_repr live free`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC ALLOC_IB_MALLOC_OLD THEN
      MAP_EVERY EXISTS_TAC [`align:num`; `free:H->int64->H`];
      MATCH_MP_TAC ALLOC_IB_FREE_OLD THEN
      MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`]] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `cfg = s2n_cn_default_config_gcc13_O2 pc t13 fips` THEN
  SUBGOAL_THEN
   `nonoverlapping (word pc:int64,libs2n_size:num)
                   (word(pc + libs2n_data),libs2n_data_size:num)`
  ASSUME_TAC THENL [NONOVERLAPPING_TAC; ALL_TAC] THEN
  MAP_EVERY (fun x ->
    SUBGOAL_THEN x ASSUME_TAC THENL
     [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `(word(pc + libs2n_data):int64,libs2n_data_size:num)` THEN
      FIRST_ASSUM(fun th ->
        if cfg_eq th then REWRITE_TAC[GSYM th] else NO_TAC) THEN
      REWRITE_TAC[S2N_CN_CONFIG_CONTAINED] THEN ASM_REWRITE_TAC[] THEN
      NO_TAC;
      ALL_TAC])
   [`nonoverlapping (cfg:int64,552) (word pc:int64,libs2n_size:num)`;
    `nonoverlapping (cfg:int64,552)
                    (word_sub stackpointer (word sk):int64,sk + 1744)`;
    `nonoverlapping (cfg:int64,552) (tlsb:int64,36)`;
    `nonoverlapping (cfg:int64,552) (ka:int64,kl:num)`] THEN
  SUBGOAL_THEN `ALL (nonoverlapping (cfg:int64,552)) regions` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CN_CONTAINED_ALL THEN
    EXISTS_TAC `(word(pc + libs2n_data):int64,libs2n_data_size:num)` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th ->
      if cfg_eq th then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    REWRITE_TAC[S2N_CN_CONFIG_CONTAINED];
    ALL_TAC];;

let S2N_CN_MAIN_INIT_TAC =
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x0:int64` `read X0` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  SUBGOAL_THEN `mode:int32 = word_zx(x0:int64)` SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `read W0 s0`)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_CN_SNAPSHOT_TAC `s0:armstate` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]);;

let S2N_CN_ALLOC_TAC k =
  S2N_CN_W1_TAC (S2N_CN_STATE k) THEN
  S2N_CN_SUB_HOOK_TAC (ALLOC_RESULT_TAC `alloc (h:H) 4280 = (p:int64,h1:H)`)
   (S2N_CN_EX, S2N_CN_ALLOC_TH)
   [`word_add stackpointer (word 1720):int64`; `h:H`; `cont:int64#num->num`;
    `p:int64`; `h1:H`; `pc:num`; `word(pc + 0x5dd6c):int64`;
    `word_add stackpointer (word 1664):int64`; `regions:(int64#num)list`;
    `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;


(* ------------------------------------------------------------------------- *)
(* The connection's block p in the model of the caller: the facts that the   *)
(* carved instance of S2N_CN_PHASE needs (the block apart from (ea,el) and   *)
(* from the other ranges, the frame widened to the owned regions, the mode   *)
(* in W21), the instance with its antecedents, and the epilogue.             *)
(* ------------------------------------------------------------------------- *)

let S2N_CN_PH_INST =
  INST [`p:int64`,`conn:int64`; `h1:H`,`h:H`;
        `word_zx (x0:int64):int32`,`mode:int32`] S2N_CN_PHASEC;;
let S2N_CN_PH_ANT_TAC =
  REPEAT CONJ_TAC THEN
  FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    CONV_TAC NORMALIZE_ALIGNED_WORD_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC ALLOC_IB_MODEL THEN ASM_REWRITE_TAC[S2N_CN_POS] THEN NO_TAC;
    MATCH_MP_TAC ALLOC_IB_MALLOC_CARVE THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `free:H->int64->H`] THEN
    ASM_REWRITE_TAC[S2N_CN_POS] THEN NO_TAC;
    MATCH_MP_TAC ALLOC_IB_FREE_CARVE THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`] THEN
    ASM_REWRITE_TAC[S2N_CN_POS] THEN NO_TAC;
    MATCH_MP_TAC ALLOC_IB_CARVE_ALLPAIRS THEN
    ASM_REWRITE_TAC[S2N_CN_POS] THEN NO_TAC;
    MATCH_MP_TAC ALLOC_IB_CARVE_INSIDE THEN
    ASM_REWRITE_TAC[CONTAINED_REFL; S2N_CN_POS] THEN NO_TAC;
    PRINT_GOAL_TAC THEN FAIL_TAC "S2N_CN_PH_ANT_TAC"];;
let S2N_CN_MAIN_FACTS_TAC =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(p:int64 = word 0)`
    then STRIP_ASSUME_TAC(MP th (ASSUME `~(p:int64 = word 0)`))
    else NO_TAC) THEN
  S2N_CN_IDEMPOT_TAC THEN S2N_CN_SNAPSHOT_UPDATE_TAC `s13:armstate` THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `h1:H`;
                `s13:armstate`; `p:int64`; `4280`] ALLOC_IB_LIVE_FACTS) THEN
  ASM_REWRITE_TAC[S2N_CN_POS; MEM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`live:H->(int64#num)list`; `h:H`; `h1:H`; `p:int64`;
                `4280`] S2N_CN_LIVE_CARVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `nonoverlapping (ea:int64,el:num) (p:int64,4280)`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let apth = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Comb(Const("ALLPAIRS",_),_),_),_) -> true | _ -> false) asl) in
    let l = rand(rator(concl apth)) in
    MP_TAC(SPECL [`p:int64`; `4280`; `p:int64`; `4280`;
                  `regions:(int64#num)list`; l] ALLOC_IB_INSIDE_APART) THEN
    ASM_REWRITE_TAC[CONTAINED_REFL] THEN DISCH_TAC) THEN
  MP_TAC(SPECL [`p:int64`; `regions:(int64#num)list`; `tlsb:int64`;
                `ka:int64`; `kl:num`; `fr:int64`; `frl:num`;
                `stackpointer:int64`; `sk:num`] S2N_CN_FRAME_WIDEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `read W21 s13 = word_zx (x0:int64):int32` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; S2N_CN_WZX_ZX];
    ALL_TAC];;

let S2N_CN_MAIN_POST_TAC =
  FIRST_X_ASSUM(ASSUME_TAC o
    REWRITE_RULE[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                 MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                 MODIFIABLE_UPPER_SIMD_REGS] o
    check (is_frame_between `s13:armstate` `s14:armstate`)) THEN
  ALLOC_CALL_UPDATE_TAC S2N_CN_EX `s13:armstate` `s14:armstate` THEN
  ASSUME_TAC(ISPEC `s14:armstate` MAYCHANGE_STARTER) THEN
  DISCARD_OLDSTATE_TAC "s14" THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    vfree_in `s13:armstate` (concl th) ||
    vfree_in `s14_call:armstate` (concl th)))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[alloc_ib_repr]) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th ->
    is_conj(concl th) &&
    (match concl th with
       Comb(Comb(Const("/\\",_),Comb(Comb(Var("heap_repr",_),_),_)),_) -> true
     | _ -> false))) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME
    `alloc_ib_live (live:H->(int64#num)list) p h1 = live h`]) THEN
  S2N_CN_SNAPSHOT_TAC `s14:armstate` THEN
  ARM_STEPS_TAC S2N_CN_EX (15--19) THEN
  S2N_CN_FINAL_STATE_TAC `s19:armstate` THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY(ASM_MESON_TAC[S2N_CN_MEM_CARVE] THEN NO_TAC) THEN
  MAP_EVERY EXISTS_TAC [`p1:int64`; `p2:int64`] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[S2N_CN_MEM_CARVE];;
let S2N_CN_MAIN_END_TAC =
  S2N_CN_REBASE_TAC `s13:armstate` `s14:armstate` THEN S2N_CN_MAIN_POST_TAC;;
let S2N_CN_MAIN_PHASE_TAC =
  S2N_CN_MAIN_FACTS_TAC THEN
  MP_TAC S2N_CN_PH_INST THEN ANTS_TAC THENL
   [S2N_CN_PH_ANT_TAC; ALL_TAC] THEN
  W(fun (asl,w) ->
    let wth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("subsumed",_),_),_) -> true | _ -> false) asl) in
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP ENSURES_FRAME_SUBSUMED
                                 (CONJ wth th)))) THEN
  MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[alloc_ib_repr] THEN ASM_REWRITE_TAC[MEM];
    X_GEN_TAC `s14:armstate` THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_CN_MAIN_END_TAC];;

let S2N_CN_MAIN_TAC =
  S2N_CN_MAIN_INTRO_TAC THEN S2N_CN_MAIN_PREP_TAC THEN
  S2N_CN_MAIN_INIT_TAC THEN
  ARM_STEPS_TAC S2N_CN_EX (1--11) THEN
  ASM_CASES_TAC `p:int64 = word 0` THEN S2N_CN_ALLOC_TAC 12 THENL
   [(*** The allocation failed: the result is NULL ***)
    ARM_STEPS_TAC S2N_CN_EX (13--19) THEN
    S2N_CN_FINAL_STATE_TAC `s19:armstate` THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `h1:H` THEN ASM_REWRITE_TAC[];
    (*** The connection's block p and S2N_CN_PHASE ***)
    ARM_STEPS_TAC S2N_CN_EX [13] THEN S2N_CN_MAIN_PHASE_TAC];;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CONNECTION_NEW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_CN_MAIN_TAC);;
