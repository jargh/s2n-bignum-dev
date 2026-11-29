(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_array_enlarge_spec.ml. The paths are split    *)
(* before the simulation: a NULL array, es * c of 2^32 or more, a static     *)
(* blob, a release (es * c = 0, of an empty blob or of a block), a resize in *)
(* place (with len = c, or with the memset of the bytes after es * len), and *)
(* a resize to a new block (a failed allocation, or a new block with len = c *)
(* or with the memset, each for an empty blob or a block). Each path is      *)
(* simulated by S2N_RUN_TAC of common.ml with the calls on it, and           *)
(* S2N_PC_TAC for the branches.                                              *)
(*                                                                           *)
(* The calls of s2n_realloc are made by SUB_TAC, the adaptation in           *)
(* s2n_realloc_proof.ml and s2n_stuffer_resize_proof.ml of the tactics of    *)
(* utils/alloc_call.ml (copied here with the prefix S2N_AE_), whose snapshot *)
(* of the allocator covers the live blocks other than the blob's. memset     *)
(* writes part of the blob's block, old or new, which ASSIGNS_IN_BLOCK and   *)
(* the frame tactics after it cover. The facts about the range that memset   *)
(* writes, whose length is a difference, are added at the call of memset:    *)
(* with them among the assumptions, the call of s2n_realloc ran out of       *)
(* memory.                                                                   *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_array_enlarge_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_ARRAY_ENLARGE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_array_enlarge"; "plt_tls_get_addr"; "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_realloc_proof.ml (FRAME_SPLIT_CONV, FRAME_IDEMPOT_RULE,         *)
(* IDEMPOT_TAC, STACK_BOUND, STACK_NORM_CONV, ASSIGNS_IN_BLOCK,              *)
(* SNAPSHOT_FRAME_TAC, SNAPSHOT_UPDATE_TAC, FINAL_STATE_TAC, SNAPSHOT_TAC,   *)
(* SIDE_TAC and SUB_TAC are copies of the helpers of                         *)
(* s2n_stuffer_resize_proof.ml).                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_AE_FRAME_SPLIT_CONV =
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

let S2N_AE_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_AE_FRAME_SPLIT_CONV tm in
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

let S2N_AE_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_AE_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_AE_STACK_BOUND = prove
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

let S2N_AE_STACK_NORM_CONV =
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

(* ------------------------------------------------------------------------- *)
(* Writes inside a live block. ALLOC_SNAPSHOT_ASSIGNS keeps a snapshot over  *)
(* a write of a whole live block, or of a range outside the owned regions;   *)
(* the memset of the bytes after es * len writes a part of a live block (the *)
(* blob's, or the new one). ASSIGNS_IN_BLOCK keeps the snapshot over a write *)
(* of a range contained in some live block of its state and disjoint from    *)
(* its blocks, and SNAPSHOT_FRAME_TAC, SNAPSHOT_UPDATE_TAC and               *)
(* FINAL_STATE_TAC are ALLOC_SNAPSHOT_FRAME_TAC, ALLOC_SNAPSHOT_UPDATE_TAC   *)
(* and ALLOC_FINAL_STATE_TAC with that case added; it needs the facts EX     *)
(* (contained (a,k)) (live h) and ALL (nonoverlapping (a,k)) blocks among    *)
(* the assumptions, for the range (a,k) of the frame.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_AE_ASSIGNS_IN_BLOCK = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks
     ==> !a k. EX (contained (a,k)) (live h) /\
               ALL (nonoverlapping (a,k)) blocks
               ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                          ASSIGNS (memory :> bytes(a,k)) s s'
                          ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  REWRITE_TAC[bytes8] THEN MATCH_MP_TAC ORTHOGONAL_MEMORY_BYTES THEN
  ASM_MESON_TAC[EX_CONTAINED_NONOVERLAPPING; NONOVERLAPPING_SYM]);;

let S2N_AE_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_AE_ASSIGNS_IN_BLOCK
  and bytes_comp rg =
    mk_binop `(:>):(armstate,int64->byte)component->
                   ((int64->byte),num)component->(armstate,num)component`
             `memory:(armstate,int64->byte)component`
             (mk_comb(`bytes:int64#num->((int64->byte),num)component`,rg)) in
  W(fun (asl,w) ->
    let s,bod = dest_forall w in
    let s',bod' = dest_forall bod in
    let snap = lhand(lhand bod') in
    let inst = term_match [] pat snap in
    let th1 = INSTANTIATE inst th0 and th1' = INSTANTIATE inst th0' in
    let hr = rand(rator(rator(rator(rator snap)))) in
    let model_th = snd(find (is_allocator_model hr o concl o snd) asl) in
    let regions = rand(rator(rator(rator(rator(rator(concl model_th)))))) in
    let ant2 = vsubst [regions,`regions:(int64#num)list`]
                      (rand(lhand(concl th1))) in
    let blocks_th = snd(find (fun (_,th) -> aconv (concl th) ant2) asl) in
    let sth = MATCH_MP th1 (CONJ model_th blocks_th) in
    let orth_th = CONJUNCT1 sth and mem_th = CONJUNCT2 sth in
    let mem_th' = MATCH_MP th1' (CONJ model_th blocks_th) in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let mem_side_tac' =
      CONJ_TAC THEN
      (FIRST_ASSUM ACCEPT_TAC ORELSE (ASM_REWRITE_TAC[EX] THEN NO_TAC) ORELSE
       ALL_NONOVERLAPPING_TAC) in
    let mem_tac =
      (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE
      (MATCH_MP_TAC mem_th' THEN mem_side_tac') in
    let leaf_tac (asl,w as g) =
      match rator(rator(rand(lhand(snd(strip_forall w))))) with
        Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
      | Comb(Const("ASSIGNS",_),c) ->
          (match (try Some(memory_range_of c) with Failure _ -> None) with
             Some rg ->
               (if c = bytes_comp rg
                then mem_tac
                else MATCH_MP_TAC FRAME_INVARIANT_SUBSUMED THEN
                     EXISTS_TAC
                      (mk_icomb(`ASSIGNS:(armstate,num)component->
                                         armstate->armstate->bool`,
                                bytes_comp rg)) THEN
                     REWRITE_TAC[ETA_AX] THEN
                     CONJ_TAC THENL [SUBSUMED_ASSIGNS_TAC; mem_tac]) g
           | None ->
             (MATCH_MP_TAC orth_th THEN
              CONV_TAC ORTHOGONAL_COMPONENTS_CONV) g)
      | _ -> failwith "SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_AE_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_AE_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_AE_FINAL_STATE_TAC sv =
  S2N_AE_IDEMPOT_TAC THEN
  S2N_AE_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* The snapshot alloc_snapshot heap_repr H L C sv from the assumptions       *)
(* heap_repr H sv and ALL (\b. read (memory :> bytes b) sv = C b) L, in      *)
(* place of any other snapshot, with ALL (\b. EX (contained b) regions) L    *)
(* when L is live H.                                                         *)

let S2N_AE_SNAPSHOT_TAC sv =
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

let S2N_AE_SIDE_TAC =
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

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_AE_SUB_TAC (execth,subth) =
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
    S2N_AE_IDEMPOT_TAC THEN
    S2N_AE_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_AE_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_AE_SIDE_TAC; ALL_TAC]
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
    TRY(S2N_AE_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Lemmas about the model (as in s2n_realloc_proof.ml): the live blocks      *)
(* after free h p and that they are in the owned regions, a live block does  *)
(* not overlap the others, the live blocks other than one are in the owned   *)
(* regions, the live blocks are not at address 0, and a block (p,n) from a   *)
(* successful alloc is in the owned regions and apart from the live blocks.  *)
(* ------------------------------------------------------------------------- *)

let S2N_AE_LIVE_FREE = prove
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

let S2N_AE_PAIRWISE_MEM = prove
 (`!R (l:A list) x y.
     PAIRWISE R l /\ MEM x l /\ MEM y l /\ ~(x = y) ==> R x y \/ R y x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_AE_LIVE_APART = prove
 (`!regions align heap_repr live alloc free (h:H) s p n.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h)
     ==> ALL (nonoverlapping (p,n)) (FILTER (\(q,m). ~(q = p)) (live h))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nonoverlapping:int64#num->int64#num->bool`;
                 `(live:H->(int64#num)list) h`;
                 `(p:int64,n:num)`; `(q:int64,m:num)`]
                S2N_AE_PAIRWISE_MEM) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_AE_FILTER_REGIONS = prove
 (`!regions align heap_repr live alloc free (h:H) s d.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> ALL (\b. EX (contained b) regions)
             (FILTER (\(q,m). ~(q = d)) (live h))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP ALLOCATOR_MODEL_LIVE) THEN
  REWRITE_TAC[ALL_FILTER] THEN MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]);;

let S2N_AE_FILTER_NONZERO = prove
 (`!regions align heap_repr live alloc free (h:H) s.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> FILTER (\(q,m). ~(q = word 0)) (live h) = live h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP ALLOCATOR_MODEL_LIVE) THEN
  REWRITE_TAC[FILTER_ALL]);;

let S2N_AE_ALLOC_FACTS = prove
 (`!regions align heap_repr live alloc free (h:H) s n p h1 (dd:int64).
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ alloc h n = (p,h1) /\ ~(p = word 0)
     ==> EX (contained (p,n)) regions /\
         ALL (nonoverlapping (p,n)) (FILTER (\(q,m). ~(q = dd)) (live h))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`; `n:num`; `p:int64`;
                             `h1:H`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ALL_FILTER] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),_),_) -> true
    | _ -> false)) THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas about words and bytes: the contents of a range read as a shorter   *)
(* one, adjacent ranges do not overlap, the carry of a comparison with 0 (as *)
(* in s2n_realloc_proof.ml), an address inside a range apart from address 0  *)
(* is not 0, 32-bit products, the fields of a zeroed blob, 32-bit words of   *)
(* values below 2^32 and their zero extensions, the result of memset as a    *)
(* number, and the bytes of a range from those of two adjacent ones.         *)
(* ------------------------------------------------------------------------- *)

let S2N_AE_BYTES_PREFIX = prove
 (`!(a:int64) k m s v.
     read (memory :> bytes(a,k)) s = v /\ m <= k
     ==> read (memory :> bytes(a,m)) s = v MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `m <= k ==> MIN k m = m`]);;

let S2N_AE_NONOVERLAPPING_NEXT = prove
 (`!(a:int64) m k.
     m + k <= 2 EXP 64 ==> nonoverlapping (a,m) (word_add a (word m),k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN
  REWRITE_TAC[WORD_RULE
   `word_add a (word i):int64 = word_add (word_add a (word m)) (word j) <=>
    word i:int64 = word(m + j)`] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `i MOD 2 EXP 64 = i /\ (m + j) MOD 2 EXP 64 = m + j`
   (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_AE_NOCARRY_0 = prove
 (`!y:N word. &0 - &(val y):int = &(val(word_sub (word 0) y)) <=> val y = 0`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`word 0:N word`; `y:N word`] NOCARRY_WORD_SUB) THEN
  REWRITE_TAC[VAL_WORD_0] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC);;

let S2N_AE_NONZERO = prove
 (`!(a:int64) n k. nonoverlapping (a,n) (word 0,1) /\ k < n
                   ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `0`]) THEN
  ASM_REWRITE_TAC[WORD_ADD_0] THEN ARITH_TAC);;

let S2N_AE_WORD_MUL = prove
 (`!a b:int32. word_mul a b = word(val a * val b)`,
  REWRITE_TAC[WORD_MUL; WORD_VAL]);;

let S2N_AE_VAL_PROD = prove
 (`!(a:int32) (b:int32). val a * val b < 2 EXP 32
               ==> val(word(val a * val b):int32) = val a * val b`,
  SIMP_TAC[VAL_WORD; DIMINDEX_32; MOD_LT]);;

let S2N_AE_BLOB_ZERO = prove
 (`!(a:int64) s.
     read (memory :> bytes(a,24)) s = 0
     ==> read (memory :> bytes64 a) s = word 0 /\
         read (memory :> bytes32(word_add a (word 8))) s = word 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[bytes64; bytes32; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  SUBGOAL_THEN
   `read (bytes(a:int64,8)) (read memory s) = 0 /\
    read (bytes(word_add a (word 8),4)) (read memory s) = 0`
   (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`a:int64`; `24`; `8`; `read memory s`] READ_BYTES_MOD);
    MP_TAC(ISPECL [`a:int64`; `24`; `8`; `read memory s`] READ_BYTES_DIV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN(MP_TAC o SYM) THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`word_add a (word 8):int64`; `16`; `4`; `read memory s`]
      READ_BYTES_MOD)] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[MOD_0; DIV_0] THEN MESON_TAC[]);;

let S2N_AE_WORD_EQ32 = prove
 (`!a b. a < 2 EXP 32 /\ b < 2 EXP 32 ==> (word a:int32 = word b <=> a = b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN
  ASM_SIMP_TAC[MOD_LT]);;

let S2N_AE_ZX_WORD32 = prove
 (`!n. n < 2 EXP 32 ==> word_zx(word n:int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_AE_ZX_SUB32 = prove
 (`!a b. a <= b /\ b < 2 EXP 32
         ==> word_zx(word_sub (word b:int32) (word a)):int64 = word(b - a)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `word_sub (word b:int32) (word a) = word(b - a)` SUBST1_TAC
  THENL [ASM_SIMP_TAC[WORD_SUB]; ALL_TAC] THEN
  MATCH_MP_TAC S2N_AE_ZX_WORD32 THEN ASM_ARITH_TAC);;

let S2N_AE_VAL_WORD_LT32 = prove
 (`!n. n < 2 EXP 32 ==> val(word n:int64) = n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let S2N_AE_ZERO = prove
 (`!(a:int64) k n s.
      (!i. i < n
           ==> read (memory :> bytes8 (word_add a (word(k + i)))) s =
               word_zx(word 0:int64))
      ==> read (memory :> bytes(word_add a (word k),n)) s = 0`,
  REWRITE_TAC[WORD_ZX_0; READ_COMPONENT_COMPOSE; READ_BYTES; BYTES8_ELEMENT;
              READ_ELEMENT; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; VAL_WORD_0; MULT_CLAUSES]);;

let S2N_AE_JOIN = prove
 (`!(a:int64) d m s.
     read (memory :> bytes(a,d + m)) s =
     read (memory :> bytes(a,d)) s +
     2 EXP (8 * d) * read (memory :> bytes(word_add a (word d),m)) s`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE]);;

(* ------------------------------------------------------------------------- *)
(* The blocks. REALLOC_EMPTY is the theorem of s2n_realloc for an empty      *)
(* blob, MODEL_ARGS the arguments of the model lemmas, and BLOCK_TAC gives,  *)
(* for the blob's block (data,allocated), the facts that the frame tactics   *)
(* and the simulation need: the block and the range (data,size) are in the   *)
(* owned regions and apart from everything apart from the regions, and the   *)
(* block is apart from the other live blocks.                                *)
(*                                                                           *)
(* PART_TAC d k gives the same facts for a range (d,k) inside the block,     *)
(* from contained (d,k) (data,val allocated): for the first es * len bytes,  *)
(* which stay (PREFIX_PART_TAC), and for the bytes from es * len to es * c,  *)
(* which memset zeroes (TAIL_PART_TAC, at the call), with NONZERO_TAC and    *)
(* NONZERO_ZX_TAC for the test of their address for NULL. NEW_PART_TAC dd d  *)
(* k does it for a range in the new block (p,es * c), with dd the data       *)
(* pointer (word 0 for an empty blob), from the facts of ALLOC_FACTS that    *)
(* NEW_FACTS_TAC adds with those for the first es * len bytes;               *)
(* NEW_NONZERO_TAC and NEW_TAIL_PART_TAC are the other two for the new       *)
(* block.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_AE_REALLOC_EMPTY =
  let th = SPECL [`b:int64`; `n:int32`; `word 0:int64`; `word 0:int32`;
                  `word 0:int32`; `g:byte`; `0`]
                 S2N_REALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`b:int64`; `n:int32`; `g:byte`]
   (REWRITE_RULE[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL;
                 MOD_0; ARITH_RULE `!x. x <= 0 <=> x = 0`; VAL_EQ_0] th);;

let S2N_AE_MODEL_ARGS h s =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
   h; s];;

let S2N_AE_BLOCK_TAC =
  SUBGOAL_THEN `EX (contained (data:int64,val(allocated:int32))) regions`
  ASSUME_TAC THENL
   [MP_TAC(SPECL (S2N_AE_MODEL_ARGS `h:H` `s0:armstate`)
                 ALLOCATOR_MODEL_LIVE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(data:int64,val(allocated:int32))` o
               REWRITE_RULE[GSYM ALL_MEM] o CONJUNCT1) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (data:int64,val(size:int32))) regions`
  ASSUME_TAC THENL
   [UNDISCH_TAC `EX (contained (data:int64,val(allocated:int32))) regions` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EX_IMP) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`data:int64`; `val(allocated:int32)`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES; LE_0];
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (data:int64,val(allocated:int32))) regions` THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (data:int64,val(size:int32))) regions` THEN
  MP_TAC(SPECL (S2N_AE_MODEL_ARGS `h:H` `s0:armstate` @
                [`data:int64`; `val(allocated:int32)`])
               S2N_AE_LIVE_APART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];;

let S2N_AE_PART_TAC d k =
  let rg = mk_pair(d,k) in
  let cont_tm = `contained:int64#num->int64#num->bool`
  and nonov_tm = `nonoverlapping:int64#num->int64#num->bool` in
  let ex_live = list_mk_icomb "EX"
                 [mk_comb(cont_tm,rg); `(live:H->(int64#num)list) h`]
  and ex_reg = list_mk_icomb "EX"
                 [mk_comb(cont_tm,rg); `regions:(int64#num)list`]
  and all_filt = list_mk_icomb "ALL"
                 [mk_comb(nonov_tm,rg);
                  `FILTER (\(q,m). ~(q = data))
                          ((live:H->(int64#num)list) h)`] in
  SUBGOAL_THEN ex_live ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EX_MEM] THEN
    EXISTS_TAC `(data:int64,val(allocated:int32))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN ex_reg ASSUME_TAC THENL
   [UNDISCH_TAC `EX (contained (data:int64,val(allocated:int32))) regions` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EX_IMP) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`data:int64`; `val(allocated:int32)`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN all_filt ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match []
       `ALL (nonoverlapping (data:int64,val(allocated:int32)))
            (l:(int64#num)list)`) (concl th))) THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(data:int64,val(allocated:int32))` THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC ex_reg;;

let S2N_AE_PREFIX_PART_TAC =
  SUBGOAL_THEN
   `contained (data:int64,val(es:int32) * val(len:int32))
              (data,val(allocated:int32))` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `val(size:int32)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_AE_PART_TAC `data:int64` `val(es:int32) * val(len:int32)`;;

let S2N_AE_TAIL_PART_TAC =
  let aes = `val(es:int32) * val(len:int32)`
  and nc = `val(es:int32) * val(word_zx (x1:int64):int32)` in
  let d = mk_comb(mk_comb(`word_add:int64->int64->int64`,`data:int64`),
                  mk_comb(`word:num->int64`,aes)) in
  let len = mk_binop `(-):num->num->num` nc aes in
  SUBGOAL_THEN (list_mk_icomb "contained"
                 [mk_pair(d,len); `(data:int64,val(allocated:int32))`])
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add a b) a:int64 = b`] THEN
    REWRITE_TAC[MATCH_MP S2N_AE_VAL_WORD_LT32
                 (ASSUME `val(es:int32) * val(len:int32) < 2 EXP 32`)] THEN
    S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  S2N_AE_PART_TAC d len THEN
  SUBGOAL_THEN (list_mk_icomb "nonoverlapping"
                 [mk_pair(`data:int64`,aes); mk_pair(d,len)]) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_AE_NONOVERLAPPING_NEXT THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[NONOVERLAPPING_CLAUSES]);;

let S2N_AE_NONZERO_TAC =
  SUBGOAL_THEN
   `~(word_add (data:int64) (word(val(es:int32) * val(len:int32))) = word 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_AE_NONZERO THEN EXISTS_TAC `val(allocated:int32)` THEN
    ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES; VAL_WORD_0];
    ALL_TAC];;

let S2N_AE_NONZERO_ZX_TAC d =
  let t = vsubst [d,`d:int64`]
   `~(word_add (d:int64) (word_zx(word(val(es:int32) * val(len:int32)):int32))
      = word 0)` in
  SUBGOAL_THEN t ASSUME_TAC THENL
   [REWRITE_TAC[MATCH_MP S2N_AE_ZX_WORD32
      (ASSUME `val(es:int32) * val(len:int32) < 2 EXP 32`)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_AE_NEW_PART_TAC dd d k =
  let nc = `val(es:int32) * val(word_zx (x1:int64):int32)` in
  let pn = mk_pair(`p:int64`,nc) and rg = mk_pair(d,k) in
  let filt = vsubst [dd,`data:int64`]
    `FILTER (\(q,m). ~(q = data:int64)) ((live:H->(int64#num)list) h)` in
  let cont_tm = `contained:int64#num->int64#num->bool`
  and nonov_tm = `nonoverlapping:int64#num->int64#num->bool` in
  let ex_pn = list_mk_icomb "EX"
                [mk_comb(cont_tm,pn); `regions:(int64#num)list`]
  and all_pn = list_mk_icomb "ALL" [mk_comb(nonov_tm,pn); filt]
  and ex_reg = list_mk_icomb "EX"
                [mk_comb(cont_tm,rg); `regions:(int64#num)list`]
  and all_filt = list_mk_icomb "ALL" [mk_comb(nonov_tm,rg); filt] in
  SUBGOAL_THEN ex_reg ASSUME_TAC THENL
   [UNDISCH_TAC ex_pn THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EX_IMP) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`p:int64`; nc] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN all_filt ASSUME_TAC THENL
   [UNDISCH_TAC all_pn THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC pn THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC ex_reg;;

let S2N_AE_NEW_FACTS_TAC dd =
  let nc = `val(es:int32) * val(word_zx (x1:int64):int32)`
  and aes = `val(es:int32) * val(len:int32)` in
  MP_TAC(SPECL (S2N_AE_MODEL_ARGS `h:H` `s0:armstate` @
                [nc; `p:int64`; `h1:H`; dd]) S2N_AE_ALLOC_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN (list_mk_icomb "contained"
                 [mk_pair(`p:int64`,aes); mk_pair(`p:int64`,nc)])
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  S2N_AE_NEW_PART_TAC dd `p:int64` aes;;

let S2N_AE_NEW_NONZERO_TAC =
  let nc = `val(es:int32) * val(word_zx (x1:int64):int32)` in
  SUBGOAL_THEN
   `~(word_add (p:int64) (word(val(es:int32) * val(len:int32))) = word 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_AE_NONZERO THEN EXISTS_TAC nc THEN CONJ_TAC THENL
     [MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  S2N_AE_NONZERO_ZX_TAC `p:int64`;;

let S2N_AE_NEW_TAIL_PART_TAC dd =
  let aes = `val(es:int32) * val(len:int32)`
  and nc = `val(es:int32) * val(word_zx (x1:int64):int32)` in
  let d = mk_comb(mk_comb(`word_add:int64->int64->int64`,`p:int64`),
                  mk_comb(`word:num->int64`,aes)) in
  let len = mk_binop `(-):num->num->num` nc aes in
  SUBGOAL_THEN (list_mk_icomb "contained"
                 [mk_pair(d,len); mk_pair(`p:int64`,nc)])
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add a b) a:int64 = b`] THEN
    REWRITE_TAC[MATCH_MP S2N_AE_VAL_WORD_LT32
                 (ASSUME `val(es:int32) * val(len:int32) < 2 EXP 32`)] THEN
    MATCH_MP_TAC(ARITH_RULE `b <= a ==> b + (a - b) <= a`) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  S2N_AE_NEW_PART_TAC dd d len THEN
  SUBGOAL_THEN (list_mk_icomb "nonoverlapping"
                 [mk_pair(`p:int64`,aes); mk_pair(d,len)]) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_AE_NONOVERLAPPING_NEXT THEN S2N_VAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[NONOVERLAPPING_CLAUSES]);;

(* ------------------------------------------------------------------------- *)
(* The start of every path. INTRO_TAC introduces the variables (with         *)
(* stackpointer the bottom of the 208 bytes below the stack pointer, by      *)
(* WORD_FORALL_OFFSET_TAC) and splits the hypotheses, with the contract of   *)
(* memset also unfolded for its call. PREP_TAC gives the facts about the     *)
(* stack: the slots at stackpointer + 200 and + 204, the outputs of          *)
(* s2n_mul_overflow, are not at address 0 (the callee tests its output for   *)
(* NULL), the alignment and that the stack window fits; it states the        *)
(* preserved registers and the ghost x1 of X1. INIT_GEN_TAC dd starts the    *)
(* simulation, with the 32-bit argument c as word_zx x1, the facts of the    *)
(* snapshot of the allocator for the live blocks other than the one at dd.   *)
(* ------------------------------------------------------------------------- *)

let S2N_AE_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`array:int64`; `c:int32`; `data:int64`; `size:int32`;
    `allocated:int32`; `g:byte`; `len:int32`; `es:int32`; `v:num`; `h:H`;
    `cont:int64#num->num`; `p:int64`; `h1:H`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 208 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let mc,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let mmc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC mc THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC msc THEN LABEL_TAC "memset" (REWRITE_RULE[memset_contract] msc)
    THEN ASSUME_TAC mmc THEN MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

let S2N_AE_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `~(word_add (stackpointer:int64) (word 200) = word 0) /\
                ~(word_add (stackpointer:int64) (word 204) = word 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_AE_NONZERO THEN
    EXISTS_TAC `208` THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 208):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 208 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_AE_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1`;;

let S2N_AE_INIT_GEN_TAC dd =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `c:int32` `x1:int64` THEN
  MP_TAC(SPECL (S2N_AE_MODEL_ARGS `h:H` `s0:armstate` @ [dd])
               S2N_AE_FILTER_REGIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  S2N_AE_SNAPSHOT_TAC `s0:armstate`;;
let S2N_AE_INIT_TAC = S2N_AE_INIT_GEN_TAC `data:int64`;;

(* ------------------------------------------------------------------------- *)
(* The calls on the paths, as functions of the step after the bl:            *)
(* s2n_calculate_stacktrace, s2n_mul_overflow (es * c, then es * len),       *)
(* s2n_realloc (REALLOC_EMPTY for an empty blob, once dd, sz and al, the     *)
(* data pointer, size and allocated size of the blob, are word 0), with the  *)
(* zeroed blob of a release split into its fields and the first es * len     *)
(* bytes of the blob's bytes after it (PREFIX_TAC), and memset through the   *)
(* PLT, with the facts mtac about the range it writes added first (nd is the *)
(* blob's block after s2n_realloc, data or p), and whose result is turned    *)
(* into a number. vt is the contents of the blob for s2n_realloc. W_TAC      *)
(* gives a fact about W0 or W1 from that about X0 or X1.                     *)
(* ------------------------------------------------------------------------- *)

let S2N_AE_W_TAC r s v =
  SUBGOAL_THEN
   (mk_eq(mk_comb(mk_comb(
      `read:(armstate,int32)component->armstate->int32`,r),s),v))
  ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; WORD_ZX_0]; ALL_TAC];;

let S2N_AE_PREFIX_TAC k =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  let aes = `val(es:int32) * val(len:int32)` in
  let minth = MATCH_MP (ARITH_RULE `b <= a ==> MIN (8 * a) (8 * b) = 8 * b`)
    (ASSUME `val(es:int32) * val(len:int32) <=
             val es * val(word_zx (x1:int64):int32)`) in
  TRY(FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
            Comb(Comb(Const(":>",_),_),Comb(Const("bytes",_),rg))),s')),rhs)
        when s' = s && (rand rg = `val(size:int32)`) ->
        let d = lhand rg in
        MP_TAC(SPECL [d; `val(size:int32)`; aes; s; rhs]
                     S2N_AE_BYTES_PREFIX) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[MOD_MOD_EXP_MIN; minth] THEN DISCH_TAC
    | _ -> NO_TAC));;

let S2N_AE_MEMSET_CALL nd =
  let ex = S2N_ARRAY_ENLARGE_GCC13_O2_EXEC in
  let aes = `val(es:int32) * val(len:int32)`
  and nc = `val(es:int32) * val(word_zx (x1:int64):int32)` in
  let dst = mk_comb(mk_comb(`word_add:int64->int64->int64`,nd),
                    mk_comb(`word:num->int64`,aes))
  and lenw = mk_comb(`word:num->int64`,mk_binop `(-):num->num->num` nc aes)
  and lt t1 t2 = ASSUME(mk_binop `(<):num->num->bool` t1 t2)
  and le t1 t2 = ASSUME(mk_binop `(<=):num->num->bool` t1 t2) in
  fun k ->
    ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[
      MATCH_MP S2N_AE_ZX_WORD32 (lt aes `2 EXP 32`);
      MATCH_MP S2N_AE_ZX_SUB32 (CONJ (le aes nc) (lt nc `2 EXP 32`))]) THEN
    S2N_CALL_TAC "memset" ex [dst; `word 0:int64`; lenw; `read X30 s`]
     (k + 4) THEN
    FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP S2N_AE_ZERO o
      check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `word_zx(word 0:int64):byte`)) (concl th)));;

let S2N_AE_CALLS dd sz al vt nd mtac =
  let empty = (dd = `word 0:int64`) in
  let ex = S2N_ARRAY_ENLARGE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and mo = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_MUL_OVERFLOW_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and rl = S2N_AE_SUB_TAC
   (ex, S2N_REALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and rle = S2N_AE_SUB_TAC
   (ex, S2N_AE_REALLOC_EMPTY) in
  let ns = `word(val(es:int32) * val(word_zx (x1:int64):int32)):int32` in
  let blob_zero_tac k =
    let s = mk_var("s"^string_of_int k,`:armstate`) in
    let pat = vsubst [s,`s:armstate`]
      `read (memory :> bytes(array:int64,24)) s = 0` in
    TRY(FIRST_ASSUM(fun th -> if concl th = pat
          then STRIP_ASSUME_TAC(MATCH_MP S2N_AE_BLOB_ZERO th)
          else NO_TAC)) in
  [layout "s2n_calculate_stacktrace",
   (fun k -> cs [`pc:num`; `read X30 s`] k);
   layout "s2n_mul_overflow",
   (fun k ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let b = if k = 10 then `word_zx (x1:int64):int32` else `len:int32` in
      S2N_AE_W_TAC `W0` s `es:int32` THEN S2N_AE_W_TAC `W1` s b THEN
      mo [`es:int32`; b; `read X2 s`; `pc:num`; `read X30 s`; `read SP s`;
          `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
   layout "s2n_realloc",
   (fun k ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let args = [`cont:int64#num->num`; `p:int64`; `h1:H`; `pc:num`;
                  `read X30 s`; `read SP s`; `regions:(int64#num)list`;
                  `align:num`; `heap_repr:H->armstate->bool`;
                  `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                  `free:H->int64->H`; `fm:int64`; `ff:int64`; `sk:num`;
                  `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
                  `ea:int64`; `el:num`; `ev:num`] in
      S2N_AE_W_TAC `W1` s ns THEN
      (if empty
       then rle ([`array:int64`; ns; `g:byte`; `h:H`] @ args) k
       else rl ([`array:int64`; ns; dd; sz; al; `g:byte`; vt; `h:H`]
                @ args) k) THEN
      blob_zero_tac k THEN S2N_AE_PREFIX_TAC k);
   layout "plt_memset", (fun k -> mtac THEN S2N_AE_MEMSET_CALL nd k)];;

(* DRIVE_GEN_TAC alternates S2N_RUN_TAC with S2N_PC_TAC for the branches,    *)
(* up to the return.                                                         *)

let S2N_AE_PC_THS =
  [BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH;
   WORD_ZX_ZX_32_64; VAL_EQ_0; S2N_WORD_HI_LEMMA; NOCARRY_WORD_SUB;
   WORD_SUB_REFL; VAL_WORD_0; INT_SUB_REFL; LE_REFL; WORD_ZX_0;
   WORD_SUB_0; WORD_SUB_EQ_0; ARITH_RULE `!x. x < 0 <=> F`;
   S2N_AE_NOCARRY_0; S2N_AE_WORD_EQ32; S2N_AE_ZX_WORD32];;

let S2N_AE_DRIVE_GEN_TAC dd sz al vt nd mtac =
  let run = S2N_RUN_TAC (S2N_ARRAY_ENLARGE_GCC13_O2_EXEC,
                         S2N_AE_CALLS dd sz al vt nd mtac) in
  let pc_of (asl,w) =
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    rhs(concl(snd(find (fun (_,th) ->
      is_eq(concl th) && lhand(concl th) = pct) asl))) in
  let rec loop k =
    if k = 0 then ALL_TAC else
    run THEN
    W(fun gl ->
      if pc_of gl = `returnaddress:int64` then ALL_TAC else
      S2N_PC_TAC S2N_AE_PC_THS THEN loop (k - 1)) in
  loop 12;;

let S2N_AE_DRIVE_TAC =
  S2N_AE_DRIVE_GEN_TAC `data:int64` `size:int32` `allocated:int32` `v:num`
   `data:int64` ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* Facts for the paths and their ends. LT_FACTS0_TAC (for len other than c,  *)
(* before the simulation) gives es * len < es * c and the inequality of the  *)
(* two 32-bit products, which decides the test of the length to zero;        *)
(* LT_FACTS_TAC adds es * len < allocated for a resize in place. VALW_TAC    *)
(* gives the value of the 64-bit length of the memset, EMPTY_SUBST_TAC       *)
(* substitutes data, size and allocated by 0 for an empty blob and           *)
(* EMPTY_V_TAC gives v = 0 then, and BLOCK_INV_TAC gives the invariant of a  *)
(* blob with a block. At the end, LEN_EQ_TAC substitutes c for len,          *)
(* TAIL_CLOSE_TAC joins the first es * len bytes and the zeroed ones, and    *)
(* EMPTY_CLOSE_TAC does it for a new block of an empty blob (es * len = 0).  *)
(* FINAL_TAC ends a path.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_AE_LT_FACTS0_TAC =
  SUBGOAL_THEN `val(es:int32) * val(len:int32) < val es * val(c:int32)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LT_MULT_LCANCEL] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[MULT_CLAUSES]; ASM_REWRITE_TAC[LT_LE; VAL_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word(val(es:int32) * val(c:int32)):int32 =
                  word(val es * val(len:int32)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[S2N_AE_WORD_EQ32] THEN S2N_VAL_ARITH_TAC; ALL_TAC];;

let S2N_AE_LT_FACTS_TAC =
  S2N_AE_LT_FACTS0_TAC THEN
  SUBGOAL_THEN `val(es:int32) * val(len:int32) < val(allocated:int32)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `val(es:int32) * val(c:int32)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC];;

let S2N_AE_VALW_TAC =
  SUBGOAL_THEN
   `val(word(val(es:int32) * val(word_zx (x1:int64):int32) -
             val es * val(len:int32)):int64) =
    val es * val(word_zx x1:int32) - val es * val len` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_AE_VAL_WORD_LT32 THEN S2N_VAL_ARITH_TAC; ALL_TAC];;

let S2N_AE_EMPTY_SUBST_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `data:int64 = word 0`)) THEN
  REWRITE_TAC[ASSUME `data:int64 = word 0`] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && is_var(lhs(concl th)) &&
    mem (fst(dest_var(lhs(concl th)))) ["data"; "size"; "allocated"])));;

let S2N_AE_EMPTY_V_TAC =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && rand(concl th) = `v:num`
    then ASSUME_TAC(SYM(REWRITE_RULE[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL]
                          th))
    else NO_TAC);;

let S2N_AE_BLOCK_INV_TAC =
  ASSUME_TAC(MP (ASSUME `~(data:int64 = word 0) ==> bit 0 (g:byte)`)
                (ASSUME `~(data:int64 = word 0)`)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `bit 0 (g:byte)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0]
   (ASSUME `~(data:int64 = word 0)`));;

let S2N_AE_LEN_EQ_TAC =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `len:int32 = word_zx(x1:int64)`)) THEN
  ASM_REWRITE_TAC[];;

let S2N_AE_TAIL_CLOSE_TAC =
  let aes = `val(es:int32) * val(len:int32)`
  and nc = `val(es:int32) * val(word_zx (x1:int64):int32)` in
  SUBGOAL_THEN (mk_eq(nc,mk_binop `(+):num->num->num` aes
                          (mk_binop `(-):num->num->num` nc aes)))
   SUBST1_TAC THENL
   [MATCH_MP_TAC(ARITH_RULE `b <= a ==> a = b + (a - b)`) THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[S2N_AE_JOIN] THEN ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES];;

let S2N_AE_EMPTY_CLOSE_TAC =
  SUBGOAL_THEN `val(es:int32) * val(len:int32) = 0` ASSUME_TAC THENL
   [UNDISCH_TAC `val(es:int32) * val(len:int32) <= val(word 0:int32)` THEN
    REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_eq(concl th) && rand(concl th) = `0` &&
    can (find_term ((=)
      `word_add (p:int64) (word(val(es:int32) * val(len:int32)))`))
     (concl th))) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; SUB_0; MOD_0];;

let S2N_AE_FINAL_TAC =
  W(fun (asl,w) -> S2N_AE_FINAL_STATE_TAC (rand w)) THEN
  ASM_REWRITE_TAC[];;

(* ------------------------------------------------------------------------- *)
(* The theorem                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_ARRAY_ENLARGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_ARRAY_ENLARGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let prep = S2N_AE_PREP_TAC and init = S2N_AE_INIT_TAC
  and block = S2N_AE_BLOCK_TAC and drive = S2N_AE_DRIVE_TAC
  and final = S2N_AE_FINAL_TAC and block_inv = S2N_AE_BLOCK_INV_TAC
  and init0 = S2N_AE_INIT_GEN_TAC `word 0:int64` THEN S2N_AE_EMPTY_V_TAC
  and drive0 nd mtac =
    S2N_AE_DRIVE_GEN_TAC `word 0:int64` `word 0:int32` `word 0:int32`
     `v:num` nd mtac
  and drive_new mtac =
    S2N_AE_DRIVE_GEN_TAC `data:int64` `size:int32` `allocated:int32`
     `v:num` `p:int64` mtac in
  S2N_AE_INTRO_TAC THEN
  (* A NULL array: the error report *)
  ASM_CASES_TAC `array:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    prep THEN init THEN drive THEN final;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(array:int64 = word 0)`] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(array:int64 = word 0)`)) THEN
    REWRITE_TAC[ASSUME `~(array:int64 = word 0)`] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0]
   (ASSUME `~(array:int64 = word 0)`)) THEN
  (* es * c does not fit: the error report of s2n_mul_overflow *)
  ASM_CASES_TAC `2 EXP 32 <= val(es:int32) * val(c:int32)` THENL
   [REWRITE_TAC[ASSUME `2 EXP 32 <= val(es:int32) * val(c:int32)`] THEN
    prep THEN init THEN drive THEN final;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(2 EXP 32 <= val(es:int32) * val(c:int32))`] THEN
  SUBGOAL_THEN `val(es:int32) * val(c:int32) < 2 EXP 32 /\
                val es * val(len:int32) < 2 EXP 32 /\
                ~(2 EXP 32 <= val es * val len) /\
                val es * val len <= val es * val c`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`val(es:int32)`; `val(len:int32)`; `val(c:int32)`]
      LE_MULT_LCANCEL) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(2 EXP 32 <= val(es:int32) * val(c:int32))` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(MATCH_MP S2N_AE_VAL_PROD
    (ASSUME `val(es:int32) * val(c:int32) < 2 EXP 32`)) THEN
  DISCH_TAC THEN
  ASSUME_TAC(SPECL [`es:int32`; `c:int32`] S2N_AE_WORD_MUL) THEN
  ASSUME_TAC(SPECL [`es:int32`; `len:int32`] S2N_AE_WORD_MUL) THEN
  (* A static blob: the error report of s2n_realloc *)
  ASM_CASES_TAC `~bit 0 (g:byte) /\
                 ~(data:int64 = word 0 /\ size:int32 = word 0 /\
                   allocated:int32 = word 0)` THENL
   [ASM_REWRITE_TAC[] THEN prep THEN init THEN
    S2N_AE_DRIVE_GEN_TAC `data:int64` `size:int32` `allocated:int32`
     `read (memory :> bytes(data:int64,val(size:int32))) s` `data:int64`
     ALL_TAC THEN
    final;
    ALL_TAC] THEN
  (* Not static: a NULL data pointer is an empty blob; for one that is not *)
  (* NULL, the blob is growable and its block is live                      *)
  REWRITE_TAC[ASSUME `~(~bit 0 (g:byte) /\
                   ~(data:int64 = word 0 /\ size:int32 = word 0 /\
                     allocated:int32 = word 0))`] THEN
  SUBGOAL_THEN `data:int64 = word 0 ==> size:int32 = word 0 /\
                                        allocated:int32 = word 0`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `bit 0 (g:byte)` THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(data:int64 = word 0) ==> bit 0 (g:byte)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  (* The release, of an empty blob or of the block *)
  ASM_CASES_TAC `val(es:int32) * val(c:int32) = 0` THENL
   [SUBGOAL_THEN `val(es:int32) * val(len:int32) = 0` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`val(es:int32) * val(len:int32) <= val es * val(c:int32)`;
        `val(es:int32) * val(c:int32) = 0`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `data:int64 = word 0` THENL
     [S2N_AE_EMPTY_SUBST_TAC THEN prep THEN init0 THEN
      drive0 `word 0:int64` ALL_TAC THEN
      final THEN REWRITE_TAC[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL] THEN
      ASM_REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC S2N_AE_FILTER_NONZERO THEN
      MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
        `free:H->int64->H`; `s0:armstate`] THEN
      ASM_REWRITE_TAC[];
      block_inv THEN prep THEN init THEN block THEN
      MP_TAC(SPECL (S2N_AE_MODEL_ARGS `h:H` `s0:armstate` @
                    [`data:int64`]) S2N_AE_LIVE_FREE) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
      drive THEN final];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(word(val(es:int32) * val(c:int32)):int32 = word 0)`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* A resize in place: with len = c nothing to zero, otherwise memset *)
  ASM_CASES_TAC `val(es:int32) * val(c:int32) <= val(allocated:int32)` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(data:int64 = word 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `data:int64 = word 0`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      UNDISCH_TAC `val(es:int32) * val(c:int32) <= val(allocated:int32)` THEN
      UNDISCH_TAC `~(val(es:int32) * val(c:int32) = 0)` THEN
      ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
      ALL_TAC] THEN
    block_inv THEN
    ASM_CASES_TAC `len:int32 = c` THENL
     [prep THEN init THEN block THEN S2N_AE_PREFIX_PART_TAC THEN
      drive THEN final THEN S2N_AE_LEN_EQ_TAC;
      S2N_AE_LT_FACTS_TAC THEN prep THEN init THEN block THEN
      S2N_AE_PREFIX_PART_TAC THEN S2N_AE_NONZERO_TAC THEN
      S2N_AE_NONZERO_ZX_TAC `data:int64` THEN
      S2N_AE_DRIVE_GEN_TAC `data:int64` `size:int32` `allocated:int32`
       `v:num` `data:int64` (S2N_AE_VALW_TAC THEN S2N_AE_TAIL_PART_TAC) THEN
      final THEN S2N_AE_TAIL_CLOSE_TAC];
    ALL_TAC] THEN
  (* A new block: a failed allocation (the error report of s2n_realloc) *)
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p:int64 = word 0` THENL
   [ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `data:int64 = word 0` THENL
     [S2N_AE_EMPTY_SUBST_TAC THEN prep THEN init0 THEN
      drive0 `word 0:int64` ALL_TAC THEN
      final THEN REWRITE_TAC[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL] THEN
      ASM_REWRITE_TAC[];
      block_inv THEN prep THEN init THEN block THEN drive THEN final];
    ALL_TAC] THEN
  (* ... or a new block, for an empty blob (with memset) *)
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `data:int64 = word 0` THENL
   [S2N_AE_EMPTY_SUBST_TAC THEN
    SUBGOAL_THEN `val(es:int32) * val(len:int32) < val es * val(c:int32)`
    ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`val(es:int32) * val(len:int32) <= val(word 0:int32)`;
        `~(val(es:int32) * val(c:int32) = 0)`] THEN
      REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(word(val(es:int32) * val(c:int32)):int32 =
                    word(val es * val(len:int32)))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[S2N_AE_WORD_EQ32] THEN S2N_VAL_ARITH_TAC; ALL_TAC] THEN
    prep THEN init0 THEN
    S2N_AE_NEW_FACTS_TAC `word 0:int64` THEN S2N_AE_NEW_NONZERO_TAC THEN
    drive0 `p:int64`
     (S2N_AE_VALW_TAC THEN S2N_AE_NEW_TAIL_PART_TAC `word 0:int64`) THEN
    final THEN S2N_AE_EMPTY_CLOSE_TAC;
    ALL_TAC] THEN
  (* ... or for a block, with len = c or with memset *)
  block_inv THEN
  ASM_CASES_TAC `len:int32 = c` THENL
   [prep THEN init THEN block THEN S2N_AE_NEW_FACTS_TAC `data:int64` THEN
    drive_new ALL_TAC THEN final THEN S2N_AE_LEN_EQ_TAC;
    S2N_AE_LT_FACTS0_TAC THEN prep THEN init THEN block THEN
    S2N_AE_NEW_FACTS_TAC `data:int64` THEN S2N_AE_NEW_NONZERO_TAC THEN
    drive_new (S2N_AE_VALW_TAC THEN S2N_AE_NEW_TAIL_PART_TAC `data:int64`)
    THEN final THEN S2N_AE_TAIL_CLOSE_TAC]);;
