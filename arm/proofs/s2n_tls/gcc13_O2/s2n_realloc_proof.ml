(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_realloc_spec.ml. The paths are split before   *)
(* the simulation: a NULL blob, a static blob that is not empty (with a data *)
(* pointer or not), an empty blob (data NULL, size and allocated 0; with n   *)
(* zero or not, the callback failing or not, growable or not), and a blob    *)
(* with a block (n zero, an in-place resize that shrinks or not, a growth    *)
(* with the callback failing, or succeeding with size zero or not). Each     *)
(* path is simulated by S2N_RUN_TAC of common.ml with the calls of the       *)
(* functions of the image on it, and S2N_PC_TAC for the branches.            *)
(*                                                                           *)
(* The calls of the callbacks (s2n_mem_malloc_no_mlock_impl through the      *)
(* function pointer, and s2n_free_without_wipe) are made by SUB_TAC, the     *)
(* adaptation in s2n_free_proof.ml of the tactics of utils/alloc_call.ml.    *)
(* Both take the contents of the live blocks that stay live, which here      *)
(* include blocks whose contents the caller does not keep in its snapshot    *)
(* (the blob's own block for the allocation, the new block for the release): *)
(* before the call their contents are abbreviated and given by a function    *)
(* that differs from cont at those blocks only, and after it the snapshot is *)
(* put back over the other blocks with cont. The copy of the old contents    *)
(* to the start of the new block and the zeroing of the end of the blob in   *)
(* an in-place shrink write part of a live block, which the snapshot frame   *)
(* tactic of alloc_call.ml does not cover; ASSIGNS_IN_BLOCK and the tactics  *)
(* after it add that case. The flags byte of the new blob is copied from a   *)
(* stack byte that the function never initializes except for bit 0, so the   *)
(* stack bytes there are ghosts.                                             *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_realloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_REALLOC_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_realloc"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_free_proof.ml (FRAME_SPLIT_CONV, FRAME_IDEMPOT_RULE,            *)
(* IDEMPOT_TAC, STACK_BOUND, STACK_NORM_CONV, SNAPSHOT_TAC, SIDE_TAC and     *)
(* SUB_TAC are copies of the helpers there, SUB_TAC with the snapshot update *)
(* of this file).                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_FRAME_SPLIT_CONV =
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

let S2N_REALLOC_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_REALLOC_FRAME_SPLIT_CONV tm in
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

let S2N_REALLOC_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_REALLOC_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_REALLOC_STACK_BOUND = prove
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

let S2N_REALLOC_STACK_NORM_CONV =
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
(* the copy of the old contents to the start of the new block and the        *)
(* zeroing of the end of the blob in an in-place shrink write a part of a    *)
(* live block. ASSIGNS_IN_BLOCK keeps the snapshot over a write of a range   *)
(* contained in some live block of its state and disjoint from its blocks,   *)
(* and SNAPSHOT_FRAME_TAC, SNAPSHOT_UPDATE_TAC and FINAL_STATE_TAC are       *)
(* ALLOC_SNAPSHOT_FRAME_TAC, ALLOC_SNAPSHOT_UPDATE_TAC and                   *)
(* ALLOC_FINAL_STATE_TAC with that case added; it needs the facts            *)
(* EX (contained (a,k)) (live h) and ALL (nonoverlapping (a,k)) blocks among *)
(* the assumptions, for the range (a,k) of the frame.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_ASSIGNS_IN_BLOCK = prove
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

let S2N_REALLOC_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_REALLOC_ASSIGNS_IN_BLOCK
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
      | _ -> failwith "S2N_REALLOC_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_REALLOC_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_REALLOC_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_REALLOC_FINAL_STATE_TAC sv =
  S2N_REALLOC_IDEMPOT_TAC THEN
  S2N_REALLOC_SNAPSHOT_UPDATE_TAC sv THEN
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

let S2N_REALLOC_SNAPSHOT_TAC sv =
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

let S2N_REALLOC_SIDE_TAC =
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

let S2N_REALLOC_SUB_TAC (execth,subth) =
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
    S2N_REALLOC_IDEMPOT_TAC THEN
    S2N_REALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_REALLOC_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_REALLOC_SIDE_TAC; ALL_TAC]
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
    TRY(S2N_REALLOC_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Lemmas about the model: the live blocks after free h p and that they are  *)
(* in the owned regions (as in s2n_free_proof.ml), a live block does not     *)
(* overlap the others, live blocks at the same address are the same, the     *)
(* contents of the live blocks with those of the block (d,k) given           *)
(* separately, a contents function that differs from cont only at a block    *)
(* (p,k) for blocks at other addresses, and the live blocks other than one   *)
(* (or than those at 0, which are all of them) in the owned regions.         *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_LIVE_FREE = prove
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

let S2N_REALLOC_PAIRWISE_MEM = prove
 (`!R (l:A list) x y.
     PAIRWISE R l /\ MEM x l /\ MEM y l /\ ~(x = y) ==> R x y \/ R y x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_REALLOC_LIVE_APART = prove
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
                S2N_REALLOC_PAIRWISE_MEM) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_REALLOC_PAIRWISE_ADDR = prove
 (`!l:(int64#num)list.
     PAIRWISE (\(p,m) (q,n). ~(p = q)) l
     ==> !p m n. MEM (p,m) l /\ MEM (p,n) l ==> m = n`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM] THEN
  SPEC_TAC(`h:int64#num`,`h:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:int64`; `b:num`] THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; PAIR_EQ] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_MESON_TAC[]);;

let S2N_REALLOC_CONT_SPLIT = prove
 (`!regions align heap_repr live alloc free (h:H) s0 d k w
    (cont:int64#num->num) s.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s0 /\ MEM (d,k) (live h)
     ==> (ALL (\blk. read (memory :> bytes blk) s =
                     (if blk = (d,k) then w else cont blk)) (live h) <=>
          read (memory :> bytes(d,k)) s = w /\
          ALL (\blk. read (memory :> bytes blk) s = cont blk)
              (FILTER (\(q,m). ~(q = d)) (live h)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s0:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP S2N_REALLOC_PAIRWISE_ADDR) THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER; FORALL_PAIR_THM; PAIR_EQ] THEN
  ASM_MESON_TAC[]);;

let S2N_REALLOC_CONT_OTHER = prove
 (`!l p k w (cont:int64#num->num) s.
     ALL (\(q,m). ~(q = p)) l
     ==> (ALL (\blk. read (memory :> bytes blk) s =
                     (if blk = (p,k) then w else cont blk)) l <=>
          ALL (\blk. read (memory :> bytes blk) s = cont blk) l)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; PAIR_EQ] THEN
  ASM_MESON_TAC[]);;

let S2N_REALLOC_FILTER_REGIONS = prove
 (`!regions align heap_repr live alloc free (h:H) s d.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> ALL (\b. EX (contained b) regions)
             (FILTER (\(q,m). ~(q = d)) (live h))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP ALLOCATOR_MODEL_LIVE) THEN
  REWRITE_TAC[ALL_FILTER] THEN MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]);;

let S2N_REALLOC_FILTER_0 = prove
 (`!regions align heap_repr live alloc free (h:H) s.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> FILTER (\(q,m). ~(q = word 0)) (live h) = live h`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP ALLOCATOR_MODEL_LIVE) THEN
  MATCH_ACCEPT_TAC FILTER_ALL);;

(* ------------------------------------------------------------------------- *)
(* Lemmas about words and bytes: the size and allocated size of a blob as    *)
(* one 64-bit word (as in s2n_free_without_wipe_proof.ml) and its halves,    *)
(* the carry of a comparison with 0, a 64-bit word as its low byte and the 7 *)
(* bytes above, the low byte of a 64-bit word and its bit 0, zero            *)
(* extensions, an address inside a range disjoint from 0 is not 0, the       *)
(* contents of a range read as a shorter one or split in two, and adjacent   *)
(* ranges do not overlap.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_BYTES64 = prove
 (`!(b:int64) s. read (memory :> bytes64(word_add b (word 8))) s =
     word_join (read (memory :> bytes32(word_add b (word 12))) s)
               (read (memory :> bytes32(word_add b (word 8))) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT)] THEN
  REWRITE_TAC[WORD_RULE
   `word_add (word_add b (word 8)) (word 4):int64 = word_add b (word 12)`]);;

let S2N_REALLOC_JOIN_EQ_0 = prove
 (`!(a:int32) (s:int32).
     val(word_join a s:int64) = 0 <=> a = word 0 /\ s = word 0`,
  REWRITE_TAC[VAL_EQ_0] THEN CONV_TAC WORD_BLAST);;

let S2N_REALLOC_JOIN_INJ = prove
 (`!(a:int32) (b:int32) (c:int32) (d:int32).
     (word_join a b:int64) = word_join c d <=> c = a /\ d = b`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [DISCH_THEN(fun th ->
      MP_TAC(AP_TERM `\x:int64. word_subword x (32,32):int32` th) THEN
      MP_TAC(AP_TERM `\x:int64. word_subword x (0,32):int32` th)) THEN
    CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN
    REWRITE_TAC[WORD_SUBWORD_JOIN_UPPER; WORD_SUBWORD_JOIN_LOWER] THEN
    CONV_TAC WORD_BLAST;
    MESON_TAC[]]);;

let S2N_REALLOC_NOCARRY_0 = prove
 (`!y:N word. &0 - &(val y):int = &(val(word_sub (word 0) y)) <=> val y = 0`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`word 0:N word`; `y:N word`] NOCARRY_WORD_SUB) THEN
  REWRITE_TAC[VAL_WORD_0] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC);;

let S2N_REALLOC_BYTES64_BYTE = prove
 (`!(a:int64) s.
     read (memory :> bytes64 a) s =
     word(val(read (memory :> bytes8 a) s) +
          256 * read (memory :> bytes(word_add a (word 1),7)) s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM READ_MEMORY_BYTES_BYTES8] THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [ARITH_RULE `8 = 1 + 7`] THEN
  REWRITE_TAC[READ_BYTES_COMBINE] THEN ARITH_TAC);;

let S2N_REALLOC_BYTES8_64 = prove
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

let S2N_REALLOC_BIT0 = prove
 (`!(x:byte) r. bit 0 (word_zx (word(val x + 256 * r):int64):byte) <=>
                bit 0 x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[BIT_WORD_ZX; BIT_WORD; DIMINDEX_8; DIMINDEX_64; ARITH] THEN
  REWRITE_TAC[BIT_VAL; EXP; DIV_1] THEN
  REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH]);;

let S2N_REALLOC_VAL_ZX = prove
 (`!x:int32. val(word_zx x:int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  ARITH_TAC);;

let S2N_REALLOC_VAL_WORD_VAL32 = prove
 (`!x:int32. val(word(val x):int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC);;

let S2N_REALLOC_WORD_ZX_VAL = prove
 (`!w:int32. (word_zx w:int64) = word(val w)`,
  REWRITE_TAC[word_zx]);;

let S2N_REALLOC_WORD_ZX_WORD_VAL = prove
 (`!w:int32. word_zx (word(val w):int64):int32 = w`,
  REWRITE_TAC[GSYM S2N_REALLOC_WORD_ZX_VAL; WORD_ZX_ZX_32_64]);;

let S2N_REALLOC_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_REALLOC_BYTES_MOD_LE = prove
 (`!(a:int64) k m s v.
     read (memory :> bytes(a,k)) s = v /\ k <= m
     ==> v MOD 2 EXP (8 * m) = v`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `k <= m ==> MIN k m = k`]);;

let S2N_REALLOC_BYTES_PREFIX = prove
 (`!(a:int64) k m s v.
     read (memory :> bytes(a,k)) s = v /\ m <= k
     ==> read (memory :> bytes(a,m)) s = v MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `m <= k ==> MIN k m = m`]);;

let S2N_REALLOC_BYTES_SPLIT = prove
 (`!(a:int64) k m s.
     m <= k
     ==> read (memory :> bytes(a,k)) s =
         read (memory :> bytes(a,m)) s +
         2 EXP (8 * m) * read (memory :> bytes(word_add a (word m),k - m)) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  FIRST_X_ASSUM(fun th ->
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
     [MATCH_MP (ARITH_RULE `m <= k ==> k = m + (k - m)`) th]) THEN
  REWRITE_TAC[READ_BYTES_COMBINE]);;

let S2N_REALLOC_NONOVERLAPPING_NEXT = prove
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

(* ------------------------------------------------------------------------- *)
(* s2n_blob_zero for an empty blob, without the empty range of the data in   *)
(* its frame (as in s2n_free_proof.ml), and for a slice (allocated 0)        *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_ASSIGNS_BYTES_0 = prove
 (`!a:int64. ASSIGNS (memory :> bytes(a,0)) = (=)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS; assign] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE; WRITE_BYTES; LT; ETA_AX] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[EXTENSIONALLY_VALID_COMPONENT]
   (EXTENSIONALLY_VALID_COMPONENT_CONV
     `extensionally_valid_component
       (memory:(armstate,int64->byte)component)`)))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_REALLOC_MAYCHANGE_BYTES_0 = prove
 (`!(a:int64) l. MAYCHANGE (CONS (memory :> bytes(a,0)) l) = MAYCHANGE l`,
  REWRITE_TAC[MAYCHANGE; S2N_REALLOC_ASSIGNS_BYTES_0; SEQ_ID]);;

let S2N_REALLOC_BLOB_ZERO_EMPTY =
  let th = SPECL [`b:int64`; `word 0:int64`; `word 0:int32`; `word 0:int32`]
                 S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GEN `b:int64`
   (REWRITE_RULE[VAL_WORD_0; ARITH_RULE `MAX 0 0 = 0`;
                 READ_MEMORY_BYTES_TRIVIAL;
                 S2N_REALLOC_MAYCHANGE_BYTES_0] th);;

let S2N_REALLOC_BLOB_ZERO_SLICE =
  let th = SPECL [`b:int64`; `d:int64`; `z:int32`; `word 0:int32`]
                 S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`b:int64`; `d:int64`; `z:int32`]
   (REWRITE_RULE[VAL_WORD_0; ARITH_RULE `!x. MAX x 0 = x`] th);;

(* ------------------------------------------------------------------------- *)
(* The start of each path. INTRO_TAC introduces the variables, with the      *)
(* stack pointer offset by 160 so that the window of the allocator is the sk *)
(* bytes below it, and splits the hypotheses. PREP_TAC gives the facts about *)
(* the stack and the preserved registers and the ghost of X1, whose low half *)
(* is n, and GHOSTS_TAC the ghosts of the stack bytes from which the flags   *)
(* byte of a new blob is copied. INIT_GEN_TAC d starts the simulation with   *)
(* the snapshot over the live blocks other than the one at d, INIT0_TAC that *)
(* for an empty blob (all the live blocks) and INIT1_TAC that for a blob     *)
(* with a block, with the facts about the block (data,allocated) and the     *)
(* part (data,size) of it that the blob uses.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`b:int64`; `n:int32`; `data:int64`; `size:int32`; `allocated:int32`;
    `g:byte`; `v:num`; `h:H`; `cont:int64#num->num`; `p:int64`; `h1:H`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 160 THEN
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
    ASSUME_TAC msc THEN ASSUME_TAC mmc THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

let S2N_REALLOC_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 160):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 160 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_REALLOC_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1`;;

let S2N_REALLOC_GHOSTS_TAC =
  GHOST_INTRO_TAC `g0:byte`
   `read (memory :> bytes8 (word_add stackpointer (word 152)))` THEN
  GHOST_INTRO_TAC `r0:num`
   `read (memory :> bytes(word_add stackpointer (word 153),7))`;;

let S2N_REALLOC_MODEL_ARGS h s =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
   h; s];;

let S2N_REALLOC_INIT_GEN_TAC d =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `n:int32` `x1:int64` THEN
  MP_TAC(SPECL (S2N_REALLOC_MODEL_ARGS `h:H` `s0:armstate` @ [d])
               S2N_REALLOC_FILTER_REGIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  S2N_REALLOC_SNAPSHOT_TAC `s0:armstate`;;

let S2N_REALLOC_INIT_TAC = S2N_REALLOC_INIT_GEN_TAC `data:int64`;;

let S2N_REALLOC_INIT0_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `n:int32` `x1:int64` THEN
  MP_TAC(SPECL (S2N_REALLOC_MODEL_ARGS `h:H` `s0:armstate`)
               S2N_REALLOC_FILTER_0) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th] THEN
    ASSUME_TAC th) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `0`)) THEN
  MP_TAC(SPECL [`b:int64`; `s0:armstate`] S2N_REALLOC_BYTES64) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV(RAND_CONV WORD_REDUCE_CONV)) THEN
  DISCH_TAC THEN
  S2N_REALLOC_SNAPSHOT_TAC `s0:armstate`;;

let S2N_REALLOC_INIT1_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `n:int32` `x1:int64` THEN
  MP_TAC(SPECL (S2N_REALLOC_MODEL_ARGS `h:H` `s0:armstate` @ [`data:int64`])
               S2N_REALLOC_FILTER_REGIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `EX (contained (data:int64,val(allocated:int32))) regions`
  ASSUME_TAC THENL
   [MP_TAC(SPECL (S2N_REALLOC_MODEL_ARGS `h:H` `s0:armstate`)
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
  MP_TAC(SPECL (S2N_REALLOC_MODEL_ARGS `h:H` `s0:armstate` @
                [`data:int64`; `val(allocated:int32)`])
               S2N_REALLOC_LIVE_APART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  S2N_REALLOC_SNAPSHOT_TAC `s0:armstate`;;

(* ------------------------------------------------------------------------- *)
(* The end of a path and the branches. FINAL_TAC finishes at the current     *)
(* state. DRIVE_TAC runner ths alternates runner, an S2N_RUN_TAC, with       *)
(* S2N_PC_TAC ths for the branches that the simulation does not resolve, up  *)
(* to the return.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_FINAL_TAC =
  W(fun (asl,w) -> S2N_REALLOC_FINAL_STATE_TAC (rand w)) THEN
  ASM_REWRITE_TAC[];;

let S2N_REALLOC_PC_THS =
  [BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH;
   WORD_ZX_ZX_32_64; VAL_EQ_0; S2N_REALLOC_NOCARRY_0; S2N_REALLOC_JOIN_EQ_0;
   WORD_SUB_REFL; VAL_WORD_0; INT_SUB_REFL; NOCARRY_WORD_SUB;
   S2N_WORD_HI_LEMMA; LE_REFL; WORD_ZX_0];;

let S2N_REALLOC_LE_0 = ARITH_RULE `!x. x <= 0 <=> x = 0`;;

let S2N_REALLOC_DRIVE_TAC runner =
  let rec loop k =
    if k = 0 then ALL_TAC else
    runner THEN
    W(fun (asl,w) ->
      let s = rand w in
      let pct = mk_comb(`read PC:armstate->int64`,s) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else S2N_PC_TAC S2N_REALLOC_PC_THS THEN loop (k - 1)) in
  loop 12;;

(* ------------------------------------------------------------------------- *)
(* The calls on the paths, as functions of the step after the bl or blr:     *)
(* s2n_calculate_stacktrace, s2n_blob_zero (for an empty blob or for the     *)
(* blob), s2n_free_without_wipe (for an empty blob, or releasing data from   *)
(* h with the contents cont), and the callback s2n_mem_malloc_no_mlock_impl  *)
(* with the contents cnt (with the 32-bit argument in W1 from X1).           *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_CS_CALL =
  let cs = S2N_CALCULATE_STACKTRACE_TAC S2N_REALLOC_GCC13_O2_EXEC in
  fun k -> cs [`pc:num`; `read X30 s`] k;;

let S2N_REALLOC_BZ0_CALL =
  let bz0 = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_REALLOC_GCC13_O2_EXEC,
    S2N_REALLOC_BLOB_ZERO_EMPTY) in
  fun k -> bz0 [`b:int64`; `pc:num`; `read X30 s`; `read SP s`;
                `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
                `el:num`; `ev:num`] k;;

let S2N_REALLOC_BZ_CALL =
  let bz = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_REALLOC_GCC13_O2_EXEC,
    S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  fun k -> bz [`b:int64`; `data:int64`; `size:int32`; `allocated:int32`;
               `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `msf:int64`;
               `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_REALLOC_FW_CALL dd sz al hh cnt hh' =
  let fw = S2N_REALLOC_SUB_TAC
   (S2N_REALLOC_GCC13_O2_EXEC,
    S2N_FREE_WITHOUT_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  fun k -> fw [`b:int64`; dd; sz; al;
        `g:byte`; hh; cnt; hh'; `pc:num`;
        `read X30 s`; `read SP s`; `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
        `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_REALLOC_W1_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`]
                 `read W1 s = word_zx (x1:int64):int32`)
   ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; WORD_ZX_ZX_32_64];
    ALL_TAC];;

let S2N_REALLOC_MC_TAC =
  S2N_REALLOC_SUB_TAC
   (S2N_REALLOC_GCC13_O2_EXEC,
    S2N_MEM_MALLOC_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_REALLOC_MC_ARGS cnt =
  [`read X0 s`; `word_zx (x1:int64):int32`; `read X2 s`; `h:H`; cnt;
   `p:int64`; `h1:H`; `pc:num`; `read X30 s`; `read SP s`;
   `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `sk:num`;
   `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_REALLOC_MC_CALL cnt =
  fun k -> S2N_REALLOC_W1_TAC k THEN
           S2N_REALLOC_MC_TAC (S2N_REALLOC_MC_ARGS cnt) k;;

(* ------------------------------------------------------------------------- *)
(* The new blob. Before the copy of the blob made on the stack to b, the     *)
(* 64-bit words at stackpointer + 144 (size and allocated) and + 152 (the    *)
(* flags byte and the 7 bytes above) as the loads read them; at the end, the *)
(* size, allocated size and bit 0 of the flags byte of b from those words.   *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_COPY_FACTS_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  MP_TAC(ISPECL [`memory:(armstate,int64->byte)component`;
                 `word_add stackpointer (word 144):int64`; s]
                (el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT))) THEN
  MP_TAC(SPECL [`word_add stackpointer (word 152):int64`; s]
               S2N_REALLOC_BYTES64_BYTE) THEN
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC;;

let S2N_REALLOC_COPY_STEP =
  0x96d88, (fun k -> S2N_REALLOC_COPY_FACTS_TAC k THEN
                     ARM_STEPS_TAC S2N_REALLOC_GCC13_O2_EXEC [k]);;

let S2N_REALLOC_BLOB_OUT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    MP_TAC(SPECL [`b:int64`; s] S2N_REALLOC_BYTES64) THEN
    MP_TAC(SPECL [`word_add b (word 16):int64`; s] S2N_REALLOC_BYTES8_64) THEN
    ASM_REWRITE_TAC[S2N_REALLOC_JOIN_INJ] THEN
    DISCH_TAC THEN STRIP_TAC);;

let S2N_REALLOC_BIT_THS =
  [WORD_ZX_ZX_32_64; S2N_REALLOC_BIT0; BIT_WORD_ZX; BIT_WORD_OR;
   BIT_WORD; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

(* ------------------------------------------------------------------------- *)
(* An in-place shrink to n zeroes the range (word_add data (word(val n)),    *)
(* val size - val n) of the end of the blob, a slice made by s2n_blob_slice  *)
(* at stackpointer + 136: the facts about the range, about the prefix        *)
(* (data,val n) that stays, and that the slice and its data are not NULL; at *)
(* the end, the contents of the size bytes from those of the two parts.      *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_SHRINK_FACTS_TAC =
  let nv = `val(word_zx (x1:int64):int32)` in
  let d = `word_add (data:int64) (word(val(word_zx (x1:int64):int32)))`
  and len = `val(size:int32) - val(word_zx (x1:int64):int32)` in
  let rg = mk_pair(d,len) in
  let nlt = `val(word_zx (x1:int64):int32) < val(size:int32)`
  and sle = `val(size:int32) <= val(allocated:int32)` in
  let cont_tm = `contained:int64#num->int64#num->bool`
  and nonov_tm = `nonoverlapping:int64#num->int64#num->bool` in
  let ex_live = list_mk_icomb "EX"
                 [mk_comb(cont_tm,rg); `(live:H->(int64#num)list) h`]
  and ex_reg = list_mk_icomb "EX"
                 [mk_comb(cont_tm,rg); `regions:(int64#num)list`]
  and all_filt = list_mk_icomb "ALL"
                 [mk_comb(nonov_tm,rg);
                  `FILTER (\(q,m). ~(q = data))
                          ((live:H->(int64#num)list) h)`]
  and pre = mk_pair(`data:int64`,nv) in
  SUBGOAL_THEN `val(word_sub (size:int32) (word_zx (x1:int64))) =
                val size - val(word_zx x1:int32)` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_SUB_CASES] THEN MP_TAC(ASSUME nlt) THEN
    SIMP_TAC[LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_zx (x1:int64):int32) +
                (val(size:int32) - val(word_zx x1:int32)) = val size`
  ASSUME_TAC THENL [MP_TAC(ASSUME nlt) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(2 EXP 32 <= val(size:int32)) /\ ~(val(size:int32) < val size)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LT_REFL; NOT_LE] THEN
    MP_TAC(ISPEC `size:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32];
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_icomb "contained"
                 [rg; `(data:int64,val(allocated:int32))`])
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add a b) a:int64 = b`] THEN
    REWRITE_TAC[S2N_REALLOC_VAL_WORD_VAL32] THEN
    MP_TAC(ASSUME nlt) THEN MP_TAC(ASSUME sle) THEN ARITH_TAC;
    ALL_TAC] THEN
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
  ALLOC_BLOCK_NONOVERLAPPING_TAC ex_reg THEN
  SUBGOAL_THEN (mk_neg(mk_eq(d,`word 0:int64`))) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_REALLOC_NONZERO THEN
    EXISTS_TAC `val(allocated:int32)` THEN
    ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES; VAL_WORD_0] THEN
    MP_TAC(ASSUME nlt) THEN MP_TAC(ASSUME sle) THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_icomb "nonoverlapping" [pre; rg]) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_REALLOC_NONOVERLAPPING_NEXT THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `size:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  SUBGOAL_THEN (list_mk_icomb "EX" [mk_comb(cont_tm,pre);
                                    `regions:(int64#num)list`])
  ASSUME_TAC THENL
   [UNDISCH_TAC `EX (contained (data:int64,val(allocated:int32))) regions` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EX_IMP) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`data:int64`; `val(allocated:int32)`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES] THEN
    MP_TAC(ASSUME nlt) THEN MP_TAC(ASSUME sle) THEN ARITH_TAC;
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   (list_mk_icomb "EX" [mk_comb(cont_tm,pre); `regions:(int64#num)list`]) THEN
  MP_TAC(SPECL [`data:int64`; `val(size:int32)`; nv; `s0:armstate`; `v:num`]
               S2N_REALLOC_BYTES_PREFIX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(ASSUME nlt) THEN ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `~(word_add stackpointer (word 136):int64 = word 0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_REALLOC_NONZERO THEN EXISTS_TAC `160` THEN
    ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES; VAL_WORD_0; ARITH];
    ALL_TAC];;

let S2N_REALLOC_SLICE_CALL =
  let bsl = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_REALLOC_GCC13_O2_EXEC,
    S2N_BLOB_SLICE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  fun k ->
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    SUBGOAL_THEN (vsubst [s,`s:armstate`]
                   `read W2 s = word_zx (x1:int64):int32 /\
                    read W3 s = word_sub (size:int32) (word_zx x1)`)
     STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32; WORD_ZX_ZX_32_64];
      ALL_TAC] THEN
    bsl [`b:int64`; `read X1 s`; `word_zx (x1:int64):int32`;
         `word_sub (size:int32) (word_zx (x1:int64))`; `data:int64`;
         `size:int32`; `pc:num`; `read X30 s`; `read SP s`;
         `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_REALLOC_WORD_ZX_VAL]);;

let S2N_REALLOC_BZS_CALL =
  let bzs = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_REALLOC_GCC13_O2_EXEC,
    S2N_REALLOC_BLOB_ZERO_SLICE) in
  fun k ->
    bzs [`read X0 s`;
         `word_add (data:int64) (word(val(word_zx (x1:int64):int32)))`;
         `word_sub (size:int32) (word_zx (x1:int64))`;
         `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
         `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

let S2N_REALLOC_SHRINK_OUT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    MP_TAC(SPECL [`data:int64`; `val(size:int32)`;
                  `val(word_zx (x1:int64):int32)`; s]
                 S2N_REALLOC_BYTES_SPLIT) THEN
    ANTS_TAC THENL
     [MP_TAC(ASSUME `val(word_zx (x1:int64):int32) < val(size:int32)`) THEN
      ARITH_TAC;
      ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN DISCH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The allocation callback for a blob with a block: before the call, the     *)
(* contents w of the block (data,allocated) are abbreviated and the contents *)
(* of all the live blocks of h given by CONTW; after it, the snapshot is put *)
(* back over the other blocks with cont, and the contents of the block and   *)
(* of the size bytes of the blob recorded.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_CONTW =
  `\blk:int64#num. if blk = (data:int64,val(allocated:int32))
                   then w else (cont:int64#num->num) blk`;;

let S2N_REALLOC_PRECALL_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  S2N_REALLOC_SNAPSHOT_UPDATE_TAC s THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_alloc_snapshot(concl th) && rand(concl th) = s)) THEN
  ABBREV_TAC (mk_eq(`w:num`,
    vsubst [s,`s:armstate`]
     `read (memory :> bytes(data:int64,val(allocated:int32))) s`)) THEN
  MP_TAC(SPECL (S2N_REALLOC_MODEL_ARGS `h:H` s @
                [`data:int64`; `val(allocated:int32)`; `w:num`;
                 `cont:int64#num->num`; s]) S2N_REALLOC_CONT_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(REWRITE_RULE[GSYM th]
    (CONJ (ASSUME (vsubst [s,`s:armstate`]
            `read (memory :> bytes(data:int64,val(allocated:int32))) s = w`))
          (ASSUME (vsubst [s,`s:armstate`]
            `ALL (\b. read (memory :> bytes b) s = (cont:int64#num->num) b)
                 (FILTER (\(q,m). ~(q = data))
                         ((live:H->(int64#num)list) h))`))))) THEN
  MP_TAC(SPECL [`data:int64`; `val(allocated:int32)`; `val(size:int32)`; s;
                `w:num`] S2N_REALLOC_BYTES_PREFIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o SYM);;

let S2N_REALLOC_POSTCALL_TAC k =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  MP_TAC(SPECL (S2N_REALLOC_MODEL_ARGS `h:H` `s0:armstate` @
                [`data:int64`; `val(allocated:int32)`; `w:num`;
                 `cont:int64#num->num`; s]) S2N_REALLOC_CONT_SPLIT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[th] o check (fun ath ->
      try aconv (fst(dest_eq(concl th))) (concl ath)
      with Failure _ -> false))) THEN
  S2N_REALLOC_SNAPSHOT_TAC s THEN
  MP_TAC(SPECL [`data:int64`; `val(allocated:int32)`; `val(size:int32)`; s;
                `w:num`] S2N_REALLOC_BYTES_PREFIX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

let S2N_REALLOC_MCW_CALL =
  fun k -> S2N_REALLOC_W1_TAC k THEN S2N_REALLOC_PRECALL_TAC k THEN
           S2N_REALLOC_MC_TAC (S2N_REALLOC_MC_ARGS S2N_REALLOC_CONTW) k THEN
           S2N_REALLOC_POSTCALL_TAC k;;

(* ------------------------------------------------------------------------- *)
(* A successful growth of a blob with a block: the facts at s0 about the new *)
(* block (p,val n) from the model, and about its first size bytes, to which  *)
(* s2n_ensure_memmove_trace copies the old contents.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_NN = `val(word_zx (x1:int64):int32)`;;

let S2N_REALLOC_NEWBLOCK_TAC =
  let allp = `ALL (\(q,m). ~(q = p:int64)) ((live:H->(int64#num)list) h)`
  and alln = `ALL (nonoverlapping (p:int64,val(word_zx (x1:int64):int32)))
                  ((live:H->(int64#num)list) h)` in
  MP_TAC(SPECL (S2N_REALLOC_MODEL_ARGS `h:H` `s0:armstate` @
                [S2N_REALLOC_NN; `p:int64`; `h1:H`])
               ALLOCATOR_MODEL_ALLOC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(data:int64 = p)` ASSUME_TAC THENL
   [MP_TAC(ASSUME allp) THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`data:int64`; `val(allocated:int32)`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p:int64 = data)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (data:int64,val(allocated:int32))
                    ((live:H->(int64#num)list) h1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MEM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (\(q,m). ~(q = p:int64))
        (FILTER (\(q,m). ~(q = data)) ((live:H->(int64#num)list) h))`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME allp) THEN REWRITE_TAC[ALL_FILTER] THEN
    MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (p:int64,val(word_zx (x1:int64):int32)))
        (FILTER (\(q,m). ~(q = data)) ((live:H->(int64#num)list) h))`
  ASSUME_TAC THENL
   [MP_TAC(ASSUME alln) THEN REWRITE_TAC[ALL_FILTER] THEN
    MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (p:int64,val(word_zx (x1:int64):int32))
                               (data,val(allocated:int32))` ASSUME_TAC THENL
   [MP_TAC(ASSUME alln) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (p:int64,val(word_zx (x1:int64):int32))) regions`;;

let S2N_REALLOC_COPYBLOCK_TAC =
  let pn = `(p:int64,val(word_zx (x1:int64):int32))` in
  let ps = `(p:int64,val(size:int32))` in
  SUBGOAL_THEN (list_mk_icomb "contained" [ps; pn]) ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES] THEN
    MP_TAC(ASSUME `val(size:int32) <= val(allocated:int32)`) THEN
    MP_TAC(ASSUME `~(val(word_zx (x1:int64):int32) <= val(allocated:int32))`)
    THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (p:int64,val(size:int32)))
                   ((live:H->(int64#num)list) h1)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EX_MEM] THEN EXISTS_TAC pn THEN
    ASM_REWRITE_TAC[MEM];
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (p:int64,val(size:int32))) regions`
  ASSUME_TAC THENL
   [UNDISCH_TAC
     `EX (contained (p:int64,val(word_zx (x1:int64):int32))) regions` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EX_IMP) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC CONTAINED_TRANS THEN
    MAP_EVERY EXISTS_TAC [`p:int64`; S2N_REALLOC_NN] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (p:int64,val(size:int32)))
        (FILTER (\(q,m). ~(q = data)) ((live:H->(int64#num)list) h))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
     `ALL (nonoverlapping (p:int64,val(word_zx (x1:int64):int32)))
          (FILTER (\(q,m). ~(q = data)) ((live:H->(int64#num)list) h))`))
    THEN MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC pn THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (p:int64,val(size:int32))
                               (data,val(allocated:int32))` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN EXISTS_TAC pn THEN
    ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (p:int64,val(size:int32))) regions` THEN
  ASSUME_TAC(ISPEC `size:int32` S2N_REALLOC_VAL_ZX);;

let S2N_REALLOC_MT_CALL =
  let mt = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_REALLOC_GCC13_O2_EXEC,
    S2N_ENSURE_MEMMOVE_TRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  fun k ->
    let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
    let l = mk_comb(`read X2:armstate->int64`,s) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = l
      then ASSUME_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64] th)
      else failwith "S2N_REALLOC_MT_CALL") THEN
    mt [`p:int64`; `data:int64`; `word_zx (size:int32):int64`; `v:num`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `mmf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k;;

(* ------------------------------------------------------------------------- *)
(* The release of the old block after a successful growth: before the call,  *)
(* the contents V of the new block are abbreviated and given by CONTV, and   *)
(* the live blocks of free h1 data are the new block and the other old       *)
(* ones; after it, the snapshot is put back over the other old blocks with   *)
(* cont. At the end, the first size bytes of the new block are v.            *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_CONTV =
  `\blk:int64#num. if blk = (p:int64,val(word_zx (x1:int64):int32))
                   then V else (cont:int64#num->num) blk`;;

let S2N_REALLOC_FILT =
  `FILTER (\(q,m). ~(q = data:int64)) ((live:H->(int64#num)list) h)`;;

let S2N_REALLOC_FREE_PRECALL_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  S2N_REALLOC_SNAPSHOT_UPDATE_TAC s THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_alloc_snapshot(concl th) && rand(concl th) = s)) THEN
  ABBREV_TAC (mk_eq(`V:num`,
    vsubst [s,`s:armstate`]
     `read (memory :> bytes(p:int64,val(word_zx (x1:int64):int32))) s`)) THEN
  MP_TAC(SPECL (S2N_REALLOC_MODEL_ARGS `h1:H` s @ [`data:int64`])
               S2N_REALLOC_LIVE_FREE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[FILTER] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [S2N_REALLOC_FILT; `p:int64`; S2N_REALLOC_NN; `V:num`;
                `cont:int64#num->num`; s] S2N_REALLOC_CONT_OTHER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(REWRITE_RULE[GSYM th]
    (ASSUME (vsubst [s,`s:armstate`]
      `ALL (\b. read (memory :> bytes b) s = (cont:int64#num->num) b)
           (FILTER (\(q,m). ~(q = data)) ((live:H->(int64#num)list) h))`))))
  THEN
  MP_TAC(SPECL [`p:int64`; S2N_REALLOC_NN; `val(size:int32)`; s; `V:num`]
               S2N_REALLOC_BYTES_PREFIX) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REWRITE_TAC[VAL_WORD_0; LE_0] THEN
    MP_TAC(ASSUME `val(size:int32) <= val(allocated:int32)`) THEN
    MP_TAC(ASSUME `~(val(word_zx (x1:int64):int32) <= val(allocated:int32))`)
    THEN ARITH_TAC;
    DISCH_THEN(ASSUME_TAC o SYM)];;

let S2N_REALLOC_FREE_POSTCALL_TAC k =
  let s = mk_var("s"^string_of_int k,`:armstate`) in
  MP_TAC(SPECL [S2N_REALLOC_FILT; `p:int64`; S2N_REALLOC_NN; `V:num`;
                `cont:int64#num->num`; s] S2N_REALLOC_CONT_OTHER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[th] o check (fun ath ->
      try aconv (fst(dest_eq(concl th))) (concl ath)
      with Failure _ -> false))) THEN
  S2N_REALLOC_SNAPSHOT_TAC s;;

let S2N_REALLOC_FWV_CALL =
  fun k -> S2N_REALLOC_FREE_PRECALL_TAC k THEN
           S2N_REALLOC_FW_CALL `data:int64` `size:int32` `allocated:int32`
             `h1:H` S2N_REALLOC_CONTV `(free:H->int64->H) h1 data` k THEN
           S2N_REALLOC_FREE_POSTCALL_TAC k;;

let S2N_REALLOC_NEWDATA_OUT_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    MP_TAC(SPECL [`p:int64`; S2N_REALLOC_NN; `val(size:int32)`; s; `V:num`]
                 S2N_REALLOC_BYTES_PREFIX) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[VAL_WORD_0; LE_0] THEN
      MP_TAC(ASSUME `val(size:int32) <= val(allocated:int32)`) THEN
      MP_TAC(ASSUME
        `~(val(word_zx (x1:int64):int32) <= val(allocated:int32))`) THEN
      ARITH_TAC;
      DISCH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The simulations of the paths, with the calls on them, keyed by the entry  *)
(* addresses of the callees (and by the address of the copy of the new blob) *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_RUN tacs =
  S2N_RUN_TAC (S2N_REALLOC_GCC13_O2_EXEC,
               (layout "s2n_calculate_stacktrace",S2N_REALLOC_CS_CALL)::tacs);;

let S2N_REALLOC_RUN_PLAIN = S2N_REALLOC_RUN [];;

let S2N_REALLOC_RUN_EMPTY0 = S2N_REALLOC_RUN
   [layout "s2n_blob_zero", S2N_REALLOC_BZ0_CALL;
    layout "s2n_free_without_wipe",
    S2N_REALLOC_FW_CALL `word 0:int64` `word 0:int32` `word 0:int32`
                        `h:H` `cont:int64#num->num` `h:H`];;

let S2N_REALLOC_RUN_EMPTYG = S2N_REALLOC_RUN
   [layout "s2n_mem_malloc_no_mlock_impl",
    S2N_REALLOC_MC_CALL `cont:int64#num->num`;
    S2N_REALLOC_COPY_STEP];;

let S2N_REALLOC_RUN_FREE = S2N_REALLOC_RUN
   [layout "s2n_blob_zero", S2N_REALLOC_BZ_CALL;
    layout "s2n_free_without_wipe",
    S2N_REALLOC_FW_CALL `data:int64` `size:int32` `allocated:int32`
                        `h:H` `cont:int64#num->num`
                        `(free:H->int64->H) h data`];;

let S2N_REALLOC_RUN_SHRINK = S2N_REALLOC_RUN
   [layout "s2n_blob_slice", S2N_REALLOC_SLICE_CALL;
    layout "s2n_blob_zero", S2N_REALLOC_BZS_CALL];;

let S2N_REALLOC_RUN_FAIL = S2N_REALLOC_RUN
   [layout "s2n_mem_malloc_no_mlock_impl", S2N_REALLOC_MCW_CALL];;

let S2N_REALLOC_RUN_GROW = S2N_REALLOC_RUN
   [layout "s2n_mem_malloc_no_mlock_impl", S2N_REALLOC_MCW_CALL;
    layout "s2n_ensure_memmove_trace", S2N_REALLOC_MT_CALL;
    layout "s2n_blob_zero", S2N_REALLOC_BZ_CALL;
    layout "s2n_free_without_wipe", S2N_REALLOC_FWV_CALL;
    S2N_REALLOC_COPY_STEP];;

(* ------------------------------------------------------------------------- *)
(* The empty blob: n zero, or the callback failing or not (each for a blob   *)
(* that is growable or not)                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_EMPTY_TAC =
  SUBGOAL_THEN `size:int32 = word 0 /\ allocated:int32 = word 0`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      mem (fst(dest_var(lhs(concl th)))) ["data"; "size"; "allocated"]))) THEN
  REWRITE_TAC[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL] THEN
  ASM_CASES_TAC `n:int32 = word 0` THENL
   [ASM_CASES_TAC `bit 0 (g:byte)` THEN
    S2N_REALLOC_PREP_TAC THEN S2N_REALLOC_INIT0_TAC THEN
    S2N_REALLOC_DRIVE_TAC S2N_REALLOC_RUN_EMPTY0 THEN S2N_REALLOC_FINAL_TAC;
    ASM_CASES_TAC `p:int64 = word 0` THENL
     [ASM_CASES_TAC `bit 0 (g:byte)` THEN
      S2N_REALLOC_PREP_TAC THEN S2N_REALLOC_INIT0_TAC THEN
      S2N_REALLOC_DRIVE_TAC S2N_REALLOC_RUN_EMPTYG THEN
      S2N_REALLOC_FINAL_TAC THEN ASM_REWRITE_TAC[S2N_REALLOC_LE_0; VAL_EQ_0];
      ASM_CASES_TAC `bit 0 (g:byte)` THEN
      S2N_REALLOC_PREP_TAC THEN S2N_REALLOC_GHOSTS_TAC THEN
      S2N_REALLOC_INIT0_TAC THEN
      S2N_REALLOC_DRIVE_TAC S2N_REALLOC_RUN_EMPTYG THEN
      S2N_REALLOC_BLOB_OUT_TAC THEN S2N_REALLOC_FINAL_TAC THEN
      ASM_REWRITE_TAC S2N_REALLOC_BIT_THS THEN
      ASM_REWRITE_TAC[S2N_REALLOC_LE_0; VAL_EQ_0] THEN
      CONV_TAC NUM_REDUCE_CONV]];;

(* ------------------------------------------------------------------------- *)
(* The theorem                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_REALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_REALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let prep = S2N_REALLOC_PREP_TAC and drive = S2N_REALLOC_DRIVE_TAC
  and final = S2N_REALLOC_FINAL_TAC in
  S2N_REALLOC_INTRO_TAC THEN
  (* A NULL blob: the error report *)
  ASM_CASES_TAC `b:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN prep THEN S2N_REALLOC_INIT_TAC THEN
    S2N_REALLOC_RUN_PLAIN THEN final;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(b:int64 = word 0)`)) THEN
  REWRITE_TAC[ASSUME `~(b:int64 = word 0)`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `~(val(b:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  (* A static blob that is not empty: the error report, after a test of the *)
  (* sizes as one 64-bit word if data is NULL                               *)
  ASM_CASES_TAC `~bit 0 (g:byte) /\
                 ~(data:int64 = word 0 /\ size:int32 = word 0 /\
                   allocated:int32 = word 0)` THENL
   [FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_CASES_TAC `data:int64 = word 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      SUBGOAL_THEN `~(allocated:int32 = word 0 /\ size:int32 = word 0)`
      ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      prep THEN S2N_REALLOC_INIT_GEN_TAC `word 0:int64` THEN
      MP_TAC(SPECL [`b:int64`; `s0:armstate`] S2N_REALLOC_BYTES64) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      drive S2N_REALLOC_RUN_PLAIN THEN final;
      SUBGOAL_THEN `~(val(data:int64) = 0)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
      prep THEN S2N_REALLOC_INIT_TAC THEN
      drive S2N_REALLOC_RUN_PLAIN THEN final];
    ALL_TAC] THEN
  (* An empty blob *)
  ASM_CASES_TAC `data:int64 = word 0` THENL
   [S2N_REALLOC_EMPTY_TAC; ALL_TAC] THEN
  (* A blob with a block, which is growable *)
  SUBGOAL_THEN `bit 0 (g:byte)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
     is_imp(concl th) && lhand(concl th) = `bit 0 (g:byte)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(val(data:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `MAX (val(size:int32)) (val(allocated:int32)) = val allocated`
  ASSUME_TAC THENL
   [UNDISCH_TAC `val(size:int32) <= val(allocated:int32)` THEN ARITH_TAC;
    ALL_TAC] THEN
  (* n zero: the block is zeroed and released *)
  ASM_CASES_TAC `n:int32 = word 0` THENL
   [prep THEN S2N_REALLOC_INIT1_TAC THEN
    MP_TAC(SPECL (S2N_REALLOC_MODEL_ARGS `h:H` `s0:armstate` @
                  [`data:int64`]) S2N_REALLOC_LIVE_FREE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    drive S2N_REALLOC_RUN_FREE THEN final;
    ALL_TAC] THEN
  (* An in-place resize, which zeroes the end of the blob if it shrinks it *)
  ASM_CASES_TAC `val(n:int32) <= val(allocated:int32)` THENL
   [ASM_CASES_TAC `val(n:int32) < val(size:int32)` THENL
     [prep THEN S2N_REALLOC_INIT1_TAC THEN S2N_REALLOC_SHRINK_FACTS_TAC THEN
      drive S2N_REALLOC_RUN_SHRINK THEN S2N_REALLOC_SHRINK_OUT_TAC THEN
      final THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_REALLOC_WORD_ZX_WORD_VAL];
      prep THEN S2N_REALLOC_INIT1_TAC THEN
      SUBGOAL_THEN `v MOD 2 EXP (8 * val(word_zx (x1:int64):int32)) = v`
      ASSUME_TAC THENL
       [MATCH_MP_TAC S2N_REALLOC_BYTES_MOD_LE THEN
        MAP_EVERY EXISTS_TAC
         [`data:int64`; `val(size:int32)`; `s0:armstate`] THEN
        ASM_REWRITE_TAC[GSYM NOT_LT];
        ALL_TAC] THEN
      drive S2N_REALLOC_RUN_PLAIN THEN final THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64]];
    ALL_TAC] THEN
  (* A growth: the callback fails *)
  ASM_CASES_TAC `p:int64 = word 0` THENL
   [prep THEN S2N_REALLOC_INIT1_TAC THEN drive S2N_REALLOC_RUN_FAIL THEN
    final THEN ASM_REWRITE_TAC[S2N_REALLOC_LE_0; VAL_EQ_0];
    ALL_TAC] THEN
  (* A successful growth, with the copy if size is not zero *)
  ASM_CASES_TAC `size:int32 = word 0` THENL
   [prep THEN S2N_REALLOC_GHOSTS_TAC THEN S2N_REALLOC_INIT1_TAC THEN
    S2N_REALLOC_NEWBLOCK_TAC THEN
    SUBGOAL_THEN `v = 0` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th ->
        is_eq(concl th) && rand(concl th) = `v:num`)) THEN
      ASM_REWRITE_TAC[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL] THEN
      MESON_TAC[];
      ALL_TAC];
    prep THEN S2N_REALLOC_GHOSTS_TAC THEN S2N_REALLOC_INIT1_TAC THEN
    S2N_REALLOC_NEWBLOCK_TAC THEN S2N_REALLOC_COPYBLOCK_TAC] THEN
  drive S2N_REALLOC_RUN_GROW THEN
  S2N_REALLOC_BLOB_OUT_TAC THEN S2N_REALLOC_NEWDATA_OUT_TAC THEN
  final THEN
  ASM_REWRITE_TAC(S2N_REALLOC_BIT_THS @
                  [VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL]) THEN
  ASM_REWRITE_TAC[S2N_REALLOC_LE_0; VAL_EQ_0] THEN
  CONV_TAC NUM_REDUCE_CONV);;
