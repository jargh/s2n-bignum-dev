(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_stuffer_resize_spec.ml. The paths are split   *)
(* before the simulation: a NULL stuffer, a tainted or static one, n equal   *)
(* to the size, n zero (s2n_stuffer_wipe and the tail call of s2n_free), a   *)
(* shrink (memset and the cursors, with the tests of the cursors split       *)
(* during the simulation), and a growth by s2n_realloc (in place, or with    *)
(* the callback failing or not, for an empty blob or one with a block). Each *)
(* path is simulated by S2N_RUN_TAC of common.ml with the calls on it, and   *)
(* S2N_PC_TAC for the branches.                                              *)
(*                                                                           *)
(* The calls of s2n_free and s2n_realloc are made by SUB_TAC, the adaptation *)
(* in s2n_realloc_proof.ml of the tactics of utils/alloc_call.ml, whose      *)
(* snapshot of the allocator covers the live blocks other than the blob's.   *)
(* The wipe for n = 0 and the memset of a shrink write part of the blob's    *)
(* block, which the snapshot frame tactic of s2n_realloc_proof.ml            *)
(* (ASSIGNS_IN_BLOCK and the tactics after it) covers.                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_stuffer_resize_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_STUFFER_RESIZE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_stuffer_resize"; "plt_tls_get_addr"; "plt_memset"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_realloc_proof.ml (FRAME_SPLIT_CONV, FRAME_IDEMPOT_RULE,         *)
(* IDEMPOT_TAC, STACK_BOUND, STACK_NORM_CONV, ASSIGNS_IN_BLOCK,              *)
(* SNAPSHOT_FRAME_TAC, SNAPSHOT_UPDATE_TAC, FINAL_STATE_TAC, SNAPSHOT_TAC,   *)
(* SIDE_TAC and SUB_TAC are copies of the helpers there).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_RESIZE_FRAME_SPLIT_CONV =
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

let S2N_STUFFER_RESIZE_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_STUFFER_RESIZE_FRAME_SPLIT_CONV tm in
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

let S2N_STUFFER_RESIZE_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_STUFFER_RESIZE_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_STUFFER_RESIZE_STACK_BOUND = prove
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

let S2N_STUFFER_RESIZE_STACK_NORM_CONV =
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
(* the wipe of the bytes up to the high water mark (for n = 0) and the       *)
(* overwriting of the end of the blob (for a shrink) write a part of a live  *)
(* block. ASSIGNS_IN_BLOCK keeps the snapshot over a write of a range        *)
(* contained in some live block of its state and disjoint from its blocks,   *)
(* and SNAPSHOT_FRAME_TAC, SNAPSHOT_UPDATE_TAC and FINAL_STATE_TAC are       *)
(* ALLOC_SNAPSHOT_FRAME_TAC, ALLOC_SNAPSHOT_UPDATE_TAC and                   *)
(* ALLOC_FINAL_STATE_TAC with that case added; it needs the facts            *)
(* EX (contained (a,k)) (live h) and ALL (nonoverlapping (a,k)) blocks among *)
(* the assumptions, for the range (a,k) of the frame.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_RESIZE_ASSIGNS_IN_BLOCK = prove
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

let S2N_STUFFER_RESIZE_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_STUFFER_RESIZE_ASSIGNS_IN_BLOCK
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

let S2N_STUFFER_RESIZE_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_STUFFER_RESIZE_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_STUFFER_RESIZE_FINAL_STATE_TAC sv =
  S2N_STUFFER_RESIZE_IDEMPOT_TAC THEN
  S2N_STUFFER_RESIZE_SNAPSHOT_UPDATE_TAC sv THEN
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

let S2N_STUFFER_RESIZE_SNAPSHOT_TAC sv =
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

let S2N_STUFFER_RESIZE_SIDE_TAC =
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

let S2N_STUFFER_RESIZE_SUB_TAC (execth,subth) =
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
    S2N_STUFFER_RESIZE_IDEMPOT_TAC THEN
    S2N_STUFFER_RESIZE_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_STUFFER_RESIZE_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_STUFFER_RESIZE_SIDE_TAC; ALL_TAC]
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
    TRY(S2N_STUFFER_RESIZE_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Lemmas about the model (as in s2n_realloc_proof.ml): the live blocks      *)
(* after free h p and that they are in the owned regions, a live block does  *)
(* not overlap the others, and the live blocks other than one are in the     *)
(* owned regions.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_RESIZE_LIVE_FREE = prove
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

let S2N_STUFFER_RESIZE_PAIRWISE_MEM = prove
 (`!R (l:A list) x y.
     PAIRWISE R l /\ MEM x l /\ MEM y l /\ ~(x = y) ==> R x y \/ R y x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_STUFFER_RESIZE_LIVE_APART = prove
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
                S2N_STUFFER_RESIZE_PAIRWISE_MEM) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_STUFFER_RESIZE_FILTER_REGIONS = prove
 (`!regions align heap_repr live alloc free (h:H) s d.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> ALL (\b. EX (contained b) regions)
             (FILTER (\(q,m). ~(q = d)) (live h))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o MATCH_MP ALLOCATOR_MODEL_LIVE) THEN
  REWRITE_TAC[ALL_FILTER] THEN MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas about words and bytes: zero extensions of 32-bit values, the       *)
(* contents of a range read as a shorter one, adjacent ranges do not         *)
(* overlap, the result of memset as a list of bytes, from the start of a     *)
(* range or from an offset (as in s2n_stuffer_reserve_proof.ml), the smaller *)
(* of two 32-bit values, the carry of a comparison with 0 (as in             *)
(* s2n_realloc_proof.ml), and the flags byte with the tainted flag cleared.  *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_RESIZE_VAL_ZX = prove
 (`!x:int32. val(word_zx x:int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_32; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  ARITH_TAC);;

let S2N_STUFFER_RESIZE_WORD_ZX_VAL = prove
 (`!w:int32. (word_zx w:int64) = word(val w)`,
  REWRITE_TAC[word_zx]);;

let S2N_STUFFER_RESIZE_VAL_WORD_VAL32 = prove
 (`!x:int32. val(word(val x):int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC);;

let S2N_STUFFER_RESIZE_BYTES_MOD_LE = prove
 (`!(a:int64) k m s v.
     read (memory :> bytes(a,k)) s = v /\ k <= m
     ==> v MOD 2 EXP (8 * m) = v`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `k <= m ==> MIN k m = k`]);;

let S2N_STUFFER_RESIZE_BYTES_PREFIX = prove
 (`!(a:int64) k m s v.
     read (memory :> bytes(a,k)) s = v /\ m <= k
     ==> read (memory :> bytes(a,m)) s = v MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
  ASM_SIMP_TAC[ARITH_RULE `m <= k ==> MIN k m = m`]);;

let S2N_STUFFER_RESIZE_NONOVERLAPPING_NEXT = prove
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

let S2N_STUFFER_RESIZE_REPLICATE = prove
 (`!n (a:int64) (b:byte) s.
     (!i. i < n ==> read (memory :> bytes8 (word_add a (word i))) s = b)
     ==> read (memory :> bytelist(a,n)) s = REPLICATE n b`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[REPLICATE; READ_COMPONENT_COMPOSE; bytelist_clauses] THEN
  REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE; CONS_11] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[LT_0; WORD_ADD_0; READ_COMPONENT_COMPOSE; BYTES8_ELEMENT;
                READ_ELEMENT];
    FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i + 1`) THEN
    ASM_REWRITE_TAC[ARITH_RULE `i + 1 < SUC n <=> i < n`] THEN
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; ADD_SYM]]);;

let S2N_STUFFER_RESIZE_REPLICATE_OFFSET = prove
 (`!n (a:int64) k (b:byte) s.
     (!i. i < n ==> read (memory :> bytes8 (word_add a (word(k + i)))) s = b)
     ==> read (memory :> bytelist(word_add a (word k),n)) s = REPLICATE n b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_STUFFER_RESIZE_REPLICATE THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[]);;

let S2N_STUFFER_RESIZE_MIN = prove
 (`!a b:int32. word(MIN (val a) (val b)) = if val b < val a then b else a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MIN] THEN
  COND_CASES_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[WORD_VAL] THEN
  ASM_ARITH_TAC);;

let S2N_STUFFER_RESIZE_NOCARRY_0 = prove
 (`!y:N word. &0 - &(val y):int = &(val(word_sub (word 0) y)) <=> val y = 0`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`word 0:N word`; `y:N word`] NOCARRY_WORD_SUB) THEN
  REWRITE_TAC[VAL_WORD_0] THEN DISCH_THEN SUBST1_TAC THEN ARITH_TAC);;

let S2N_STUFFER_RESIZE_AND_FB = prove
 (`!fl:byte. ~bit 2 fl ==> word_and fl (word 0xfb) = fl`,
  GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[WORD_EQ_BITS_ALT] THEN
  REWRITE_TAC[BIT_WORD_AND; DIMINDEX_8] THEN
  CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC(DEPTH_CONV BIT_WORD_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

(* The theorem of s2n_realloc for an empty blob whose byte of the growable   *)
(* flag is g (as in s2n_stuffer_resize_if_empty_proof.ml)                    *)

let S2N_STUFFER_RESIZE_REALLOC_EMPTY =
  let th = SPECL [`b:int64`; `n:int32`; `word 0:int64`; `word 0:int32`;
                  `word 0:int32`; `g:byte`; `0`]
                 S2N_REALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GENL [`b:int64`; `n:int32`; `g:byte`]
   (REWRITE_RULE[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL;
                 MOD_0; ARITH_RULE `!x. x <= 0 <=> x = 0`; VAL_EQ_0] th);;

(* ------------------------------------------------------------------------- *)
(* The start of each path. INTRO_TAC introduces the variables, with the      *)
(* stack pointer offset by 208 so that the window of the allocator is the sk *)
(* bytes below it, and splits the hypotheses (with the contract of memset    *)
(* also unfolded, for the call of memset). PREP_TAC gives the facts about    *)
(* the stack and the preserved registers and the ghost of X1, whose low half *)
(* is n. INIT_TAC starts the simulation with the snapshot over the live      *)
(* blocks other than the blob's (INIT_GEN_TAC with the data pointer given,   *)
(* for word 0 once it is substituted), and BLOCK_TAC adds the facts about    *)
(* the block (data,allocated) and the part (data,size) of it that the blob   *)
(* uses.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_RESIZE_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`stuffer:int64`; `n:int32`; `data:int64`; `size:int32`;
    `allocated:int32`; `g:byte`; `rc:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `v:num`; `h:H`; `cont:int64#num->num`; `p:int64`; `h1:H`;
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

let S2N_STUFFER_RESIZE_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 208):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 208 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_STUFFER_RESIZE_STACK_BOUND THEN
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

let S2N_STUFFER_RESIZE_MODEL_ARGS h s =
  [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
   `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
   h; s];;

let S2N_STUFFER_RESIZE_INIT_GEN_TAC dd =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_WARG_TAC `n:int32` `x1:int64` THEN
  MP_TAC(SPECL (S2N_STUFFER_RESIZE_MODEL_ARGS `h:H` `s0:armstate` @ [dd])
               S2N_STUFFER_RESIZE_FILTER_REGIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  S2N_STUFFER_RESIZE_SNAPSHOT_TAC `s0:armstate`;;

let S2N_STUFFER_RESIZE_INIT_TAC =
  S2N_STUFFER_RESIZE_INIT_GEN_TAC `data:int64`;;

let S2N_STUFFER_RESIZE_BLOCK_TAC =
  SUBGOAL_THEN `EX (contained (data:int64,val(allocated:int32))) regions`
  ASSUME_TAC THENL
   [MP_TAC(SPECL (S2N_STUFFER_RESIZE_MODEL_ARGS `h:H` `s0:armstate`)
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
  MP_TAC(SPECL (S2N_STUFFER_RESIZE_MODEL_ARGS `h:H` `s0:armstate` @
                [`data:int64`; `val(allocated:int32)`])
               S2N_STUFFER_RESIZE_LIVE_APART) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The calls on the paths, as functions of the step after the bl or b, with  *)
(* dd, sz and al the data pointer, size and allocated size of the blob       *)
(* (word 0 for an empty blob once they are substituted, when s2n_realloc is  *)
(* used through REALLOC_EMPTY):                                              *)
(* s2n_calculate_stacktrace, s2n_blob_validate, s2n_stuffer_wipe, s2n_free   *)
(* (releasing the blob's block from h), s2n_realloc (with the 32-bit         *)
(* argument in W1 from the ghost x1 of X1, which the simulation may have     *)
(* rewritten), and memset through the PLT, whose address and length are put  *)
(* first in the forms word_add data (word(val n)) and word(val size - val n) *)
(* and whose result is turned into a list of bytes.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_RESIZE_W1_TAC k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`]
                 `read W1 s = word_zx (x1:int64):int32`)
   ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32; WORD_ZX_ZX_32_64; WORD_ZX_0];
    ALL_TAC];;

let S2N_STUFFER_RESIZE_CALLS dd sz al =
  let empty = (dd = `word 0:int64`) in
  let ex = S2N_STUFFER_RESIZE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and bv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and sw = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_STUFFER_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and fr = S2N_STUFFER_RESIZE_SUB_TAC
   (ex, S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and rl = S2N_STUFFER_RESIZE_SUB_TAC
   (ex, S2N_REALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and rle = S2N_STUFFER_RESIZE_SUB_TAC
   (ex, S2N_STUFFER_RESIZE_REALLOC_EMPTY) in
  let normalize k reg =
    let l = mk_comb(reg,mk_var("s"^string_of_int(k + 3),`:armstate`)) in
    FIRST_X_ASSUM(fun th ->
      if is_eq(concl th) && lhand(concl th) = l
      then ASSUME_TAC(REWRITE_RULE[WORD_ZX_ZX_32_64;
                                   S2N_STUFFER_RESIZE_WORD_ZX_VAL] th)
      else NO_TAC) in
  let memset_call k =
    ARM_STEPS_TAC ex [k] THEN S2N_ADRP_TAC THEN
    ARM_STEPS_TAC ex ((k + 1)--(k + 3)) THEN
    normalize k `read X0:armstate->int64` THEN
    normalize k `read X2:armstate->int64` THEN
    S2N_CALL_TAC "memset" ex
     [`word_add data (word(val(word_zx (x1:int64):int32))):int64`;
      `word 0x77:int64`;
      `word(val(word_sub (size:int32) (word_zx (x1:int64)))):int64`;
      `read X30 s`] (k + 4) THEN
    FIRST_X_ASSUM(ASSUME_TAC o
      MATCH_MP S2N_STUFFER_RESIZE_REPLICATE_OFFSET o
      CONV_RULE(ONCE_DEPTH_CONV WORD_REDUCE_CONV) o
      check (fun th -> is_forall(concl th))) in
  [layout "s2n_calculate_stacktrace",
   (fun k -> cs [`pc:num`; `read X30 s`] k);
   layout "s2n_blob_validate",
   (fun k -> bv [`stuffer:int64`; `pc:num`; `read X30 s`; `read SP s`;
                 `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                 `ev:num`] k);
   layout "s2n_stuffer_wipe",
   (fun k -> sw [`stuffer:int64`; dd; `hwm:int32`; `fl:byte`;
                 `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                 `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                 `ev:num`] k);
   layout "s2n_free",
   (fun k -> fr [`stuffer:int64`; dd; sz; al; `g:byte`; `h:H`;
                 `cont:int64#num->num`;
                 mk_comb(`(free:H->int64->H) h`,dd); `pc:num`; `read X30 s`;
                 `read SP s`; `regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`;
                 `sk:num`; `tga:int64`; `msf:int64`; `tlsb:int64`;
                 `ea:int64`; `el:num`; `ev:num`] k);
   layout "s2n_realloc",
   (fun k ->
      let args = [`cont:int64#num->num`; `p:int64`; `h1:H`; `pc:num`;
                  `read X30 s`; `read SP s`; `regions:(int64#num)list`;
                  `align:num`; `heap_repr:H->armstate->bool`;
                  `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
                  `free:H->int64->H`; `fm:int64`; `ff:int64`; `sk:num`;
                  `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
                  `ea:int64`; `el:num`; `ev:num`] in
      S2N_STUFFER_RESIZE_W1_TAC k THEN
      (if empty
       then rle ([`stuffer:int64`; `word_zx (x1:int64):int32`; `g:byte`;
                  `h:H`] @ args) k
       else rl ([`stuffer:int64`; `word_zx (x1:int64):int32`; dd; sz; al;
                 `g:byte`; `v:num`; `h:H`] @ args) k));
   layout "plt_memset", memset_call];;

(* ------------------------------------------------------------------------- *)
(* DRIVE_TAC alternates S2N_RUN_TAC with S2N_PC_TAC for the branches, up to  *)
(* the return; a branch on a comparison of a cursor or the high water mark   *)
(* (val a < val b or its negation) that the assumptions do not decide (the   *)
(* tests of the cursors against n in a shrink) is split on the comparison.   *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_RESIZE_PC_THS =
  [BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH;
   WORD_ZX_ZX_32_64; VAL_EQ_0; S2N_WORD_HI_LEMMA; NOCARRY_WORD_SUB;
   WORD_SUB_REFL; VAL_WORD_0; INT_SUB_REFL; LE_REFL; WORD_ZX_0;
   WORD_SUB_0; WORD_SUB_EQ_0; ARITH_RULE `!x. x < 0 <=> F`;
   S2N_STUFFER_RESIZE_NOCARRY_0];;

let S2N_STUFFER_RESIZE_DRIVE_GEN_TAC dd sz al =
  let run = S2N_RUN_TAC (S2N_STUFFER_RESIZE_GCC13_O2_EXEC,
                         S2N_STUFFER_RESIZE_CALLS dd sz al) in
  let pc_of (asl,w) =
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    rhs(concl(snd(find (fun (_,th) ->
      is_eq(concl th) && lhand(concl th) = pct) asl))) in
  let rec loop k =
    if k = 0 then ALL_TAC else
    run THEN
    W(fun gl ->
      if pc_of gl = `returnaddress:int64` then ALL_TAC else
      S2N_PC_TAC S2N_STUFFER_RESIZE_PC_THS THEN
      W(fun gl' ->
        let v = pc_of gl' in
        let c = if is_cond v then fst(dest_cond v) else `T` in
        let c' = if is_neg c then dest_neg c else c in
        if is_binary "<" c' &&
           exists (fun x -> vfree_in x c')
            [`rc:int32`; `wc:int32`; `hwm:int32`] then
          ASM_CASES_TAC c' THEN S2N_PC_TAC[] THEN loop (k - 1)
        else loop (k - 1))) in
  loop 12;;

let S2N_STUFFER_RESIZE_DRIVE_TAC =
  S2N_STUFFER_RESIZE_DRIVE_GEN_TAC
   `data:int64` `size:int32` `allocated:int32`;;

(* ------------------------------------------------------------------------- *)
(* The ranges inside the block (data,allocated) that the code writes: PART   *)
(* gives, from contained (d,k) (data,val allocated), the facts that the      *)
(* frame tactics need (the range is in a live block and in the owned         *)
(* regions, and apart from the other live blocks and from everything apart   *)
(* from the regions). SHRINK_FACTS_TAC gives those for the end of the blob   *)
(* that a shrink overwrites and its start, which stays, with the contents of *)
(* the start and the length that memset gets.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_RESIZE_PART_TAC d k =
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

let S2N_STUFFER_RESIZE_SHRINK_FACTS_TAC =
  let nv = `val(word_zx (x1:int64):int32)` in
  let d = `word_add (data:int64) (word(val(word_zx (x1:int64):int32)))`
  and len = `val(size:int32) - val(word_zx (x1:int64):int32)` in
  let rg = mk_pair(d,len) in
  let nlt = `val(word_zx (x1:int64):int32) < val(size:int32)`
  and sle = `val(size:int32) <= val(allocated:int32)` in
  let pre = mk_pair(`data:int64`,nv) in
  SUBGOAL_THEN `val(word(val(word_sub (size:int32) (word_zx (x1:int64)))):
                     int64) = val size - val(word_zx x1:int32)`
  ASSUME_TAC THENL
   [REWRITE_TAC[S2N_STUFFER_RESIZE_VAL_WORD_VAL32; VAL_WORD_SUB_CASES] THEN
    MP_TAC(ASSUME nlt) THEN SIMP_TAC[LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_icomb "contained"
                 [rg; `(data:int64,val(allocated:int32))`])
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add a b) a:int64 = b`] THEN
    REWRITE_TAC[S2N_STUFFER_RESIZE_VAL_WORD_VAL32] THEN
    MP_TAC(ASSUME nlt) THEN MP_TAC(ASSUME sle) THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_STUFFER_RESIZE_PART_TAC d len THEN
  SUBGOAL_THEN (list_mk_icomb "contained"
                 [pre; `(data:int64,val(allocated:int32))`])
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES] THEN
    MP_TAC(ASSUME nlt) THEN MP_TAC(ASSUME sle) THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_STUFFER_RESIZE_PART_TAC `data:int64` nv THEN
  SUBGOAL_THEN (list_mk_icomb "nonoverlapping" [pre; rg]) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_STUFFER_RESIZE_NONOVERLAPPING_NEXT THEN
    MP_TAC(ISPEC `size:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    MP_TAC(ASSUME nlt) THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  MP_TAC(SPECL [`data:int64`; `val(size:int32)`; nv; `s0:armstate`; `v:num`]
               S2N_STUFFER_RESIZE_BYTES_PREFIX) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(ASSUME nlt) THEN ARITH_TAC; DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* The theorem                                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_STUFFER_RESIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_STUFFER_RESIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let prep = S2N_STUFFER_RESIZE_PREP_TAC and init = S2N_STUFFER_RESIZE_INIT_TAC
  and drive = S2N_STUFFER_RESIZE_DRIVE_TAC
  and final =
    W(fun (asl,w) -> S2N_STUFFER_RESIZE_FINAL_STATE_TAC (rand w)) THEN
    ASM_REWRITE_TAC[] in
  (* The invariant of the blob for a data pointer that is not NULL       *)
  let block_inv =
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `~(data:int64 = word 0)`)) THEN
    REWRITE_TAC[ASSUME `~(data:int64 = word 0)`] THEN STRIP_TAC THEN
    ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0]
     (ASSUME `~(data:int64 = word 0)`)) in
  S2N_STUFFER_RESIZE_INTRO_TAC THEN
  (* A NULL stuffer: the error report *)
  ASM_CASES_TAC `stuffer:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    prep THEN init THEN drive THEN final;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(stuffer:int64 = word 0)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(stuffer:int64 = word 0)`)) THEN
  REWRITE_TAC[ASSUME `~(stuffer:int64 = word 0)`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0]
   (ASSUME `~(stuffer:int64 = word 0)`)) THEN
  (* A tainted or static stuffer: the error reports *)
  ASM_CASES_TAC `bit 2 (fl:byte)` THENL
   [REWRITE_TAC[ASSUME `bit 2 (fl:byte)`] THEN
    prep THEN init THEN drive THEN final;
    ALL_TAC] THEN
  ASM_CASES_TAC `bit 1 (fl:byte)` THENL
   [ALL_TAC;
    REWRITE_TAC[ASSUME `~bit 2 (fl:byte)`; ASSUME `~bit 1 (fl:byte)`] THEN
    prep THEN init THEN drive THEN final] THEN
  REWRITE_TAC[ASSUME `~bit 2 (fl:byte)`; ASSUME `bit 1 (fl:byte)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) &&
    lhand(concl th) = `~(stuffer:int64 = word 0) /\ ~bit 2 (fl:byte) /\
                       bit 1 fl`)) THEN
  REWRITE_TAC[ASSUME `~(stuffer:int64 = word 0)`; ASSUME `~bit 2 (fl:byte)`;
              ASSUME `bit 1 (fl:byte)`] THEN
  STRIP_TAC THEN
  (* n equal to the size: nothing to do *)
  ASM_CASES_TAC `n:int32 = size` THENL
   [REWRITE_TAC[EQT_INTRO(ASSUME `n:int32 = size`)] THEN
    prep THEN init THEN drive THEN final;
    ALL_TAC] THEN
  ASSUME_TAC(GSYM(ASSUME `~(n:int32 = size)`)) THEN
  (* n zero: the wipe and the release of the block *)
  ASM_CASES_TAC `n:int32 = word 0` THENL
   [REWRITE_TAC[ASSUME `~(n:int32 = size)`;
                EQT_INTRO(ASSUME `n:int32 = word 0`)] THEN
    SUBGOAL_THEN `~(size:int32 = word 0)` ASSUME_TAC THENL
     [UNDISCH_TAC `~(n:int32 = size)` THEN
      UNDISCH_TAC `n:int32 = word 0` THEN MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(data:int64 = word 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(size:int32 = word 0)` THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `data:int64 = word 0`)) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    block_inv THEN
    ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0]
     (ASSUME `~(size:int32 = word 0)`)) THEN
    prep THEN init THEN S2N_STUFFER_RESIZE_BLOCK_TAC THEN
    SUBGOAL_THEN
     `contained (data:int64,val(hwm:int32)) (data,val(allocated:int32))`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
      REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES] THEN
      MAP_EVERY UNDISCH_TAC [`val(hwm:int32) <= val(size:int32)`;
                             `val(size:int32) <= val(allocated:int32)`] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    S2N_STUFFER_RESIZE_PART_TAC `data:int64` `val(hwm:int32)` THEN
    MP_TAC(SPECL (S2N_STUFFER_RESIZE_MODEL_ARGS `h:H` `s0:armstate` @
                  [`data:int64`]) S2N_STUFFER_RESIZE_LIVE_FREE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
    drive THEN final THEN ASM_SIMP_TAC[S2N_STUFFER_RESIZE_AND_FB];
    ALL_TAC] THEN
  (* A shrink: memset and the cursors *)
  ASM_CASES_TAC `val(n:int32) < val(size:int32)` THENL
   [REWRITE_TAC[ASSUME `~(n:int32 = size)`; ASSUME `~(n:int32 = word 0)`;
                EQT_INTRO(ASSUME `val(n:int32) < val(size:int32)`)] THEN
    SUBGOAL_THEN `~(size:int32 = word 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `val(n:int32) < val(size:int32)` THEN
      ASM_REWRITE_TAC[VAL_WORD_0; LT];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(data:int64 = word 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(size:int32 = word 0)` THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `data:int64 = word 0`)) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    block_inv THEN
    ASSUME_TAC(REWRITE_RULE[GSYM VAL_EQ_0]
     (ASSUME `~(size:int32 = word 0)`)) THEN
    prep THEN init THEN S2N_STUFFER_RESIZE_BLOCK_TAC THEN
    S2N_STUFFER_RESIZE_SHRINK_FACTS_TAC THEN
    drive THEN final THEN
    REWRITE_TAC[WORD_ZX_ZX_32_64; S2N_STUFFER_RESIZE_MIN] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* A growth by s2n_realloc: in place *)
  REWRITE_TAC[ASSUME `~(n:int32 = size)`; ASSUME `~(n:int32 = word 0)`;
              ASSUME `~(val(n:int32) < val(size:int32))`] THEN
  ASM_CASES_TAC `val(n:int32) <= val(allocated:int32)` THENL
   [REWRITE_TAC[EQT_INTRO(ASSUME `val(n:int32) <= val(allocated:int32)`)]
    THEN
    SUBGOAL_THEN `~(data:int64 = word 0)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `data:int64 = word 0`)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      UNDISCH_TAC `val(n:int32) <= val(allocated:int32)` THEN
      UNDISCH_TAC `~(n:int32 = word 0)` THEN
      ASM_REWRITE_TAC[VAL_WORD_0; LE; VAL_EQ_0];
      ALL_TAC] THEN
    block_inv THEN prep THEN init THEN S2N_STUFFER_RESIZE_BLOCK_TAC THEN
    SUBGOAL_THEN `v MOD 2 EXP (8 * val(word_zx (x1:int64):int32)) = v`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_STUFFER_RESIZE_BYTES_MOD_LE THEN
      MAP_EVERY EXISTS_TAC [`data:int64`; `val(size:int32)`; `s0:armstate`]
      THEN ASM_REWRITE_TAC[GSYM NOT_LT];
      ALL_TAC] THEN
    drive THEN final;
    ALL_TAC] THEN
  (* A growth by the callback, failing or not, for an empty blob or a     *)
  (* blob with a block                                                    *)
  REWRITE_TAC[ASSUME `~(val(n:int32) <= val(allocated:int32))`] THEN
  ASM_CASES_TAC `data:int64 = word 0` THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `data:int64 = word 0`)) THEN
    REWRITE_TAC[ASSUME `data:int64 = word 0`] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq(concl th) && is_var(lhs(concl th)) &&
      mem (fst(dest_var(lhs(concl th)))) ["data"; "size"; "allocated"])))
    THEN
    ASM_CASES_TAC `p:int64 = word 0` THEN
    prep THEN S2N_STUFFER_RESIZE_INIT_GEN_TAC `word 0:int64` THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) && rand(concl th) = `v:num`
      then ASSUME_TAC(SYM(REWRITE_RULE[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL]
                            th))
      else NO_TAC) THEN
    S2N_STUFFER_RESIZE_DRIVE_GEN_TAC
     `word 0:int64` `word 0:int32` `word 0:int32` THEN
    final THEN REWRITE_TAC[VAL_WORD_0; READ_MEMORY_BYTES_TRIVIAL] THEN
    ASM_REWRITE_TAC[];
    block_inv THEN
    ASM_CASES_TAC `p:int64 = word 0` THEN
    prep THEN init THEN S2N_STUFFER_RESIZE_BLOCK_TAC THEN drive THEN final]);;
