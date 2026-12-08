(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_iow_writev_alloc_spec.ml: s2n_record_writev   *)
(* for a connection whose output stuffer out has no buffer yet and the null  *)
(* cipher. The proof has four groups of paths, for the writing side (client  *)
(* or server) and the content type (change_cipher_spec, which uses the       *)
(* initial parameters, or not), each with the paths of the checks that fail  *)
(* before out is looked at (a NULL configuration, a zero fragment length,    *)
(* an override of the send buffer size that leaves no room), the path of the *)
(* allocation that fails, and the path that allocates and goes on with the   *)
(* tail lemma of s2n_iow_writev_alloc_tail_proof.ml at the label 7c2f4,      *)
(* where the committed code goes on as for a buffer that was there. The      *)
(* checks, the calls of the callees and the tail are simulated with the      *)
(* tactics of the committed proof of s2n_record_writev (s2n_record_writev_   *)
(* proof.ml); the calls of s2n_record_max_write_size and of                  *)
(* s2n_stuffer_growable_alloc (with the allocator of utils/alloc_call.ml,    *)
(* whose snapshot of the state of the allocator follows the paths and is     *)
(* updated over the call and the tail: the tail writes in the new block      *)
(* only) are the new steps. The state of the allocator after the call is     *)
(* h1, with the new block (ob,n) first among its live blocks; n is           *)
(* s2n_iow_bufsize_gcc13_O2, the larger of the send buffer size override     *)
(* and the size of the largest record, as the code computes it.              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_writev_alloc_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_iow_writev_alloc_tail_proof.ml";;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_collect_client_hello_proof.ml (copies of its helpers, from      *)
(* FRAME_SPLIT_CONV to SUB_TAC, and of its lemmas about the model).          *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWA_FRAME_SPLIT_CONV =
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

let S2N_IOWA_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_IOWA_FRAME_SPLIT_CONV tm in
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

let S2N_IOWA_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_IOWA_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_IOWA_STACK_BOUND = prove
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
(* word_add (word_sub x (word y)) (word(c - k)) or word_sub x (word y): an   *)
(* offset from the base of the window of the allocator                       *)

let S2N_IOWA_STACK_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                     word_add (word_sub x (word y)) (word a)`,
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
(* the copy of the bytes of the stuffer into the blob after s2n_realloc      *)
(* writes a part of a live block. ASSIGNS_IN_BLOCK keeps the snapshot over a *)
(* write of a range contained in some live block of its state and disjoint   *)
(* from its blocks, and SNAPSHOT_FRAME_TAC, SNAPSHOT_UPDATE_TAC and          *)
(* FINAL_STATE_TAC are ALLOC_SNAPSHOT_FRAME_TAC, ALLOC_SNAPSHOT_UPDATE_TAC   *)
(* and ALLOC_FINAL_STATE_TAC with that case added; it needs the facts        *)
(* EX (contained (a,k)) (live h) and ALL (nonoverlapping (a,k)) blocks among *)
(* the assumptions, for the range (a,k) of the frame.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWA_ASSIGNS_IN_BLOCK = prove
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

let S2N_IOWA_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_IOWA_ASSIGNS_IN_BLOCK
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

let S2N_IOWA_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_IOWA_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_IOWA_FINAL_STATE_TAC sv =
  S2N_IOWA_IDEMPOT_TAC THEN
  S2N_IOWA_SNAPSHOT_UPDATE_TAC sv THEN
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

let S2N_IOWA_SNAPSHOT_TAC sv =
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

let S2N_IOWA_SIDE_TAC =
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
   FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
                         NO_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_IOWA_SUB_TAC (execth,subth) =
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
    let th0 = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
                (SPECL ilist subth) in
    S2N_IOWA_IDEMPOT_TAC THEN
    S2N_IOWA_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_IOWA_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_IOWA_SIDE_TAC; ALL_TAC]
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
    TRY(S2N_IOWA_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_IOWA_NONZERO_OFFSET = prove
 (`!(a:int64) k n. ~(a = word 0) /\ val a + n <= 2 EXP 64 /\ k < n
                   ==> ~(word_add a (word k) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `k MOD 2 EXP 64 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(val(a:int64) + k) MOD 2 EXP 64 = val a + k` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(a:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: a region inside a region that is apart from all of a list is      *)
(* apart from them, and the value of an address with an offset.              *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWA_NOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_IOWA_ALL_CONTAINED = prove
 (`!(x:int64#num) (y:int64#num) l.
     contained x y /\ ALL (nonoverlapping y) l ==> ALL (nonoverlapping x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `y:int64#num` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[S2N_IOWA_NOV_SYM] THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_IOWA_VAL_ADD = prove
 (`!(a:int64) n.
     val a + n < 2 EXP 64 ==> val(word_add a (word n)) = val a + n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 64 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* The fields of the crypto parameters (the sequence number at sa, the IV    *)

(* ------------------------------------------------------------------------- *)
(* Lemmas: a block in a region that does not contain 0 does not wrap         *)
(* around, the carry of the comparison of the override and the size, and     *)
(* the largest of the two.                                                   *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Lemmas about the new block and the size of the buffer.                    *)
(* ------------------------------------------------------------------------- *)

(* A block contained in a region that does not contain address 0 does not    *)
(* wrap around the end of the address space.                                 *)

let S2N_IOWA_BLOCK_NOWRAP = prove
 (`!(p:int64) n (q:int64) m.
     contained (p,n) (q,m) /\ nonoverlapping (q,m) (word 0,1)
     ==> val p + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONTAINED; NONOVERLAPPING] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `p:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `?i. i < n /\ word_add (p:int64) (word i) = word 0`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `val(p:int64) = 0` THENL
     [EXISTS_TAC `0` THEN REWRITE_TAC[WORD_ADD_0] THEN
      CONJ_TAC THENL
       [ASM_ARITH_TAC;
        ONCE_REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[]];
      EXISTS_TAC `2 EXP 64 - val(p:int64)` THEN CONJ_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64;
                  VAL_WORD_0] THEN
      SUBGOAL_THEN `(2 EXP 64 - val(p:int64)) MOD 2 EXP 64 =
                    2 EXP 64 - val p` SUBST1_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `val(p:int64) + (2 EXP 64 - val p) = 2 EXP 64`
      SUBST1_TAC THENL
       [ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    is_forall(concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `word_add (q:int64) (word j) = word 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `0`] o
    REWRITE_RULE[NOT_EXISTS_THM] o check (fun th -> is_neg(concl th))) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 1`; WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* The carry of the comparison of the override and the size of the largest   *)
(* record (the unsigned maximum that the code computes with a conditional    *)
(* select).                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWA_CF = prove
 (`!(a:int32) (c:int16).
     (&(val a) - &(val c):int = &(val(word_sub a (word_zx c:int32)))) <=>
     val c <= val a`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`a:int32`; `word_zx (c:int16):int32`] NOCARRY_WORD_SUB) THEN
  SIMP_TAC[VAL_WORD_ZX; DIMINDEX_16; DIMINDEX_32; ARITH]);;

let S2N_IOWA_N_LEMMA = prove
 (`!(ovr:int32) (mx:num) (e:num).
     mx + e < 65536
     ==> (if val(word_add (word_subword (word_zx (word mx:int16):int32) (0,16)
                           :int16) (word e:int16)) <= val ovr
          then ovr
          else word_zx (word_add (word_subword (word_zx (word mx:int16)
                        :int32) (0,16):int16) (word e:int16)):int32) =
         word(MAX (val ovr) (mx + e))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[S2N_RWV_SUBWORD_ZX16; GSYM WORD_ADD] THEN
  SUBGOAL_THEN `val(word(mx + e):int16) = mx + e` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_16] THEN MATCH_MP_TAC MOD_LT THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `MAX (val(ovr:int32)) (mx + e) = val ovr` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[WORD_VAL]];
    SUBGOAL_THEN `MAX (val(ovr:int32)) (mx + e) = mx + e` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[word_zx; VAL_WORD; DIMINDEX_16] THEN
    SUBGOAL_THEN `(mx + e) MOD 2 EXP 16 = mx + e` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; REFL_TAC]]);;

let S2N_IOWA_EX_NOWRAP = prove
 (`!(p:int64) n (l:(int64#num)list).
     EX (contained (p,n)) l /\ ALL (nonoverlapping (word 0,1)) l
     ==> val p + n <= 2 EXP 64`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[EX; ALL] THEN
  STRIP_TAC THENL
   [MP_TAC(SPECL [`p:int64`; `n:num`; `FST(h:int64#num)`; `SND(h:int64#num)`]
                 S2N_IOWA_BLOCK_NOWRAP) THEN
    REWRITE_TAC[PAIR] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) =
                               "nonoverlapping")) (concl th))) THEN
    ONCE_REWRITE_TAC[S2N_IOWA_NOV_SYM] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The start of the proof: the variables, the hypotheses, the preparation    *)
(* (register preservation, initial state, snapshot of the allocator).        *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The statement in pieces, the introduction of the variables of a path,     *)
(* and the preparation of the assumptions.                                   *)
(* ------------------------------------------------------------------------- *)

let s2n_iowk_all_vars,s2n_iowk_body =
  strip_forall S2N_IOW_WRITEV_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;

let s2n_iowk_first_vars =
  let rec take l = match l with
      v::t -> v::(if fst(dest_var v) = "returnaddress" then [] else take t)
    | [] -> failwith "s2n_iowk_first_vars" in
  take s2n_iowk_all_vars;;

let S2N_IOWA_K2_INTRO_TAC =
  MAP_EVERY X_GEN_TAC s2n_iowk_first_vars THEN
  WORD_FORALL_OFFSET_TAC 4096 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; PAIRWISE; C_ARGUMENTS] THEN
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

(* ------------------------------------------------------------------------- *)
(* The start of a path: the facts of the precondition, and the unfolding of  *)
(* the payload in the assumptions.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWA_PURE_TAC =
  S2N_RWV_FLG_TAC THEN
  S2N_RWV_FACTS_TAC THEN
  S2N_RWV_STACK_FACTS_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = `offs < LENGTH(x:byte list) ==> ~(idata:int64 = word 0)`
    then ASSUME_TAC(MATCH_MP (TAUT `(a ==> ~b) ==> ~(a /\ b)`) th)
    else NO_TAC);;

(* the unfolding of the payload in the assumptions, for the abbreviation mx  *)

let S2N_IOWA_UNFOLD_TAC =
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> match t with
         Const("s2n_record_writev_payload_gcc13_O2",_) -> true | _ -> false))
         (concl th)
    then REWRITE_RULE[s2n_record_writev_payload_gcc13_O2] th else th) THEN
  REWRITE_TAC[s2n_record_writev_payload_gcc13_O2];;

(* After ALLOC_STACK_TAC: the alignment of the stack pointer, its bound, the *)
(* facts of the path in plain form, then the nonoverlapping facts in the     *)
(* modulo form of the heap tactics, the preserved registers, the initial     *)
(* state with its snapshot.                                                  *)

let S2N_IOWA_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 4096):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 4096 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IOWA_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  S2N_IOWA_PURE_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
  ALLOC_PRESERVED_TAC "x23_init" `X23` THEN
  ALLOC_PRESERVED_TAC "x24_init" `X24` THEN
  ALLOC_PRESERVED_TAC "x25_init" `X25` THEN
  ALLOC_PRESERVED_TAC "x26_init" `X26` THEN
  ALLOC_PRESERVED_TAC "x27_init" `X27` THEN
  ALLOC_PRESERVED_TAC "x28_init" `X28` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x1:int64` `read X1` THEN
  GHOST_INTRO_TAC `x3:int64` `read X3` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  FIRST_ASSUM(fun th ->
    if concl th = `read W3 s0 = word 1`
    then ASSUME_TAC(REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                                 READ_ZEROTOP_32; ASSUME `read X3 s0 = x3`] th)
    else NO_TAC) THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       lhand(concl th) = `read (W1 :> bottom_16 :> bottom_8) s0`
    then ASSUME_TAC(MATCH_MP S2N_RWV_CT
           (REWRITE_RULE[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                         READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                         READ_SUBWORD; DIMINDEX_16; DIMINDEX_8;
                         ASSUME `read X1 s0 = x1`] th))
    else NO_TAC) THEN
  S2N_IOWA_SNAPSHOT_TAC `s0:armstate`;;

(* ------------------------------------------------------------------------- *)
(* The checks, and the paths that end in the errors before the buffer.       *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Path tactics: the preparation, the call of the drain check, the early     *)
(* ends.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWA_PRE_TAC =
  S2N_RWV_SUBST_TAC THEN S2N_IOWA_UNFOLD_TAC THEN
  ABBREV_TAC `nn = s2n_iow_bufsize_gcc13_O2 mfl ovr htype` THEN
  S2N_IOWA_PREP_TAC;;

let S2N_IOWA_DRAIN_CALL =
  LABEL_TAC "drain" S2N_RWV_DRAIN THEN
  W(fun (asl,w) ->
    let k = s2n_rwv_state_num w + 1 in
    S2N_CALL_TAC "drain" S2N_RWV_EX
     [`conn:int64`; `cfl:int32`; `word 0:int32`; `word 0:int32`; `pc:num`] k);;

let S2N_IOWA_EARLY_END_TAC =
  W(fun (asl,w) -> S2N_IOWA_FINAL_STATE_TAC (rand w)) THEN
  REWRITE_TAC[s2n_iow_early_gcc13_O2; COND_CLAUSES;
              s2n_record_writev_result_gcc13_O2;
              s2n_record_writev_failed_gcc13_O2;
              GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[];;

(* the path with the NULL configuration *)

let S2N_IOWA_PATH_CFG0_TAC =
  S2N_IOWA_PRE_TAC THEN
  s2n_rwv_dr [508452] THEN S2N_RWV_NORM_FLAG_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `cfg:int64 = word 0`)) THEN
  s2n_rwv_dr [508512] THEN S2N_IOWA_DRAIN_CALL THEN s2n_rwv_dren [] THEN
  S2N_IOWA_EARLY_END_TAC;;

(* ------------------------------------------------------------------------- *)
(* The calls of the block of the allocation.                                 *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The call of s2n_record_max_write_size, and the table of the calls of the  *)
(* paths.                                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWA_MWS_CALL k =
  S2N_RWV_W1_ARG_TAC 16 THEN
  W(fun g ->
    let l = mk_comb(`read (W1 :> bottom_16)`,rand(snd g)) in
    let u = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                lhand(concl th) = l) (fst g)))) in
    s2n_rwv_sim S2N_RECORD_MAX_WRITE_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
     (["conn",`conn:int64`; "mfl",u; "out",`read X2 s`;
       "htype",`htype:int32`; "version",`word 34:byte`] @ s2n_rwv_env) k);;

let s2n_iowa_calls () =
  s2n_rwv_calls() @
  [layout "s2n_record_max_write_size", S2N_IOWA_MWS_CALL];;

let s2n_iowa_dr stops =
  S2N_RWV_DRIVE_TAC (s2n_rwv_lemmas()) (s2n_iowa_calls()) stops;;

(* ------------------------------------------------------------------------- *)
(* The bounds of the expansion of a record, and the call of the allocation   *)
(* s2n_stuffer_growable_alloc (with the heap).                               *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWA_EXTRA_BOUND = prove
 (`!htype v. s2n_record_max_write_extra_gcc13_O2 htype v <= 1029`,
  REWRITE_TAC[s2n_record_max_write_extra_gcc13_O2] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC);;

let S2N_IOWA_EXTRA_LOWER = prove
 (`!htype v. 261 <= s2n_record_max_write_extra_gcc13_O2 htype v`,
  REWRITE_TAC[s2n_record_max_write_extra_gcc13_O2] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ARITH_TAC);;

(* before the call: the value of W1 (the size nn) and of val(word nn)        *)

let S2N_IOWA_W1_TAC =
  SUBGOAL_THEN `MAX (val (ovr:int32))
                 (mx + s2n_record_max_write_extra_gcc13_O2 htype (word 34)) =
                nn` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `s2n_iow_bufsize_gcc13_O2 mfl ovr htype = nn`
      then MP_TAC th else NO_TAC) THEN
    REWRITE_TAC[s2n_iow_bufsize_gcc13_O2; s2n_record_writev_payload_gcc13_O2]
    THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  S2N_RWV_NORM_REGS_TAC ["X1"] THEN
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (vsubst[s,`s:armstate`] `read W1 s = word nn:int32`)
    ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN
      CONV_TAC S2N_RWV_ZX_CONV THEN
      REWRITE_TAC[S2N_IOWA_CF] THEN
      MP_TAC(SPECL [`ovr:int32`; `mx:num`;
                    `s2n_record_max_write_extra_gcc13_O2 htype (word 34)`]
               S2N_IOWA_N_LEMMA) THEN
      ANTS_TAC THENL
       [MP_TAC(SPECL [`htype:int32`; `word 34:byte`] S2N_IOWA_EXTRA_BOUND) THEN
        UNDISCH_TAC `mx <= 16384` THEN ARITH_TAC;
        ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  SUBGOAL_THEN `nn < 2 EXP 32` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th = `s2n_iow_bufsize_gcc13_O2 mfl ovr htype = nn`
      then MP_TAC(SPECL [`mfl:int16`; `ovr:int32`; `htype:int32`]
                   S2N_IOW_BUFSIZE_BOUND) THEN ASM_REWRITE_TAC[]
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word nn:int32) = nn` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word nn:int32 = word 0)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`htype:int32`; `word 34:byte`] S2N_IOWA_EXTRA_LOWER) THEN
    UNDISCH_TAC `MAX (val (ovr:int32))
                  (mx + s2n_record_max_write_extra_gcc13_O2 htype (word 34)) =
                 nn` THEN ARITH_TAC;
    ALL_TAC];;

let S2N_IOWA_GA_CALL k =
  S2N_IOWA_SUB_TAC
   (S2N_RWV_EX, S2N_STUFFER_GROWABLE_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
   [`word_add conn (word 1752):int64`; `word nn:int32`; `h:H`;
    `cont:int64#num->num`; `ob:int64`; `h1:H`; `pc:num`; `read X30 s`;
    `read SP s`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] k;;

let s2n_iowa_calls2 () =
  s2n_iowa_calls() @
  [layout "s2n_stuffer_growable_alloc",
   (fun k -> S2N_IOWA_W1_TAC THEN S2N_IOWA_GA_CALL k)];;

let s2n_iowa_dr2 stops =
  S2N_RWV_DRIVE_TAC (s2n_rwv_lemmas()) (s2n_iowa_calls2()) stops;;

(* ------------------------------------------------------------------------- *)
(* The tail: the block that was allocated, the tail lemma, the ends.         *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The facts about the new block (ob,nn) and the use of a tail lemma.        *)
(* ------------------------------------------------------------------------- *)

(* nonoverlapping facts of the block with the regions of the lists of the    *)
(* statements of the tails, in both orders                                   *)

let S2N_IOWA_BLOCK_FACTS_TAC =
  let ys =
   [`(word pc:int64),libs2n_size`;
    `(word(pc + libs2n_data):int64),libs2n_data_size`;
    `(ea:int64),(el:num)`; `(ka:int64),(kl:num)`;
    `(conn:int64),s2n_connection_size`;
    `(p:int64),s2n_crypto_parameters_size`; `(cs:int64),s2n_cipher_suite_size`;
    `(ra:int64),s2n_record_algorithm_size`; `(c:int64),s2n_cipher_size`;
    `(iov:int64),16`; `(idata:int64),LENGTH(x:byte list)`;
    `(stackpointer:int64),4096`; `(tlsb:int64),libs2n_tls_size`;
    `(word 0:int64),1`] in
  W(fun (asl,w) ->
    let ex_th = snd(find (fun (_,th) ->
      concl th =
      `EX (contained (ob:int64,nn)) (regions:(int64#num)list)`) asl) in
    let facts = mapfilter (fun y ->
      let all_th = snd(find (fun (_,th) ->
        match concl th with
          Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),y')),
               Var("regions",_)) -> y' = y
        | _ -> false) asl) in
      MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ ex_th all_th)) ys in
    MAP_EVERY (fun th ->
      ASSUME_TAC (REWRITE_RULE[NONOVERLAPPING_CLAUSES] th) THEN
      ASSUME_TAC (REWRITE_RULE[NONOVERLAPPING_CLAUSES]
                   (ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th)))
      facts);;

(* the arguments of the statement of a tail, in the order of its variables,  *)
(* for the context of K2 after the substitution of the parameters p:         *)
(* ip, cp and spp as they are now, the writing side offsets sq, iv, key      *)

let s2n_iowa_tail_terms ipt cpt sppt sq iv key =
  let wa k = mk_comb(mk_comb(`word_add:int64->int64->int64`,`p:int64`),
                     mk_comb(`word:num->int64`,mk_small_numeral k)) in
  [`conn:int64`; `ct:byte`; `iov:int64`; `idata:int64`; `x:byte list`;
   `offs:num`; `len:num`; `cfl:int32`; `cfg:int64`; `ovr:int32`;
   `mfl:int16`; `htype:int32`; `mode:int32`; `spv:byte`; ipt; cpt; sppt;
   `p:int64`; `ob:int64`; `word nn:int32`; `word 0:int32`; `word 0:int32`;
   `word 0:int32`; `word 3:byte`; `cs:int64`; `ra:int64`; `c:int64`;
   `flg:int32`; wa sq; `seq:byte list`; wa iv; `ivb:byte list`; wa key;
   `actx:int64`; `word 0:int64`; `a:num`; `k:byte list`; `m:num`; `pc:num`;
   `returnaddress:int64`; `stackpointer:int64`; `tga:int64`; `mmf:int64`;
   `word 0:int64`; `ka:int64`; `kl:num`;
   `aeadv:num->int64->(num#byte list)option`;
   `blkv:num->int64->num option`; `cipv:num->int64->C option`; `ko:num->K`;
   `SEAL:num->byte list->byte list->byte list->byte list->byte list`;
   `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

(* the end of the path that allocates and fails *)

let S2N_IOWA_ALLOCFAIL_END_TAC =
  W(fun (asl,w) -> S2N_IOWA_FINAL_STATE_TAC (rand w)) THEN
  REWRITE_TAC[s2n_iow_early_gcc13_O2; COND_CLAUSES;
              s2n_record_writev_result_gcc13_O2;
              s2n_record_writev_failed_gcc13_O2;
              GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[];;

(* the end of the path that allocates and calls the tail: the result of the  *)
(* tail is the result predicate for the null cipher, with the condition      *)
(* c = null in place of true                                                 *)

let S2N_IOWA_SUCC_END_TAC2 =
  W(fun (asl,w) -> S2N_IOWA_FINAL_STATE_TAC (rand w)) THEN
  REWRITE_TAC[s2n_iow_early_gcc13_O2; COND_CLAUSES;
              GSYM READ_COMPONENT_COMPOSE] THEN
  ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let eqs = filter (fun th -> match concl th with
        Comb(Comb(Const("=",_),_),r) -> r = `mx:num` || r = `kk:num`
      | _ -> false) (map snd asl) in
    FIRST_ASSUM(fun th ->
      if can (find_term (fun x -> is_const x &&
            fst(dest_const x) = "s2n_record_writev_result_gcc13_O2"))
            (concl th) && not (is_forall(concl th))
      then ACCEPT_TAC(REWRITE_RULE (s2n_record_writev_payload_gcc13_O2 :: eqs)
                        th)
      else NO_TAC));;

let S2N_IOWA_BLOCK_NUM_TAC =
  SUBGOAL_THEN `val(ob:int64) + nn <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_IOWA_EX_NOWRAP THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `kk + 22 <= nn` ASSUME_TAC THENL
   [MP_TAC(SPECL [`htype:int32`; `word 34:byte`] S2N_IOWA_EXTRA_LOWER) THEN
    MAP_EVERY UNDISCH_TAC
     [`MAX (val (ovr:int32))
        (mx + s2n_record_max_write_extra_gcc13_O2 htype (word 34)) = nn`;
      `kk <= mx`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(ob:int64) + 5 < 2 EXP 64` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`val(ob:int64) + nn <= 2 EXP 64`;
                           `kk + 22 <= nn`] THEN ARITH_TAC;
    ALL_TAC];;

let S2N_IOWA_ACCEPT_NOV_TAC =
  FIRST_ASSUM ACCEPT_TAC ORELSE
  FIRST_ASSUM(fun th ->
    ACCEPT_TAC(ONCE_REWRITE_RULE[NONOVERLAPPING_MODULO_SYM] th));;

let S2N_IOWA_TAIL_HYPS_TAC =
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES; VAL_WORD_0;
              s2n_record_writev_own_gcc13_O2;
              s2n_record_writev_payload_gcc13_O2] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [S2N_IOWA_ACCEPT_NOV_TAC;
         REWRITE_TAC[s2n_record_writev_params_gcc13_O2] THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         NONOVERLAPPING_TAC;
         MAP_EVERY UNDISCH_TAC [`kk + 22 <= nn`;
                                `val(ob:int64) + 5 < 2 EXP 64`] THEN
         ARITH_TAC];;

let S2N_IOWA_TAIL_USE name th terms =
  let inst = SPECL terms th in
  let hyp = lhand(concl inst) in
  SUBGOAL_THEN hyp (fun h -> LABEL_TAC name (MP inst h)) THENL
   [S2N_IOWA_TAIL_HYPS_TAC; ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The paths of the four variants, and the theorem.                          *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The paths of the four variants (server or client, content type            *)
(* change_cipher_spec or not).                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_IOWA_VARIANT name tac =
  fun g ->
    Printf.printf "s2n_iow_writev_alloc: variant %s\n%!" name;
    let r = tac g in
    Printf.printf "s2n_iow_writev_alloc: variant %s done\n%!" name;
    r;;

(* the path with cfg not NULL, from the first instruction *)

let S2N_IOWA_MAIN_PATH_TAC tailname th terms =
  S2N_IOWA_PRE_TAC THEN
  s2n_rwv_dr [508452] THEN S2N_RWV_NORM_FLAG_TAC THEN
  s2n_rwv_dr [508512] THEN S2N_IOWA_DRAIN_CALL THEN
  s2n_rwv_dr [508548] THEN
  (* the fragment length is 0 *)
  (ASM_CASES_TAC `mfl:int16 = word 0` THENL
    [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
       concl th = `mfl:int16 = word 0`)) THEN
     s2n_rwv_dren [] THEN S2N_IOWA_EARLY_END_TAC;
     ALL_TAC]) THEN
  (* the send buffer size override is too small *)
  (ASM_CASES_TAC `~(ovr:int32 = word 0) /\
                  val ovr <= s2n_record_max_write_extra_gcc13_O2 htype
                               (word 34)` THENL
    [s2n_rwv_dren [] THEN S2N_IOWA_EARLY_END_TAC; ALL_TAC]) THEN
  s2n_rwv_dr [508560] THEN s2n_rwv_dr [S2N_RWV_OFF 0x14c] THEN
  S2N_RWV_KK_TAC THEN
  (* the block of the allocation *)
  s2n_iowa_dr [S2N_RWV_OFF 0x604] THEN
  ALLOC_RESULT_TAC
   `(alloc:H->num->int64#H) (h:H) (nn:num) = (ob:int64,h1:H)` THEN
  (ASM_CASES_TAC `ob:int64 = word 0` THENL
    [s2n_iowa_dr2 [] THEN S2N_IOWA_ALLOCFAIL_END_TAC;
     ALL_TAC]) THEN
  s2n_iowa_dr2 [S2N_RWV_OFF 0x194] THEN
  (* the tail lemma *)
  FIRST_X_ASSUM(fun th -> if is_imp(concl th) &&
      lhand(concl th) = `~(ob:int64 = word 0)`
    then STRIP_ASSUME_TAC(MP th (ASSUME `~(ob:int64 = word 0)`))
    else NO_TAC) THEN
  W(fun (asl,w) ->
    ABBREV_TAC (mk_eq(`gb:byte`, vsubst[rand w,`s:armstate`]
      `read (memory :> bytes8 (word_add conn (word 1768)))
            (s:armstate)`))) THEN
  S2N_IOWA_BLOCK_FACTS_TAC THEN S2N_IOWA_BLOCK_NUM_TAC THEN
  S2N_IOWA_TAIL_USE tailname th terms THEN
  S2N_RWV_TAIL_CALL tailname THEN
  RULE_ASSUM_TAC(fun th ->
    if can (find_term (fun t -> t = `word_add ob (word 0):int64`)) (concl th)
    then REWRITE_RULE[WORD_ADD_0; SUB_0] th else th) THEN
  SUBGOAL_THEN `EX (contained (ob:int64,nn)) (live (h1:H))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EX; CONTAINED_REFL]; ALL_TAC] THEN
  S2N_IOWA_SUCC_END_TAC2;;

let S2N_IOWA_PATHS name tailname th terms =
  S2N_IOWA_VARIANT name
   (ASM_CASES_TAC `cfg:int64 = word 0` THENL
     [S2N_IOWA_PATH_CFG0_TAC;
      S2N_RWV_CFG_FACTS_TAC THEN S2N_IOWA_MAIN_PATH_TAC tailname th terms]);;

let S2N_IOWA_MAIN_TAC =
  S2N_IOWA_K2_INTRO_TAC THEN
  ASM_CASES_TAC `ct:byte = word 20` THENL
   [ASM_CASES_TAC `mode:int32 = word 1` THENL
     [S2N_IOWA_PATHS "NCC" "tailNcc" S2N_IOWA_TAIL_NCC
       (s2n_iowa_tail_terms `p:int64` `cp:int64` `spp:int64` 936 904 8);
      S2N_IOWA_PATHS "NSC" "tailNsc" S2N_IOWA_TAIL_NSC
       (s2n_iowa_tail_terms `p:int64` `cp:int64` `spp:int64` 944 920 24)];
    ASM_CASES_TAC `mode:int32 = word 1` THENL
     [S2N_IOWA_PATHS "NC" "tailNc" S2N_IOWA_TAIL_NC
       (s2n_iowa_tail_terms `ip:int64` `p:int64` `spp:int64` 936 904 8);
      S2N_IOWA_PATHS "NS" "tailNs" S2N_IOWA_TAIL_NS
       (s2n_iowa_tail_terms `ip:int64` `cp:int64` `p:int64` 944 920 24)]];;

let S2N_IOW_WRITEV_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_IOW_WRITEV_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_IOWA_MAIN_TAC);;
