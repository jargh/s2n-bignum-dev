(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_psk_parameters_wipe_secrets_spec.ml. The      *)
(* blobs that the function releases with s2n_free lie in the memory of the   *)
(* PSK array, a live block of the allocator, which the theorems of s2n_free  *)
(* and s2n_free_without_wipe (for blobs apart from the owned regions) do not *)
(* cover: the code of those two functions is verified here again for a blob  *)
(* at an offset of a live block (S2N_PW_FWW and S2N_PW_FREE), relative to    *)
(* the theorems of s2n_blob_validate, s2n_blob_zero and                      *)
(* s2n_mem_free_no_mlock_impl, with the stores into that block handled by a  *)
(* snapshot of the other live blocks. The loop over the PSKs uses the rule   *)
(* of ENSURES_WHILE_UP_TAC with the invariant s2n_pw_inv: after i iterations *)
(* the allocator is in the state s2n_pw_hf and the blocks kept have the      *)
(* contents s2n_pw_cw.                                                       *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_parameters_wipe_secrets_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_PW_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_psk_parameters_wipe_secrets"; "s2n_free_without_wipe"; "s2n_free";
    "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_free_proof.ml (FRAME_SPLIT_CONV, FRAME_IDEMPOT_RULE,            *)
(* IDEMPOT_TAC, STACK_BOUND, STACK_NORM_CONV, SNAPSHOT_TAC, SIDE_TAC and     *)
(* SUB_TAC are copies of the helpers there, with the prefix of this file).   *)
(* ------------------------------------------------------------------------- *)

let S2N_PW_FRAME_SPLIT_CONV =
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

let S2N_PW_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_PW_FRAME_SPLIT_CONV tm in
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

let S2N_PW_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_PW_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_PW_STACK_BOUND = prove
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

let S2N_PW_STACK_NORM_CONV =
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

let S2N_PW_SNAPSHOT_TAC sv =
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

let S2N_PW_SIDE_TAC =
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
(* Frames with stores into a block of the owned regions: a store of a word   *)
(* is a store of its bytes (S2N_PW_ASSIGNS_MEMORY_BYTES), so that            *)
(* MAYCHANGE_REGIONS_SUBSUMED applies; S2N_PW_SUBSUMED_TAC and               *)
(* S2N_PW_REBASE_TAC are ALLOC_SUBSUMED_TAC and ALLOC_REBASE_TAC of          *)
(* utils/alloc_call.ml with that case.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_PW_ASSIGNS_COMPOSE_EQ = prove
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

let S2N_PW_ASSIGNS_MEMORY_BYTES = prove
 (`(!a:int64. ASSIGNS (memory :> bytes64 a) =
              ASSIGNS (memory :> bytes(a,8))) /\
   (!a:int64. ASSIGNS (memory :> bytes32 a) =
              ASSIGNS (memory :> bytes(a,4))) /\
   (!a:int64. ASSIGNS (memory :> bytes128 a) =
              ASSIGNS (memory :> bytes(a,16)))`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC S2N_PW_ASSIGNS_COMPOSE_EQ THEN
  REWRITE_TAC[ASSIGNS_BYTES64; ASSIGNS_BYTES32; ASSIGNS_BYTES128]);;

let S2N_PW_SUBSUMED_LEAF_TAC =
  ALLOC_SUBSUMED_LEAF_TAC ORELSE
  (GEN_REWRITE_TAC LAND_CONV [S2N_PW_ASSIGNS_MEMORY_BYTES] THEN
   ALLOC_SUBSUMED_LEAF_TAC);;

let S2N_PW_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_PW_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_PW_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_PW_SUBSUMED_TAC idem_th) in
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

(* ------------------------------------------------------------------------- *)
(* Snapshots across stores into a part of a live block. The snapshot         *)
(* alloc_snapshot hr h blocks cont s is kept by a write to a range (a,k)     *)
(* contained in a live block (p,n) of h that does not overlap the blocks of  *)
(* the snapshot (S2N_PW_SNAPSHOT_SUBBLOCK); S2N_PW_SNAPSHOT_FRAME_TAC is     *)
(* ALLOC_SNAPSHOT_FRAME_TAC of utils/alloc_call.ml with that case for the    *)
(* block in s2n_pw_subblock (with MEM (p,n) (live h) and ALL (nonoverlapping *)
(* (p,n)) blocks among the assumptions), and S2N_PW_SNAPSHOT_UPDATE_TAC,     *)
(* S2N_PW_FINAL_STATE_TAC and S2N_PW_SUB_TAC are ALLOC_SNAPSHOT_UPDATE_TAC,  *)
(* ALLOC_FINAL_STATE_TAC and SUB_TAC with it.                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PW_SNAPSHOT_SUBBLOCK = prove
 (`!regions align heap_repr live alloc free (h:H) blocks cont p n.
     allocator_model regions align heap_repr live alloc free /\
     ALL (\b. EX (contained b) regions) blocks /\
     MEM (p,n) (live h) /\ ALL (nonoverlapping (p,n)) blocks
     ==> !a k. contained (a,k) (p,n)
               ==> !s s'. alloc_snapshot heap_repr h blocks cont s /\
                          ASSIGNS (memory :> bytes(a,k)) s s'
                          ==> alloc_snapshot heap_repr h blocks cont s'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ASSIGNS_THM] THEN
  DISCH_THEN(CHOOSE_THEN (SUBST1_TAC o SYM)) THEN
  MATCH_MP_TAC ALLOC_SNAPSHOT_FRAME THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `s:armstate`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:int64` THEN STRIP_TAC THEN
  MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
  REWRITE_TAC[bytes8] THEN MATCH_MP_TAC ORTHOGONAL_MEMORY_BYTES THEN
  (SUBGOAL_THEN `nonoverlapping (x:int64,1) (p,n)` MP_TAC THENL
   [FIRST
     [FIRST_X_ASSUM(MP_TAC o SPEC `(p:int64,n:num)` o
        REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
          concl th = `ALL (nonoverlapping (x:int64,1))
                          ((live:H->(int64#num)list) h)`)) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
      EXISTS_TAC `blocks:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ALL (nonoverlapping (p:int64,n:num)) blocks` THEN
      MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
      MESON_TAC[NONOVERLAPPING_SYM]];
    DISCH_TAC THEN ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN
    MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(p:int64,n:num)` THEN ASM_REWRITE_TAC[]]));;

(* contained (word_add ad x,k) (ad,n) from val x + k <= n                    *)

let S2N_PW_CONTAINED_OFFSET = prove
 (`!(ad:int64) x k n. val x + k <= n ==> contained (word_add ad x,k) (ad,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  ASM_REWRITE_TAC[WORD_RULE `word_sub (word_add (ad:int64) x) ad = x`]);;

let S2N_PW_CONTAINED_TAC =
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  MATCH_MP_TAC S2N_PW_CONTAINED_OFFSET THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  W(fun (asl,w) ->
    let facts = filter (fun th -> let c = concl th in
                          (is_binary "<=" c || is_binary "<" c) &&
                          type_of(lhand c) = `:num` &&
                          not(can (find_term (fun t -> match t with
                                Const(n,_) -> mem n ["read"; "word"]
                              | _ -> false)) c)) (map snd asl) in
    MAP_EVERY MP_TAC facts THEN
    SIMP_TAC[MOD_LT; ARITH_RULE
     `a + 24 <= n /\ n < 2 EXP 32 ==> a < 2 EXP 64 /\ a + 16 < 2 EXP 64`] THEN
    ARITH_TAC);;

let s2n_pw_subblock = ref (None:term option);;

let S2N_PW_SNAPSHOT_FRAME_TAC =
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
    let sub_tac =
      match !s2n_pw_subblock with
        None -> NO_TAC
      | Some pn ->
         (fun (asl,w as g) ->
           let hh = rand(rator(rator(rator snap)))
           and bl = rand(rator(rator snap))
           and lv = rand(rator(rator(concl model_th))) in
           let memt = mk_comb(mk_comb(`MEM:int64#num->(int64#num)list->bool`,
                                      pn),mk_comb(lv,hh))
           and dist = mk_comb(mk_comb(`ALL:(int64#num->bool)->
                                           (int64#num)list->bool`,
                                      mk_comb(`nonoverlapping:int64#num->
                                                int64#num->bool`,pn)),bl) in
           let mth = snd(find (fun (_,th) -> aconv (concl th) memt) asl)
           and dth = snd(find (fun (_,th) -> aconv (concl th) dist) asl) in
           let subth = MATCH_MP
             (ISPECL [regions] S2N_PW_SNAPSHOT_SUBBLOCK)
             (CONJ model_th (CONJ blocks_th (CONJ mth dth))) in
           (MATCH_MP_TAC subth THEN S2N_PW_CONTAINED_TAC) g) in
    let mem_side_tac =
      (DISJ2_TAC THEN ASM_REWRITE_TAC[MEM] THEN NO_TAC) ORELSE
      (DISJ1_TAC THEN ALL_NONOVERLAPPING_TAC) in
    let mem_leaf_tac =
      (MATCH_MP_TAC mem_th THEN mem_side_tac) ORELSE sub_tac in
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
      | _ -> failwith "S2N_PW_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_PW_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_PW_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_PW_FINAL_STATE_TAC sv =
  S2N_PW_IDEMPOT_TAC THEN
  S2N_PW_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_PW_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;
(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_PW_SUB_HOOK_TAC (pre:tactic) (execth,subth) =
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
    S2N_PW_IDEMPOT_TAC THEN
    S2N_PW_SNAPSHOT_UPDATE_TAC sv THEN pre THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_PW_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_PW_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_PW_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_PW_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_PW_SUB_TAC = S2N_PW_SUB_HOOK_TAC ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The live blocks after free h p and that they are in the owned regions (as *)
(* in s2n_free_without_wipe_proof.ml).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_PW_LIVE_FREE = prove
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

(* ------------------------------------------------------------------------- *)
(* The bytes of a live block (ad,an) around the 24 bytes of a blob at offset *)
(* off: split into the three parts, combined again with the blob 0, and the  *)
(* result as s2n_bytes_clear.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_PW_SPLIT = prove
 (`!(ad:int64) an off c s.
     read (memory :> bytes(ad,an)) s = c /\ off + 24 <= an
     ==> read (memory :> bytes(ad,off)) s = c MOD 2 EXP (8 * off) /\
         read (memory :> bytes(word_add ad (word off),24)) s =
         c DIV 2 EXP (8 * off) MOD 2 EXP (8 * 24) /\
         read (memory :> bytes(word_add ad (word(off + 24)),an - (off + 24)))
              s = c DIV 2 EXP (8 * (off + 24))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
    ASSUME_TAC) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD; READ_BYTES_DIV] THEN
  SUBGOAL_THEN `MIN an off = off /\ MIN (an - off) 24 = 24`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[MIN] THEN CONJ_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let S2N_PW_COMBINE = prove
 (`!(ad:int64) an off x1 x3 s.
     off + 24 <= an /\
     read (memory :> bytes(ad,off)) s = x1 /\
     read (memory :> bytes(word_add ad (word off),24)) s = 0 /\
     read (memory :> bytes(word_add ad (word(off + 24)),an - (off + 24))) s =
     x3
     ==> read (memory :> bytes(ad,an)) s = x1 + 2 EXP (8 * (off + 24)) * x3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `an = off + 24 + (an - (off + 24))` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD_CLAUSES; LEFT_ADD_DISTRIB; EXP_ADD; MULT_ASSOC;
              MULT_CLAUSES]);;

let S2N_PW_CLEAR = prove
 (`!c off. s2n_bytes_clear c off 24 =
           c MOD 2 EXP (8 * off) +
           2 EXP (8 * (off + 24)) * c DIV 2 EXP (8 * (off + 24))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_bytes_clear] THEN
  ABBREV_TAC `p = 2 EXP (8 * off)` THEN
  SUBGOAL_THEN `2 EXP (8 * (off + 24)) = p * 2 EXP (8 * 24)` SUBST1_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD]; ALL_TAC] THEN
  ABBREV_TAC `q = 2 EXP (8 * 24)` THEN
  SUBGOAL_THEN `~(p = 0) /\ ~(q = 0)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN EXPAND_TAC "q" THEN
    REWRITE_TAC[EXP_EQ_0; ARITH_EQ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM DIV_DIV] THEN
  MP_TAC(SPECL [`c:num`; `p:num`] DIVISION) THEN
  MP_TAC(SPECL [`c DIV p`; `q:num`] DIVISION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `x = c DIV p` THEN ABBREV_TAC `y = x DIV q` THEN
  ABBREV_TAC `r1 = c MOD p` THEN ABBREV_TAC `r2 = x MOD q` THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `c:num`
                          then SUBST1_TAC th else NO_TAC) THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `x:num`
                          then SUBST1_TAC th else NO_TAC) THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB; MULT_AC] THEN
  ARITH_TAC);;

let S2N_PW_CLEAR_IDEMPOT = prove
 (`!c off. s2n_bytes_clear (s2n_bytes_clear c off 24) off 24 =
           s2n_bytes_clear c off 24`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_PW_CLEAR] THEN
  ABBREV_TAC `p = 2 EXP (8 * off)` THEN
  SUBGOAL_THEN `2 EXP (8 * (off + 24)) = p * 2 EXP 192` SUBST1_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN
    CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(p = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `~(p * 2 EXP 192 = 0) /\ c MOD p < p * 2 EXP 192 /\
    ((p * 2 EXP 192) * c DIV (p * 2 EXP 192)) MOD p = 0`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MULT_EQ_0; EXP_EQ_0; ARITH_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `p:num` THEN
      ASM_SIMP_TAC[MOD_LT_EQ] THEN
      GEN_REWRITE_TAC LAND_CONV [ARITH_RULE `p = p * 1`] THEN
      REWRITE_TAC[LE_MULT_LCANCEL] THEN ARITH_TAC;
      REWRITE_TAC[GSYM MULT_ASSOC] THEN ASM_SIMP_TAC[MOD_MULT]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIV_MULT_ADD; DIV_LT; ADD_CLAUSES] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`c MOD p`; `(p * 2 EXP 192) * c DIV (p * 2 EXP 192)`;
                `p:num`] (GSYM MOD_ADD_MOD)) THEN
  ASM_SIMP_TAC[MOD_MOD_REFL; ADD_CLAUSES]);;

let S2N_PW_BLOCK_END = prove
 (`!(ad:int64) an off c s.
     off + 24 <= an /\
     read (memory :> bytes(ad,off)) s = c MOD 2 EXP (8 * off) /\
     read (memory :> bytes64(word_add ad (word off))) s = word 0 /\
     read (memory :> bytes64(word_add ad (word(off + 8)))) s = word 0 /\
     read (memory :> bytes64(word_add ad (word(off + 16)))) s = word 0 /\
     read (memory :> bytes(word_add ad (word(off + 24)),an - (off + 24))) s =
     c DIV 2 EXP (8 * (off + 24))
     ==> read (memory :> bytes(ad,an)) s = s2n_bytes_clear c off 24`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_PW_CLEAR] THEN
  MATCH_MP_TAC S2N_PW_COMBINE THEN ASM_REWRITE_TAC[S2N_READ_BYTES24] THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD; VAL_WORD_0] THEN
  ARITH_TAC);;

let S2N_PW_BLOB_FIELDS = prove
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

let S2N_PW_NZ = prove
 (`!p:int64 n k. nonoverlapping (p,n) (word 0,1) /\ k < n
                 ==> ~(word_add p (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_PW_ASSIGNS_BYTES_0 = prove
 (`!a:int64. ASSIGNS (memory :> bytes(a,0)) = (=)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ASSIGNS; assign] THEN
  MAP_EVERY X_GEN_TAC [`s:armstate`; `s':armstate`] THEN
  REWRITE_TAC[WRITE_COMPONENT_COMPOSE; WRITE_BYTES; LT; ETA_AX] THEN
  MP_TAC(CONJUNCT1(CONJUNCT2(REWRITE_RULE[EXTENSIONALLY_VALID_COMPONENT]
   (EXTENSIONALLY_VALID_COMPONENT_CONV
     `extensionally_valid_component
       (memory:(armstate,int64->byte)component)`)))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let S2N_PW_MAYCHANGE_BYTES_0 = prove
 (`!(a:int64) l. MAYCHANGE (CONS (memory :> bytes(a,0)) l) = MAYCHANGE l`,
  REWRITE_TAC[MAYCHANGE; S2N_PW_ASSIGNS_BYTES_0; SEQ_ID]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas about the live blocks: a block apart from the others, contents     *)
(* over a filtered list, and the blob's block apart from the list.           *)
(* ------------------------------------------------------------------------- *)

let S2N_PW_PAIRWISE_MEM = prove
 (`!R (l:A list) x y.
     PAIRWISE R l /\ MEM x l /\ MEM y l /\ ~(x = y) ==> R x y \/ R y x`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; MEM] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_PW_LIVE_APART = prove
 (`!regions align heap_repr live alloc free (h:H) s p n l.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h) /\ (!x. MEM x l ==> MEM x (live h))
     ==> ALL (nonoverlapping (p,n)) (FILTER (\x. ~(x = (p,n))) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[allocator_model] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) STRIP_ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPECL [`h:H`; `s:armstate`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN X_GEN_TAC `x:int64#num` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `MEM (x:int64#num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`nonoverlapping:int64#num->int64#num->bool`;
                 `(live:H->(int64#num)list) h`;
                 `(p:int64,n:num)`; `x:int64#num`] S2N_PW_PAIRWISE_MEM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg(concl th))) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN
  DISCH_THEN DISJ_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]);;

let S2N_PW_CONT_EXTEND = prove
 (`!s mb (cont:int64#num->num) bl l.
     (\x. read (memory :> bytes x) s) = mb /\
     ALL (\b. read (memory :> bytes b) s = cont b) bl
     ==> ALL (\b. read (memory :> bytes b) s =
                  (if MEM b bl then cont b else mb b)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[] THEN FIRST_X_ASSUM(fun th ->
    if is_eq(concl th) && is_abs(lhand(concl th))
    then REWRITE_TAC[GSYM th] else NO_TAC));;

let S2N_PW_ALL_INSERT = prove
 (`!s (f:int64#num->num) p y l.
     ALL (\x. read (memory :> bytes x) s = f x) (FILTER (\x. ~(x = p)) l) /\
     read (memory :> bytes p) s = y
     ==> ALL (\x. read (memory :> bytes x) s = (if x = p then y else f x)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
  STRIP_TAC THEN X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let S2N_PW_ALL_FINAL = prove
 (`!s (cc:int64#num->num) (ccx:int64#num->num) p (f:int64#num->num) l bl.
     (!x. MEM x bl ==> MEM x l) /\
     (!x. MEM x bl /\ ~(x = p) ==> ccx x = cc x) /\
     ALL (\x. read (memory :> bytes x) s = ccx x) (FILTER (\x. ~(x = p)) l) /\
     read (memory :> bytes p) s = f p
     ==> ALL (\x. read (memory :> bytes x) s = (if x = p then f x else cc x))
             bl`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN
  STRIP_TAC THEN X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let S2N_PW_ALL_FILTER_SUB = prove
 (`!(P:A->bool) Q l l'.
     ALL P l /\ (!x. MEM x l' ==> MEM x l) ==> ALL P (FILTER Q l')`,
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* S2N_PW_FWW: s2n_free_without_wipe for a blob that s2n_blob_freeable       *)
(* covers, at the offset off of a live block (ad,an) of the list bl: the     *)
(* blob's block is freed (if it has one), and the blob's 24 bytes in the     *)
(* block become 0; the other blocks of bl keep their contents cc.            *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* The contents of the blocks after a blob at offset off of the block p is   *)
(* zeroed (s2n_pw_clr), and the state of the allocator after the release of  *)
(* the blob v (s2n_pw_fr: unchanged for an empty blob).                      *)
(* ------------------------------------------------------------------------- *)

let s2n_pw_clr = new_definition
 `s2n_pw_clr (cc:int64#num->num) p off blk =
    if blk = p then s2n_bytes_clear (cc blk) off 24 else cc blk`;;

let s2n_pw_fr = new_definition
 `s2n_pw_fr (free:H->int64->H) h v =
    if s2n_blobv_data v = word 0 then h else free h (s2n_blobv_data v)`;;

let S2N_PW_FWW_STMT =
 `!b v ad an off bl h (cc:int64#num->num) pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk tga
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     b = word_add ad (word off) /\ off + 24 <= an /\ an < 2 EXP 32 /\
     s2n_blob_freeable (live h) v /\ MEM (ad,an) bl /\
     (!x. MEM x bl ==> MEM x (live h) /\ ~(FST x = s2n_blobv_data v)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 48)),sk + 48]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 48)),sk + 48))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free_without_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\
               read (memory :> bytes(b,24)) s = v /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cc blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               heap_repr (s2n_pw_fr free h v) s /\
               live (s2n_pw_fr free h v) =
               FILTER (\(q,n). ~(q = s2n_blobv_data v)) (live h) /\
               ALL (\blk. read (memory :> bytes blk) s =
                          s2n_pw_clr cc (ad,an) off blk) bl)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 48)),
                                      sk + 48)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* A part of a block in the owned regions is in them                         *)

let S2N_PW_SUBRANGE_REGIONS = prove
 (`!(ad:int64) an off k regions.
     EX (contained (ad,an)) regions /\ off + k <= an /\ an < 2 EXP 32
     ==> EX (contained (word_add ad (word off),k)) regions`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `EX (contained (ad:int64,an:num)) regions` THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EX_IMP) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`r:int64`; `rn:num`] THEN DISCH_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTAINED_TRANS THEN EXISTS_TAC `ad:int64` THEN
  EXISTS_TAC `an:num` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_PW_CONTAINED_OFFSET THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `off < 2 EXP 64` (fun th -> SIMP_TAC[th; MOD_LT]) THEN
  ASM_ARITH_TAC);;

let S2N_PW_STORE_REGIONS_TAC =
  MAP_EVERY (fun k ->
    let offk = if k = 0 then `off:num` else
               mk_binop `(+):num->num->num` `off:num` (mk_small_numeral k) in
    MP_TAC(SPECL [`ad:int64`; `an:num`; offk; `8`;
                  `regions:(int64#num)list`] S2N_PW_SUBRANGE_REGIONS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `off + 24 <= an` THEN ARITH_TAC;
      DISCH_TAC]) [0; 8; 16];;

(* The setup of S2N_PW_FWW after the case splits: the stack, the preserved   *)
(* registers, the initial state, extra facts (pre), the fields of the blob,  *)
(* the block (ad,an) of the blob in three parts, and the snapshot of the     *)
(* other live blocks of the state hh' after the call (with the contents of   *)
(* bl from cc and the others from the ghost mb)                              *)

let S2N_PW_FWW_SETUP_TAC (pre:tactic) hh' =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 48):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 48 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PW_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `MEM (ad:int64,an:num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN pre THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) o
    MATCH_MP S2N_PW_BLOB_FIELDS o
    check (fun th -> is_eq(concl th) &&
                     lhand(concl th) =
                     `read (memory :> bytes(word_add ad (word off),24)) s0`))
  THEN
  (* The block of the blob, in three parts *)
  SUBGOAL_THEN `read (memory :> bytes(ad,an)) s0 = cc(ad:int64,an:num)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),_),Var("bl",_)) -> true | _ -> false)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC
     `(ad:int64,an:num)`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = `read (memory :> bytes(ad,an)) s0`
    then STRIP_ASSUME_TAC(MATCH_MP S2N_PW_SPLIT
           (CONJ th (ASSUME `off + 24 <= an`)))
    else NO_TAC) THEN
  (* The block in the owned regions, apart from the rest *)
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `EX (contained (ad:int64,an:num)) regions` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(ad:int64,an:num)` o
      REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
        match concl th with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("EX",_),_),_))),
               Comb(Var("live",_),Var("h",_))) -> true
        | _ -> false)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (ad:int64,an:num)) regions` THEN
  FIRST_ASSUM(fun th ->
    if concl th = `nonoverlapping_modulo (2 EXP 64) (val(ad:int64),an) (0,1)`
    then ASSUME_TAC(MATCH_MP
           (REWRITE_RULE[NONOVERLAPPING_CLAUSES] S2N_PW_NZ)
           (CONJ th (MATCH_MP (ARITH_RULE `off + 24 <= an ==> off < an`)
                              (ASSUME `off + 24 <= an`))))
    else NO_TAC) THEN
  (* The snapshot of the other live blocks of hh' *)
  ABBREV_TAC `ccx = \x:int64#num. if MEM x bl then (cc:int64#num->num) x
                                  else (mb:int64#num->num) x` THEN
  W(fun (asl,w) ->
    let lst = vsubst [hh',`hh:H`]
      `FILTER (\x. ~(x = (ad:int64,an:num)))
              ((live:H->(int64#num)list) hh)` in
    let liv = vsubst [hh',`hh:H`] `(live:H->(int64#num)list) hh` in
    SUBGOAL_THEN (mk_forall(`x:int64#num`,
        mk_imp(mk_comb(`MEM:int64#num->(int64#num)list->bool`,`x:int64#num`)
                |> fun t -> mk_comb(t,liv),
               `MEM (x:int64#num) ((live:H->(int64#num)list) h)`)))
    ASSUME_TAC THENL
     [FIRST [FIRST_ASSUM ACCEPT_TAC;
             ASM_REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[]]; ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_comb(`ALL (\b. EX (contained b) (regions:(int64#num)list))`,lst))
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PW_ALL_FILTER_SUB THEN
      EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_comb(`ALL (nonoverlapping (ad:int64,an:num))`,lst))
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_PW_LIVE_APART THEN
      MAP_EVERY EXISTS_TAC
       [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
        `s0:armstate`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     (mk_comb(`ALL (\x. read (memory :> bytes x) s0 =
                        (ccx:int64#num->num) x)`,lst))
    ASSUME_TAC THENL
     [EXPAND_TAC "ccx" THEN BETA_TAC THEN MATCH_MP_TAC S2N_PW_CONT_EXTEND THEN
      ASM_REWRITE_TAC[];
      ALL_TAC]) THEN
  S2N_PW_SNAPSHOT_TAC `s0:armstate`;;

(* !x. MEM x bl ==> MEM x l, for l the live blocks of h or of free h d       *)

let S2N_PW_SUBLIST_TAC =
  TRY(FIRST_ASSUM(fun th ->
        if is_eq(concl th) && is_comb(rhs(concl th)) &&
           rator(rhs(concl th)) = `live:H->(int64#num)list`
        then REWRITE_TAC[SYM th] else NO_TAC)) THEN
  REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  MAP_EVERY X_GEN_TAC [`p1:int64`; `p2:num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) &&
       can (find_term ((=) `bl:(int64#num)list`)) (concl th)
    then MP_TAC(SPEC `(p1:int64,p2:num)` th) else NO_TAC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FST] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];;

(* Path 3 of S2N_PW_FWW: the call of the free callback                       *)

let S2N_PW_ALL_FILTER = prove
 (`!(P:A->bool) Q l. ALL P l ==> ALL P (FILTER Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; FILTER] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[ALL]);;

let S2N_PW_ALL_INSERT_ABBREV = prove
 (`!s (f:int64#num->num) p y l g.
     (\x. if x = p then y else f x) = g /\
     ALL (\x. read (memory :> bytes x) s = f x) (FILTER (\x. ~(x = p)) l) /\
     read (memory :> bytes p) s = y
     ==> ALL (\x. read (memory :> bytes x) s = g x) l`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  BETA_TAC THEN MATCH_MP_TAC S2N_PW_ALL_INSERT THEN ASM_REWRITE_TAC[]);;

(* After the initial state: the live blocks after the free, the block of the *)
(* blob among them, and the block of the data                                *)

let S2N_PW_FWW_PRE3_TAC =
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`; `s2n_blobv_data v`]
               S2N_PW_LIVE_FREE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `val(s2n_blobv_alloc v)` THEN ASM_REWRITE_TAC[];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)] THEN
  SUBGOAL_THEN
   `!x. MEM x ((live:H->(int64#num)list) (free (h:H) (s2n_blobv_data v)))
        ==> MEM x (live h)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ad:int64 = s2n_blobv_data v)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(ad:int64,an:num)` o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `bl:(int64#num)list`)) (concl th))) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      DISCH_THEN(ACCEPT_TAC o REWRITE_RULE[FST] o CONJUNCT2)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `MEM (ad:int64,an:num)
        ((live:H->(int64#num)list) (free (h:H) (s2n_blobv_data v)))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhs(concl th) =
         `(live:H->(int64#num)list) (free (h:H) (s2n_blobv_data v))`
      then REWRITE_TAC[th] else NO_TAC) THEN
    REWRITE_TAC[MEM_FILTER] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. MEM (s2n_blobv_data v,n) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [EXISTS_TAC `val(s2n_blobv_alloc v)` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) &&
    lhs(concl th) =
    `(live:H->(int64#num)list) (free (h:H) (s2n_blobv_data v))`));;

(* Before the call (at the state of its entry): the block of the blob from   *)
(* its parts, and the contents cc2 of the live blocks after the free         *)

let S2N_PW_FWW_CALLPRE_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let t1 = snd(find (fun (_,th) -> is_eq(concl th) &&
               lhand(concl th) =
               vsubst [sv,`s:armstate`]
                `read (memory :> bytes(ad:int64,off:num)) s`) asl) in
    let c = lhand(rhs(concl t1)) in
    let ab = vsubst [c,`c:num`]
     `cc2 = \x:int64#num. if x = (ad:int64,an:num)
                          then s2n_bytes_clear c off 24
                          else (ccx:int64#num->num) x` in
    MP_TAC(SPECL [`ad:int64`; `an:num`; `off:num`; c; sv] S2N_PW_BLOCK_END)
    THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    ABBREV_TAC ab) THEN
  W(fun (asl,w) ->
    let sv = rand w in
    let lv = `FILTER (\x:int64#num. ~(x = (ad,an)))
               ((live:H->(int64#num)list) (free (h:H) (s2n_blobv_data v)))` in
    let allth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),_),s)),Comb(Var("ccx",_),_)))),l) ->
          s = sv && aconv l lv
      | _ -> false) asl)
    and blkth = snd(find (fun (_,th) -> is_eq(concl th) &&
       lhand(concl th) =
       vsubst [sv,`s:armstate`] `read (memory :> bytes(ad:int64,an:num)) s`)
       asl)
    and abth = snd(find (fun (_,th) -> is_eq(concl th) &&
       rhs(concl th) = `cc2:int64#num->num`) asl) in
    ASSUME_TAC(MATCH_MP S2N_PW_ALL_INSERT_ABBREV
                (CONJ abth (CONJ allth blkth)))) THEN
  S2N_PW_STORE_REGIONS_TAC;;

(* After the call, at the state with the number k: the block of the blob     *)
(* from the contents cc2, in three parts, and the snapshot of the other live *)
(* blocks                                                                    *)

let S2N_PW_FWW_CALLPOST_TAC k =
  let sv = mk_var("s"^string_of_int k,`:armstate`) in
  let lv = `(live:H->(int64#num)list) (free (h:H) (s2n_blobv_data v))` in
  W(fun (asl,w) ->
    let allth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
          Comb(Comb(Const("read",_),_),s)),Comb(Var("cc2",_),_)))),l) ->
          s = sv && l = lv
      | _ -> false) asl)
    and memth = snd(find (fun (_,th) -> concl th =
       `MEM (ad:int64,an:num)
            ((live:H->(int64#num)list) (free (h:H) (s2n_blobv_data v)))`) asl)
    and abth = snd(find (fun (_,th) -> is_eq(concl th) &&
       rhs(concl th) = `cc2:int64#num->num`) asl) in
    let bth = MP (SPEC `(ad:int64,an:num)`
                   (REWRITE_RULE[GSYM ALL_MEM] allth)) memth in
    let bth' = CONV_RULE(RAND_CONV(REWRITE_CONV[SYM abth])) bth in
    let fth = SPEC `\x:int64#num. ~(x = (ad,an))`
                (MATCH_MP S2N_PW_ALL_FILTER allth) in
    ASSUME_TAC bth' THEN
    STRIP_ASSUME_TAC(MATCH_MP S2N_PW_SPLIT
                      (CONJ bth' (ASSUME `off + 24 <= an`))) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = concl allth)) THEN
    ASSUME_TAC fth THEN S2N_PW_SNAPSHOT_TAC sv);;

let S2N_PW_FWW_RUN_TAC =
  let ex = S2N_PW_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex
  and bv = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_VALIDATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and fr = S2N_PW_SUB_HOOK_TAC S2N_PW_FWW_CALLPRE_TAC
   (ex, S2N_MEM_FREE_NO_MLOCK_IMPL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_blob_validate",
    (fun k -> bv [`word_add ad (word off):int64`; `pc:num`; `read X30 s`;
                  `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`;
                  `el:num`; `ev:num`] k);
    layout "s2n_mem_free_no_mlock_impl",
    (fun k -> fr [`s2n_blobv_data v`; `h:H`; `cc2:int64#num->num`;
                  `pc:num`; `read X30 s`; `read SP s`;
                  `regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`;
                  `sk:num`; `ea:int64`; `el:num`; `ev:num`] k THEN
              S2N_PW_FWW_CALLPOST_TAC k)]);;

(* The end of a path with the contents cname of the other live blocks        *)

let S2N_PW_FWW_END_TAC cname sv =
  W(fun (asl,w) ->
    let t1 = snd(find (fun (_,th) -> is_eq(concl th) &&
               lhand(concl th) =
               vsubst [sv,`s:armstate`]
                `read (memory :> bytes(ad:int64,off:num)) s`) asl) in
    let c = lhand(rhs(concl t1)) in
    MP_TAC(SPECL [`ad:int64`; `an:num`; `off:num`; c; sv] S2N_PW_BLOCK_END)
    THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[S2N_PW_CLEAR_IDEMPOT] THEN DISCH_TAC]) THEN
  S2N_PW_STORE_REGIONS_TAC THEN
  S2N_PW_FINAL_STATE_TAC sv THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY(CONV_TAC SYM_CONV THEN MATCH_MP_TAC FILTER_ALL THEN
      FIRST_ASSUM(fun th ->
        if aconv (concl th)
           `ALL (\(p:int64,n:num). ~(p = word 0))
                ((live:H->(int64#num)list) h)`
        then ACCEPT_TAC th else NO_TAC) THEN NO_TAC) THEN
  W(fun (asl,w) ->
    let lst = match concl(snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
            Comb(Comb(Const("read",_),_),s)),Comb(Var(n,_),_)))),_)
            -> s = sv && n = cname
        | _ -> false) asl)) with Comb(_,l) -> l | _ -> failwith "lst" in
    let l = match lst with Comb(_,l) -> l | _ -> failwith "l" in
    let ccv = mk_var(cname,`:int64#num->num`) in
    MATCH_MP_TAC(ISPECL [sv; `cc:int64#num->num`; ccv;
                         `(ad:int64,an:num)`] S2N_PW_ALL_FINAL) THEN
    EXISTS_TAC l THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [S2N_PW_SUBLIST_TAC;
      (if cname = "cc2" then EXPAND_TAC "cc2" else ALL_TAC) THEN
      EXPAND_TAC "ccx" THEN SIMP_TAC[]]);;

(* The whole path: S2N_RUN_TAC with the calls of s2n_blob_validate and of    *)
(* the free callback, and the branches resolved by S2N_PC_TAC                *)

let S2N_PW_DRIVE_TAC run ths =
  let rec loop n =
    if n = 0 then ALL_TAC else
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let pcv = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = pct) asl))) in
      if is_cond pcv then S2N_PC_TAC ths THEN run THEN loop (n - 1)
      else ALL_TAC) in
  run THEN loop 6;;

let S2N_PW_JOIN_0 = prove
 (`word_join (word 0:int32) (word 0:int32):int64 = word 0`,
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_PW_FWW_THS =
  [VAL_EQ_0; VAL_WORD_0; BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
   ARITH; WORD_ZX_ZX_32_64; S2N_PW_JOIN_0];;

let S2N_PW_FWW = prove
 (S2N_PW_FWW_STMT,
  let path setup run endt =
    setup THEN
    (fun g -> s2n_pw_subblock := Some `(ad:int64,an:num)`; ALL_TAC g) THEN
    S2N_PW_DRIVE_TAC run S2N_PW_FWW_THS THEN
    W(fun (asl,w) -> endt (rand w)) in
  MAP_EVERY X_GEN_TAC
   [`b:int64`; `v:num`; `ad:int64`; `an:num`; `off:num`;
    `bl:(int64#num)list`; `h:H`; `cc:int64#num->num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS;
              s2n_pw_fr; s2n_pw_clr] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    is_eq(concl th) && lhs(concl th) = `b:int64`)) THEN
  GHOST_INTRO_TAC `mb:int64#num->num`
   `\s:armstate. \x:int64#num. read (memory :> bytes x) s` THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[s2n_blob_freeable] o check (fun th ->
    match concl th with
      Comb(Comb(Const("s2n_blob_freeable",_),_),_) -> true
    | _ -> false)) THEN
  ASM_CASES_TAC `s2n_blobv_data v = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [ASM_CASES_TAC `bit 0 (s2n_blobv_flags v)` THENL
     [(* An empty growable blob: its 24 bytes become 0 *)
      path (S2N_PW_FWW_SETUP_TAC ALL_TAC `h:H`) S2N_PW_FWW_RUN_TAC
           (S2N_PW_FWW_END_TAC "ccx");
      (* An empty static blob: the test of its two sizes, then the same *)
      path (S2N_PW_FWW_SETUP_TAC ALL_TAC `h:H` THEN
            MP_TAC(ISPECL [`memory`; `word_add ad (word (off + 8)):int64`;
                           `s0:armstate`]
                   (el 2 (CONJUNCTS READ_MEMORY_BYTESIZED_SPLIT))) THEN
            REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
                        ARITH_RULE `(off + 8) + 4 = off + 12`] THEN
            ASM_REWRITE_TAC[S2N_PW_JOIN_0] THEN DISCH_TAC)
           S2N_PW_FWW_RUN_TAC (S2N_PW_FWW_END_TAC "ccx")];
    (* A blob with memory: the call of the free callback *)
    path (S2N_PW_FWW_SETUP_TAC S2N_PW_FWW_PRE3_TAC
           `(free:H->int64->H) h (s2n_blobv_data v)`)
         S2N_PW_FWW_RUN_TAC (S2N_PW_FWW_END_TAC "cc2")]);;

(* ------------------------------------------------------------------------- *)
(* S2N_PW_FREE: s2n_free for a blob v that s2n_blob_freeable covers, at the  *)
(* offset off of a live block (ad,an) of the list bl (whose contents cc give *)
(* the blob): s2n_blob_zero zeroes the blob's block (if it has one), and     *)
(* S2N_PW_FWW frees it and zeroes the blob's 24 bytes.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_PW_FREE_STMT =
 `!v ad an off bl h (cc:int64#num->num) pc returnaddress stackpointer
   regions align (heap_repr:H->armstate->bool) live alloc free ff sk tga msf
   tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     off + 24 <= an /\ an < 2 EXP 32 /\
     cc(ad,an) DIV 2 EXP (8 * off) MOD 2 EXP 192 = v /\
     s2n_blob_freeable (live h) v /\ MEM (ad,an) bl /\
     (!x. MEM x bl ==> MEM x (live h) /\ ~(FST x = s2n_blobv_data v)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 80)),sk + 80]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 80)),sk + 80))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = word_add ad (word off) /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cc blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               heap_repr (s2n_pw_fr free h v) s /\
               live (s2n_pw_fr free h v) =
               FILTER (\(q,n). ~(q = s2n_blobv_data v)) (live h) /\
               ALL (\blk. read (memory :> bytes blk) s =
                          s2n_pw_clr cc (ad,an) off blk) bl)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 80)),
                                      sk + 80)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* s2n_blob_zero for an empty blob, without the empty range in its frame     *)

let S2N_PW_BLOB_ZERO_EMPTY =
  let th = SPECL [`b:int64`; `word 0:int64`; `word 0:int32`; `word 0:int32`]
                 S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GEN `b:int64`
   (REWRITE_RULE[VAL_WORD_0; ARITH_RULE `MAX 0 0 = 0`;
                 READ_MEMORY_BYTES_TRIVIAL;
                 S2N_PW_MAYCHANGE_BYTES_0] th);;

let S2N_PW_ALL_SUB = prove
 (`!(P:A->bool) l l'. ALL P l /\ (!x. MEM x l' ==> MEM x l) ==> ALL P l'`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

(* A live block is apart from the live blocks at other addresses             *)

let S2N_PW_LIVE_APART2 = prove
 (`!regions align heap_repr live alloc free (h:H) s p n l.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (p,n) (live h) /\
     (!x. MEM x l ==> MEM x (live h) /\ ~(FST x = p))
     ==> ALL (nonoverlapping (p,n)) l`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FILTER (\x. ~(x = (p:int64,n:num))) l = l` MP_TAC THENL
   [MATCH_MP_TAC FILTER_ALL THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; PAIR_EQ] THEN MESON_TAC[];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC S2N_PW_LIVE_APART THEN
  MAP_EVERY EXISTS_TAC
   [`regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `h:H`; `s:armstate`] THEN
  ASM_MESON_TAC[]);;

let S2N_PW_FREE_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`v:num`; `ad:int64`; `an:num`; `off:num`; `bl:(int64#num)list`; `h:H`;
    `cc:int64#num->num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 80 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC msc THEN MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  SUBGOAL_THEN `MEM (ad:int64,an:num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. MEM x bl ==> MEM (x:int64#num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[s2n_blob_freeable] o check (fun th ->
    match concl th with
      Comb(Comb(Const("s2n_blob_freeable",_),_),_) -> true
    | _ -> false)) THEN
  ASM_CASES_TAC `s2n_blobv_data v = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC;;

(* The setup after the case split, up to the initial state s0: the block of  *)
(* the blob in the owned regions, apart from the rest, the blob's 24 bytes   *)
(* and fields from the block, extra facts (for a blob with memory), and the  *)
(* snapshot of bl                                                            *)

let S2N_PW_FREE_PREP_TAC (extra:tactic) =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 80):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 80 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PW_STACK_BOUND THEN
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
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\b. EX (contained b) regions) (bl:(int64#num)list)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PW_ALL_SUB THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `EX (contained (ad:int64,an:num)) regions` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(ad:int64,an:num)` o
      REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
        match concl th with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("EX",_),_),_))),
               Var("bl",_)) -> true
        | _ -> false)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (ad:int64,an:num)) regions` THEN
  MP_TAC(SPECL [`ad:int64`; `an:num`; `off:num`; `24`;
                `regions:(int64#num)list`] S2N_PW_SUBRANGE_REGIONS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (word_add (ad:int64) (word off),24)) regions` THEN
  FIRST_ASSUM(fun th ->
    if concl th = `nonoverlapping_modulo (2 EXP 64) (val(ad:int64),an) (0,1)`
    then ASSUME_TAC(MATCH_MP
           (REWRITE_RULE[NONOVERLAPPING_CLAUSES] S2N_PW_NZ)
           (CONJ th (MATCH_MP (ARITH_RULE `off + 24 <= an ==> off < an`)
                              (ASSUME `off + 24 <= an`))))
    else NO_TAC) THEN
  SUBGOAL_THEN `read (memory :> bytes(ad,an)) s0 = cc(ad:int64,an:num)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),_),_))),
           Var("bl",_)) -> true
    | _ -> false)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN DISCH_THEN(MP_TAC o SPEC
     `(ad:int64,an:num)`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) &&
       lhand(concl th) = `read (memory :> bytes(ad,an)) s0`
    then MP_TAC(CONJUNCT1(CONJUNCT2(MATCH_MP S2N_PW_SPLIT
           (CONJ th (ASSUME `off + 24 <= an`)))))
    else NO_TAC) THEN
  REWRITE_TAC[ARITH_RULE `8 * 24 = 192`] THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    CONV_RULE(REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD]) o
    MATCH_MP S2N_PW_BLOB_FIELDS o
    check (fun th -> is_eq(concl th) &&
                     lhand(concl th) =
                     `read (memory :> bytes(word_add ad (word off),24))
                           s0`)) THEN
  extra THEN
  S2N_PW_SNAPSHOT_TAC `s0:armstate`;;

let S2N_PW_FREE_EXTRA_TAC =
  (* with the data pointer d and the allocated size al of the blob *)
  SUBGOAL_THEN
   `MAX (val(s2n_blobv_size v)) (val(al:int32)) =
    val(al:int32)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `val(s2n_blobv_size v) <= val(al:int32)` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `EX (contained (d:int64,val(al:int32))) regions`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(d:int64,val(al:int32))` o
      REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
        match concl th with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("EX",_),_),_))),
               Comb(Var("live",_),Var("h",_))) -> true
        | _ -> false)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
   `EX (contained (d:int64,val(al:int32))) regions` THEN
  SUBGOAL_THEN
   `ALL (nonoverlapping (d:int64,val(al:int32)))
        (bl:(int64#num)list)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PW_LIVE_APART2 THEN
    MAP_EVERY EXISTS_TAC
     [`regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
      `s0:armstate`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `nonoverlapping (word_add (ad:int64) (word off),24)
                   (d:int64,val(al:int32))`
  (ASSUME_TAC o REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(ad:int64,an:num)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC S2N_PW_CONTAINED_OFFSET THEN
      REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
      SUBGOAL_THEN `off < 2 EXP 64` (fun th -> SIMP_TAC[th; MOD_LT]) THEN
      MAP_EVERY UNDISCH_TAC [`off + 24 <= an`; `an < 2 EXP 32`] THEN
      ARITH_TAC;
      FIRST_ASSUM(MP_TAC o SPEC `(ad:int64,an:num)` o
        REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
          concl th =
          `ALL (nonoverlapping (d:int64,val(al:int32)))
               (bl:(int64#num)list)`)) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC];;

let S2N_PW_FREE = prove
 (S2N_PW_FREE_STMT,
  let ex = S2N_PW_EXEC in
  let bz = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_BLOB_ZERO_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and bz0 = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, S2N_PW_BLOB_ZERO_EMPTY)
  and fw = S2N_PW_SUB_TAC (ex, S2N_PW_FWW) in
  let tail =
    ARM_STEPS_TAC ex (7--9) THEN
    fw [`word_add ad (word off):int64`; `v:num`; `ad:int64`; `an:num`;
        `off:num`; `bl:(int64#num)list`; `h:H`; `cc:int64#num->num`;
        `pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
        `align:num`; `heap_repr:H->armstate->bool`;
        `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
        `free:H->int64->H`; `ff:int64`; `sk:num`; `tga:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 10 THEN
    ARM_STEPS_TAC ex (11--15) THEN
    S2N_PW_FINAL_STATE_TAC `s15:armstate` THEN ASM_REWRITE_TAC[] in
  S2N_PW_FREE_INTRO_TAC THENL
   [(* An empty blob: s2n_blob_zero zeroes nothing *)
    S2N_PW_FREE_PREP_TAC ALL_TAC THEN
    REPEAT(FIRST_X_ASSUM(fun th -> match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),_),Var("s0",_))),r)
        when mem r [`s2n_blobv_data v`; `s2n_blobv_size v`;
                    `s2n_blobv_alloc v`] ->
        ASSUME_TAC(REWRITE_RULE[ASSUME `s2n_blobv_data v = word 0`;
                                ASSUME `s2n_blobv_size v = word 0`;
                                ASSUME `s2n_blobv_alloc v = word 0`] th)
      | _ -> NO_TAC)) THEN
    ARM_STEPS_TAC ex (1--5) THEN
    bz0 [`word_add ad (word off):int64`; `pc:num`; `read X30 s`;
         `read SP s`; `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
         `el:num`; `ev:num`] 6 THEN
    tail;
    (* A blob with memory: s2n_blob_zero zeroes its block *)
    ABBREV_TAC `d = s2n_blobv_data v` THEN
    ABBREV_TAC `al = s2n_blobv_alloc v` THEN
    S2N_PW_FREE_PREP_TAC S2N_PW_FREE_EXTRA_TAC THEN
    ARM_STEPS_TAC ex (1--5) THEN
    bz [`word_add ad (word off):int64`; `d:int64`; `s2n_blobv_size v`;
        `al:int32`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
        `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] 6 THEN
    tail]);;

(* ------------------------------------------------------------------------- *)
(* The contents of the live blocks after the secrets of the first i PSKs are *)
(* released (s2n_pw_cw: the array's block p with those blobs zeroed), and    *)
(* the state of the allocator then (s2n_pw_hf).                              *)
(* ------------------------------------------------------------------------- *)

let s2n_pw_cw = new_definition
 `s2n_pw_cw (cont:int64#num->num) p es i blk =
    if blk = p then s2n_pw_wiped (cont blk) es i else cont blk`;;

let s2n_pw_hf = define
 `s2n_pw_hf (free:H->int64->H) h ac es 0 = h /\
  s2n_pw_hf free h ac es (SUC i) =
    s2n_pw_fr free (s2n_pw_fr free (s2n_pw_hf free h ac es i)
                      (s2n_pw_blob ac es i s2n_psk__early_secret))
              (s2n_pw_blob ac es i s2n_psk__secret)`;;

(* ------------------------------------------------------------------------- *)
(* The rule of ENSURES_WHILE_UP_TAC (common/relational.ml), whose tactic     *)
(* proves C ,, C = C by MAYCHANGE_IDEMPOT_TAC, which does not handle the     *)
(* owned regions: S2N_PW_WHILE_UP_TAC uses S2N_PW_FRAME_IDEMPOT_RULE.        *)
(* ------------------------------------------------------------------------- *)

let S2N_PW_WHILE_UP = prove
 (`!k pc1 pc2 (loopinvariant:num->A->bool).
     C ,, C = C /\
     ~(k = 0) /\
     ensures step (\s. program_decodes s /\
                       read pcounter s = word pc /\
                       precondition s)
                  (\s. program_decodes s /\
                       read pcounter s = word pc1 /\
                       loopinvariant 0 s)
                  C /\
     (!i. i < k /\ ~(i = k) /\ ~(k = 0) /\ 0 < k
          ==> ensures step (\s. program_decodes s /\
                                read pcounter s = word pc1 /\
                                loopinvariant i s)
                           (\s. program_decodes s /\
                                read pcounter s = word pc2 /\
                                loopinvariant (i + 1) s)
                           C) /\
     (!i. 0 < i /\ i < k /\ ~(i = k) /\ ~(i = 0) /\ ~(k = 0) /\ 0 < k
          ==> ensures step (\s. program_decodes s /\
                                read pcounter s = word pc2 /\
                                loopinvariant i s)
                           (\s. program_decodes s /\
                                read pcounter s = word pc1 /\
                                loopinvariant i s)
                           C) /\
     ensures step (\s. program_decodes s /\
                       read pcounter s = word pc2 /\
                       loopinvariant k s)
                  postcondition
                  C
     ==> ensures step
           (\s. program_decodes s /\
                read pcounter s = word pc /\
                precondition s)
           postcondition
           C`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC I [IMP_CONJ] THEN
  DISCH_THEN(LABEL_TAC "*" o MATCH_MP
    (ONCE_REWRITE_RULE[IMP_CONJ] ENSURES_TRANS_SIMPLE)) THEN
  REWRITE_TAC[CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  USE_THEN "*" (fun th ->
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] th)) THEN
  POP_ASSUM MP_TAC THEN REWRITE_TAC[GSYM CONJ_ASSOC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  USE_THEN "*" (fun th ->
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] th)) THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP (ARITH_RULE
   `~(k = 0) ==> k = (k - 1) + 1`)) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (ARITH_RULE `~(k = 0) ==> k - 1 < k`)) THEN
  SPEC_TAC(`k - 1`,`j:num`) THEN MATCH_MP_TAC num_INDUCTION THEN
  ASM_REWRITE_TAC[ADD1] THEN CONJ_TAC THENL
   [STRIP_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `0` o CONJUNCT1) THEN
    ASM_ARITH_TAC;
    X_GEN_TAC `i:num`] THEN
  ASM_CASES_TAC `i + 1 < k` THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP (ARITH_RULE `i + 1 < k ==> i < k`)) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "*" (fun th ->
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] th)) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN (MP_TAC o SPEC `i + 1`)) THEN
  MATCH_MP_TAC(TAUT
   `(p /\ r) /\ (q /\ s ==> t) ==> (p ==> q) ==> (r ==> s) ==> t`) THEN
  ASM_REWRITE_TAC[ENSURES_TRANS_SIMPLE] THEN ASM_ARITH_TAC);;

let S2N_PW_WHILE_UP_TAC k pc1 pc2 iv =
  MATCH_MP_TAC S2N_PW_WHILE_UP THEN
  MAP_EVERY EXISTS_TAC [k; pc1; pc2; iv] THEN
  BETA_TAC THEN CONJ_TAC THENL
   [W(fun (asl,w) -> ACCEPT_TAC(S2N_PW_FRAME_IDEMPOT_RULE (rhs w)));
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Lists of live blocks: no blob released, the contents with no PSK wiped,   *)
(* and the blocks kept (bl0) among those that remain after i iterations.     *)
(* ------------------------------------------------------------------------- *)

let S2N_PW_FILTER_T = prove
 (`!l:(A#B)list. FILTER (\(q,n). T) l = l`,
  GEN_TAC THEN MATCH_MP_TAC FILTER_ALL THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]);;

let S2N_PW_CW_0 = prove
 (`!(cont:int64#num->num) p es. s2n_pw_cw cont p es 0 = cont`,
  REWRITE_TAC[FUN_EQ_THM; s2n_pw_cw; s2n_pw_wiped; COND_ID]);;

let S2N_PW_BLOBS_MONO = prove
 (`!ac es i j v. i <= j /\ MEM v (s2n_pw_blobs ac es i)
                 ==> MEM v (s2n_pw_blobs ac es j)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LE] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[LE] THEN REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[s2n_pw_blobs; MEM_APPEND] THEN DISJ1_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let S2N_PW_BL0_SUB = prove
 (`!ac es i k (l:(int64#num)list) x.
     i <= k /\
     MEM x (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data (s2n_pw_blobs ac es k)))
                   l)
     ==> MEM x (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                         (s2n_pw_blobs ac es i))) l)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[MEM_MAP] THEN MESON_TAC[S2N_PW_BLOBS_MONO]);;

(* The counter and the number of PSKs as values, for the test of the loop    *)

let S2N_PW_COUNT_TAC iv =
  let i_lt = vsubst [iv,`i:num`] `i < val(len:int32)` in
  MP_TAC(ISPEC `len:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN (vsubst [iv,`i:num`] `val(word i:int64) = i`) ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_64] THEN
    MAP_EVERY UNDISCH_TAC [i_lt; `val(len:int32) < 2 EXP 32`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `val(word_zx (len:int32):int64) = val len` ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC `val(len:int32) < 2 EXP 32` THEN ARITH_TAC;
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* Bytes outside a zeroed range are kept (S2N_PW_CLEAR_BELOW/ABOVE), so the  *)
(* blobs of the PSKs from i on are those of the original bytes after the     *)
(* first i are released (S2N_PW_WIPED_KEEP).                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_PW_CLEAR_ABOVE = prove
 (`!x a off. a + 24 <= off
             ==> s2n_bytes_clear x a 24 DIV 2 EXP (8 * off) =
                 x DIV 2 EXP (8 * off)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_PW_CLEAR] THEN
  ABBREV_TAC `pq = 2 EXP (8 * (a + 24))` THEN
  SUBGOAL_THEN `2 EXP (8 * off) = pq * 2 EXP (8 * (off - (a + 24)))`
  SUBST1_TAC THENL
   [EXPAND_TAC "pq" THEN REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `a + 24 <= off` THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM DIV_DIV] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(pq = 0) /\ x MOD 2 EXP (8 * a) < pq` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "pq" THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
    MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP (8 * a)` THEN
    REWRITE_TAC[MOD_LT_EQ; EXP_EQ_0; ARITH_EQ; LE_EXP] THEN ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[DIV_MULT_ADD; DIV_LT] THEN
  REWRITE_TAC[ADD_CLAUSES]);;

let S2N_PW_CLEAR_BELOW = prove
 (`!x a off. off + 24 <= a
             ==> s2n_bytes_clear x a 24 DIV 2 EXP (8 * off) MOD 2 EXP 192 =
                 x DIV 2 EXP (8 * off) MOD 2 EXP 192`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_PW_CLEAR] THEN
  ABBREV_TAC `r = 2 EXP (8 * off)` THEN
  SUBGOAL_THEN `~(r = 0)` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[EXP_EQ_0; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `2 EXP (8 * a) = (r * 2 EXP 192) * 2 EXP (8 * (a - (off + 24)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `off + 24 <= a` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `2 EXP (8 * (a + 24)) =
    r * (2 EXP 192 * 2 EXP (8 * (a - (off + 24))) * 2 EXP 192)`
  SUBST1_TAC THENL
   [REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MULT_AC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[DIV_MULT_ADD] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  REWRITE_TAC[MULT_ASSOC; MOD_MULT_ADD] THEN
  ASM_REWRITE_TAC[DIV_MOD] THEN
  REWRITE_TAC[GSYM MULT_ASSOC; MOD_MOD]);;

let S2N_PW_WIPED_KEEP = prove
 (`!c es i off.
     96 <= es /\ es * i <= off
     ==> s2n_pw_wiped c es i DIV 2 EXP (8 * off) MOD 2 EXP 192 =
         c DIV 2 EXP (8 * off) MOD 2 EXP 192`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[s2n_pw_wiped] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(es * i + 72) + 24 <= off /\ (es * i + 32) + 24 <= off /\
                es * i <= off`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `es * SUC i <= off` THEN UNDISCH_TAC `96 <= es` THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[S2N_PW_CLEAR_ABOVE]);;

(* ------------------------------------------------------------------------- *)
(* Lists of blobs and filtered lists of live blocks                          *)
(* ------------------------------------------------------------------------- *)

let S2N_PW_FILTER_FILTER = prove
 (`!P Q (l:A list). FILTER P (FILTER Q l) = FILTER (\x. Q x /\ P x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[FILTER] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_PW_FILTER_SNOC = prove
 (`!d ds (l:(int64#num)list).
     FILTER (\(q,n). ~(q = d)) (FILTER (\(q,n). ~MEM q ds) l) =
     FILTER (\(q,n). ~MEM q (APPEND ds [d])) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_PW_FILTER_FILTER] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
  REWRITE_TAC[MEM_APPEND; MEM] THEN MESON_TAC[]);;

let S2N_PW_BLOBS_PREFIX = prove
 (`!ac es m n. m <= n ==> ?rest. s2n_pw_blobs ac es n =
                                 APPEND (s2n_pw_blobs ac es m) rest`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LE] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `[]:num list` THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[LE] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN EXISTS_TAC `[]:num list` THEN
      REWRITE_TAC[APPEND_NIL];
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `r:num list`) THEN
      EXISTS_TAC `APPEND r [s2n_pw_blob ac es n s2n_psk__early_secret;
                            s2n_pw_blob ac es n s2n_psk__secret]` THEN
      ASM_REWRITE_TAC[s2n_pw_blobs; APPEND_ASSOC]]]);;

(* A blob that is still to be released is freeable with the live blocks that *)
(* remain                                                                    *)

let S2N_PW_FREEABLE_FILTER = prove
 (`!l ds v. s2n_blob_freeable l v /\
            (~(s2n_blobv_data v = word 0) ==> ~MEM (s2n_blobv_data v) ds)
            ==> s2n_blob_freeable (FILTER (\(q,n). ~MEM q ds) l) v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blob_freeable; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_CASES_TAC `s2n_blobv_data v = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The facts about the iteration i of the loop: the two blobs v1 (the early  *)
(* secret) and v2 (the secret) of the PSK i, read from the contents of the   *)
(* array's block (ad,an) at that point, their release with the live blocks   *)
(* that remain, and the state after both.                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_PW_DISTINCT_STEP = prove
 (`!c es i len.
     SUC i <= len /\ s2n_blobs_distinct (s2n_pw_blobs c es len)
     ==> (~(s2n_blobv_data (s2n_pw_blob c es i 72) = word 0)
          ==> ~MEM (s2n_blobv_data (s2n_pw_blob c es i 72))
                   (MAP s2n_blobv_data (s2n_pw_blobs c es i))) /\
         (~(s2n_blobv_data (s2n_pw_blob c es i 32) = word 0)
          ==> ~MEM (s2n_blobv_data (s2n_pw_blob c es i 32))
                   (APPEND (MAP s2n_blobv_data (s2n_pw_blobs c es i))
                           [s2n_blobv_data (s2n_pw_blob c es i 72)]))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_comb(concl th) &&
    fst(strip_comb(concl th)) = `s2n_blobs_distinct`)) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `rest:num list` SUBST1_TAC o
    MATCH_MP (SPECL [`c:num`; `es:num`] S2N_PW_BLOBS_PREFIX)) THEN
  REWRITE_TAC[s2n_blobs_distinct; s2n_pw_blobs; PAIRWISE_APPEND] THEN
  REWRITE_TAC[PAIRWISE; ALL; MEM; MEM_APPEND; MEM_MAP] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  CONJ_TAC THEN DISCH_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term ((=) `s2n_pw_blobs c es i`)) (concl th)
      then MP_TAC(SPECL [`x:num`; `s2n_pw_blob c es i 72`] th)
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    REWRITE_TAC[DE_MORGAN_THM] THEN CONJ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:num` STRIP_ASSUME_TAC) THEN
      FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
        can (find_term ((=) `s2n_pw_blobs c es i`)) (concl th)
        then MP_TAC(SPECL [`x:num`; `s2n_pw_blob c es i 32`] th)
        else NO_TAC) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]]]);;

let S2N_PW_F6_TAC =
  REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER; MEM_APPEND; MEM] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  MAP_EVERY X_GEN_TAC [`p1:int64`; `p2:num`] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `(p1:int64,p2:num)` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `bl0:(int64#num)list`)) (concl th) &&
    can (find_term ((=) `len:num`)) (concl th))) THEN
  REWRITE_TAC[FST] THEN ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p1:int64` o check (fun th ->
    is_forall(concl th) &&
    fst(dest_var(fst(dest_forall(concl th)))) = "d")) THEN
  ASM_REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];;

let S2N_PW_FREEABLE_TAC =
  MATCH_MP_TAC S2N_PW_FREEABLE_FILTER THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[GSYM ALL_MEM] o check
    (fun th -> is_comb(concl th) && is_comb(rator(concl th)) &&
               rator(rator(concl th)) = `ALL:(num->bool)->num list->bool`))
  THEN ASM_REWRITE_TAC[];;

let S2N_PW_STEP_FACTS = prove
 (`!(live:H->(int64#num)list) h (cont:int64#num->num) c es len an ad i bl0.
     i < len /\ 168 <= es /\ len * es <= an /\ cont(ad,an) = c /\
     ALL (s2n_blob_freeable (live h)) (s2n_pw_blobs c es len) /\
     s2n_blobs_distinct (s2n_pw_blobs c es len) /\
     FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data (s2n_pw_blobs c es len)))
            (live h) = bl0
     ==> (i * es + 72) + 24 <= an /\ (i * es + 32) + 24 <= an /\
         s2n_pw_cw cont (ad,an) es i (ad,an) DIV 2 EXP (8 * (i * es + 72))
         MOD 2 EXP 192 = s2n_pw_blob c es i 72 /\
         s2n_pw_clr (s2n_pw_cw cont (ad,an) es i) (ad,an) (i * es + 72)
                    (ad,an) DIV 2 EXP (8 * (i * es + 32)) MOD 2 EXP 192 =
         s2n_pw_blob c es i 32 /\
         s2n_blob_freeable
          (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data (s2n_pw_blobs c es i)))
                  (live h))
          (s2n_pw_blob c es i 72) /\
         s2n_blob_freeable
          (FILTER (\(q,n). ~(q = s2n_blobv_data (s2n_pw_blob c es i 72)))
            (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                          (s2n_pw_blobs c es i)))
                    (live h)))
          (s2n_pw_blob c es i 32) /\
         (!x. MEM x bl0
              ==> MEM x (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                                  (s2n_pw_blobs c es i)))
                                (live h)) /\
                  ~(FST x = s2n_blobv_data (s2n_pw_blob c es i 72))) /\
         (!x. MEM x bl0
              ==> MEM x (FILTER (\(q,n). ~(q = s2n_blobv_data
                                                (s2n_pw_blob c es i 72)))
                          (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                                    (s2n_pw_blobs c es i)))
                                  (live h))) /\
                  ~(FST x = s2n_blobv_data (s2n_pw_blob c es i 32))) /\
         FILTER (\(q,n). ~(q = s2n_blobv_data (s2n_pw_blob c es i 32)))
          (FILTER (\(q,n). ~(q = s2n_blobv_data (s2n_pw_blob c es i 72)))
            (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                          (s2n_pw_blobs c es i)))
                    (live h))) =
         FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                  (s2n_pw_blobs c es (i + 1))))
                (live h) /\
         s2n_pw_clr (s2n_pw_clr (s2n_pw_cw cont (ad,an) es i) (ad,an)
                                (i * es + 72)) (ad,an) (i * es + 32) =
         s2n_pw_cw cont (ad,an) es (i + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  (* the bounds *)
  SUBGOAL_THEN `(i + 1) * es <= an` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `len * es` THEN
    ASM_REWRITE_TAC[LE_MULT_RCANCEL] THEN
    UNDISCH_TAC `i < len` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `SUC i <= len` ASSUME_TAC THENL
   [UNDISCH_TAC `i < len` THEN ARITH_TAC; ALL_TAC] THEN
  (* the two blobs among those of the list *)
  SUBGOAL_THEN
   `MEM (s2n_pw_blob c es i 72) (s2n_pw_blobs c es len) /\
    MEM (s2n_pw_blob c es i 32) (s2n_pw_blobs c es len)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC S2N_PW_BLOBS_MONO THEN
    EXISTS_TAC `SUC i` THEN ASM_REWRITE_TAC[s2n_pw_blobs; MEM_APPEND; MEM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:num`; `es:num`; `i:num`; `len:num`]
               S2N_PW_DISTINCT_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!x. MEM x bl0
        ==> MEM (x:int64#num) ((live:H->(int64#num)list) h) /\
            ~MEM (FST x) (MAP s2n_blobv_data (s2n_pw_blobs c es len))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      rhs(concl th) = `bl0:(int64#num)list`)) THEN
    REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[FST] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!d. MEM d (MAP s2n_blobv_data (s2n_pw_blobs c es i)) \/
        d = s2n_blobv_data (s2n_pw_blob c es i 72) \/
        d = s2n_blobv_data (s2n_pw_blob c es i 32)
        ==> MEM d (MAP s2n_blobv_data (s2n_pw_blobs c es len))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[MEM_MAP] THEN STRIP_TAC THENL
     [EXISTS_TAC `x:num` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_PW_BLOBS_MONO THEN EXISTS_TAC `i:num` THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `i < len` THEN ARITH_TAC;
      EXISTS_TAC `s2n_pw_blob c es i 72` THEN ASM_REWRITE_TAC[];
      EXISTS_TAC `s2n_pw_blob c es i 32` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[S2N_PW_FILTER_SNOC; GSYM APPEND_ASSOC; APPEND] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `(i + 1) * es <= an` THEN UNDISCH_TAC `168 <= es` THEN
    ARITH_TAC;
    UNDISCH_TAC `(i + 1) * es <= an` THEN UNDISCH_TAC `168 <= es` THEN
    ARITH_TAC;
    ASM_REWRITE_TAC[s2n_pw_cw; s2n_pw_blob] THEN
    MP_TAC(SPECL [`c:num`; `es:num`; `i:num`; `i * es + 72`]
                 S2N_PW_WIPED_KEEP) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `168 <= es` THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ARITH_RULE `i * es + 72 = es * i + 72`];
    ASM_REWRITE_TAC[s2n_pw_clr; s2n_pw_cw; s2n_pw_blob] THEN
    MP_TAC(SPECL [`s2n_pw_wiped c es i`; `i * es + 72`; `i * es + 32`]
                 S2N_PW_CLEAR_BELOW) THEN
    REWRITE_TAC[ARITH_RULE `(i * es + 32) + 24 <= i * es + 72`] THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`c:num`; `es:num`; `i:num`; `i * es + 32`]
                 S2N_PW_WIPED_KEEP) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `168 <= es` THEN ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ARITH_RULE `i * es + 32 = es * i + 32`];
    S2N_PW_FREEABLE_TAC;
    S2N_PW_FREEABLE_TAC;
    S2N_PW_F6_TAC;
    S2N_PW_F6_TAC;
    REWRITE_TAC[GSYM ADD1; s2n_pw_blobs; MAP_APPEND; MAP];
    REWRITE_TAC[FUN_EQ_THM; s2n_pw_clr; s2n_pw_cw; GSYM ADD1;
                s2n_pw_wiped] THEN
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[MULT_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* The invariant of the loop at the iteration i: the registers of the loop   *)
(* (the counter i, params, the array at params + 8 and the slot of the PSK   *)
(* pointer in the frame), the saved registers in the frame, the fields of    *)
(* the array, the GOT and data facts, and the allocator in state s2n_pw_hf   *)
(* with the blocks kept (bl0) of contents s2n_pw_cw.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_pw_inv = `\i s.
       read X19 s = word i /\ read X20 s = params /\
       read X21 s = word_add params (word 8) /\
       read X22 s = word_add stackpointer (word 168) /\
       read SP s = word_add stackpointer (word 112) /\
       read X29 s = word_add stackpointer (word 112) /\
       read (memory :> bytes64 (word_add stackpointer (word 112))) s =
       x29_init /\
       read (memory :> bytes64 (word_add stackpointer (word 120))) s =
       returnaddress /\
       read (memory :> bytes64 (word_add stackpointer (word 128))) s =
       x19_init /\
       read (memory :> bytes64 (word_add stackpointer (word 136))) s =
       x20_init /\
       read (memory :> bytes64 (word_add stackpointer (word 144))) s =
       x21_init /\
       read (memory :> bytes64 (word_add stackpointer (word 152))) s =
       x22_init /\
       read (memory :> bytes64 (word_add params (word 8))) s = ad /\
       read (memory :> bytes32 (word_add params (word 16))) s = asz /\
       read (memory :> bytes32 (word_add params (word 20))) s = aal /\
       read (memory :> bytes8 (word_add params (word 24))) s = ag /\
       read (memory :> bytes32 (word_add params (word 32))) s = len /\
       read (memory :> bytes32 (word_add params (word 36))) s = es /\
       read (memory :> bytes64(word(pc + got_free))) s = ff /\
       read (memory :> bytes64(word(pc + got_memset))) s = msf /\
       read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
       read (memory :> bytes8
              (word(pc + data_s_s2n_stack_traces_enabled))) s = word 0 /\
       read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
       word(pc + s2n_mem_free_no_mlock_impl) /\
       read (memory :> bytes8(word(pc + data_initialized))) s = word 1 /\
       read (memory :> bytes(ea,el)) s = ev /\
       heap_repr (s2n_pw_hf (free:H->int64->H) h c (val(es:int32)) i) s /\
       ALL (\blk. read (memory :> bytes blk) s =
                  s2n_pw_cw cont (ad,val(aal:int32)) (val es) i blk)
           (bl0:(int64#num)list) /\
       (live:H->(int64#num)list) (s2n_pw_hf free h c (val es) i) =
       FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                (s2n_pw_blobs c (val es) i)))
              (live h)`;;

(* ------------------------------------------------------------------------- *)
(* The main proof: the introduction, with c the contents of the array's      *)
(* block and bl0 the live blocks that are not those of the blobs.            *)
(* ------------------------------------------------------------------------- *)

let S2N_PW_MAIN_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`params:int64`; `ad:int64`; `asz:int32`; `aal:int32`; `ag:byte`;
    `len:int32`; `es:int32`; `h:H`; `cont:int64#num->num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 176 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
    `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  ABBREV_TAC `c = (cont:int64#num->num) (ad,val(aal:int32))` THEN
  ABBREV_TAC
   `bl0 = FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                    (s2n_pw_blobs c (val(es:int32)) (val(len:int32)))))
                 ((live:H->(int64#num)list) h)` THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC msc THEN MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

(* The stack and the preserved registers, before the case splits             *)

let S2N_PW_MAIN_STACK_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 176):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 176 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PW_STACK_BOUND THEN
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
  ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29`;;

(* At the initial state s0 of a part of the proof with the allocator in      *)
(* state hh: the blocks bl0 in the owned regions and the snapshot of them    *)

let S2N_PW_MAIN_SNAP_TAC hh =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                hh; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\b. EX (contained b) regions) (bl0:(int64#num)list)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PW_ALL_SUB THEN
    EXISTS_TAC (mk_comb(`live:H->(int64#num)list`,hh)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  S2N_PW_SNAPSHOT_TAC `s0:armstate`;;

let S2N_PW_MAIN_RUN_TAC =
  let ex = S2N_PW_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]);;

(* Facts for the call of s2n_array_get in the iteration i                    *)

let S2N_PW_BODY_FACTS1_TAC =
  MP_TAC(ISPEC `len:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(word i:int32) = i` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN
    MAP_EVERY UNDISCH_TAC [`i < val(len:int32)`; `val(len:int32) < 2 EXP 32`]
    THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(val(len:int32) <= i)` ASSUME_TAC THENL
   [UNDISCH_TAC `i < val(len:int32)` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `asz:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(2 EXP 32 <= val(len:int32) * val(es:int32))` ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC
     [`val(len:int32) * val(es:int32) <= val(asz:int32)`;
      `val(asz:int32) < 2 EXP 32`] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(val(asz:int32) < val(len:int32) * val(es:int32) \/
      ~(asz = word 0) /\ ~bit 0 (ag:byte))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NOT_LT; DE_MORGAN_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add params (word 8):int64 = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th =
         `nonoverlapping_modulo (2 EXP 64) (val(params:int64),64) (0,1)`
      then ACCEPT_TAC(MATCH_MP
             (REWRITE_RULE[NONOVERLAPPING_CLAUSES] S2N_PW_NZ)
             (CONJ th (ARITH_RULE `8 < 64`)))
      else NO_TAC);
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add stackpointer (word 168):int64 = word 0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th =
         `nonoverlapping_modulo (2 EXP 64)
           (val(word_sub stackpointer (word sk):int64),sk + 176) (0,1)`
      then MP_TAC(MATCH_MP
             (REWRITE_RULE[NONOVERLAPPING_CLAUSES] S2N_PW_NZ)
             (CONJ th (ARITH_RULE `sk + 168 < sk + 176`)))
      else NO_TAC) THEN
    REWRITE_TAC[WORD_ADD; WORD_RULE
     `word_add (word_sub (x:int64) y) (word_add y z) = word_add x z`];
    ALL_TAC];;

let S2N_PSK_PARAMETERS_WIPE_SECRETS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PSK_PARAMETERS_WIPE_SECRETS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_PW_EXEC in
  let agt = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_ARRAY_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and frt = S2N_PW_SUB_TAC (ex, S2N_PW_FREE) in
  let final =
    W(fun (asl,w) -> S2N_PW_FINAL_STATE_TAC (rand w)) THEN
    ASM_REWRITE_TAC[] in
  let sub_live tm =
    SUBGOAL_THEN
     (vsubst [tm,`i:num`]
       `!x. MEM x bl0
            ==> MEM (x:int64#num)
                    (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                              (s2n_pw_blobs c (val(es:int32)) i)))
                            ((live:H->(int64#num)list) h))`)
    ASSUME_TAC THENL
     [EXPAND_TAC "bl0" THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC S2N_PW_BL0_SUB THEN EXISTS_TAC `val(len:int32)` THEN
      ASM_SIMP_TAC[LT_IMP_LE; LE_REFL];
      ALL_TAC] in
  let hf tm =
    vsubst [tm,`i:num`] `s2n_pw_hf (free:H->int64->H) h c (val(es:int32)) i`
  in
  let freeargs v off hh cc =
    [v; `ad:int64`; `val(aal:int32)`; off; `bl0:(int64#num)list`; hh; cc;
     `pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
     `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
     `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
     `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
     `ev:num`] in
  let norm sv c =
    FIRST_X_ASSUM(ASSUME_TAC o
      REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] o check (fun th ->
        is_eq(concl th) &&
        lhand(concl th) = mk_comb(mk_comb(`read:(armstate,int64)component->
                                           armstate->int64`,c),sv))) in
  S2N_PW_MAIN_INTRO_TAC THEN S2N_PW_MAIN_STACK_TAC THEN
  SUBGOAL_THEN
   `!x. MEM x bl0 ==> MEM (x:int64#num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [EXPAND_TAC "bl0" THEN REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  (fun g -> s2n_pw_subblock := None; ALL_TAC g) THEN
  ASM_CASES_TAC `params:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL params: the error report *)
    S2N_PW_MAIN_SNAP_TAC `h:H` THEN
    S2N_PW_DRIVE_TAC S2N_PW_MAIN_RUN_TAC S2N_PW_FWW_THS THEN final;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(params:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ASM_CASES_TAC `len:int32 = word 0` THENL
   [(* No PSKs: nothing changes *)
    FIRST_X_ASSUM(fun th -> if concl th = `len:int32 = word 0`
                            then SUBST_ALL_TAC th else NO_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; s2n_pw_blobs; MAP; MEM;
                                S2N_PW_FILTER_T]) THEN
    REWRITE_TAC[VAL_WORD_0; s2n_pw_wiped; COND_ID] THEN
    S2N_PW_MAIN_SNAP_TAC `h:H` THEN
    S2N_PW_DRIVE_TAC S2N_PW_MAIN_RUN_TAC S2N_PW_FWW_THS THEN final THEN
    EXISTS_TAC `h:H` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(len:int32 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  (* The block of the array among the blocks kept *)
  SUBGOAL_THEN `MEM (ad:int64,val(aal:int32)) bl0` ASSUME_TAC THENL
   [EXPAND_TAC "bl0" THEN REWRITE_TAC[MEM_FILTER] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MEM_MAP] THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),Abs(_,Comb(Const("~",_),_))),_) -> true
    | _ -> false)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `aal:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  (* The loop over the PSKs *)
  S2N_PW_WHILE_UP_TAC `val(len:int32)` `pc + 489892` `pc + 489880`
   s2n_pw_inv THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0];
    (* From the entry to the first iteration *)
    REWRITE_TAC[s2n_pw_hf; s2n_pw_blobs; MAP; MEM; S2N_PW_FILTER_T;
                S2N_PW_CW_0] THEN
    S2N_PW_MAIN_SNAP_TAC `h:H` THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_PC_TAC S2N_PW_FWW_THS THEN
    ARM_STEPS_TAC ex (4--11) THEN S2N_PC_TAC S2N_PW_FWW_THS THEN final;
    (* The iteration i: s2n_array_get and the two calls of s2n_free *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    S2N_PW_BODY_FACTS1_TAC THEN sub_live `i:num` THEN
    SUBGOAL_THEN `i * val(es:int32) < val(aal:int32)` ASSUME_TAC THENL
     [SUBGOAL_THEN `(i + 1) * val(es:int32) <= val(len:int32) * val es`
      MP_TAC THENL
       [REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
        UNDISCH_TAC `i < val(len:int32)` THEN ARITH_TAC;
        MAP_EVERY UNDISCH_TAC
         [`val(len:int32) * val(es:int32) <= val(asz:int32)`;
          `val(asz:int32) <= val(aal:int32)`; `168 <= val(es:int32)`] THEN
        ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`live:H->(int64#num)list`; `h:H`; `cont:int64#num->num`;
                  `c:num`; `val(es:int32)`; `val(len:int32)`;
                  `val(aal:int32)`; `ad:int64`; `i:num`;
                  `bl0:(int64#num)list`] S2N_PW_STEP_FACTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY UNDISCH_TAC
       [`val(len:int32) * val(es:int32) <= val(asz:int32)`;
        `val(asz:int32) <= val(aal:int32)`] THEN ARITH_TAC;
      DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))] THEN
    (* The state after the iteration in the forms of the calls *)
    SUBGOAL_THEN
     `s2n_pw_hf (free:H->int64->H) h c (val(es:int32)) (i + 1) =
      s2n_pw_fr free (s2n_pw_fr free (s2n_pw_hf free h c (val es) i)
                        (s2n_pw_blob c (val es) i 72))
                (s2n_pw_blob c (val es) i 32)`
    SUBST1_TAC THENL [REWRITE_TAC[GSYM ADD1; s2n_pw_hf]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> let c = concl th in
      if is_eq c &&
         can (find_term (fun t -> match t with
                Const("s2n_pw_cw",_) -> true | _ -> false)) (rhs c) &&
         (match fst(strip_comb(lhs c)) with
            Const("s2n_pw_clr",_) -> true | _ -> false)
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    FIRST_ASSUM(fun th -> let c = concl th in
      if is_eq c &&
         can (find_term ((=) `s2n_pw_blobs c (val(es:int32)) (i + 1)`))
             (rhs c) &&
         (match fst(strip_comb(lhs c)) with
            Const("FILTER",_) -> true | _ -> false)
      then REWRITE_TAC[GSYM th] else NO_TAC) THEN
    S2N_PW_MAIN_SNAP_TAC (hf `i:num`) THEN
    (* The address of the PSK i is not NULL *)
    SUBGOAL_THEN `~(word_add ad (word (i * val(es:int32))):int64 = word 0)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `EX (contained (ad:int64,val(aal:int32))) regions`
      MP_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `(ad:int64,val(aal:int32))` o
          REWRITE_RULE[GSYM ALL_MEM] o check (fun th ->
            match concl th with
              Comb(Comb(Const("ALL",_),
                        Abs(_,Comb(Comb(Const("EX",_),_),_))),
                   Var("bl0",_)) -> true
            | _ -> false)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      DISCH_THEN(fun th ->
        MP_TAC(MATCH_MP EX_CONTAINED_NONOVERLAPPING
          (CONJ th (ASSUME
            `ALL (nonoverlapping (word 0:int64,1)) regions`)))) THEN
      DISCH_THEN(MP_TAC o C CONJ
        (ASSUME `i * val(es:int32) < val(aal:int32)`)) THEN
      DISCH_THEN(ACCEPT_TAC o MATCH_MP S2N_PW_NZ);
      ALL_TAC] THEN
    ARM_STEPS_TAC ex (1--5) THEN
    SUBGOAL_THEN `read W1 s5 = (word i:int32)` ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; VAL_WORD; DIMINDEX_32;
                  DIMINDEX_64] THEN
      SUBGOAL_THEN `i < 2 EXP 64 /\ i < 2 EXP 32` STRIP_ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC
         [`i < val(len:int32)`; `val(len:int32) < 2 EXP 32`] THEN
        ARITH_TAC;
        ASM_SIMP_TAC[MOD_LT]];
      ALL_TAC] THEN
    agt [`word_add params (word 8):int64`; `word i:int32`;
         `word_add stackpointer (word 168):int64`; `ad:int64`; `asz:int32`;
         `ag:byte`; `len:int32`; `es:int32`; `pc:num`; `read X30 s`;
         `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
         `ev:num`] 6 THEN
    ARM_STEPS_TAC ex (7--10) THEN S2N_PC_TAC S2N_PW_FWW_THS THEN
    norm `s10:armstate` `X0` THEN ARM_STEPS_TAC ex [11] THEN
    (* The early secret *)
    frt (freeargs `s2n_pw_blob c (val(es:int32)) i 72`
                  `i * val(es:int32) + 72` (hf `i:num`)
                  `s2n_pw_cw cont (ad,val(aal:int32)) (val(es:int32)) i`)
        12 THEN
    ARM_STEPS_TAC ex (13--16) THEN norm `s16:armstate` `X0` THEN
    ARM_STEPS_TAC ex [17] THEN
    (* The secret *)
    frt (freeargs `s2n_pw_blob c (val(es:int32)) i 32`
                  `i * val(es:int32) + 32`
                  `s2n_pw_fr (free:H->int64->H)
                     (s2n_pw_hf free h c (val(es:int32)) i)
                     (s2n_pw_blob c (val es) i 72)`
                  `s2n_pw_clr (s2n_pw_cw cont (ad,val(aal:int32))
                                 (val(es:int32)) i)
                              (ad,val aal) (i * val es + 72)`)
        18 THEN
    ARM_STEPS_TAC ex [19] THEN
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM WORD_ADD] o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `read X19 s19`)) THEN
    final;
    (* The test of the loop, back to the iteration i *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN sub_live `i:num` THEN
    S2N_PW_MAIN_SNAP_TAC (hf `i:num`) THEN
    ARM_STEPS_TAC ex (1--3) THEN
    S2N_PW_COUNT_TAC `i:num` THEN
    SUBGOAL_THEN
     `~(val(word_sub (word_zx (len:int32):int64) (word i)) = 0) /\
      i <= val len`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
      UNDISCH_TAC `i < val(len:int32)` THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_PC_TAC[] THEN final;
    (* The test of the loop, to the return *)
    sub_live `val(len:int32)` THEN
    S2N_PW_MAIN_SNAP_TAC (hf `val(len:int32)`) THEN
    ARM_STEPS_TAC ex (1--3) THEN
    MP_TAC(ISPEC `len:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN
     `val(word(val(len:int32)):int64) = val len /\
      val(word_zx (len:int32):int64) = val len /\
      val(word_sub (word_zx (len:int32):int64) (word(val len))) = 0`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64; VAL_WORD] THEN
      SUBGOAL_THEN `val(len:int32) MOD 2 EXP 64 = val len` ASSUME_TAC THENL
       [MATCH_MP_TAC MOD_LT THEN
        UNDISCH_TAC `val(len:int32) < 2 EXP 32` THEN ARITH_TAC;
        ASM_REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
        REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ZX_GEN; DIMINDEX_64; VAL_WORD] THEN
        ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    S2N_PC_TAC[LE_REFL] THEN
    ARM_STEPS_TAC ex (4--8) THEN final THEN
    EXISTS_TAC (hf `val(len:int32)`) THEN
    REWRITE_TAC[GSYM s2n_pw_cw] THEN ASM_REWRITE_TAC[]]);;
