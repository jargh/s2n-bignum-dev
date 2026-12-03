(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_psk_parameters_wipe_spec.ml. The loop over    *)
(* the PSKs is that of s2n_psk_parameters_wipe_secrets_proof.ml (the rule of *)
(* ENSURES_WHILE_UP_TAC and heap tactics copied from there), with the        *)
(* invariant s2n_ppw_inv: after i iterations the allocator is in the state   *)
(* with the blobs of the first i PSKs released (s2n_ppw_blobs) and the       *)
(* blocks kept have the contents s2n_ppw_cw (the array's block with the      *)
(* blobs of those PSKs zeroed, s2n_ppw_wiped). Each iteration calls          *)
(* s2n_array_get and then s2n_psk_wipe through S2N_PPW_WIPE_STEP, a          *)
(* corollary of S2N_PSK_WIPE_BLOCK (s2n_psk_wipe_spec.ml) for the PSK i. At  *)
(* the end, s2n_free and s2n_psk_parameters_init are called through          *)
(* corollaries of their theorems that keep the contents of a list of live    *)
(* blocks (S2N_PPW_FREE_ARRAY, S2N_PPW_INIT).                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_psk_parameters_wipe_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_PPW_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_psk_parameters_wipe"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_psk_parameters_wipe_secrets_proof.ml (copies of the helpers     *)
(* there, with the prefix of this file, without the stores into a part of a  *)
(* live block, which this function does not make).                          *)
(* ------------------------------------------------------------------------- *)

let S2N_PPW_FRAME_SPLIT_CONV =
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

let S2N_PPW_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_PPW_FRAME_SPLIT_CONV tm in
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

let S2N_PPW_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_PPW_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_PPW_STACK_BOUND = prove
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

let S2N_PPW_STACK_NORM_CONV =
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

let S2N_PPW_SNAPSHOT_TAC sv =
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

let S2N_PPW_SIDE_TAC =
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
(* Frames: a store of a word is a store of its bytes                         *)
(* (S2N_PPW_ASSIGNS_MEMORY_BYTES), so that MAYCHANGE_REGIONS_SUBSUMED        *)
(* applies; S2N_PPW_SUBSUMED_TAC and S2N_PPW_REBASE_TAC are                  *)
(* ALLOC_SUBSUMED_TAC and ALLOC_REBASE_TAC of utils/alloc_call.ml with that  *)
(* case; then the snapshot of the allocator across the stores of the         *)
(* function and the calls (S2N_PPW_SUB_TAC: the call of the function of     *)
(* subth after the bl at step n - 1, with the arguments ilist of subth, in   *)
(* which s is the state before the call).                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_PPW_ASSIGNS_COMPOSE_EQ = prove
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

let S2N_PPW_ASSIGNS_MEMORY_BYTES = prove
 (`(!a:int64. ASSIGNS (memory :> bytes64 a) =
              ASSIGNS (memory :> bytes(a,8))) /\
   (!a:int64. ASSIGNS (memory :> bytes32 a) =
              ASSIGNS (memory :> bytes(a,4))) /\
   (!a:int64. ASSIGNS (memory :> bytes128 a) =
              ASSIGNS (memory :> bytes(a,16)))`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC S2N_PPW_ASSIGNS_COMPOSE_EQ THEN
  REWRITE_TAC[ASSIGNS_BYTES64; ASSIGNS_BYTES32; ASSIGNS_BYTES128]);;

let S2N_PPW_SUBSUMED_LEAF_TAC =
  ALLOC_SUBSUMED_LEAF_TAC ORELSE
  (GEN_REWRITE_TAC LAND_CONV [S2N_PPW_ASSIGNS_MEMORY_BYTES] THEN
   ALLOC_SUBSUMED_LEAF_TAC);;

let S2N_PPW_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_PPW_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_PPW_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_PPW_SUBSUMED_TAC idem_th) in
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

let S2N_PPW_SNAPSHOT_FRAME_TAC =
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
      | _ -> failwith "S2N_PPW_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_PPW_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_PPW_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_PPW_FINAL_STATE_TAC sv =
  S2N_PPW_IDEMPOT_TAC THEN
  S2N_PPW_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_PPW_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

let S2N_PPW_SUB_HOOK_TAC (pre:tactic) (execth,subth) =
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
    S2N_PPW_IDEMPOT_TAC THEN
    S2N_PPW_SNAPSHOT_UPDATE_TAC sv THEN pre THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_PPW_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_PPW_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_PPW_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_PPW_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_PPW_SUB_TAC = S2N_PPW_SUB_HOOK_TAC ALL_TAC;;

(* A path: run, with the branches that the simulation leaves open resolved  *)
(* by S2N_PC_TAC with ths                                                    *)

let S2N_PPW_DRIVE_TAC run ths =
  let rec loop n =
    if n = 0 then ALL_TAC else
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let pcv = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = pct) asl))) in
      if is_cond pcv then S2N_PC_TAC ths THEN run THEN loop (n - 1)
      else ALL_TAC) in
  run THEN loop 6;;

let S2N_PPW_JOIN_0 = prove
 (`word_join (word 0:int32) (word 0:int32):int64 = word 0`,
  CONV_TAC WORD_REDUCE_CONV);;

let S2N_PPW_THS =
  [VAL_EQ_0; VAL_WORD_0; BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
   ARITH; WORD_ZX_ZX_32_64; S2N_PPW_JOIN_0];;

let S2N_PPW_ALL_SUB = prove
 (`!(P:A->bool) l l'. ALL P l /\ (!x. MEM x l' ==> MEM x l) ==> ALL P l'`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The rule of ENSURES_WHILE_UP_TAC (common/relational.ml), whose tactic     *)
(* proves C ,, C = C by MAYCHANGE_IDEMPOT_TAC, which does not handle the     *)
(* owned regions: S2N_PPW_WHILE_UP_TAC uses S2N_PPW_FRAME_IDEMPOT_RULE.      *)
(* ------------------------------------------------------------------------- *)

let S2N_PPW_WHILE_UP = prove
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

let S2N_PPW_WHILE_UP_TAC k pc1 pc2 iv =
  MATCH_MP_TAC S2N_PPW_WHILE_UP THEN
  MAP_EVERY EXISTS_TAC [k; pc1; pc2; iv] THEN
  BETA_TAC THEN CONJ_TAC THENL
   [W(fun (asl,w) -> ACCEPT_TAC(S2N_PPW_FRAME_IDEMPOT_RULE (rhs w)));
    ALL_TAC];;


let S2N_PPW_FILTER_T = prove
 (`!l:(A#B)list. FILTER (\(q,n). T) l = l`,
  GEN_TAC THEN MATCH_MP_TAC FILTER_ALL THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[]);;

(* The counter and the number of PSKs as values, for the test of the loop    *)

let S2N_PPW_COUNT_TAC iv =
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
(* Bytes and blobs. s2n_bytes_clear x a 24 as the bytes below a and above    *)
(* a + 24 (S2N_PPW_CLEAR), the bytes above a zeroed range kept               *)
(* (S2N_PPW_CLEAR_ABOVE), the contents of the array's block after the first  *)
(* i PSKs are wiped (s2n_ppw_wiped) and of the blocks kept (s2n_ppw_cw),     *)
(* whose bytes from the PSK i on are those of the original contents          *)
(* (S2N_PPW_WIPED_ABOVE), so that the blobs of the PSK i are those of the    *)
(* original contents (S2N_PPW_BLOBS_KEEP).                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_PPW_CLEAR = prove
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

let S2N_PPW_CLEAR_ABOVE = prove
 (`!x a off. a + 24 <= off
             ==> s2n_bytes_clear x a 24 DIV 2 EXP (8 * off) =
                 x DIV 2 EXP (8 * off)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[S2N_PPW_CLEAR] THEN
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

let s2n_ppw_wiped = define
 `s2n_ppw_wiped (c:num) es 0 = c /\
  s2n_ppw_wiped c es (SUC i) = s2n_psk_wiped (s2n_ppw_wiped c es i) (i * es)`;;

let s2n_ppw_cw = new_definition
 `s2n_ppw_cw (cont:int64#num->num) p es i blk =
    if blk = p then s2n_ppw_wiped (cont blk) es i else cont blk`;;

let S2N_PPW_WIPED_ABOVE = prove
 (`!c es i off.
     168 <= es /\ i * es <= off
     ==> s2n_ppw_wiped c es i DIV 2 EXP (8 * off) = c DIV 2 EXP (8 * off)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[s2n_ppw_wiped] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_psk_wiped] THEN
  SUBGOAL_THEN
   `(i * es + 136) + 24 <= off /\ (i * es + 112) + 24 <= off /\
    (i * es + 32) + 24 <= off /\ (i * es + 8) + 24 <= off /\
    (i * es + 72) + 24 <= off /\ i * es <= off`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `SUC i * es <= off` THEN UNDISCH_TAC `168 <= es` THEN
    REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC;
    ASM_SIMP_TAC[S2N_PPW_CLEAR_ABOVE]]);;

let S2N_PPW_BLOBS_KEEP = prove
 (`!c es i. 168 <= es
            ==> s2n_psk_wipe_blobs (s2n_ppw_wiped c es i) (i * es) =
                s2n_psk_wipe_blobs c (i * es)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[s2n_psk_wipe_blobs] THEN
  ASM_SIMP_TAC[S2N_PPW_WIPED_ABOVE; LE_ADD]);;

let S2N_PPW_CW_ARRAY = prove
 (`!(cont:int64#num->num) p es i.
     s2n_ppw_cw cont p es i p = s2n_ppw_wiped (cont p) es i`,
  REWRITE_TAC[s2n_ppw_cw]);;

let S2N_PPW_CW_0 = prove
 (`!(cont:int64#num->num) p es. s2n_ppw_cw cont p es 0 = cont`,
  REWRITE_TAC[FUN_EQ_THM; s2n_ppw_cw; s2n_ppw_wiped; COND_ID]);;

let S2N_PPW_CW_STEP = prove
 (`!(cont:int64#num->num) p es i.
     (\blk. if blk = p
            then s2n_psk_wiped (s2n_ppw_cw cont p es i blk) (i * es)
            else s2n_ppw_cw cont p es i blk) =
     s2n_ppw_cw cont p es (i + 1)`,
  REWRITE_TAC[FUN_EQ_THM; s2n_ppw_cw; GSYM ADD1; s2n_ppw_wiped] THEN
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lists of blobs and of live blocks: the release of a list of blobs in two  *)
(* parts, the blobs of the PSK i among those of the len PSKs, the filters of *)
(* the live blocks, and the facts about the blobs of the PSK i.              *)
(* ------------------------------------------------------------------------- *)

let S2N_PPW_BLOBS_FREE_HEAP_APPEND = prove
 (`!(free:H->int64->H) l1 l2 h.
     s2n_blobs_free_heap free h (APPEND l1 l2) =
     s2n_blobs_free_heap free (s2n_blobs_free_heap free h l1) l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; s2n_blobs_free_heap]);;

let S2N_PPW_BLOBS_PREFIX = prove
 (`!c es m n. m <= n ==> ?rest. s2n_ppw_blobs c es n =
                                APPEND (s2n_ppw_blobs c es m) rest`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LE] THEN DISCH_THEN SUBST1_TAC THEN
    EXISTS_TAC `[]:num list` THEN REWRITE_TAC[APPEND_NIL];
    REWRITE_TAC[LE] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN EXISTS_TAC `[]:num list` THEN
      REWRITE_TAC[APPEND_NIL];
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `r:num list`) THEN
      EXISTS_TAC `APPEND r (s2n_psk_wipe_blobs c (n * es))` THEN
      ASM_REWRITE_TAC[s2n_ppw_blobs; APPEND_ASSOC]]]);;

let S2N_PPW_BLOBS_MID = prove
 (`!c es i len.
     i < len
     ==> ?rest. s2n_ppw_blobs c es len =
                APPEND (s2n_ppw_blobs c es i)
                       (APPEND (s2n_psk_wipe_blobs c (i * es)) rest)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:num`; `es:num`; `SUC i`; `len:num`]
               S2N_PPW_BLOBS_PREFIX) THEN
  ASM_REWRITE_TAC[LE_SUC_LT; s2n_ppw_blobs; GSYM APPEND_ASSOC]);;

let S2N_PPW_FILTER_FILTER = prove
 (`!P Q (l:A list). FILTER P (FILTER Q l) = FILTER (\x. Q x /\ P x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[FILTER] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_PPW_FILTER_APPEND = prove
 (`!a b (l:(int64#num)list).
     FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data b))
            (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data a)) l) =
     FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data (APPEND a b))) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_PPW_FILTER_FILTER] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; MAP_APPEND; MEM_APPEND] THEN
  MESON_TAC[]);;

let S2N_PPW_FREEABLE_FILTER = prove
 (`!l ds v. s2n_blob_freeable l v /\
            (~(s2n_blobv_data v = word 0) ==> ~MEM (s2n_blobv_data v) ds)
            ==> s2n_blob_freeable (FILTER (\(q,n). ~MEM q ds) l) v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blob_freeable; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  ASM_CASES_TAC `s2n_blobv_data v = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_PPW_STEP_BLOBS = prove
 (`!(l:(int64#num)list) c es i len.
     i < len /\
     ALL (s2n_blob_freeable l) (s2n_ppw_blobs c es len) /\
     s2n_blobs_distinct (s2n_ppw_blobs c es len)
     ==> ALL (s2n_blob_freeable
               (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                          (s2n_ppw_blobs c es i))) l))
             (s2n_psk_wipe_blobs c (i * es)) /\
         s2n_blobs_distinct (s2n_psk_wipe_blobs c (i * es))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `rest:num list` SUBST_ALL_TAC o
    MATCH_MP (SPECL [`c:num`; `es:num`] S2N_PPW_BLOBS_MID)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_APPEND; s2n_blobs_distinct;
                              PAIRWISE_APPEND]) THEN
  REWRITE_TAC[s2n_blobs_distinct] THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
    else NO_TAC)) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `v:num` THEN DISCH_TAC THEN
  MATCH_MP_TAC S2N_PPW_FREEABLE_FILTER THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match [] `ALL (s2n_blob_freeable l)
                              (s2n_psk_wipe_blobs c (i * es))`) (concl th)))
    THEN REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[];
    DISCH_TAC THEN REWRITE_TAC[MEM_MAP; NOT_EXISTS_THM] THEN
    X_GEN_TAC `x:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:num`; `v:num`] o check (fun th ->
      is_forall(concl th) &&
      can (find_term ((=) `s2n_ppw_blobs c es i`)) (concl th))) THEN
    ASM_REWRITE_TAC[MEM_APPEND] THEN ASM_MESON_TAC[]]);;

let S2N_PPW_STEP_BL0 = prove
 (`!(l:(int64#num)list) c es i len bl0.
     i < len /\
     FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data (s2n_ppw_blobs c es len)))
            l = bl0
     ==> !x. MEM x bl0
             ==> MEM x (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                          (s2n_ppw_blobs c es i))) l) /\
                 ~MEM (FST x) (MAP s2n_blobv_data
                                   (s2n_psk_wipe_blobs c (i * es)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `rest:num list` SUBST1_TAC o
    MATCH_MP (SPECL [`c:num`; `es:num`] S2N_PPW_BLOBS_MID)) THEN
  REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER; MAP_APPEND; MEM_APPEND] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[FST] THEN
  MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Corollaries of the theorems of the callees in the forms that the loop and *)
(* the end of the function use. The theorems of s2n_free and                 *)
(* s2n_psk_parameters_init take the contents of all the live blocks; with a  *)
(* ghost mb for the whole memory they give those of any list bl of live      *)
(* blocks (S2N_PPW_CONT_EXTEND, S2N_PPW_CONT_RESTRICT).                      *)
(* ------------------------------------------------------------------------- *)

let S2N_PPW_ENSURES_PREPOST = prove
 (`!P Q C P' Q'.
     ensures arm P Q C
     ==> (!s. P' s ==> P s) /\ (!s. Q s ==> Q' s) ==> ensures arm P' Q' C`,
  MESON_TAC[ENSURES_PREPOSTCONDITION_THM]);;

let S2N_PPW_CONT_EXTEND = prove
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

let S2N_PPW_CONT_RESTRICT = prove
 (`!s (mb:int64#num->num) (cont:int64#num->num) bl l l'.
     (!x. MEM x l' ==> MEM x bl /\ MEM x l) /\
     ALL (\b. read (memory :> bytes b) s =
              (if MEM b bl then cont b else mb b)) l
     ==> ALL (\b. read (memory :> bytes b) s = cont b) l'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num`) THEN ASM_SIMP_TAC[]);;

(* The conditions of a callee about the stack, the GOT slots and the data   *)
(* that it reads, from those about the whole of the data (libs2n_data)       *)

let S2N_PPW_HYP_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  REWRITE_TAC[ALLPAIRS; ALL] THEN REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) -> match w with
       Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) ->
         ALL_NONOVERLAPPING_TAC
     | _ -> NO_TAC) ORELSE
   (REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN NONOVERLAPPING_TAC));;

(* ------------------------------------------------------------------------- *)
(* s2n_psk_wipe for the PSK i, after the first i are released: the theorem  *)
(* for a psk in a live block (S2N_PSK_WIPE_BLOCK) with the blocks bl0 that   *)
(* are not those of the blobs, of contents s2n_ppw_cw, and the allocator in  *)
(* the state after the release of the blobs of the first i PSKs.             *)
(* ------------------------------------------------------------------------- *)

let S2N_PPW_CW_STEP_PT = prove
 (`!(cont:int64#num->num) p es i blk.
     (if blk = p then s2n_psk_wiped (s2n_ppw_cw cont p es i blk) (i * es)
      else s2n_ppw_cw cont p es i blk) =
     s2n_ppw_cw cont p es (i + 1) blk`,
  REPEAT GEN_TAC THEN
  MP_TAC(AP_THM (SPEC_ALL S2N_PPW_CW_STEP) `blk:int64#num`) THEN
  REWRITE_TAC[]);;

let S2N_PPW_BLOBS_ADD1 = prove
 (`!c es i. s2n_ppw_blobs c es (i + 1) =
            APPEND (s2n_ppw_blobs c es i) (s2n_psk_wipe_blobs c (i * es))`,
  REWRITE_TAC[GSYM ADD1; s2n_ppw_blobs]);;

let S2N_PPW_WIPE_STEP = prove
 (`!ad an es len i bl0 h (cont:int64#num->num) pc returnaddress stackpointer
    regions align (heap_repr:H->armstate->bool) live alloc free ff sk tga msf
    tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     i < len /\ 168 <= es /\ len * es <= an /\ an < 2 EXP 32 /\
     MEM (ad,an) bl0 /\
     ALL (s2n_blob_freeable (live h)) (s2n_ppw_blobs (cont(ad,an)) es len) /\
     s2n_blobs_distinct (s2n_ppw_blobs (cont(ad,an)) es len) /\
     FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                               (s2n_ppw_blobs (cont(ad,an)) es len)))
            (live h) = bl0 /\
     live (s2n_blobs_free_heap free h (s2n_ppw_blobs (cont(ad,an)) es i)) =
     FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                               (s2n_ppw_blobs (cont(ad,an)) es i)))
            (live h) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 144)),sk + 144]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 144)),sk + 144))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_psk_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = word_add ad (word(i * es)) /\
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
               heap_repr (s2n_blobs_free_heap free h
                           (s2n_ppw_blobs (cont(ad,an)) es i)) s /\
               ALL (\blk. read (memory :> bytes blk) s =
                          s2n_ppw_cw cont (ad,an) es i blk) bl0)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               ALL (\blk. read (memory :> bytes blk) s =
                          s2n_ppw_cw cont (ad,an) es (i + 1) blk) bl0 /\
               heap_repr (s2n_blobs_free_heap free h
                           (s2n_ppw_blobs (cont(ad,an)) es (i + 1))) s /\
               live (s2n_blobs_free_heap free h
                      (s2n_ppw_blobs (cont(ad,an)) es (i + 1))) =
               FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                         (s2n_ppw_blobs (cont(ad,an)) es
                                                        (i + 1))))
                      (live h))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 144)),
                                      sk + 144)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL
   [`ad:int64`; `an:num`; `i * es`; `bl0:(int64#num)list`;
    `s2n_blobs_free_heap (free:H->int64->H) h
       (s2n_ppw_blobs ((cont:int64#num->num)(ad,an)) es i)`;
    `s2n_ppw_cw (cont:int64#num->num) (ad,an) es i`; `pc:num`;
    `returnaddress:int64`; `stackpointer:int64`; `regions:(int64#num)list`;
    `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_PSK_WIPE_BLOCK_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  SUBGOAL_THEN
   `!c i. s2n_psk_wipe_blobs (s2n_ppw_wiped c es i) (i * es) =
          s2n_psk_wipe_blobs c (i * es)`
   (fun th -> REWRITE_TAC[S2N_PPW_CW_ARRAY; th]) THENL
   [ASM_SIMP_TAC[S2N_PPW_BLOBS_KEEP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(live:H->(int64#num)list) h`;
                 `(cont:int64#num->num)(ad,an)`; `es:num`; `i:num`;
                 `len:num`] S2N_PPW_STEP_BLOBS) THEN
  MP_TAC(ISPECL [`(live:H->(int64#num)list) h`;
                 `(cont:int64#num->num)(ad,an)`; `es:num`; `i:num`;
                 `len:num`; `bl0:(int64#num)list`] S2N_PPW_STEP_BL0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `i * es + 168 <= an` ASSUME_TAC THENL
   [SUBGOAL_THEN `(i + 1) * es <= len * es` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_RCANCEL] THEN DISJ1_TAC THEN
      UNDISCH_TAC `i < len` THEN ARITH_TAC;
      MAP_EVERY UNDISCH_TAC [`len * es <= an`; `168 <= es`] THEN
      ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_PPW_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[S2N_PPW_CW_STEP_PT]) THEN
  ASM_REWRITE_TAC[S2N_PPW_BLOBS_ADD1; S2N_PPW_BLOBS_FREE_HEAP_APPEND] THEN
  REWRITE_TAC[S2N_PPW_FILTER_APPEND]);;

(* ------------------------------------------------------------------------- *)
(* s2n_free for the memory of the array (the blob at params + 8, with its    *)
(* fields): the blocks of the list bl, other than the blob's, keep their     *)
(* contents.                                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_PPW_OFFSETS = prove
 (`!p:int64. word_add (word_add p (word 8)) (word 8) = word_add p (word 16) /\
             word_add (word_add p (word 8)) (word 12) = word_add p (word 20) /\
             word_add (word_add p (word 8)) (word 16) = word_add p (word 24)`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let S2N_PPW_NZ = prove
 (`!p:int64 n k. nonoverlapping (p,n) (word 0,1) /\ k < n
                 ==> ~(word_add p (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

let S2N_PPW_FREE_ARRAY = prove
 (`!params data size allocated g bl h cont pc returnaddress stackpointer
    regions align (heap_repr:H->armstate->bool) live alloc free ff sk tga msf
    tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     (data = word 0 ==> size = word 0 /\ allocated = word 0) /\
     (~(data = word 0)
      ==> bit 0 g /\ MEM (data,val allocated) (live h) /\
          val size <= val allocated) /\
     (!x. MEM x bl ==> MEM x (live h)) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 80)),sk + 80]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 80)),sk + 80))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (params,s2n_psk_parameters_size)) regions /\
     ALL (nonoverlapping (params,s2n_psk_parameters_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 80)),sk + 80]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = word_add params (word 8) /\
               read (memory :> bytes64(word_add params (word 8))) s = data /\
               read (memory :> bytes32(word_add params (word 16))) s = size /\
               read (memory :> bytes32(word_add params (word 20))) s =
               allocated /\
               read (memory :> bytes8(word_add params (word 24))) s = g /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes(word_add params (word 8),24)) s = 0 /\
               heap_repr (if data = word 0 then h else free h data) s /\
               live (if data = word 0 then h else free h data) =
               FILTER (\(q,n). ~(q = data)) (live h) /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (FILTER (\(q,n). ~(q = data)) bl))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add params (word 8),24);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 80)),
                                      sk + 80)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS; ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(word_add params (word 8):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PPW_NZ THEN EXISTS_TAC `64` THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  GHOST_INTRO_TAC `mb:int64#num->num`
   `\s:armstate. \x:int64#num. read (memory :> bytes x) s` THEN
  MP_TAC(SPECL
   [`word_add params (word 8):int64`; `data:int64`; `size:int32`;
    `allocated:int32`; `g:byte`;
    `h:H`; `\x:int64#num. if MEM x bl then (cont:int64#num->num) x
                          else (mb:int64#num->num) x`;
    `if data:int64 = word 0 then h:H else (free:H->int64->H) h data`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  REWRITE_TAC[S2N_PPW_OFFSETS] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_PPW_HYP_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_PPW_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC S2N_PPW_CONT_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `if data:int64 = word 0 then h:H
                 else (free:H->int64->H) h data`;
                `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(live:H->(int64#num)list)
      (if data:int64 = word 0 then h:H else (free:H->int64->H) h data) =
    FILTER (\(q,n). ~(q = data)) (live h)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `data:int64 = word 0` THEN ASM_SIMP_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FILTER_ALL THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `data:int64 = word 0`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_PPW_CONT_RESTRICT THEN
  MAP_EVERY EXISTS_TAC
   [`mb:int64#num->num`; `bl:(int64#num)list`;
    `(live:H->(int64#num)list)
       (if data:int64 = word 0 then h:H else (free:H->int64->H) h data)`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* s2n_psk_parameters_init with the contents of a list bl of live blocks.   *)
(* ------------------------------------------------------------------------- *)

let S2N_PPW_INIT = prove
 (`!params bl h cont pc returnaddress stackpointer regions align
    (heap_repr:H->armstate->bool) live alloc free fm ff sk tga msf mmf tlsb
    ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     ~(params = word 0) /\
     (!x. MEM x bl ==> MEM x (live h)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 240)),sk + 240]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 240)),sk + 240))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (params,s2n_psk_parameters_size)) regions /\
     ALL (nonoverlapping (params,s2n_psk_parameters_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 240)),sk + 240]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_psk_parameters_init) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = params /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
               word(pc + s2n_mem_malloc_no_mlock_impl) /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes(params,s2n_psk_parameters_size)) s =
               2 EXP (8 * s2n_psk_parameters__psk_list__element_size) *
               s2n_psk_size /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(params,s2n_psk_parameters_size);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 240)),
                                      sk + 240)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS; ALL] THEN STRIP_TAC THEN
  GHOST_INTRO_TAC `mb:int64#num->num`
   `\s:armstate. \x:int64#num. read (memory :> bytes x) s` THEN
  MP_TAC(SPECL
   [`params:int64`; `h:H`;
    `\x:int64#num. if MEM x bl then (cont:int64#num->num) x
                   else (mb:int64#num->num) x`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `fm:int64`; `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_PSK_PARAMETERS_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_PPW_HYP_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_PPW_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC S2N_PPW_CONT_EXTEND THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC S2N_PPW_CONT_RESTRICT THEN
    MAP_EVERY EXISTS_TAC
     [`mb:int64#num->num`; `bl:(int64#num)list`;
      `(live:H->(int64#num)list) h`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The end of the function, after the PSKs: the facts of the final state     *)
(* about the live blocks.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_PPW_FINAL_LIVE = prove
 (`!(l:(int64#num)list) bs (ad:int64).
     FILTER (\(q,n). ~(q = ad))
            (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data bs)) l) =
     FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data bs) /\ ~(q = ad)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_PPW_FILTER_FILTER] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]);;

let S2N_PPW_CL_FILTER = prove
 (`!s (cont:int64#num->num) ad an es i l.
     ALL (\blk. read (memory :> bytes blk) s =
                s2n_ppw_cw cont (ad,an) es i blk)
         (FILTER (\(q,n). ~(q = ad)) l)
     ==> ALL (\blk. read (memory :> bytes blk) s = cont blk)
             (FILTER (\(q,n). ~(q = ad)) l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`q:int64`; `n:num`] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`q:int64`; `n:num`]) THEN
  ASM_REWRITE_TAC[s2n_ppw_cw] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[MEM_FILTER]) THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
  SIMP_TAC[PAIR_EQ]);;

(* ------------------------------------------------------------------------- *)
(* The invariant of the loop at the iteration i: the registers of the loop   *)
(* (the counter i, params, the array at params + 8 and the slot of the PSK   *)
(* pointer in the frame), the saved registers in the frame, the fields of    *)
(* the array, the GOT and data facts, and the allocator after the release    *)
(* of the blobs of the first i PSKs, with the blocks kept (bl0) of contents  *)
(* s2n_ppw_cw.                                                               *)
(* ------------------------------------------------------------------------- *)

let s2n_ppw_inv = `\i s.
       read X19 s = word i /\ read X20 s = params /\
       read X21 s = word_add params (word 8) /\
       read X22 s = word_add stackpointer (word 296) /\
       read SP s = word_add stackpointer (word 240) /\
       read X29 s = word_add stackpointer (word 240) /\
       read (memory :> bytes64 (word_add stackpointer (word 240))) s =
       x29_init /\
       read (memory :> bytes64 (word_add stackpointer (word 248))) s =
       returnaddress /\
       read (memory :> bytes64 (word_add stackpointer (word 256))) s =
       x19_init /\
       read (memory :> bytes64 (word_add stackpointer (word 264))) s =
       x20_init /\
       read (memory :> bytes64 (word_add stackpointer (word 272))) s =
       x21_init /\
       read (memory :> bytes64 (word_add stackpointer (word 280))) s =
       x22_init /\
       read (memory :> bytes64 (word_add params (word 8))) s = ad /\
       read (memory :> bytes32 (word_add params (word 16))) s = asz /\
       read (memory :> bytes32 (word_add params (word 20))) s = aal /\
       read (memory :> bytes8 (word_add params (word 24))) s = ag /\
       read (memory :> bytes32 (word_add params (word 32))) s = len /\
       read (memory :> bytes32 (word_add params (word 36))) s = es /\
       read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
       read (memory :> bytes64(word(pc + got_free))) s = ff /\
       read (memory :> bytes64(word(pc + got_memset))) s = msf /\
       read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
       read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
       read (memory :> bytes8
              (word(pc + data_s_s2n_stack_traces_enabled))) s = word 0 /\
       read (memory :> bytes64(word(pc + data_s2n_mem_malloc_cb))) s =
       word(pc + s2n_mem_malloc_no_mlock_impl) /\
       read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
       word(pc + s2n_mem_free_no_mlock_impl) /\
       read (memory :> bytes8(word(pc + data_initialized))) s = word 1 /\
       read (memory :> bytes(ea,el)) s = ev /\
       heap_repr (s2n_blobs_free_heap (free:H->int64->H) h
                   (s2n_ppw_blobs c (val(es:int32)) i)) s /\
       ALL (\blk. read (memory :> bytes blk) s =
                  s2n_ppw_cw cont (ad,val(aal:int32)) (val es) i blk)
           (bl0:(int64#num)list) /\
       (live:H->(int64#num)list)
        (s2n_blobs_free_heap free h (s2n_ppw_blobs c (val es) i)) =
       FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                (s2n_ppw_blobs c (val es) i)))
              (live h)`;;

(* ------------------------------------------------------------------------- *)
(* The main proof: the introduction, with c the contents of the array's      *)
(* block and bl0 the live blocks that are not those of the blobs, and the    *)
(* stack with the preserved registers (after the split on params).           *)
(* ------------------------------------------------------------------------- *)

let S2N_PPW_MAIN_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`params:int64`; `ad:int64`; `asz:int32`; `aal:int32`; `ag:byte`;
    `len:int32`; `es:int32`; `h:H`; `cont:int64#num->num`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 304 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  ABBREV_TAC `c = (cont:int64#num->num) (ad,val(aal:int32))` THEN
  ABBREV_TAC
   `bl0 = FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                    (s2n_ppw_blobs c (val(es:int32)) (val(len:int32)))))
                 ((live:H->(int64#num)list) h)` THEN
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

let S2N_PPW_MAIN_STACK_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 304):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 304 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PPW_STACK_BOUND THEN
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

let S2N_PPW_MAIN_SNAP_TAC hh =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                hh; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ALL (\b. EX (contained b) regions) (bl0:(int64#num)list)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PPW_ALL_SUB THEN
    EXISTS_TAC (mk_comb(`live:H->(int64#num)list`,hh)) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  S2N_PPW_SNAPSHOT_TAC `s0:armstate`;;

(* Facts for the call of s2n_array_get in the iteration i                    *)

let S2N_PPW_BODY_FACTS_TAC =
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
   [ASM_REWRITE_TAC[NOT_LT; DE_MORGAN_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add stackpointer (word 296):int64 = word 0)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th =
         `nonoverlapping_modulo (2 EXP 64)
           (val(word_sub stackpointer (word sk):int64),sk + 304) (0,1)`
      then MP_TAC(MATCH_MP
             (REWRITE_RULE[NONOVERLAPPING_CLAUSES] S2N_PPW_NZ)
             (CONJ th (ARITH_RULE `sk + 296 < sk + 304`)))
      else NO_TAC) THEN
    REWRITE_TAC[WORD_ADD; WORD_RULE
     `word_add (word_sub (x:int64) y) (word_add y z) = word_add x z`];
    ALL_TAC];;

(* The blocks kept after s2n_free in the owned regions, for the snapshot of  *)
(* the call of s2n_psk_parameters_init                                       *)

let S2N_PPW_FILT_REGIONS_TAC =
  SUBGOAL_THEN
   `ALL (\b. EX (contained b) regions)
        (FILTER (\(q:int64,n:num). ~(q = ad)) bl0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_PPW_ALL_SUB THEN EXISTS_TAC `bl0:(int64#num)list` THEN
    ASM_REWRITE_TAC[MEM_FILTER] THEN SIMP_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_PSK_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_PSK_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_PPW_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let agt = S2N_SUBROUTINE_SIM_TAC
   (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
    S2N_ARRAY_GET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and wpt = S2N_PPW_SUB_TAC (ex, S2N_PPW_WIPE_STEP)
  and frt = S2N_PPW_SUB_TAC (ex, S2N_PPW_FREE_ARRAY)
  and itt = S2N_PPW_SUB_TAC (ex, S2N_PPW_INIT) in
  let final =
    W(fun (asl,w) -> S2N_PPW_FINAL_STATE_TAC (rand w)) THEN
    ASM_REWRITE_TAC[] in
  let sub_live tm =
    SUBGOAL_THEN
     (vsubst [tm,`i:num`]
       `!x. MEM x bl0
            ==> MEM (x:int64#num)
                    (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                              (s2n_ppw_blobs c (val(es:int32)) i)))
                            ((live:H->(int64#num)list) h))`)
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(live:H->(int64#num)list) h`; `c:num`;
                     `val(es:int32)`; tm; `val(len:int32)`;
                     `bl0:(int64#num)list`] S2N_PPW_STEP_BL0) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] in
  let hf tm =
    vsubst [tm,`i:num`]
     `s2n_blobs_free_heap (free:H->int64->H) h
        (s2n_ppw_blobs c (val(es:int32)) i)` in
  let rest =
    [`pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
     `align:num`; `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
     `alloc:H->num->int64#H`; `free:H->int64->H`] in
  let tail hl cl hh =
    S2N_PPW_DRIVE_TAC
     (S2N_RUN_TAC (ex,
       [layout "s2n_calculate_stacktrace",
        (fun k -> cs [`pc:num`; `read X30 s`] k);
        layout "s2n_free",
        frt ([`params:int64`; `ad:int64`; `asz:int32`;
              `aal:int32`; `ag:byte`; `bl0:(int64#num)list`; hl; cl] @
             rest @
             [`ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `tlsb:int64`;
              `ea:int64`; `el:num`; `ev:num`]);
        layout "s2n_psk_parameters_init",
        (fun k ->
          S2N_PPW_FILT_REGIONS_TAC THEN
          itt ([`params:int64`;
                `FILTER (\(q:int64,n:num). ~(q = ad)) bl0`; hh; cl] @
               rest @
               [`fm:int64`; `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`;
                `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`])
              k)]))
     S2N_PPW_THS in
  let hlen = hf `val(len:int32)` in
  let norm sv c =
    FIRST_X_ASSUM(ASSUME_TAC o
      REWRITE_RULE[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] o check (fun th ->
        is_eq(concl th) &&
        lhand(concl th) = mk_comb(mk_comb(`read:(armstate,int64)component->
                                           armstate->int64`,c),sv))) in
  S2N_PPW_MAIN_INTRO_TAC THEN
  ASM_CASES_TAC `params:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL params: the error report *)
    S2N_PPW_MAIN_STACK_TAC THEN
    SUBGOAL_THEN `!x. MEM x bl0 ==> MEM (x:int64#num)
                                       ((live:H->(int64#num)list) h)`
    ASSUME_TAC THENL
     [EXPAND_TAC "bl0" THEN REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
      ALL_TAC] THEN
    S2N_PPW_MAIN_SNAP_TAC `h:H` THEN
    S2N_PPW_DRIVE_TAC
     (S2N_RUN_TAC (ex,
       [layout "s2n_calculate_stacktrace",
        (fun k -> cs [`pc:num`; `read X30 s`] k)])) S2N_PPW_THS THEN
    final;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(params:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  S2N_PPW_MAIN_STACK_TAC THEN
  SUBGOAL_THEN
   `!x. MEM x bl0 ==> MEM (x:int64#num) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL
   [EXPAND_TAC "bl0" THEN REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add params (word 8):int64 = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      if concl th =
         `nonoverlapping_modulo (2 EXP 64) (val(params:int64),64) (0,1)`
      then ACCEPT_TAC(MATCH_MP
             (REWRITE_RULE[NONOVERLAPPING_CLAUSES] S2N_PPW_NZ)
             (CONJ th (ARITH_RULE `8 < 64`)))
      else NO_TAC);
    ALL_TAC] THEN
  MP_TAC(ISPEC `aal:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `len:int32 = word 0` THENL
   [(* No PSKs: the array's memory is released and the struct initialized *)
    FIRST_X_ASSUM(fun th -> if concl th = `len:int32 = word 0`
                            then SUBST_ALL_TAC th else NO_TAC) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[VAL_WORD_0; s2n_ppw_blobs; MAP; MEM;
                                S2N_PPW_FILTER_T]) THEN
    REWRITE_TAC[VAL_WORD_0; s2n_ppw_blobs; MAP; MEM; s2n_ppw_heap;
                s2n_blobs_free_heap] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `(live:H->(int64#num)list) h = bl0`
      then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
      else NO_TAC) THEN
    S2N_PPW_MAIN_SNAP_TAC `h:H` THEN
    tail `h:H` `cont:int64#num->num`
         `if ad:int64 = word 0 then h:H else (free:H->int64->H) h ad` THEN
    final THEN CONV_TAC NUM_REDUCE_CONV;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(len:int32 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(ad:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  (* The block of the array among the blocks kept, and the bounds *)
  SUBGOAL_THEN `MEM (ad:int64,val(aal:int32)) bl0` ASSUME_TAC THENL
   [EXPAND_TAC "bl0" THEN REWRITE_TAC[MEM_FILTER] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[MEM_MAP] THEN
    FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Const("ALL",_),Abs(_,Comb(Const("~",_),_))),_) -> true
    | _ -> false)) THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `val(len:int32) * val(es:int32) <= val(aal:int32) /\
                ~(es:int32 = word 0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC
       [`val(len:int32) * val(es:int32) <= val(asz:int32)`;
        `val(asz:int32) <= val(aal:int32)`] THEN ARITH_TAC;
      REWRITE_TAC[GSYM VAL_EQ_0] THEN
      UNDISCH_TAC `168 <= val(es:int32)` THEN ARITH_TAC];
    ALL_TAC] THEN
  (* The loop over the PSKs *)
  S2N_PPW_WHILE_UP_TAC `val(len:int32)` `pc + 489628` `pc + 489616`
   s2n_ppw_inv THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0];
    (* From the entry to the first iteration *)
    REWRITE_TAC[s2n_ppw_blobs; s2n_blobs_free_heap; MAP; MEM;
                S2N_PPW_FILTER_T; S2N_PPW_CW_0] THEN
    S2N_PPW_MAIN_SNAP_TAC `h:H` THEN
    ARM_STEPS_TAC ex (1--3) THEN S2N_PC_TAC S2N_PPW_THS THEN
    ARM_STEPS_TAC ex (4--11) THEN S2N_PC_TAC S2N_PPW_THS THEN final;
    (* The iteration i: s2n_array_get and s2n_psk_wipe *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    S2N_PPW_BODY_FACTS_TAC THEN sub_live `i:num` THEN
    S2N_PPW_MAIN_SNAP_TAC (hf `i:num`) THEN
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
         `word_add stackpointer (word 296):int64`; `ad:int64`; `asz:int32`;
         `ag:byte`; `len:int32`; `es:int32`; `pc:num`; `read X30 s`;
         `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
         `ev:num`] 6 THEN
    ARM_STEPS_TAC ex [7] THEN S2N_PC_TAC S2N_PPW_THS THEN
    ARM_STEPS_TAC ex (8--10) THEN norm `s10:armstate` `X0` THEN
    wpt ([`ad:int64`; `val(aal:int32)`; `val(es:int32)`; `val(len:int32)`;
          `i:num`; `bl0:(int64#num)list`; `h:H`; `cont:int64#num->num`] @
         rest @
         [`ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `tlsb:int64`;
          `ea:int64`; `el:num`; `ev:num`]) 11 THEN
    ARM_STEPS_TAC ex [12] THEN
    FIRST_X_ASSUM(ASSUME_TAC o REWRITE_RULE[GSYM WORD_ADD] o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `read X19 s12`)) THEN
    final;
    (* The test of the loop, back to the iteration i *)
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN sub_live `i:num` THEN
    S2N_PPW_MAIN_SNAP_TAC (hf `i:num`) THEN
    ARM_STEPS_TAC ex (1--3) THEN
    S2N_PPW_COUNT_TAC `i:num` THEN
    SUBGOAL_THEN
     `~(val(word_sub (word_zx (len:int32):int64) (word i)) = 0) /\
      i <= val len`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0; GSYM VAL_EQ] THEN
      UNDISCH_TAC `i < val(len:int32)` THEN ARITH_TAC;
      ALL_TAC] THEN
    S2N_PC_TAC[] THEN final;
    (* The test of the loop, to the end: the array's memory and the struct *)
    sub_live `val(len:int32)` THEN
    S2N_PPW_MAIN_SNAP_TAC hlen THEN
    SUBGOAL_THEN (mk_eq(mk_comb(`live:H->(int64#num)list`,hlen),
                        `bl0:(int64#num)list`))
    ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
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
    tail hlen
         `s2n_ppw_cw (cont:int64#num->num) (ad,val(aal:int32))
                     (val(es:int32)) (val(len:int32))`
         (mk_comb(mk_comb(`free:H->int64->H`,hlen),`ad:int64`)) THEN
    final THEN REWRITE_TAC[s2n_ppw_heap] THEN
    ASM_REWRITE_TAC[GSYM S2N_PPW_FINAL_LIVE] THEN
    MATCH_MP_TAC S2N_PPW_CL_FILTER THEN
    MAP_EVERY EXISTS_TAC
     [`val(aal:int32)`; `val(es:int32)`; `val(len:int32)`] THEN
    ASM_REWRITE_TAC[]]);;
