(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_free_spec.ml. The connection is a  *)
(* live block, which the theorems of the callees (heap-aware, with the       *)
(* structures they write apart from the owned regions) cannot have inside.   *)
(* So the proof has two parts:                                               *)
(*                                                                           *)
(*  - Phase 1 (S2N_CF_PHASE1): from the entry to 0x5a07c, before the free of *)
(*    the connection's own block, or to the return with -1 when the          *)
(*    callback of the async operation fails, for any allocator model and a   *)
(*    connection apart from its regions, with the old contracts              *)
(*    (malloc_contract, free_contract). It is simulated with the theorems of *)
(*    the callees as they are (corollaries S2N_CF_FREE ... S2N_CF_CP with    *)
(*    their outcomes merged), keeping the live blocks as one filter of the   *)
(*    initial ones by the addresses freed so far (S2N_CF_CUM_TAC), the       *)
(*    AWS-LC region through a decoder invariant (s2n_cf_dec), and the        *)
(*    managed I/O as a lemma (S2N_CF_IO). The PRF space, the handshake       *)
(*    hashes and the crypto parameters are frozen at s0 as facts about any   *)
(*    later state with the same bytes of their blocks.                       *)
(*                                                                           *)
(*  - The theorem: phase 1 for the model with the connection's block carved  *)
(*    out of the regions (alloc_inblock.ml: ALLOC_IB_MODEL, the contracts by *)
(*    ALLOC_IB_MALLOC_CARVE and ALLOC_IB_FREE_CARVE), its frame widened to   *)
(*    the regions (S2N_CF_FRAME_WIDEN), then the end of the function         *)
(*    (S2N_CF_FIN: s2n_free_object of the connection and the epilogue) in    *)
(*    the model itself, with free_contract from free_contract_ib             *)
(*    (ALLOC_IB_FREE_OLD).                                                   *)
(*                                                                           *)
(* s2n_connection_wipe_keys is used through its keeping variant              *)
(* (s2n_conn_inblock_callees.ml), the validator through its _EMPTY theorem.  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_free_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/s2n_conn_inblock_callees.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_psk_parameters_wipe_proof.ml (copies of the helpers there, with *)
(* the prefix of this file).                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_FRAME_SPLIT_CONV =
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

let S2N_CF_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_CF_FRAME_SPLIT_CONV tm in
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

let S2N_CF_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_CF_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_CF_STACK_BOUND = prove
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

let S2N_CF_STACK_NORM_CONV =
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

let S2N_CF_SNAPSHOT_TAC sv =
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

let S2N_CF_SIDE_TAC =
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
(* (S2N_CF_ASSIGNS_MEMORY_BYTES), so that MAYCHANGE_REGIONS_SUBSUMED         *)
(* applies; S2N_CF_SUBSUMED_TAC and S2N_CF_REBASE_TAC are                    *)
(* ALLOC_SUBSUMED_TAC and ALLOC_REBASE_TAC of utils/alloc_call.ml with that  *)
(* case; then the snapshot of the allocator across the stores of the         *)
(* function and the calls (S2N_CF_SUB_TAC: the call of the function of       *)
(* subth after the bl at step n - 1, with the arguments ilist of subth, in   *)
(* which s is the state before the call).                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_ASSIGNS_COMPOSE_EQ = prove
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

let S2N_CF_ASSIGNS_MEMORY_BYTES = prove
 (`(!a:int64. ASSIGNS (memory :> bytes64 a) =
              ASSIGNS (memory :> bytes(a,8))) /\
   (!a:int64. ASSIGNS (memory :> bytes32 a) =
              ASSIGNS (memory :> bytes(a,4))) /\
   (!a:int64. ASSIGNS (memory :> bytes128 a) =
              ASSIGNS (memory :> bytes(a,16)))`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC S2N_CF_ASSIGNS_COMPOSE_EQ THEN
  REWRITE_TAC[ASSIGNS_BYTES64; ASSIGNS_BYTES32; ASSIGNS_BYTES128]);;

let S2N_CF_SUBSUMED_LEAF_TAC =
  ALLOC_SUBSUMED_LEAF_TAC ORELSE
  (GEN_REWRITE_TAC LAND_CONV [S2N_CF_ASSIGNS_MEMORY_BYTES] THEN
   ALLOC_SUBSUMED_LEAF_TAC);;

let S2N_CF_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_CF_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CF_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_CF_SUBSUMED_TAC idem_th) in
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

let S2N_CF_SNAPSHOT_FRAME_TAC =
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
      | _ -> failwith "S2N_CF_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_CF_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_CF_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_CF_FINAL_STATE_TAC sv =
  S2N_CF_IDEMPOT_TAC THEN
  S2N_CF_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_CF_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

let S2N_CF_SUB_HOOK_TAC (pre:tactic) (execth,subth) =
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
    S2N_CF_IDEMPOT_TAC THEN
    S2N_CF_SNAPSHOT_UPDATE_TAC sv THEN pre THEN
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
        S2N_CF_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_CF_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_CF_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_CF_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_CF_SUB_TAC = S2N_CF_SUB_HOOK_TAC ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml, with the addresses relative   *)
(* to registers normalized in the precondition and postcondition but not in  *)
(* the frame, so that the stack region keeps the form that the frame of the  *)
(* caller contains (ALLOC_CONTAINED_TAC); copied from                        *)
(* s2n_connection_wipe_all_keyshares_proof.ml.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl = SPECL ilist subth in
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
            "S2N_CF_SIM_TAC: could not discharge the precondition"));;

(* ------------------------------------------------------------------------- *)
(* S2N_RUN_TAC of common.ml with a list of addresses at which to stop (the   *)
(* ends of the lemmas for parts of the function).                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_RUN_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_CF_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_CF_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith ("S2N_CF_RUN_TAC: no decoding at "^string_of_int n) in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs,stops) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         (if mem n stops then ALL_TAC
          else if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_CF_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_CF_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the allocator's live blocks after frees, kept as a filter of the  *)
(* initial live blocks by the list of the addresses freed so far; the        *)
(* distinctness of the addresses freed, taken one call at a time; fields of  *)
(* blocks from their contents; the representations of the PRF space, the     *)
(* handshake hashes and the crypto parameters at a later state.              *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_ENSURES_PREPOST = prove
 (`!P Q C P' Q'.
     ensures arm P Q C
     ==> (!s. P' s ==> P s) /\ (!s. Q s ==> Q' s) ==> ensures arm P' Q' C`,
  MESON_TAC[ENSURES_PREPOSTCONDITION_THM]);;

let S2N_CF_ALL_FILTER = prove
 (`!P Q (l:A list). ALL P l ==> ALL P (FILTER Q l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; FILTER] THEN
  STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[ALL]);;

let S2N_CF_FILTER_AND = prove
 (`!P Q (l:A list). FILTER P (FILTER Q l) = FILTER (\x. Q x /\ P x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER] THEN
  MAP_EVERY ASM_CASES_TAC [`(Q:A->bool) h`; `(P:A->bool) h`] THEN
  ASM_REWRITE_TAC[FILTER]);;

let S2N_CF_FILTER_NEXT = prove
 (`!(l:(int64#num)list) A F.
     FILTER (\(q,n). ~MEM q F) (FILTER (\(q,n). ~MEM q A) l) =
     FILTER (\(q,n). ~MEM q (APPEND A F)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CF_FILTER_AND] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; MEM_APPEND] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC TAUT);;

let S2N_CF_FILTER_NEXT1 = prove
 (`!(l:(int64#num)list) A d.
     FILTER (\(q,n). ~(q = d)) (FILTER (\(q,n). ~MEM q A) l) =
     FILTER (\(q,n). ~MEM q (APPEND A [d])) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM S2N_CF_FILTER_NEXT; MEM]);;

let S2N_CF_FILTER_NIL = prove
 (`!l:(int64#num)list. FILTER (\(q,n). ~MEM q []) l = l`,
  GEN_TAC THEN MATCH_MP_TAC FILTER_ALL THEN
  REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM; MEM]);;

let S2N_CF_MEM_FILTER = prove
 (`!(l:(int64#num)list) A d n.
     MEM (d,n) l /\ ~MEM d A ==> MEM (d,n) (FILTER (\(q,n). ~MEM q A) l)`,
  REWRITE_TAC[MEM_FILTER] THEN SIMP_TAC[]);;

let S2N_CF_FREEABLE_FILTER = prove
 (`!(l:(int64#num)list) A v.
     s2n_blob_freeable l v /\
     (~(s2n_blobv_data v = word 0) ==> ~MEM (s2n_blobv_data v) A)
     ==> s2n_blob_freeable (FILTER (\(q,n). ~MEM q A) l) v`,
  REWRITE_TAC[s2n_blob_freeable; MEM_FILTER] THEN MESON_TAC[]);;

(* The live blocks after a free of a live block or of NULL                   *)

let S2N_CF_LIVE_FREE = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s p.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (p = word 0 \/ ?n. MEM (p,n) (live h))
     ==> live(free h p) = FILTER (\(q,n). ~(q = p)) (live h)`,
  REWRITE_TAC[allocator_model] THEN MESON_TAC[]);;

let S2N_CF_LIVE_NOFREE = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s
     ==> FILTER (\(q,n). ~(q = word 0)) (live h) = live h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FILTER_ALL THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN SIMP_TAC[]);;

let S2N_CF_LIVE_COND = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s p.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (p = word 0 \/ ?n. MEM (p,n) (live h))
     ==> live(if p = word 0 then h else free h p) =
         FILTER (\(q,n). ~(q = p)) (live h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[S2N_CF_LIVE_NOFREE]; ASM_MESON_TAC[S2N_CF_LIVE_FREE]]);;

(* The addresses freed, one call at a time: those of a call are not among    *)
(* those freed before (unless NULL)                                          *)

let S2N_CF_PW_NEXT1 = prove
 (`!(A:int64 list) d B.
     PAIRWISE (\p q. p = word 0 \/ ~(p = q)) (APPEND A (CONS d B))
     ==> (~(d = word 0) ==> ~MEM d A) /\
         PAIRWISE (\p q. p = word 0 \/ ~(p = q)) (APPEND (APPEND A [d]) B)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM APPEND_ASSOC; APPEND] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[PAIRWISE_APPEND; ALL]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `d:int64`) THEN
  ASM_CASES_TAC `MEM (d:int64) A` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:int64`) THEN REWRITE_TAC[MEM]);;

let S2N_CF_PW_NEXTL = prove
 (`!(A:int64 list) L B.
     PAIRWISE (\p q. p = word 0 \/ ~(p = q)) (APPEND A (APPEND L B))
     ==> ALL (\d. ~(d = word 0) ==> ~MEM d A) L /\
         PAIRWISE (\p q. p = word 0 \/ ~(p = q)) L /\
         PAIRWISE (\p q. p = word 0 \/ ~(p = q)) (APPEND (APPEND A L) B)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM APPEND_ASSOC] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[PAIRWISE_APPEND; ALL_APPEND]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `d:int64` THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPECL [`d:int64`; `d:int64`] o check (fun th ->
    is_forall(concl th) && free_in `A:int64 list` (concl th))) THEN
  REWRITE_TAC[MEM_APPEND] THEN ASM_REWRITE_TAC[]);;

(* A 64-bit field at an offset of a block, from the contents of the block    *)

let S2N_CF_BYTES64_IN = prove
 (`!(a:int64) n k s c.
     read (memory :> bytes(a,n)) s = c /\ k + 8 <= n
     ==> read (memory :> bytes64(word_add a (word k))) s =
         word(c DIV 2 EXP (8 * k) MOD 2 EXP 64)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
    ASSUME_TAC) THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[READ_BYTES_DIV] THEN
  REWRITE_TAC[ARITH_RULE `2 EXP 64 = 2 EXP (8 * 8)`; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_CF_BYTES_SUB = prove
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

let S2N_CF_BYTES64_SAME = prove
 (`!(a:int64) n k s s'.
     k + 8 <= n /\
     read (memory :> bytes(a,n)) s' = read (memory :> bytes(a,n)) s
     ==> read (memory :> bytes64(word_add a (word k))) s' =
         read (memory :> bytes64(word_add a (word k))) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `k:num`; `8`; `s:armstate`;
                `s':armstate`] S2N_CF_BYTES_SUB) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bytes64; asword; through; read; READ_COMPONENT_COMPOSE] THEN
  SIMP_TAC[]);;

(* The representations at a later state with the same bytes, for a later     *)
(* region m' of AWS-LC in which the contexts still have their relation       *)

let S2N_CF_HMAC_MOVE = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m m' st c1 c2 c3 c4 s s'.
     s2n_hmac_ctxs_gcc13_O2 pc mdr m st c1 c2 c3 c4 s /\
     read (memory :> bytes(st,224)) s' = read (memory :> bytes(st,224)) s /\
     mdr m' c1 0 [] /\ mdr m' c2 0 [] /\ mdr m' c3 0 [] /\ mdr m' c4 0 []
     ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m' st c1 c2 c3 c4 s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`st:int64`; `224`] S2N_CF_BYTES64_SAME) THEN
  DISCH_THEN(fun th -> MAP_EVERY (fun k ->
    MP_TAC(CONV_RULE NUM_REDUCE_CONV
     (SPECL [mk_small_numeral k; `s:armstate`; `s':armstate`] th)))
    [16; 48; 72; 104; 128; 160; 184; 216]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[]);;

let S2N_CF_HASHES_MOVE = prove
 (`!pc (mdr:num->int64->num->byte list->bool) m m' hs ctx s s'.
     s2n_handshake_hashes_live_gcc13_O2 pc mdr m hs ctx s /\
     read (memory :> bytes(hs,496)) s' = read (memory :> bytes(hs,496)) s /\
     ALL (\c. mdr m' c 0 []) (s2n_handshake_hashes_ctxs_gcc13_O2 ctx)
     ==> s2n_handshake_hashes_live_gcc13_O2 pc mdr m' hs ctx s'`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[s2n_handshake_hashes_live_gcc13_O2;
              s2n_handshake_hash_live_gcc13_O2;
              s2n_handshake_hashes_ctxs_gcc13_O2; ALL] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!k. k + 8 <= 496
        ==> read (memory :> bytes64(word_add hs (word k))) s' =
            read (memory :> bytes64(word_add hs (word k))) s`
   (fun th -> SIMP_TAC[th; ARITH]) THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CF_BYTES64_SAME THEN
    EXISTS_TAC `496` THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* A list of the elements of another                                         *)

let S2N_CF_ALL_FILTER_SUB = prove
 (`!(P:A->bool) l l'. ALL P l /\ (!x. MEM x l' ==> MEM x l) ==> ALL P l'`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* s2n_free_object(pdata, size) for a non-NULL pdata holding data, NULL or   *)
(* the live block (data,size), with s2n-tls initialized: the two outcomes in *)
(* one, with the frame of the release.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_HYP_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  REWRITE_TAC[ALLPAIRS; ALL] THEN REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) -> match w with
       Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) ->
         ALL_NONOVERLAPPING_TAC
     | _ -> NO_TAC) ORELSE
   (REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN NONOVERLAPPING_TAC));;

let S2N_CF_FREE_OBJECT = prove
 (`!pdata size data h cont pc returnaddress stackpointer regions align
    (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ~(pdata = word 0) /\
     (~(data = word 0) ==> MEM (data,val size) (live h)) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 112)),sk + 112]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (pdata,8)) regions /\
     ALL (nonoverlapping (pdata,8))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 112)),sk + 112]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free_object) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = pdata /\ read W1 s = size /\
               read (memory :> bytes64 pdata) s = data /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               heap_repr (if data = word 0 then h else free h data) s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (live(if data = word 0 then h else free h data)) /\
               live(if data = word 0 then h else free h data) =
               FILTER (\(q,n). ~(q = data)) (live h))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(pdata,8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 112)),
                                      sk + 112)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS; ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL
   [`pdata:int64`; `size:int32`; `data:int64`; `word 1:byte`; `h:H`;
    `cont:int64#num->num`;
    `if data = word 0 then h:H else (free:H->int64->H) h data`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_FREE_OBJECT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV WORD_RED_CONV) THEN REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    S2N_CF_HYP_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL [ALL_TAC; ASSUME_TAC th]) THENL
   [COND_CASES_TAC THEN REWRITE_TAC[SUBSUMED_REFL] THEN
    W(fun (asl,w) ->
      S2N_CF_SUBSUMED_TAC (S2N_CF_FRAME_IDEMPOT_RULE (rand w)));
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_CF_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                  `s:armstate`; `data:int64`] S2N_CF_LIVE_COND) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_CASES_TAC `data:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `val(size:int32)` THEN ASM_MESON_TAC[];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC S2N_CF_ALL_FILTER THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `data:int64 = word 0` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th =
      `data:int64 = word 0`)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[]) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                  `s:armstate`] S2N_CF_LIVE_NOFREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_cond o concl))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The managed I/O, from 0x59f30 (after s2n_handshake_hashes_free) to the    *)
(* merge point 0x59f48: x19 saved at sp + 16 and loaded with conn, and for   *)
(* each of bits 8 and 7 of the flags word fw that is set the context (at     *)
(* conn + 72, resp. conn + 64) freed by s2n_free_object, the callback        *)
(* pointer (at conn + 56, resp. conn + 48) cleared and the bit cleared. The  *)
(* allocator, with the cumulative form of the live blocks (a filter of the   *)
(* live blocks of h0 by the addresses freed before, A), ends with the two    *)
(* addresses (or NULL) appended to A.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_EXEC = S2N_TLS_GCC13_O2_EXEC ["s2n_connection_free";
                                         "plt_tls_get_addr"];;

let S2N_CF_NZ = prove
 (`!p:int64 n k. nonoverlapping (p,n) (word 0,1) /\ k < n
                 ==> ~(word_add p (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The pointers conn + k (k < 4280) into the connection are not NULL         *)

let S2N_CF_NZ_TAC conn ks =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [conn; `4280`; mk_small_numeral k] S2N_CF_NZ) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC) ks;;

let S2N_CF_IO_STMT =
 `!conn fw rctx sctx x19v A B h0 h cont pc sp regions align
   (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 sp /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     live h = FILTER (\(q,n). ~MEM q A) (live h0) /\
     PAIRWISE (\p q. p = word 0 \/ ~(p = q))
      (APPEND A (CONS (if bit 8 fw then rctx else word 0)
                 (CONS (if bit 7 fw then sctx else word 0) B))) /\
     (bit 8 fw /\ ~(rctx = word 0) ==> MEM (rctx,12) (live h0)) /\
     (bit 7 fw /\ ~(sctx = word 0) ==> MEM (sctx,12) (live h0)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub sp (word(sk + 112)),sk + 112; word_add sp (word 16),8]
      regions /\
     ALL (nonoverlapping (word_sub sp (word(sk + 112)),sk + 112))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; word_add sp (word 16),8] /\
     ALL (nonoverlapping (word_add sp (word 16),8))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; word_sub sp (word(sk + 112)),sk + 112;
       word_add sp (word 16),8]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x59f30) /\
               read SP s = sp /\
               read X19 s = x19v /\
               read (memory :> bytes64(word_add sp (word 40))) s = conn /\
               read (memory :> bytes32 conn) s = fw /\
               read (memory :> bytes64(word_add conn (word s2n_cf_rctx))) s =
               rctx /\
               read (memory :> bytes64(word_add conn (word s2n_cf_sctx))) s =
               sctx /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = word(pc + 0x59f48) /\
               read SP s = sp /\
               read X19 s = conn /\
               read (memory :> bytes64(word_add sp (word 16))) s = x19v /\
               (?h'. heap_repr h' s /\
                     ALL (\blk. read (memory :> bytes blk) s = cont blk)
                         (live h') /\
                     live h' =
                     FILTER (\(q,n). ~MEM q
                       (APPEND (APPEND A [if bit 8 fw then rctx else word 0])
                               [if bit 7 fw then sctx else word 0]))
                       (live h0)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X30] ,,
           MAYCHANGE [memory :> bytes(conn,4);
                      memory :> bytes(word_add conn (word 48),32);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_add sp (word 16),8);
                      memory :> bytes(word_sub sp (word(sk + 112)),
                                      sk + 112)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* A path: run, with the branches that the simulation leaves open resolved   *)
(* by S2N_PC_TAC with ths (as S2N_CWK_DRIVE_TAC)                             *)

let S2N_CF_DRIVE_TAC run ths =
  let rec loop n =
    if n = 0 then ALL_TAC else
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let pcv = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = pct) asl))) in
      if is_cond pcv then S2N_PC_TAC ths THEN run THEN loop (n - 1)
      else ALL_TAC) in
  run THEN loop 20;;

let S2N_CF_VALUE asl c sv =
  let l = mk_comb(c,sv) in
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l)
                     asl)));;

let S2N_CF_SNAP_HEAP asl =
  let th = snd(find (is_alloc_snapshot o concl o snd) asl) in
  rand(rator(rator(rator(concl th))));;

let S2N_CF_STATE k = mk_var("s"^string_of_int(k-1),`:armstate`);;

(* The 32-bit argument register W1 from X1 at the state sv                   *)

let S2N_CF_W1_TAC sv =
  W(fun (asl,_) ->
    let x1 = S2N_CF_VALUE asl `read X1` sv in
    let tm = vsubst [sv,`s:armstate`; x1,`x:int64`]
               `read W1 s = word_zx (x:int64):int32` in
    SUBGOAL_THEN tm (ASSUME_TAC o CONV_RULE(RAND_CONV WORD_REDUCE_CONV))
    THENL
     [ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                      READ_ZEROTOP_32];
      ALL_TAC]);;

(* s2n_free_object of a managed I/O context (12 bytes)                       *)

let S2N_CF_FREE_OBJECT12 =
  GEN `pdata:int64`
   (CONV_RULE(ONCE_DEPTH_CONV WORD_REDUCE_CONV)
     (SPECL [`pdata:int64`; `word 12:int32`] S2N_CF_FREE_OBJECT));;

let S2N_CF_MEMREAD64 asl a sv =
  rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
    (match lhs(concl th) with
       Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
            Comb(Const("bytes64",_),a'))),s) -> a' = a && s = sv
     | _ -> false)) asl)));;

let S2N_CF_IOFREE_TAC k =
  let sv = S2N_CF_STATE k in
  S2N_CF_W1_TAC sv THEN
  W(fun (asl,w) ->
    let x0 = S2N_CF_VALUE asl `read X0` sv and hh = S2N_CF_SNAP_HEAP asl in
    let data = S2N_CF_MEMREAD64 asl x0 sv in
    let memtm = vsubst [data,`d:int64`; hh,`hh:H`]
     `~(d = word 0) ==> MEM (d:int64,12) ((live:H->(int64#num)list) hh)` in
    SUBGOAL_THEN memtm ASSUME_TAC THENL
     [DISCH_TAC THEN ASM_REWRITE_TAC[S2N_CF_FILTER_NEXT1] THEN
      MATCH_MP_TAC S2N_CF_MEM_FILTER THEN
      REWRITE_TAC[MEM_APPEND; MEM] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    S2N_CF_SUB_TAC (S2N_CF_EXEC, S2N_CF_FREE_OBJECT12)
     [x0; data; hh; `cont:int64#num->num`; `pc:num`; `read X30 s`;
      `read SP s`; `regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
      `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] k);;

let S2N_CF_IO_RUN_TAC =
  S2N_CF_RUN_TAC (S2N_CF_EXEC, [layout "s2n_free_object", S2N_CF_IOFREE_TAC],
                  [0x59f48]);;

let S2N_CF_BIT7_LEMMA = prove
 (`!x:int32. bit 7 (word_and x (word 4294967039)) <=> bit 7 x`,
  BITBLAST_TAC);;

(* The end of a path: the frame and the snapshot at the final state          *)

let S2N_CF_FINAL_TAC =
  W(fun (asl,w) -> S2N_CF_FINAL_STATE_TAC (rand w)) THEN
  ASM_REWRITE_TAC[];;

(* FILTER (q <> word 0) (live H) = live H for the states H represented,      *)
(* with the live blocks rewritten by the equations among the assumptions     *)

let S2N_CF_NOFREE_TAC =
  ASSUM_LIST(fun ths ->
    let model = find (fun th -> match strip_comb(concl th) with
        Const("allocator_model",_),[_;_;_;_;_;_] -> true | _ -> false) ths in
    let _,args = strip_comb(concl model) in
    let rg = el 0 args and al = el 1 args and hr = el 2 args
    and lv = el 3 args and ac = el 4 args and fr = el 5 args in
    let leqs = filter (fun th -> is_eq(concl th) &&
      (match lhs(concl th) with Comb(lv',_) -> lv' = lv | _ -> false)) ths in
    let nf = mapfilter (fun th -> match concl th with
        Comb(Comb(hr',hx),sx) when hr' = hr ->
          MP (SPECL [rg;al;hr;lv;ac;fr;hx;sx] S2N_CF_LIVE_NOFREE)
             (CONJ model th)
      | _ -> failwith "") ths in
    REWRITE_TAC(map (REWRITE_RULE leqs) nf));;

(* The live blocks at the end, from those after each call and the            *)
(* cumulative form at the start (live h = FILTER ... (live h0))              *)

let S2N_CF_LIVE_END_TAC =
  REWRITE_TAC[GSYM S2N_CF_FILTER_NEXT1] THEN ASM_REWRITE_TAC[] THEN
  S2N_CF_NOFREE_TAC;;

let S2N_CF_IO_END_TAC =
  S2N_CF_FINAL_TAC THEN
  W(fun (asl,w) -> EXISTS_TAC (S2N_CF_SNAP_HEAP asl)) THEN
  ASM_REWRITE_TAC[] THEN S2N_CF_LIVE_END_TAC;;

let S2N_CF_IO_TAC =
  REPEAT GEN_TAC THEN
  MAP_EVERY ASM_CASES_TAC [`bit 8 (fw:int32)`; `bit 7 (fw:int32)`] THEN
  ASM_REWRITE_TAC[ALLPAIRS; ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  (SUBGOAL_THEN `~(conn:int64 = word 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `4280`; `0`] S2N_CF_NZ) THEN
    ASM_REWRITE_TAC[WORD_ADD_0; ARITH];
    ALL_TAC] THEN
  S2N_CF_NZ_TAC `conn:int64` [64; 72] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP S2N_CF_PW_NEXT1 o check (fun th ->
    match concl th with Comb(Comb(Const("PAIRWISE",_),_),_) -> true
                      | _ -> false)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (MP_TAC o CONJUNCT1 o MATCH_MP S2N_CF_PW_NEXT1)) THEN
  DISCH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MEM_APPEND; MEM; DE_MORGAN_THM]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_CF_SNAPSHOT_TAC `s0:armstate` THEN
  S2N_CF_DRIVE_TAC S2N_CF_IO_RUN_TAC
   [VAL_EQ_0; WORD_ZX_ZX_32_64; S2N_CF_BIT7_LEMMA] THEN
  S2N_CF_IO_END_TAC);;

let S2N_CF_IO = prove(S2N_CF_IO_STMT, S2N_CF_IO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The fields of a blob from the number v of its 24 bytes                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_BLOB_FIELDS = prove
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

(* The live blocks after a call: those of h, or of h with the block at d     *)
(* freed, are FILTER (q <> d) (live h) (also for d = word 0), from the       *)
(* post of the callee for d not NULL                                         *)

let S2N_CF_LIVE_POST_TAC d =
  let dz = mk_eq(d,`word 0:int64`) in
  let is_live_imp th =
    is_imp(concl th) &&
    (let c = rand(concl th) in is_eq c &&
     (match lhs c with Comb(Var("live",_),_) -> true | _ -> false)) in
  ASM_CASES_TAC dz THENL
   [FIRST_ASSUM(fun th -> if concl th = dz
      then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN S2N_CF_NOFREE_TAC;
    REPEAT(FIRST_X_ASSUM(MP_TAC o check is_live_imp)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]];;

(* ------------------------------------------------------------------------- *)
(* s2n_free for a blob, given by the number v of its 24 bytes at b, that     *)
(* s2n_blob_freeable covers, with the contents of all the live blocks        *)
(* before (as S2N_CWK_FREE of s2n_connection_wipe_keys_proof.ml).            *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_FREE = prove
 (`!b v h cont pc returnaddress stackpointer regions align
    (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ~(b = word 0) /\ s2n_blob_freeable (live h) v /\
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
     ALL (nonoverlapping (b,24)) regions /\
     ALL (nonoverlapping (b,24))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 80)),sk + 80]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = b /\
               read (memory :> bytes(b,24)) s = v /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes(b,24)) s = 0 /\
               heap_repr (if s2n_blobv_data v = word 0 then h
                          else free h (s2n_blobv_data v)) s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (live(if s2n_blobv_data v = word 0 then h
                         else free h (s2n_blobv_data v))) /\
               live(if s2n_blobv_data v = word 0 then h
                    else free h (s2n_blobv_data v)) =
               FILTER (\(q,n). ~(q = s2n_blobv_data v)) (live h))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(b,24);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 80)),
                                      sk + 80)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS; ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `(s2n_blobv_data v = word 0
     ==> s2n_blobv_size v = word 0 /\ s2n_blobv_alloc v = word 0) /\
    (~(s2n_blobv_data v = word 0)
     ==> bit 0 (s2n_blobv_flags v) /\
         MEM (s2n_blobv_data v,val(s2n_blobv_alloc v))
             ((live:H->(int64#num)list) h) /\
         val(s2n_blobv_size v) <= val(s2n_blobv_alloc v))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[s2n_blob_freeable] o check (fun th ->
      match concl th with
        Comb(Comb(Const("s2n_blob_freeable",_),_),_) -> true
      | _ -> false)) THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`b:int64`; `s2n_blobv_data v`; `s2n_blobv_size v`; `s2n_blobv_alloc v`;
    `s2n_blobv_flags v`; `h:H`; `cont:int64#num->num`;
    `if s2n_blobv_data v = word 0 then h:H
     else (free:H->int64->H) h (s2n_blobv_data v)`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_CF_HYP_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_CF_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_CF_BLOB_FIELDS o
      check (fun th -> is_eq(concl th) &&
                       lhand(concl th) = `read (memory :> bytes(b,24)) s`))
    THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(live:H->(int64#num)list)
        (if s2n_blobv_data v = word 0 then h
         else free h (s2n_blobv_data v)) =
      FILTER (\(q,n). ~(q = s2n_blobv_data v)) (live h)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC S2N_CF_LIVE_COND THEN
      MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
        `s:armstate`] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `s2n_blobv_data v = word 0` THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[];
      MATCH_MP_TAC S2N_CF_ALL_FILTER THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  S2N_CF_LIVE_POST_TAC `s2n_blobv_data v`);;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_free for a non-NULL stuffer at st, its blob t (24 bytes) and  *)
(* its flags byte f, with the blob freeable if the stuffer is alloced        *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_STUFFER = prove
 (`!st t f h cont pc returnaddress stackpointer regions align
    (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ~(st = word 0) /\ (bit 0 f ==> s2n_blob_freeable (live h) t) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 112)),sk + 112]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (st,40)) regions /\
     ALL (nonoverlapping (st,40))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 112)),sk + 112]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = st /\
               read (memory :> bytes(st,24)) s = t /\
               read (memory :> bytes8(word_add st (word 36))) s = f /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes(st,40)) s = 0 /\
               heap_repr (if bit 0 f /\ ~(s2n_blobv_data t = word 0)
                          then free h (s2n_blobv_data t) else h) s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (live(if bit 0 f /\ ~(s2n_blobv_data t = word 0)
                         then free h (s2n_blobv_data t) else h)) /\
               live(if bit 0 f /\ ~(s2n_blobv_data t = word 0)
                    then free h (s2n_blobv_data t) else h) =
               FILTER (\(q,n). ~(q = (if bit 0 f then s2n_blobv_data t
                                      else word 0))) (live h))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(st,40);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 112)),
                                      sk + 112)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS; ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `bit 0 (f:byte)
    ==> (s2n_blobv_data t = word 0
         ==> s2n_blobv_size t = word 0 /\ s2n_blobv_alloc t = word 0) /\
        (~(s2n_blobv_data t = word 0)
         ==> bit 0 (s2n_blobv_flags t) /\
             MEM (s2n_blobv_data t,val(s2n_blobv_alloc t))
                 ((live:H->(int64#num)list) h) /\
             val(s2n_blobv_size t) <= val(s2n_blobv_alloc t))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
      lhand(concl th) = `bit 0 (f:byte)`)) THEN
    REWRITE_TAC[s2n_blob_freeable] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`st:int64`; `s2n_blobv_data t`; `s2n_blobv_size t`; `s2n_blobv_alloc t`;
    `s2n_blobv_flags t`; `f:byte`; `h:H`; `cont:int64#num->num`;
    `if bit 0 (f:byte) /\ ~(s2n_blobv_data t = word 0)
     then (free:H->int64->H) h (s2n_blobv_data t) else h`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_STUFFER_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [S2N_CF_HYP_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_CF_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_CF_BLOB_FIELDS o
      check (fun th -> is_eq(concl th) &&
                       lhand(concl th) = `read (memory :> bytes(st,24)) s`))
    THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_CF_ALL_FILTER_SUB THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                  `s:armstate`; `s2n_blobv_data t`] S2N_CF_LIVE_FREE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `val(s2n_blobv_alloc t)` THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `bit 0 (f:byte)`)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[MEM_FILTER] THEN
    SIMP_TAC[FORALL_PAIR_THM];
    ALL_TAC] THEN
  ASM_CASES_TAC `bit 0 (f:byte)` THENL
   [ASM_REWRITE_TAC[] THEN S2N_CF_LIVE_POST_TAC `s2n_blobv_data t`;
    FIRST_ASSUM(fun th -> if concl th = `~bit 0 (f:byte)`
      then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN S2N_CF_NOFREE_TAC]);;

(* ------------------------------------------------------------------------- *)
(* s2n_client_hello_free_raw_message for a non-NULL client_hello whose raw   *)
(* message is the freeable blob u                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_CHRAW = prove
 (`!chl u h cont pc returnaddress stackpointer regions align
    (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ~(chl = word 0) /\ s2n_blob_freeable (live h) u /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 112)),sk + 112]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 112)),sk + 112))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (chl,s2n_client_hello_size)) regions /\
     ALL (nonoverlapping (chl,s2n_client_hello_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 112)),sk + 112]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_client_hello_free_raw_message) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = chl /\
               read (memory :> bytes(chl,24)) s = u /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               heap_repr (if s2n_blobv_data u = word 0 then h
                          else free h (s2n_blobv_data u)) s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (live(if s2n_blobv_data u = word 0 then h
                         else free h (s2n_blobv_data u))) /\
               live(if s2n_blobv_data u = word 0 then h
                    else free h (s2n_blobv_data u)) =
               FILTER (\(q,n). ~(q = s2n_blobv_data u)) (live h))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(chl,24);
                      memory :> bytes(word_add chl
                        (word s2n_client_hello__extensions__raw__data),8);
                      memory :> bytes(word_add chl
                        (word s2n_client_hello__cipher_suites__data),8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 112)),
                                      sk + 112)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS; ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `(s2n_blobv_data u = word 0
     ==> s2n_blobv_size u = word 0 /\ s2n_blobv_alloc u = word 0) /\
    (~(s2n_blobv_data u = word 0)
     ==> bit 0 (s2n_blobv_flags u) /\
         MEM (s2n_blobv_data u,val(s2n_blobv_alloc u))
             ((live:H->(int64#num)list) h) /\
         val(s2n_blobv_size u) <= val(s2n_blobv_alloc u))`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[s2n_blob_freeable] o check (fun th ->
      match concl th with
        Comb(Comb(Const("s2n_blob_freeable",_),_),_) -> true
      | _ -> false)) THEN
    CONV_TAC TAUT;
    ALL_TAC] THEN
  MP_TAC(SPECL
   [`chl:int64`; `s2n_blobv_data u`; `s2n_blobv_size u`;
    `s2n_blobv_alloc u`; `s2n_blobv_flags u`; `h:H`; `cont:int64#num->num`;
    `if s2n_blobv_data u = word 0 then h:H
     else (free:H->int64->H) h (s2n_blobv_data u)`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_CLIENT_HELLO_FREE_RAW_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    S2N_CF_HYP_TAC;
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_CF_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_CF_BLOB_FIELDS o
      check (fun th -> is_eq(concl th) &&
                       lhand(concl th) = `read (memory :> bytes(chl,24)) s`))
    THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(live:H->(int64#num)list)
        (if s2n_blobv_data u = word 0 then h
         else free h (s2n_blobv_data u)) =
      FILTER (\(q,n). ~(q = s2n_blobv_data u)) (live h)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC S2N_CF_LIVE_COND THEN
      MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
        `s:armstate`] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `s2n_blobv_data u = word 0` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `val(s2n_blobv_alloc u)` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC S2N_CF_ALL_FILTER THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  S2N_CF_LIVE_POST_TAC `s2n_blobv_data u`);;

(* ------------------------------------------------------------------------- *)
(* s2n_psk_parameters_wipe for non-NULL params, with the contents of all the *)
(* live blocks before and the live blocks after as one filter                *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_FILTER_MEM_ONE = prove
 (`!(L:int64 list) ad (l:(int64#num)list).
     FILTER (\(q,n). ~MEM q L /\ ~(q = ad)) l =
     FILTER (\(q,n). ~MEM q (APPEND L [ad])) l`,
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; MEM_APPEND; MEM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[DE_MORGAN_THM]);;

let S2N_CF_PSKW_STMT =
  let th = S2N_PSK_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT in
  let vs,bod = strip_forall th in
  let ant,ens = dest_imp bod in
  let e3,c = dest_comb ens in
  let e2,q = dest_comb e3 in
  let e1,p = dest_comb e2 in
  let sv,pb = dest_abs p in
  let psk = `s2n_ppw_blobs ((cont:int64#num->num)(ad:int64,val(aal:int32)))
                           (val(es:int32)) (val(len:int32))` in
  let pre_old = vsubst [sv,`s:armstate`]
   (subst [psk,`psk:num list`]
    `ALL (\blk. read (memory :> bytes blk) s = (cont:int64#num->num) blk)
         (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data psk))
                 ((live:H->(int64#num)list) h))`)
  and pre_new = vsubst [sv,`s:armstate`]
   `ALL (\blk. read (memory :> bytes blk) s = (cont:int64#num->num) blk)
        ((live:H->(int64#num)list) h)` in
  let pb' = subst [pre_new,pre_old] pb in
  let heap' = `s2n_ppw_heap (free:H->int64->H) (h:H) (ad:int64)
                 ((cont:int64#num->num)(ad,val(aal:int32)))
                 (val(es:int32)) (val(len:int32))` in
  let post = vsubst [sv,`s:armstate`]
   (subst [heap',`hh:H`; psk,`psk:num list`]
    `\s. read PC s = (returnaddress:int64) /\ read X0 s = word 0 /\
         heap_repr (hh:H) s /\
         ALL (\blk. read (memory :> bytes blk) s = (cont:int64#num->num) blk)
             ((live:H->(int64#num)list) hh) /\
         live hh =
         FILTER (\(q,n). ~MEM q (APPEND (MAP s2n_blobv_data psk)
                                        [ad:int64]))
                (live (h:H))`) in
  let frame = `MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
               MAYCHANGE [memory :> bytes(params:int64,
                                          s2n_psk_parameters_size);
                          memory :> bytes(tlsb:int64,libs2n_tls_size);
                          memory :> bytes(word_sub stackpointer
                                           (word(sk + 304)),sk + 304)] ,,
               MAYCHANGE (MAP (\r. memory :> bytes r)
                              (regions:(int64#num)list))` in
  let ant' = mk_conj(`~(params:int64 = word 0)`,ant) in
  list_mk_forall(vs,mk_imp(ant',
    mk_comb(mk_comb(mk_comb(e1,mk_abs(sv,pb')),post),frame)));;

let S2N_CF_PSKW = prove
 (S2N_CF_PSKW_STMT,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(MATCH_MP (SPEC_ALL
      S2N_PSK_PARAMETERS_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_CF_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[S2N_CF_FILTER_MEM_ONE] THEN
  MATCH_MP_TAC S2N_CF_ALL_FILTER THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* s2n_prf_free for a non-NULL connection whose PRF space ps is NULL or the  *)
(* live block of its HMAC state: the two outcomes in one, with the frame of  *)
(* the release.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_STACK32 = prove
 (`!(sp:int64) k. word_sub sp (word 32) =
                  word_add (word_sub sp (word(k + 32))) (word k)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_CF_PRF = prove
 (`!conn ps ictx ikctx octx okctx m h cont pc returnaddress stackpointer
    regions align (heap_repr:H->armstate->bool) live alloc free ff sk tga
    msf fcf ka kl (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea
    el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     ~(conn = word 0) /\
     (~(ps = word 0) ==> MEM (ps,s2n_prf_working_space_size) (live h)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 144)),sk + 144]
      regions /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 144)),sk + 144))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (word_add conn (word s2n_connection__prf_space),8))
         regions /\
     ALL (nonoverlapping (word_add conn (word s2n_connection__prf_space),8))
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size;
       word_sub stackpointer (word(sk + 144)),sk + 144;
       tlsb,libs2n_tls_size; ea,el; ka,kl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_prf_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_connection__prf_space))) s = ps /\
               (~(ps = word 0)
                ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m ps ictx ikctx octx okctx
                      s) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               heap_repr (if ps = word 0 then h else free h ps) s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (live(if ps = word 0 then h else free h ps)) /\
               live(if ps = word 0 then h else free h ps) =
               FILTER (\(q,n). ~(q = ps)) (live h) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     s2n_hmac_frame mdr ko m [ictx; ikctx; octx; okctx] m'))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add conn
                                       (word s2n_connection__prf_space),8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(word_sub stackpointer (word(sk + 144)),
                                      sk + 144)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS; ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL
   [`conn:int64`; `ps:int64`; `ictx:int64`; `ikctx:int64`; `octx:int64`;
    `okctx:int64`; `m:num`; `h:H`; `cont:int64#num->num`;
    `if ps = word 0 then h:H else (free:H->int64->H) h ps`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `fcf:int64`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_PRF_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    S2N_CF_HYP_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL [ALL_TAC; ASSUME_TAC th]) THENL
   [COND_CASES_TAC THENL
     [REWRITE_TAC[ISPECL [`stackpointer:int64`; `sk + 112`] S2N_CF_STACK32;
                  ARITH_RULE `(sk + 112) + 32 = sk + 144`] THEN
      W(fun (asl,w) ->
        S2N_CF_SUBSUMED_TAC (S2N_CF_FRAME_IDEMPOT_RULE (rand w)));
      REWRITE_TAC[SUBSUMED_REFL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_CF_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `(live:H->(int64#num)list) (if ps = word 0 then h else free h ps) =
      FILTER (\(q,n). ~(q = ps)) (live h)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC S2N_CF_LIVE_COND THEN
      MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
        `s:armstate`] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `ps:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `560` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC S2N_CF_ALL_FILTER THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `ps:int64 = word 0` THENL
   [FIRST_ASSUM(fun th -> if concl th = `ps:int64 = word 0`
      then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN S2N_CF_NOFREE_TAC;
      EXISTS_TAC `m:num` THEN REWRITE_TAC[S2N_HMAC_FRAME_REFL]];
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_cond o concl))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* s2n_handshake_hashes_free for a non-NULL pointer hp to the handshake      *)
(* hashes p, NULL or a live block: the two outcomes in one.                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_HASHES = prove
 (`!hp p ctx h cont m pc returnaddress stackpointer regions align
    (heap_repr:H->armstate->bool) live alloc free ff sk tga msf fcf ka kl
    (mdr:num->int64->num->byte list->bool) (ko:num->K) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     ~(hp = word 0) /\
     (~(p = word 0)
      ==> MEM (p,s2n_handshake_hashes_size) (live h) /\
          ALL (nonoverlapping (p,s2n_handshake_hashes_size))
              [word(pc + libs2n_data),libs2n_data_size] /\
          val p + s2n_handshake_hashes_size <= 2 EXP 64) /\
     ALLPAIRS nonoverlapping
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 144)),sk + 144]
      regions /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 144)),sk + 144))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (hp,8)) regions /\
     ALL (nonoverlapping (hp,8))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 144)),sk + 144]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_handshake_hashes_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = hp /\
               read (memory :> bytes64 hp) s = p /\
               (~(p = word 0)
                ==> s2n_handshake_hashes_live_gcc13_O2 pc mdr m p ctx s) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               heap_repr (if p = word 0 then h else free h p) s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (live(if p = word 0 then h else free h p)) /\
               live(if p = word 0 then h else free h p) =
               FILTER (\(q,n). ~(q = p)) (live h) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     s2n_handshake_hashes_frame_gcc13_O2 mdr ko m
                       (s2n_handshake_hashes_ctxs_gcc13_O2 ctx) m'))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(hp,8);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 144)),
                                      sk + 144)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS; ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL
   [`hp:int64`; `p:int64`; `ctx:num->int64`; `h:H`; `cont:int64#num->num`;
    `if p = word 0 then h:H else (free:H->int64->H) h p`; `m:num`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `fcf:int64`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_HANDSHAKE_HASHES_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(DISCH_TAC THEN ASM_SIMP_TAC[ALL] THEN NO_TAC) THEN
    S2N_CF_HYP_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL [ALL_TAC; ASSUME_TAC th]) THENL
   [COND_CASES_TAC THENL
     [W(fun (asl,w) ->
        S2N_CF_SUBSUMED_TAC (S2N_CF_FRAME_IDEMPOT_RULE (rand w)));
      REWRITE_TAC[SUBSUMED_REFL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_CF_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `(live:H->(int64#num)list) (if p = word 0 then h else free h p) =
      FILTER (\(q,n). ~(q = p)) (live h)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC S2N_CF_LIVE_COND THEN
      MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
        `s:armstate`] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `p:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `496` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC S2N_CF_ALL_FILTER THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `p:int64 = word 0` THENL
   [FIRST_ASSUM(fun th -> if concl th = `p:int64 = word 0`
      then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN S2N_CF_NOFREE_TAC;
      EXISTS_TAC `m:num` THEN REWRITE_TAC[S2N_HANDSHAKE_HASHES_FRAME_REFL]];
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_cond o concl))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* s2n_crypto_parameters_free for a non-NULL pointer pp to the crypto        *)
(* parameters p, NULL or a live block: the two outcomes in one.              *)
(* ------------------------------------------------------------------------- *)

let s2n_cf_cp_post = new_definition
 `s2n_cf_cp_post (mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m (p:int64) (cc1:int64) (ac1:int64)
    (cc2:int64) (ac2:int64) (ctxs:int64 list) m' <=>
    if p = word 0 then m' = m
    else (!q a bs. ~MEM q ctxs /\ mdr m q a bs ==> mdr m' q a bs) /\
         (!x. ~(x = ac1) /\ ~(x = ac2)
              ==> aeadv m' x = aeadv m x /\ blkv m' x = blkv m x) /\
         (!x. ~(x = cc1) /\ ~(x = cc2) ==> cipv m' x = cipv m x) /\
         (~(cc1 = word 0) ==> cipv m' cc1 = NONE) /\
         (~(cc2 = word 0) ==> cipv m' cc2 = NONE) /\
         (~(ac1 = word 0) ==> aeadv m' ac1 = NONE /\ blkv m' ac1 = NONE) /\
         (~(ac2 = word 0) ==> aeadv m' ac2 = NONE /\ blkv m' ac2 = NONE)`;;

let S2N_CF_CP = prove
 (`!pp p cc1 ac1 cc2 ac2 ictx1 ikctx1 octx1 okctx1 ictx2 ikctx2 octx2 okctx2
    m h cont pc returnaddress stackpointer regions align
    (heap_repr:H->armstate->bool) live alloc free ff sk tga msf fcf cff aff ka
    kl (mdr:num->int64->num->byte list->bool) (ko:num->K)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (ko':num->L) tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr ko /\
     evp_cipher_ctx_free_contract cff ea el ev sk ka kl aeadv blkv cipv ko' /\
     evp_aead_ctx_free_contract aff ea el ev sk ka kl aeadv blkv cipv ko' /\
     (!m1 m2. ko m1 = ko m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ko' m1 = ko' m2 ==> mdr m1 = mdr m2) /\
     ~(pp = word 0) /\
     (~(p = word 0)
      ==> MEM (p,952) (live h) /\
          PAIRWISE (\x y. ~(x = y))
           [ictx1; ikctx1; octx1; okctx1; ictx2; ikctx2; octx2; okctx2] /\
          (~(cc1 = word 0) ==> ~(cipv m cc1 = NONE) /\ ~(cc1 = cc2)) /\
          (~(ac1 = word 0)
           ==> ~(aeadv m ac1 = NONE) /\ ~(blkv m ac1 = NONE) /\
               ~(ac1 = ac2)) /\
          (~(cc2 = word 0) ==> ~(cipv m cc2 = NONE)) /\
          (~(ac2 = word 0)
           ==> ~(aeadv m ac2 = NONE) /\ ~(blkv m ac2 = NONE))) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size; ea,el;
       tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 144)),sk + 144]
      regions /\
     ALL (nonoverlapping (ka,kl))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 144)),sk + 144))
         [word 0,1; word pc,libs2n_size;
          word(pc + libs2n_data),libs2n_data_size; tlsb,libs2n_tls_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el; ka,kl] /\
     ALL (nonoverlapping (pp,8)) regions /\
     ALL (nonoverlapping (pp,8))
      [word 0,1; word pc,libs2n_size;
       word(pc + libs2n_data),libs2n_data_size;
       word_sub stackpointer (word(sk + 144)),sk + 144;
       tlsb,libs2n_tls_size; ea,el; ka,kl]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_crypto_parameters_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = pp /\
               read (memory :> bytes64 pp) s = p /\
               (~(p = word 0)
                ==> read (memory :> bytes64(word_add p (word 8))) s = cc1 /\
                    read (memory :> bytes64(word_add p (word 16))) s = ac1 /\
                    read (memory :> bytes64(word_add p (word 24))) s = cc2 /\
                    read (memory :> bytes64(word_add p (word 32))) s = ac2 /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add p (word 40))
                      ictx1 ikctx1 octx1 okctx1 s /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add p (word 472))
                      ictx2 ikctx2 octx2 okctx2 s) /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_free))) s =
               aff /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
               word(pc + s2n_mem_free_no_mlock_impl) /\
               read (memory :> bytes8(word(pc + data_initialized))) s =
               word 1 /\
               read (memory :> bytes(ea,el)) s = ev /\
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               heap_repr (if p = word 0 then h else free h p) s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (live(if p = word 0 then h else free h p)) /\
               live(if p = word 0 then h else free h p) =
               FILTER (\(q,n). ~(q = p)) (live h) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     s2n_cf_cp_post mdr aeadv blkv cipv m p cc1 ac1 cc2 ac2
                      [ictx1; ikctx1; octx1; okctx1; ictx2; ikctx2; octx2;
                       okctx2] m'))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(pp,8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl);
                      memory :> bytes(word_sub stackpointer (word(sk + 144)),
                                      sk + 144)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS; ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL
   [`pp:int64`; `p:int64`; `cc1:int64`; `ac1:int64`; `cc2:int64`;
    `ac2:int64`; `ictx1:int64`; `ikctx1:int64`; `octx1:int64`;
    `okctx1:int64`; `ictx2:int64`; `ikctx2:int64`; `octx2:int64`;
    `okctx2:int64`; `m:num`; `h:H`; `cont:int64#num->num`;
    `if p = word 0 then h:H else (free:H->int64->H) h p`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `fcf:int64`;
    `cff:int64`; `aff:int64`; `ka:int64`; `kl:num`;
    `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`;
    `ko':num->L`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_CRYPTO_PARAMETERS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY(DISCH_TAC THEN ASM_SIMP_TAC[ALL] THEN NO_TAC) THEN
    S2N_CF_HYP_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL [ALL_TAC; ASSUME_TAC th]) THENL
   [COND_CASES_TAC THENL
     [REWRITE_TAC[ISPECL [`stackpointer:int64`; `sk + 112`] S2N_CF_STACK32;
                  ARITH_RULE `(sk + 112) + 32 = sk + 144`] THEN
      W(fun (asl,w) ->
        S2N_CF_SUBSUMED_TAC (S2N_CF_FRAME_IDEMPOT_RULE (rand w)));
      REWRITE_TAC[SUBSUMED_REFL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_CF_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN
     `(live:H->(int64#num)list) (if p = word 0 then h else free h p) =
      FILTER (\(q,n). ~(q = p)) (live h)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC S2N_CF_LIVE_COND THEN
      MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `alloc:H->num->int64#H`;
        `s:armstate`] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_CASES_TAC `p:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `952` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC S2N_CF_ALL_FILTER THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_CASES_TAC `p:int64 = word 0` THENL
   [FIRST_ASSUM(fun th -> if concl th = `p:int64 = word 0`
      then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th
      else NO_TAC) THEN
    ASM_REWRITE_TAC[s2n_cf_cp_post] THEN CONJ_TAC THENL
     [CONV_TAC SYM_CONV THEN S2N_CF_NOFREE_TAC;
      EXISTS_TAC `m:num` THEN REWRITE_TAC[]];
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_cond o concl))) THEN
    ASM_REWRITE_TAC[s2n_cf_cp_post] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* s2n_async_offload_op_free for a non-NULL op: the outcomes in one, with    *)
(* the frame of a call of the callback.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_ASYNC = prove
 (`!op fp r n cr cl pc returnaddress stackpointer tga tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     ~(op = word 0) /\
     (~(fp = word 0)
      ==> s2n_async_offload_free_contract_gcc13_O2 fp n pc tga tlsb ea el ev
            op cr cl r) /\
     ALL (nonoverlapping (word_sub stackpointer (word(n + 32)),n + 32))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          tlsb,libs2n_tls_size; ea,el; cr,cl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
          ea,el] /\
     nonoverlapping (cr,cl) (word pc,libs2n_size) /\
     ALL (nonoverlapping (op,s2n_async_offload_op_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       word_sub stackpointer (word(n + 32)),n + 32;
       tlsb,libs2n_tls_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_async_offload_op_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = op /\
               read (memory :> bytes64(word_add op
                      (word s2n_async_offload_op__op_data_free))) s = fp /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = (if ~(fp = word 0) /\ ~(r = word 0)
                            then word 0xffffffff else word 0))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(op,s2n_async_offload_op_size);
                      memory :> bytes(cr,cl);
                      memory :> bytes(word_sub stackpointer (word(n + 32)),
                                      n + 32)])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL
   [`op:int64`; `fp:int64`; `r:int32`; `n:num`; `cr:int64`; `cl:num`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_ASYNC_OFFLOAD_OP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[ALL] THEN
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL [ALL_TAC; ASSUME_TAC th]) THENL
   [COND_CASES_TAC THENL
     [REWRITE_TAC[ISPECL [`stackpointer:int64`; `n:num`] S2N_CF_STACK32] THEN
      W(fun (asl,w) ->
        let f = rand w in
        let fth = REWRITE_CONV[MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] f in
        let f' = rhs(concl fth) in
        let idem = prove(mk_eq(mk_binop seq_armstate f' f',f'),
                         MAYCHANGE_IDEMPOT_TAC) in
        S2N_CF_SUBSUMED_TAC (SUBS[SYM fth] idem));
      REWRITE_TAC[SUBSUMED_REFL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_CF_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY ASM_CASES_TAC [`fp:int64 = word 0`; `r:int32 = word 0`] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(op:int64 = word 0)`]) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_cond o concl))) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* s2n_connection_wipe_keys for a non-NULL connection, by the keeping        *)
(* variant S2N_CIB_WIPE_KEYS_KEEP with the decoders of the digest, AEAD and  *)
(* cipher objects as the decoder kept, and with the contents of all the      *)
(* live blocks before.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_WK_ZO =
  `\m. ((mdr:num->int64->num->byte list->bool) m,
        (aeadv:num->int64->(num#byte list)option) m,
        (blkv:num->int64->num option) m, (cipv:num->int64->C option) m)`;;

let S2N_CF_WK_STMT =
  let zty = type_of(rand(rator(snd(dest_abs S2N_CF_WK_ZO)))) in
  let zty = snd(dest_fun_ty(type_of S2N_CF_WK_ZO)) in
  let t0 = inst [zty,`:Z`] S2N_CIB_WIPE_KEYS_KEEP_STMT in
  let vs,bod = strip_forall t0 in
  let zov = last vs in
  let vs' = butlast vs @ [`mdr:num->int64->num->byte list->bool`;
                          `aeadv:num->int64->(num#byte list)option`;
                          `blkv:num->int64->num option`;
                          `cipv:num->int64->C option`] in
  let bod' = vsubst [S2N_CF_WK_ZO,zov] bod in
  let cn = `~(conn:int64 = word 0)` in
  let simp t = rhs(concl((DEPTH_CONV BETA_CONV THENC
                          REWRITE_CONV[ASSUME cn; PAIR_EQ]) t)) in
  let ant,ens = dest_imp bod' in
  let ant' = mk_conj(cn,simp ant) in
  let ens' = simp ens in
  let e3,c = dest_comb ens' in
  let e2,q = dest_comb e3 in
  let e1,p = dest_comb e2 in
  let sv,pb = dest_abs p in
  let oldall = find_term (fun t -> match t with
      Comb(Comb(Const("ALL",_),Abs(_,_)),Comb(Comb(Const("FILTER",_),_),_))
        -> true
    | _ -> false) pb in
  let newall = mk_comb(rator oldall,rand(rand oldall)) in
  let pb' = subst [newall,oldall] pb in
  let ens'' = mk_comb(mk_comb(mk_comb(e1,mk_abs(sv,pb')),q),c) in
  list_mk_forall(vs',mk_imp(ant',ens''));;

let S2N_CF_WK = prove
 (S2N_CF_WK_STMT,
  let zty = snd(dest_fun_ty(type_of S2N_CF_WK_ZO)) in
  let th0 = INST_TYPE [zty,`:Z`] S2N_CIB_WIPE_KEYS_KEEP in
  let vs = fst(strip_forall(concl th0)) in
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL (butlast vs @ [S2N_CF_WK_ZO]) th0) THEN
  CONV_TAC(DEPTH_CONV BETA_CONV) THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
  W(fun (asl,w) -> if is_imp w && is_imp(lhand w) then
     ANTS_TAC THENL
      [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
       ASM_MESON_TAC[];
       ALL_TAC]
    else ALL_TAC) THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_CF_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC S2N_CF_ALL_FILTER THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Phase 1: from the entry to 0x5a07c (before the free of the connection's   *)
(* own block), or the return with -1 when the callback of the async          *)
(* operation fails, for a connection apart from the owned regions (any       *)
(* allocator model; the theorem of s2n_connection_free instantiates it with  *)
(* the model that has the connection's block carved out).                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_AWSOK = new_definition
 `S2N_CF_AWSOK (mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m (ctxs:int64 list) (p1:int64) ca1 aa1 ca2
    aa2 (p2:int64) ca3 aa3 ca4 aa4 m' <=>
    (!q a bs. ~MEM q ctxs /\ mdr m q a bs ==> mdr m' q a bs) /\
    (!x. ~MEM x [aa1; aa2; aa3; aa4]
         ==> aeadv m' x = aeadv m x /\ blkv m' x = blkv m x) /\
    (!x. ~MEM x [ca1; ca2; ca3; ca4] ==> cipv m' x = cipv m x) /\
    (~(p1 = word 0)
     ==> ALL (\x. ~(x = word 0) ==> cipv m' x = NONE) [ca1; ca2] /\
         ALL (\x. ~(x = word 0) ==> aeadv m' x = NONE /\ blkv m' x = NONE)
             [aa1; aa2]) /\
    (~(p2 = word 0)
     ==> ALL (\x. ~(x = word 0) ==> cipv m' x = NONE) [ca3; ca4] /\
         ALL (\x. ~(x = word 0) ==> aeadv m' x = NONE /\ blkv m' x = NONE)
             [aa3; aa4])`;;

let S2N_CF_PHASE1_STMT =
 `!conn epk1 epk2 ctx ch crl v dh k1 k2 k3 k4 b1 b2 b3 b4 b5 b6 kb1 kb2 kb3
   cc ct ad asz aal ag len es ps ictx ikctx octx okctx hsp hctx fw rctx sctx
   u1 u2 u3 u4 u5 u6 u7 u8 u9 t1 t2 t3 t4 t5 f1 f2 f3 f4 f5 fp r n cr cl uch
   p1 ca1 aa1 ca2 aa2 i1 ik1 o1 ok1 i2 ik2 o2 ok2
   p2 ca3 aa3 ca4 aa4 i3 ik3 o3 ok3 i4 ik4 o4 ok4
   m h cont pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free fm ff sk tga msf mmf pkf xcf
   xpf xff dff fcf cff aff ka kl (kv:num->int64->kex_obj option) (ko:num->K)
   (xv:num->int64->x509_obj option) (xo:num->K) (dhv:num->int64->bool)
   (dho:num->K) (mdr:num->int64->num->byte list->bool) (mo:num->K)
   (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
   (cipv:num->int64->C option) (ao:num->L) tlsb ea el ev x19v x29v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     memmove_contract mmf ea el ev /\
     evp_pkey_free_contract pkf ea el ev sk ka kl kv ko /\
     x509_store_ctx_free_contract xcf ea el ev sk ka kl xv xo /\
     openssl_sk_pop_free_ex_contract xpf ea el ev sk ka kl xv xo pc xff /\
     dh_free_contract dff ea el ev sk ka kl dhv dho /\
     evp_md_ctx_free_contract fcf ea el ev sk ka kl mdr mo /\
     evp_cipher_ctx_free_contract cff ea el ev sk ka kl aeadv blkv cipv ao /\
     evp_aead_ctx_free_contract aff ea el ev sk ka kl aeadv blkv cipv ao /\
     (~(fp = word 0)
      ==> s2n_async_offload_free_contract_gcc13_O2 fp n pc tga tlsb ea el ev
            (word_add conn (word s2n_cf_async)) cr cl r) /\
     n <= sk + 272 /\
     (!m1 m2. ko m1 = ko m2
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
     (!m1 m2. mo m1 = mo m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2) /\
     (!m1 m2. ao m1 = ao m2 ==> mdr m1 = mdr m2) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; cr,cl;
       word_sub stackpointer (word(sk + 352)),sk + 352]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 352)),sk + 352))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; cr,cl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl; cr,cl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       cr,cl] /\
     ALL (nonoverlapping (cr,cl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl; cr,cl;
       word_sub stackpointer (word(sk + 352)),sk + 352] /\
     s2n_evp_keys_freeable kv m [epk1; epk2; k1; k2; k3; k4] /\
     (ctx = word 0 \/ xv m ctx = SOME X509_store_ctx) /\
     (ch = word 0 \/ ?n. xv m ch = SOME(X509_cert_stack n)) /\
     (dh = word 0 \/ dhv m dh) /\
     (~(crl = word 0)
      ==> MEM (crl,s2n_array_size) (live h) /\
          s2n_blob_freeable (live h) v) /\
     ALL (s2n_blob_freeable (live h))
         [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct] /\
     (ad = word 0 ==> asz = word 0 /\ aal = word 0) /\
     (~(ad = word 0)
      ==> bit 0 ag /\ MEM (ad,val aal) (live h) /\ val asz <= val aal) /\
     (~(len = word 0)
      ==> ~(ad = word 0) /\ s2n_psk_size <= val es /\
          val len * val es <= val asz /\
          ALL (s2n_blob_freeable (live h))
              (s2n_ppw_blobs (cont(ad,val aal)) (val es) (val len))) /\
     (~(ps = word 0) ==> MEM (ps,s2n_prf_working_space_size) (live h)) /\
     (~(hsp = word 0)
      ==> MEM (hsp,s2n_handshake_hashes_size) (live h)) /\
     (bit 8 fw /\ ~(rctx = word 0) ==> MEM (rctx,12) (live h)) /\
     (bit 7 fw /\ ~(sctx = word 0) ==> MEM (sctx,12) (live h)) /\
     ALL (s2n_blob_freeable (live h)) [u1; u2; u3; u4; u5; u6; u7; u8; u9] /\
     ALL (\(t,f). bit 0 f ==> s2n_blob_freeable (live h) t)
         [t1,f1; t2,f2; t3,f3; t4,f4; t5,f5] /\
     s2n_blob_freeable (live h) uch /\
     (~(p1 = word 0)
      ==> MEM (p1,s2n_crypto_parameters_size) (live h) /\
          (~(ca1 = word 0) ==> ~(cipv m ca1 = NONE) /\ ~(ca1 = ca2)) /\
          (~(aa1 = word 0)
           ==> ~(aeadv m aa1 = NONE) /\ ~(blkv m aa1 = NONE) /\
               ~(aa1 = aa2)) /\
          (~(ca2 = word 0) ==> ~(cipv m ca2 = NONE)) /\
          (~(aa2 = word 0)
           ==> ~(aeadv m aa2 = NONE) /\ ~(blkv m aa2 = NONE))) /\
     (~(p2 = word 0)
      ==> MEM (p2,s2n_crypto_parameters_size) (live h) /\
          (~(ca3 = word 0) ==> ~(cipv m ca3 = NONE) /\ ~(ca3 = ca4)) /\
          (~(aa3 = word 0)
           ==> ~(aeadv m aa3 = NONE) /\ ~(blkv m aa3 = NONE) /\
               ~(aa3 = aa4)) /\
          (~(ca4 = word 0) ==> ~(cipv m ca4 = NONE)) /\
          (~(aa4 = word 0)
           ==> ~(aeadv m aa4 = NONE) /\ ~(blkv m aa4 = NONE))) /\
     PAIRWISE (\p q. p = word 0 \/ ~(p = q))
      (APPEND (s2n_cf_freed1 crl v [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3;
                                    cc; ct]
                ad (cont(ad,val aal)) (val es) (val len) ps hsp fw rctx sctx
                [u1; u2; u3; u4; u5; u6]
                [t1,f1; t2,f2; t3,f3; t4,f4; t5,f5])
       (s2n_cf_freed2 uch [u7; u8; u9] p1 p2)) /\
     PAIRWISE (\x y. ~(x = y))
      (APPEND [ictx; ikctx; octx; okctx]
       (APPEND (s2n_handshake_hashes_ctxs_gcc13_O2 hctx)
        [i1; ik1; o1; ok1; i2; ik2; o2; ok2;
         i3; ik3; o3; ok3; i4; ik4; o4; ok4])) /\
     PAIRWISE (\p q. p = word 0 \/ ~(p = q)) [ca1; ca2; ca3; ca4] /\
     PAIRWISE (\p q. p = word 0 \/ ~(p = q)) [aa1; aa2; aa3; aa4]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_spkey))) s =
               epk1 /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_cpkey))) s =
               epk2 /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_vctx))) s =
               ctx /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_vch))) s =
               ch /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_vcrl))) s =
               crl /\
               (~(crl = word 0)
                ==> read (memory :> bytes(word_add crl (word s2n_array__mem),
                                          24)) s = v) /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_dh))) s =
               dh /\
               read (memory :> bytes64(word_add conn (word s2n_wak_sekey))) s =
               k1 /\
               read (memory :> bytes64(word_add conn (word s2n_wak_cekey))) s =
               k2 /\
               read (memory :> bytes64(word_add conn (word s2n_wak_skkey))) s =
               k3 /\
               read (memory :> bytes64(word_add conn (word s2n_wak_ckkey))) s =
               k4 /\
               read (memory :> bytes(word_add conn (word s2n_wak_spub),24)) s =
               b1 /\
               read (memory :> bytes(word_add conn (word s2n_wak_spriv),24))
                    s = b2 /\
               read (memory :> bytes(word_add conn (word s2n_wak_sss),24)) s =
               b3 /\
               read (memory :> bytes(word_add conn (word s2n_wak_cpub),24)) s =
               b4 /\
               read (memory :> bytes(word_add conn (word s2n_wak_cpriv),24))
                    s = b5 /\
               read (memory :> bytes(word_add conn (word s2n_wak_css),24)) s =
               b6 /\
               read (memory :> bytes(word_add conn (word s2n_cwk_kpub),24)) s =
               kb1 /\
               read (memory :> bytes(word_add conn (word s2n_cwk_kpriv),24))
                    s = kb2 /\
               read (memory :> bytes(word_add conn (word s2n_cwk_kss),24)) s =
               kb3 /\
               read (memory :> bytes(word_add conn (word s2n_cwk_cc),24)) s =
               cc /\
               read (memory :> bytes(word_add conn (word s2n_cwk_ct),24)) s =
               ct /\
               read (memory :> bytes64(word_add conn (word s2n_cf_psk_data)))
                    s = ad /\
               read (memory :> bytes32(word_add conn (word s2n_cf_psk_size)))
                    s = asz /\
               read (memory :> bytes32(word_add conn (word s2n_cf_psk_alloc)))
                    s = aal /\
               read (memory :> bytes8(word_add conn (word s2n_cf_psk_flags)))
                    s = ag /\
               read (memory :> bytes32(word_add conn (word s2n_cf_psk_len)))
                    s = len /\
               read (memory :> bytes32(word_add conn (word s2n_cf_psk_es))) s =
               es /\
               read (memory :> bytes64(word_add conn (word s2n_cf_prf))) s =
               ps /\
               (~(ps = word 0)
                ==> s2n_hmac_ctxs_gcc13_O2 pc mdr m ps ictx ikctx octx okctx
                      s) /\
               read (memory :> bytes64(word_add conn (word s2n_cf_hashes))) s =
               hsp /\
               (~(hsp = word 0)
                ==> s2n_handshake_hashes_live_gcc13_O2 pc mdr m hsp hctx s) /\
               read (memory :> bytes32 conn) s = fw /\
               read (memory :> bytes64(word_add conn (word s2n_cf_rctx))) s =
               rctx /\
               read (memory :> bytes64(word_add conn (word s2n_cf_sctx))) s =
               sctx /\
               read (memory :> bytes(word_add conn (word s2n_cf_ticket),24))
                    s = u1 /\
               read (memory :> bytes(word_add conn (word s2n_cf_status),24))
                    s = u2 /\
               read (memory :> bytes(word_add conn (word s2n_cf_oqtp),24)) s =
               u3 /\
               read (memory :> bytes(word_add conn (word s2n_cf_pqtp),24)) s =
               u4 /\
               read (memory :> bytes(word_add conn (word s2n_cf_edctx),24)) s =
               u5 /\
               read (memory :> bytes(word_add conn (word s2n_cf_sess),24)) s =
               u6 /\
               read (memory :> bytes(word_add conn (word s2n_cf_apo),24)) s =
               u7 /\
               read (memory :> bytes(word_add conn (word s2n_cf_cookie),24))
                    s = u8 /\
               read (memory :> bytes(word_add conn (word s2n_cf_cauth),24)) s =
               u9 /\
               read (memory :> bytes(word_add conn (word s2n_cf_bufin),24)) s =
               t1 /\
               read (memory :> bytes8(word_add conn (word s2n_cf_bufin_fl)))
                    s = f1 /\
               read (memory :> bytes(word_add conn (word s2n_cf_in),24)) s =
               t2 /\
               read (memory :> bytes8(word_add conn (word s2n_cf_in_fl))) s =
               f2 /\
               read (memory :> bytes(word_add conn (word s2n_cf_out),24)) s =
               t3 /\
               read (memory :> bytes8(word_add conn (word s2n_cf_out_fl))) s =
               f3 /\
               read (memory :> bytes(word_add conn (word s2n_cf_hsio),24)) s =
               t4 /\
               read (memory :> bytes8(word_add conn (word s2n_cf_hsio_fl))) s =
               f4 /\
               read (memory :> bytes(word_add conn (word s2n_cf_phin),24)) s =
               t5 /\
               read (memory :> bytes8(word_add conn (word s2n_cf_phin_fl))) s =
               f5 /\
               read (memory :> bytes64(word_add conn (word s2n_cf_async_free)))
                    s = fp /\
               read (memory :> bytes(word_add conn (word s2n_cf_chraw),24)) s =
               uch /\
               read (memory :> bytes64(word_add conn (word s2n_cf_initial)))
                    s = p1 /\
               (~(p1 = word 0)
                ==> read (memory :> bytes64(word_add p1 (word 8))) s = ca1 /\
                    read (memory :> bytes64(word_add p1 (word 16))) s = aa1 /\
                    read (memory :> bytes64(word_add p1 (word 24))) s = ca2 /\
                    read (memory :> bytes64(word_add p1 (word 32))) s = aa2 /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add p1 (word 40))
                      i1 ik1 o1 ok1 s /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add p1 (word 472))
                      i2 ik2 o2 ok2 s) /\
               read (memory :> bytes64(word_add conn (word s2n_cf_secure))) s =
               p2 /\
               (~(p2 = word 0)
                ==> read (memory :> bytes64(word_add p2 (word 8))) s = ca3 /\
                    read (memory :> bytes64(word_add p2 (word 16))) s = aa3 /\
                    read (memory :> bytes64(word_add p2 (word 24))) s = ca4 /\
                    read (memory :> bytes64(word_add p2 (word 32))) s = aa4 /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add p2 (word 40))
                      i3 ik3 o3 ok3 s /\
                    s2n_hmac_ctxs_gcc13_O2 pc mdr m (word_add p2 (word 472))
                      i4 ik4 o4 ok4 s) /\
               read (memory :> bytes64(word(pc + got_malloc))) s = fm /\
               read (memory :> bytes64(word(pc + got_free))) s = ff /\
               read (memory :> bytes64(word(pc + got_memset))) s = msf /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pkf /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_free))) s =
               xcf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_pop_free_ex)))
                    s = xpf /\
               read (memory :> bytes64(word(pc + got_globdat_X509_free))) s =
               xff /\
               read (memory :> bytes64(word(pc + got_DH_free))) s = dff /\
               read (memory :> bytes64(word(pc + got_EVP_MD_CTX_free))) s =
               fcf /\
               read (memory :> bytes64(word(pc + got_EVP_CIPHER_CTX_free))) s =
               cff /\
               read (memory :> bytes64(word(pc + got_EVP_AEAD_CTX_free))) s =
               aff /\
               read (memory :> bytes64
                      (word(pc + data_s2n_evp_hash + s2n_hash__free))) s =
               word(pc + s2n_evp_hash_free) /\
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
               read (memory :> bytes(ka,kl)) s = m /\
               read X19 s = x19v /\ read X29 s = x29v /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) (live h))
          (\s. (read PC s = word(pc + 0x5a07c) /\
                read SP s = word_sub stackpointer (word 48) /\
                read (memory :> bytes64(word_sub stackpointer (word 8))) s =
                conn /\
                read (memory :> bytes64(word_sub stackpointer (word 32))) s =
                x19v /\
                read (memory :> bytes64(word_sub stackpointer (word 48))) s =
                x29v /\
                read (memory :> bytes64(word_sub stackpointer (word 40))) s =
                returnaddress /\
                aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
                read (memory :> bytes64(word(pc + got_free))) s = ff /\
                read (memory :> bytes64(word(pc + got_memset))) s = msf /\
                read (memory :> bytes64(word(pc + got_tls_get_addr))) s =
                tga /\
                read (memory :> bytes8
                       (word(pc + data_s_s2n_stack_traces_enabled))) s =
                word 0 /\
                read (memory :> bytes64(word(pc + data_s2n_mem_free_cb))) s =
                word(pc + s2n_mem_free_no_mlock_impl) /\
                read (memory :> bytes8(word(pc + data_initialized))) s =
                word 1 /\
                read (memory :> bytes(ea,el)) s = ev /\
                (fp = word 0 \/ r = word 0) /\
                (?h'. heap_repr h' s /\
                      live h' =
                      FILTER (\(q,n). ~MEM q
                        (APPEND
                          (s2n_cf_freed1 crl v
                            [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct]
                            ad (cont(ad,val aal)) (val es) (val len) ps hsp
                            fw rctx sctx [u1; u2; u3; u4; u5; u6]
                            [t1,f1; t2,f2; t3,f3; t4,f4; t5,f5])
                          (s2n_cf_freed2 uch [u7; u8; u9] p1 p2)))
                        (live h) /\
                      ALL (\blk. read (memory :> bytes blk) s = cont blk)
                          (live h')) /\
                (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                      S2N_CF_AWSOK mdr aeadv blkv cipv m
                       (APPEND [ictx; ikctx; octx; okctx]
                        (APPEND (s2n_handshake_hashes_ctxs_gcc13_O2 hctx)
                         [i1; ik1; o1; ok1; i2; ik2; o2; ok2;
                          i3; ik3; o3; ok3; i4; ik4; o4; ok4]))
                       p1 ca1 aa1 ca2 aa2 p2 ca3 aa3 ca4 aa4 m')) \/
               (read PC s = returnaddress /\
                ~(fp = word 0) /\ ~(r = word 0) /\
                read X0 s = word 0xffffffff /\
                read SP s = stackpointer /\ read X30 s = returnaddress /\
                read X19 s = x19v /\ read X29 s = x29v /\
                (?h'. heap_repr h' s /\
                      live h' =
                      FILTER (\(q,n). ~MEM q
                        (s2n_cf_freed1 crl v
                          [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct]
                          ad (cont(ad,val aal)) (val es) (val len) ps hsp
                          fw rctx sctx [u1; u2; u3; u4; u5; u6]
                          [t1,f1; t2,f2; t3,f3; t4,f4; t5,f5]))
                        (live h) /\
                      ALL (\blk. read (memory :> bytes blk) s = cont blk)
                          (live h')) /\
                (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                      (!q a bs.
                         ~MEM q (APPEND [ictx; ikctx; octx; okctx]
                                  (s2n_handshake_hashes_ctxs_gcc13_O2 hctx)) /\
                         mdr m q a bs
                         ==> mdr m' q a bs) /\
                      aeadv m' = aeadv m /\ blkv m' = blkv m /\
                      cipv m' = cipv m)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(conn,s2n_connection_size);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(ka,kl); memory :> bytes(cr,cl);
                      memory :> bytes(word_sub stackpointer (word(sk + 352)),
                                      sk + 352)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* ------------------------------------------------------------------------- *)
(* AWS-LC's region through the frees: s2n_cf_dec ... m mi X Y Z says that    *)
(* from m to mi the digest contexts other than X kept their relations and    *)
(* the AEAD (and block) objects other than Y and the cipher objects other    *)
(* than Z are unchanged.                                                     *)
(* ------------------------------------------------------------------------- *)

let s2n_cf_dec = new_definition
 `s2n_cf_dec (mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m mi (X:int64 list) (Y:int64 list)
    (Z:int64 list) <=>
    (!q a bs. ~MEM q X /\ mdr m q a bs ==> mdr mi q a bs) /\
    (!x. ~MEM x Y ==> aeadv mi x = aeadv m x /\ blkv mi x = blkv m x) /\
    (!x. ~MEM x Z ==> cipv mi x = cipv m x)`;;

let S2N_CF_DEC_START = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m m1.
     mdr m1 = mdr m /\ aeadv m1 = aeadv m /\ blkv m1 = blkv m /\
     cipv m1 = cipv m
     ==> s2n_cf_dec mdr aeadv blkv cipv m m1 [] [] []`,
  SIMP_TAC[s2n_cf_dec; MEM]);;

let S2N_CF_DEC_MD = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (mo:num->K) m mi mj X Y Z F.
     s2n_cf_dec mdr aeadv blkv cipv m mi X Y Z /\
     (!q a bs. ~MEM q F /\ mdr mi q a bs ==> mdr mj q a bs) /\
     mo mj = mo mi /\
     (!m1 m2. mo m1 = mo m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2)
     ==> s2n_cf_dec mdr aeadv blkv cipv m mj (APPEND X F) Y Z`,
  REWRITE_TAC[s2n_cf_dec; MEM_APPEND; DE_MORGAN_THM] THEN MESON_TAC[]);;

let S2N_CF_DEC_HMAC = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (mo:num->K) m mi mj X Y Z F.
     s2n_cf_dec mdr aeadv blkv cipv m mi X Y Z /\
     s2n_hmac_frame mdr mo mi F mj /\
     (!m1 m2. mo m1 = mo m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2)
     ==> s2n_cf_dec mdr aeadv blkv cipv m mj (APPEND X F) Y Z`,
  REWRITE_TAC[s2n_hmac_frame] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_CF_DEC_MD THEN
  MAP_EVERY EXISTS_TAC [`mo:num->K`; `mi:num`] THEN ASM_REWRITE_TAC[]);;

let S2N_CF_DEC_HASHES = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) (mo:num->K) m mi mj X Y Z F.
     s2n_cf_dec mdr aeadv blkv cipv m mi X Y Z /\
     s2n_handshake_hashes_frame_gcc13_O2 mdr mo mi F mj /\
     (!m1 m2. mo m1 = mo m2
              ==> aeadv m1 = aeadv m2 /\ blkv m1 = blkv m2 /\
                  cipv m1 = cipv m2)
     ==> s2n_cf_dec mdr aeadv blkv cipv m mj (APPEND X F) Y Z`,
  REWRITE_TAC[s2n_handshake_hashes_frame_gcc13_O2] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC S2N_CF_DEC_MD THEN
  MAP_EVERY EXISTS_TAC [`mo:num->K`; `mi:num`] THEN ASM_REWRITE_TAC[]);;

let S2N_CF_DEC_CP = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m mi mj X Y Z p cc1 ac1 cc2 ac2 F.
     s2n_cf_dec mdr aeadv blkv cipv m mi X Y Z /\
     s2n_cf_cp_post mdr aeadv blkv cipv mi p cc1 ac1 cc2 ac2 F mj
     ==> s2n_cf_dec mdr aeadv blkv cipv m mj (APPEND X F)
                    (APPEND Y [ac1; ac2]) (APPEND Z [cc1; cc2])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cf_cp_post] THEN
  COND_CASES_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
    REWRITE_TAC[s2n_cf_dec; MEM_APPEND; DE_MORGAN_THM] THEN MESON_TAC[];
    REWRITE_TAC[s2n_cf_dec; MEM_APPEND; MEM; DE_MORGAN_THM] THEN
    MESON_TAC[]]);;

(* The relation of a digest context, an AEAD and a cipher object at mi       *)

let S2N_CF_DEC_MDR = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m mi X Y Z c.
     s2n_cf_dec mdr aeadv blkv cipv m mi X Y Z /\ ~MEM c X /\ mdr m c 0 []
     ==> mdr mi c 0 []`,
  REWRITE_TAC[s2n_cf_dec] THEN MESON_TAC[]);;

let S2N_CF_DEC_AEAD = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m mi X Y Z x.
     s2n_cf_dec mdr aeadv blkv cipv m mi X Y Z /\ ~MEM x Y
     ==> aeadv mi x = aeadv m x /\ blkv mi x = blkv m x`,
  REWRITE_TAC[s2n_cf_dec] THEN MESON_TAC[]);;

let S2N_CF_DEC_CIP = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m mi X Y Z x.
     s2n_cf_dec mdr aeadv blkv cipv m mi X Y Z /\ ~MEM x Z
     ==> cipv mi x = cipv m x`,
  REWRITE_TAC[s2n_cf_dec] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Phase 1: the setup.                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_PH1_INTRO_TAC =
  let vs = fst(strip_forall S2N_CF_PHASE1_STMT) in
  let rec split l = match l with
      [] -> [],[]
    | v::t -> if fst(dest_var v) = "stackpointer" then [],l
              else let a,b = split t in v::a,b in
  let pre,post = split vs in
  MAP_EVERY X_GEN_TAC pre THEN WORD_FORALL_OFFSET_TAC 352 THEN
  MAP_EVERY X_GEN_TAC post THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th));;

let S2N_CF_PH1_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 352):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 352 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CF_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(conn:int64 = word 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `4280`; `0`] S2N_CF_NZ) THEN
    ASM_REWRITE_TAC[WORD_ADD_0; ARITH];
    ALL_TAC] THEN
  S2N_CF_NZ_TAC `conn:int64`
   [1544; 1912; 3592; 3648; 2752; 168; 176; 3792; 2648; 2704; 2728; 4128;
    3824; 4040; 4064; 4088; 1672; 1712; 1752; 1872; 4160] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]);;

(* The ties of the decoders in the forms of the theorems of the callees      *)

let S2N_CF_TIES_TAC =
  let tie keeper = W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> match concl th with
        Comb(Const("!",_),Abs(m1,Comb(Const("!",_),Abs(m2,
          Comb(Comb(Const("==>",_),Comb(Comb(Const("=",_),Comb(k,_)),_)),
               c))))) -> k = keeper && length(conjuncts c) = 6
      | _ -> false) asl) in
    MP_TAC th THEN MESON_TAC[]) in
  MAP_EVERY (fun (t,k) -> SUBGOAL_THEN t ASSUME_TAC THENL
                           [tie k; ALL_TAC])
   [`!m1 m2. (ko:num->K) m1 = ko m2
             ==> (mdr:num->int64->num->byte list->bool) m1 = mdr m2 /\
                 (aeadv:num->int64->(num#byte list)option) m1 = aeadv m2 /\
                 (blkv:num->int64->num option) m1 = blkv m2 /\
                 (cipv:num->int64->C option) m1 = cipv m2`, `ko:num->K`;
    `!m1 m2. (xo:num->K) m1 = xo m2
             ==> (mdr:num->int64->num->byte list->bool) m1 = mdr m2 /\
                 (aeadv:num->int64->(num#byte list)option) m1 = aeadv m2 /\
                 (blkv:num->int64->num option) m1 = blkv m2 /\
                 (cipv:num->int64->C option) m1 = cipv m2`, `xo:num->K`;
    `!m1 m2. (dho:num->K) m1 = dho m2
             ==> (mdr:num->int64->num->byte list->bool) m1 = mdr m2 /\
                 (aeadv:num->int64->(num#byte list)option) m1 = aeadv m2 /\
                 (blkv:num->int64->num option) m1 = blkv m2 /\
                 (cipv:num->int64->C option) m1 = cipv m2`, `dho:num->K`;
    `!m1 m2. (ko:num->K) m1 = ko m2
             ==> (xv:num->int64->x509_obj option) m1 = xv m2 /\
                 (dhv:num->int64->bool) m1 = dhv m2`, `ko:num->K`;
    `!m1 m2. (xo:num->K) m1 = xo m2
             ==> (kv:num->int64->kex_obj option) m1 = kv m2 /\
                 (dhv:num->int64->bool) m1 = dhv m2`, `xo:num->K`;
    `!m1 m2. (dho:num->K) m1 = dho m2
             ==> (kv:num->int64->kex_obj option) m1 = kv m2 /\
                 (xv:num->int64->x509_obj option) m1 = xv m2`, `dho:num->K`];;

(* The precondition at s0, the pc-relative facts and the snapshot            *)

let S2N_CF_PH1_INIT_TAC =
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  S2N_CF_SNAPSHOT_TAC `s0:armstate`;;

(* ------------------------------------------------------------------------- *)
(* The distinctness of the addresses freed: the list as one PAIRWISE fact,   *)
(* those freed by s2n_connection_wipe_keys in the forms of its theorem, and  *)
(* the others one by one (~(d = word 0) ==> ~MEM d A, A those before d).     *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_CWK_DIST = prove
 (`!crl v bs B.
     PAIRWISE (\p q. p = word 0 \/ ~(p = q))
      (APPEND (s2n_cwk_freed crl v bs) B)
     ==> s2n_blobs_distinct bs /\
         (~(crl = word 0)
          ==> ~(s2n_blobv_data v = crl) /\
              ALL (\b. ~(s2n_blobv_data b = crl) /\
                       (s2n_blobv_data b = word 0 \/
                        ~(s2n_blobv_data b = s2n_blobv_data v))) bs)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE_APPEND; s2n_cwk_freed] THEN
  COND_CASES_TAC THEN
  REWRITE_TAC[APPEND; s2n_blobs_distinct; PAIRWISE; PAIRWISE_MAP; ALL;
              ALL_MAP; o_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(FIRST_ASSUM(fun th -> if concl th = `crl:int64 = word 0`
        then FIRST_X_ASSUM(MP_TAC o check (fun th' ->
               concl th' = `~(crl:int64 = word 0)`)) THEN ASM_REWRITE_TAC[]
        else NO_TAC) THEN NO_TAC) THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN X_GEN_TAC `b:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `MEM (s2n_blobv_data b) (MAP s2n_blobv_data bs)` ASSUME_TAC
  THENL [REWRITE_TAC[MEM_MAP] THEN EXISTS_TAC `b:num` THEN
         ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      free_in `bs:num list` (concl th) && free_in `crl:int64` (concl th) &&
      not(free_in `B:int64 list` (concl th))
    then MP_TAC(SPECL [`crl:int64`; `s2n_blobv_data b`] th) THEN
         MP_TAC(SPECL [`s2n_blobv_data v`; `s2n_blobv_data b`] th)
    else NO_TAC) THEN
  ASM_REWRITE_TAC[MEM] THEN MESON_TAC[]);;

let S2N_CF_EXPAND_FREED_TAC =
  FIRST_X_ASSUM(fun th -> match concl th with
      Comb(Comb(Const("PAIRWISE",_),_),l) when
        can (find_term (fun t -> match t with
               Const("s2n_cf_freed1",_) -> true | _ -> false)) l ->
        ASSUME_TAC(CONV_RULE(REWRITE_CONV[s2n_cf_freed1; s2n_cf_freed2; MAP;
                                          APPEND; GSYM APPEND_ASSOC] THENC
                             DEPTH_CONV GEN_BETA_CONV) th)
    | _ -> NO_TAC);;

(* The fact ~(d = word 0) ==> ~MEM d A for the element d of the PAIRWISE     *)
(* list L of the assumptions that follows the explicit elements of A (or     *)
(* comes first), A as cwk, APPEND cwk (MAP s2n_blobv_data psk) or            *)
(* APPEND cwk (APPEND (MAP s2n_blobv_data psk) [e1; ...])                    *)

let S2N_CF_PW_ELEMENT = prove
 (`!(A:int64 list) d B L.
     PAIRWISE (\p q. p = word 0 \/ ~(p = q)) L /\ L = APPEND A (CONS d B)
     ==> (~(d = word 0) ==> ~MEM d A)`,
  MESON_TAC[S2N_CF_PW_NEXT1]);;

let S2N_CF_DIST_TAC atm d =
  W(fun (asl,w) ->
    let pw = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("PAIRWISE",_),_),l) -> is_comb l &&
          (match strip_comb l with
             Const("APPEND",_),[a;_] ->
               (match a with Comb(Const("s2n_cwk_freed",_),_) -> true
                           | Comb(Comb(Comb(Const("s2n_cwk_freed",_),_),_),_)
                               -> true
                           | _ -> false)
           | _ -> false)
      | _ -> false) asl) in
    let l = rand(concl pw) in
    (* the elements after the PSK blobs *)
    let cwk,rest = dest_binop `APPEND:int64 list->int64 list->int64 list` l in
    let mp,tail = dest_binop `APPEND:int64 list->int64 list->int64 list`
                    rest in
    let rec elems t = match t with
        Comb(Comb(Const("CONS",_),x),y) -> x::elems y
      | _ -> [] in
    let es = elems tail in
    let rec idx i l = match l with
        x::t -> if x = d then i else idx (i + 1) t
      | [] -> failwith "S2N_CF_DIST_TAC: no such element" in
    let j = idx 0 es in
    let rec drop k t = if k = 0 then t else
      (match t with Comb(Comb(Const("CONS",_),_),y) -> drop (k - 1) y
                  | _ -> failwith "drop") in
    let b = rand(drop j tail) in
    let th = SPECL [atm; d; b; l] S2N_CF_PW_ELEMENT in
    let eq = mk_eq(l,mk_binop `APPEND:int64 list->int64 list->int64 list` atm
                      (mk_cons d b)) in
    let eth = prove(eq,REWRITE_TAC[APPEND; GSYM APPEND_ASSOC]) in
    ASSUME_TAC(MP th (CONJ pw eth)));;

(* ------------------------------------------------------------------------- *)
(* Frozen facts of s0.                                                       *)
(* ------------------------------------------------------------------------- *)

(* The first m bytes of a block (a,n) of a list of blocks with contents      *)

let S2N_CF_BLOCK_PREFIX = prove
 (`!(l:(int64#num)list) cont (s:armstate) a n m.
     ALL (\blk. read (memory :> bytes blk) s = cont blk) l /\
     MEM (a,n) l /\ m <= n
     ==> read (memory :> bytes(a,m)) s = cont(a,n) MOD 2 EXP (8 * m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(a:int64,n:num)`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

(* At s0: the memory blob of the CRL lookup list as a fact about cont        *)

(* Prove the goal (or a conjunct of the consequent) from an assumption       *)
(* a ==> c with a the given case fact, an assumption                         *)

let S2N_CF_MP_TAC a =
  W(fun (asl,w) ->
    let ath = snd(find (fun (_,th) -> concl th = a) asl) in
    let ths = mapfilter (fun (_,th) ->
      if is_imp(concl th) && lhand(concl th) = a then MP th ath
      else failwith "") asl in
    let cs = itlist (fun th l -> CONJUNCTS th @ l) ths [] in
    FIRST (map ACCEPT_TAC cs) ORELSE (REWRITE_TAC cs THEN NO_TAC));;

let S2N_CF_CRL_FREEZE_TAC =
  SUBGOAL_THEN `~(crl:int64 = word 0) ==> cont(crl,32) MOD 2 EXP 192 = v`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `MEM (crl:int64,32) ((live:H->(int64#num)list) h)`
    ASSUME_TAC THENL [S2N_CF_MP_TAC `~(crl:int64 = word 0)`; ALL_TAC] THEN
    SUBGOAL_THEN `read (memory :> bytes(crl:int64,24)) s0 = v`
     (SUBST1_TAC o SYM) THENL
     [FIRST_ASSUM(fun th -> if is_imp(concl th) &&
         lhand(concl th) = `~(crl:int64 = word 0)` &&
         vfree_in `s0:armstate` (concl th)
       then MP_TAC(MP th (ASSUME `~(crl:int64 = word 0)`)) else NO_TAC) THEN
      REWRITE_TAC[WORD_ADD_0];
      ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC(REWRITE_RULE[ARITH_RULE `8 * 24 = 192`]
      (SPECL [`(live:H->(int64#num)list) h`; `cont:int64#num->num`;
              `s0:armstate`; `crl:int64`; `32`; `24`]
             S2N_CF_BLOCK_PREFIX)) THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC];;

(* At the call of s2n_connection_wipe_keys (state sv): the memory blob of    *)
(* the CRL lookup list from the snapshot                                     *)

let S2N_CF_CRL_THAW_TAC sv =
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
   `~(crl:int64 = word 0)
    ==> read (memory :> bytes(word_add crl (word 0),24)) s = v`)
  ASSUME_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[WORD_ADD_0] THEN
    SUBGOAL_THEN `MEM (crl:int64,32) ((live:H->(int64#num)list) h)`
    ASSUME_TAC THENL [S2N_CF_MP_TAC `~(crl:int64 = word 0)`; ALL_TAC] THEN
    SUBGOAL_THEN `(cont:int64#num->num)(crl,32) MOD 2 EXP 192 = v`
     (SUBST1_TAC o SYM) THENL [S2N_CF_MP_TAC `~(crl:int64 = word 0)`;
                               ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[ARITH_RULE `8 * 24 = 192`]
      (SPECL [`(live:H->(int64#num)list) h`; `cont:int64#num->num`;
              sv; `crl:int64`; `32`; `24`] S2N_CF_BLOCK_PREFIX)) THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC];;

(* Bytes of a block, from contents equal at two states                       *)

let S2N_CF_SAME_PREFIX = prove
 (`!(a:int64) n m c s s'.
     read (memory :> bytes(a,n)) s' = c /\
     read (memory :> bytes(a,n)) s = c /\ m <= n
     ==> read (memory :> bytes(a,m)) s' = read (memory :> bytes(a,m)) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a:int64`; `n:num`; `0`; `m:num`] S2N_CF_BYTES_SUB) THEN
  ASM_REWRITE_TAC[WORD_ADD_0; ADD_CLAUSES] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let S2N_CF_BLOCK_READ = prove
 (`!(l:(int64#num)list) cont (s:armstate) a n.
     ALL (\blk. read (memory :> bytes blk) s = cont blk) l /\ MEM (a,n) l
     ==> read (memory :> bytes(a,n)) s = cont(a,n)`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

(* At s0: the PRF space, the handshake hashes and the crypto parameters in   *)
(* forms that hold at any later state with the same bytes of their blocks    *)
(* and any region of AWS-LC in which their contexts still have a relation    *)

let S2N_CF_FIND asl p = snd(find (fun (_,th) -> p(concl th)) asl);;

let S2N_CF_IS_CONST c tm =
  match fst(strip_comb tm) with Const(c',_) -> c' = c | _ -> false;;

(* The implication ~(p = word 0) ==> P s0 for the given predicate name       *)

let S2N_CF_S0_IMP asl p c =
  S2N_CF_FIND asl (fun t -> is_imp t &&
    lhand t = mk_neg(mk_eq(p,`word 0:int64`)) &&
    vfree_in `s0:armstate` t &&
    can (find_term (S2N_CF_IS_CONST c)) (rand t));;

let S2N_CF_FREEZE_BYTES_TAC =
  (* the bytes of the blocks at s0 *)
  MAP_EVERY (fun (p,n) ->
    let pz = mk_neg(mk_eq(p,`word 0:int64`)) in
    SUBGOAL_THEN (subst [p,`p:int64`; n,`n:num`]
      `~(p:int64 = word 0)
       ==> read (memory :> bytes(p,n)) s0 = (cont:int64#num->num)(p,n)`)
    ASSUME_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC S2N_CF_BLOCK_READ THEN
      EXISTS_TAC `(live:H->(int64#num)list) h` THEN CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; S2N_CF_MP_TAC pz];
      ALL_TAC])
   [`ps:int64`,`560`; `hsp:int64`,`496`; `p1:int64`,`952`;
    `p2:int64`,`952`];;

let S2N_CF_FREEZE_PRF_TAC =
  (* the PRF space *)
  SUBGOAL_THEN
   `~(ps:int64 = word 0)
    ==> ((mdr:num->int64->num->byte list->bool) m ictx 0 [] /\
         mdr m ikctx 0 [] /\ mdr m octx 0 [] /\ mdr m okctx 0 []) /\
        (!mm s'. mdr mm ictx 0 [] /\ mdr mm ikctx 0 [] /\
                 mdr mm octx 0 [] /\ mdr mm okctx 0 [] /\
                 read (memory :> bytes(ps,560)) s' = cont(ps,560)
                 ==> s2n_hmac_ctxs_gcc13_O2 pc mdr mm ps ictx ikctx octx
                       okctx s')`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    W(fun (asl,w) ->
      let pz = `~(ps:int64 = word 0)` in
      let sth = MP (S2N_CF_S0_IMP asl `ps:int64` "s2n_hmac_ctxs_gcc13_O2")
                   (ASSUME pz)
      and bth = MP (S2N_CF_FIND asl (fun t -> is_imp t && lhand t = pz &&
                      vfree_in `s0:armstate` t &&
                      can (find_term (S2N_CF_IS_CONST "bytes")) (rand t)))
                   (ASSUME pz) in
      CONJ_TAC THENL
       [MP_TAC sth THEN REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2] THEN SIMP_TAC[];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        MATCH_MP_TAC S2N_CF_HMAC_MOVE THEN
        MAP_EVERY EXISTS_TAC [`m:num`; `s0:armstate`] THEN
        ASM_REWRITE_TAC[sth] THEN MATCH_MP_TAC S2N_CF_SAME_PREFIX THEN
        MAP_EVERY EXISTS_TAC [`560`; `(cont:int64#num->num)(ps,560)`] THEN
        ASM_REWRITE_TAC[bth; ARITH]]);
    ALL_TAC];;

let S2N_CF_FREEZE_HASHES_TAC =
  (* the handshake hashes *)
  SUBGOAL_THEN
   `~(hsp:int64 = word 0)
    ==> ALL (\c. (mdr:num->int64->num->byte list->bool) m c 0 [])
            (s2n_handshake_hashes_ctxs_gcc13_O2 hctx) /\
        (!mm s'. ALL (\c. mdr mm c 0 [])
                     (s2n_handshake_hashes_ctxs_gcc13_O2 hctx) /\
                 read (memory :> bytes(hsp,496)) s' = cont(hsp,496)
                 ==> s2n_handshake_hashes_live_gcc13_O2 pc mdr mm hsp hctx
                       s')`
  ASSUME_TAC THENL
   [DISCH_TAC THEN
    W(fun (asl,w) ->
      let pz = `~(hsp:int64 = word 0)` in
      let sth = MP (S2N_CF_S0_IMP asl `hsp:int64`
                      "s2n_handshake_hashes_live_gcc13_O2") (ASSUME pz)
      and bth = MP (S2N_CF_FIND asl (fun t -> is_imp t && lhand t = pz &&
                      vfree_in `s0:armstate` t &&
                      can (find_term (S2N_CF_IS_CONST "bytes")) (rand t)))
                   (ASSUME pz) in
      CONJ_TAC THENL
       [MP_TAC sth THEN
        REWRITE_TAC[s2n_handshake_hashes_live_gcc13_O2;
                    s2n_handshake_hash_live_gcc13_O2;
                    s2n_handshake_hashes_ctxs_gcc13_O2; ALL] THEN
        SIMP_TAC[];
        REPEAT GEN_TAC THEN STRIP_TAC THEN
        MATCH_MP_TAC S2N_CF_HASHES_MOVE THEN
        MAP_EVERY EXISTS_TAC [`m:num`; `s0:armstate`] THEN
        ASM_REWRITE_TAC[sth; bth]]);
    ALL_TAC];;

let S2N_CF_FREEZE_CP_TAC =
  (* the crypto parameters *)
  MAP_EVERY (fun (p,cs) ->
    let [ca1;aa1;ca2;aa2;i1;ik1;o1;ok1;i2;ik2;o2;ok2] = cs in
    let pz = mk_neg(mk_eq(p,`word 0:int64`)) in
    let tm = subst [p,`p1:int64`; ca1,`ca1:int64`; aa1,`aa1:int64`;
                    ca2,`ca2:int64`; aa2,`aa2:int64`; i1,`i1:int64`;
                    ik1,`ik1:int64`; o1,`o1:int64`; ok1,`ok1:int64`;
                    i2,`i2:int64`; ik2,`ik2:int64`; o2,`o2:int64`;
                    ok2,`ok2:int64`]
     `~(p1:int64 = word 0)
      ==> ALL (\c. (mdr:num->int64->num->byte list->bool) m c 0 [])
              [i1; ik1; o1; ok1; i2; ik2; o2; ok2] /\
          (!mm s'. ALL (\c. mdr mm c 0 [])
                       [i1; ik1; o1; ok1; i2; ik2; o2; ok2] /\
                   read (memory :> bytes(p1,952)) s' = cont(p1,952)
                   ==> read (memory :> bytes64(word_add p1 (word 8))) s' =
                       ca1 /\
                       read (memory :> bytes64(word_add p1 (word 16))) s' =
                       aa1 /\
                       read (memory :> bytes64(word_add p1 (word 24))) s' =
                       ca2 /\
                       read (memory :> bytes64(word_add p1 (word 32))) s' =
                       aa2 /\
                       s2n_hmac_ctxs_gcc13_O2 pc mdr mm
                         (word_add p1 (word 40)) i1 ik1 o1 ok1 s' /\
                       s2n_hmac_ctxs_gcc13_O2 pc mdr mm
                         (word_add p1 (word 472)) i2 ik2 o2 ok2 s')` in
    SUBGOAL_THEN tm ASSUME_TAC THENL
     [DISCH_TAC THEN
      W(fun (asl,w) ->
        let sth = MP (S2N_CF_S0_IMP asl p "s2n_hmac_ctxs_gcc13_O2")
                     (ASSUME pz)
        and bth = MP (S2N_CF_FIND asl (fun t -> is_imp t && lhand t = pz &&
                        vfree_in `s0:armstate` t &&
                        can (find_term (S2N_CF_IS_CONST "bytes")) (rand t)))
                     (ASSUME pz) in
        let sths = CONJUNCTS sth in
        CONJ_TAC THENL
         [MP_TAC sth THEN REWRITE_TAC[s2n_hmac_ctxs_gcc13_O2; ALL] THEN
          SIMP_TAC[];
          REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
          SUBGOAL_THEN (vsubst [p,`p1:int64`]
            `read (memory :> bytes(p1,952)) s' =
             read (memory :> bytes(p1,952)) s0`)
          ASSUME_TAC THENL [ASM_REWRITE_TAC[bth]; ALL_TAC] THEN
          SUBGOAL_THEN (subst [p,`p1:int64`]
            `!k. k + 8 <= 952
                 ==> read (memory :> bytes64(word_add p1 (word k))) s' =
                     read (memory :> bytes64(word_add p1 (word k))) s0`)
           (fun th -> REWRITE_TAC(map (fun k ->
              MP (SPEC (mk_small_numeral k) th)
                 (ARITH_RULE(mk_binary "<=" (mk_binary "+"
                    (mk_small_numeral k,`8`),`952`)))) [8; 16; 24; 32]))
          THENL
           [REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_CF_BYTES64_SAME THEN
            EXISTS_TAC `952` THEN ASM_REWRITE_TAC[bth];
            ALL_TAC] THEN
          REWRITE_TAC sths THEN CONJ_TAC THEN
          MATCH_MP_TAC S2N_CF_HMAC_MOVE THEN
          MAP_EVERY EXISTS_TAC [`m:num`; `s0:armstate`] THEN
          ASM_REWRITE_TAC sths THEN MATCH_MP_TAC S2N_CF_BYTES_SUB THEN
          EXISTS_TAC `952` THEN CONV_TAC NUM_REDUCE_CONV THEN
          ASM_REWRITE_TAC[bth]]);
      ALL_TAC])
   [`p1:int64`,[`ca1:int64`;`aa1:int64`;`ca2:int64`;`aa2:int64`;
                `i1:int64`;`ik1:int64`;`o1:int64`;`ok1:int64`;
                `i2:int64`;`ik2:int64`;`o2:int64`;`ok2:int64`];
    `p2:int64`,[`ca3:int64`;`aa3:int64`;`ca4:int64`;`aa4:int64`;
                `i3:int64`;`ik3:int64`;`o3:int64`;`ok3:int64`;
                `i4:int64`;`ik4:int64`;`o4:int64`;`ok4:int64`]];;

let S2N_CF_FREEZE_TAC =
  S2N_CF_FREEZE_BYTES_TAC THEN S2N_CF_FREEZE_PRF_TAC THEN
  S2N_CF_FREEZE_HASHES_TAC THEN S2N_CF_FREEZE_CP_TAC;;

(* ------------------------------------------------------------------------- *)
(* The handlers of the calls of phase 1.                                     *)
(* ------------------------------------------------------------------------- *)

(* The variable of a fact read c sv = v at the state sv                      *)

let S2N_CF_KA asl sv =
  S2N_CF_VALUE asl `read (memory :> bytes(ka:int64,kl:num))` sv;;

(* Drop the assumptions that satisfy p                                       *)

let S2N_CF_DROP_TAC p =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (p o concl)));;

(* s2n_connection_wipe_keys                                                  *)

let S2N_CF_WK_TAC k =
  let sv = S2N_CF_STATE k in
  W(fun (asl,w) ->
    let pw = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("PAIRWISE",_),_),l) ->
          can (find_term (fun t -> match t with
                 Const("s2n_cwk_freed",_) -> true | _ -> false)) l
      | _ -> false) asl) in
    let th = MATCH_MP S2N_CF_CWK_DIST pw in
    ASSUME_TAC(CONJUNCT1 th) THEN
    ASSUME_TAC(REWRITE_RULE[ALL] (CONJUNCT2 th))) THEN
  S2N_CF_SUB_HOOK_TAC (S2N_CF_CRL_THAW_TAC sv) (S2N_CF_EXEC, S2N_CF_WK)
   [`conn:int64`; `epk1:int64`; `epk2:int64`; `ctx:int64`; `ch:int64`;
    `crl:int64`; `v:num`; `dh:int64`; `k1:int64`; `k2:int64`; `k3:int64`;
    `k4:int64`; `b1:num`; `b2:num`; `b3:num`; `b4:num`; `b5:num`; `b6:num`;
    `kb1:num`; `kb2:num`; `kb3:num`; `cc:num`; `ct:num`; `m:num`; `h:H`;
    `cont:int64#num->num`; `pc:num`; `read X30 s`; `read SP s`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `pkf:int64`;
    `xcf:int64`; `xpf:int64`; `xff:int64`; `dff:int64`; `ka:int64`;
    `kl:num`; `kv:num->int64->kex_obj option`; `ko:num->K`;
    `xv:num->int64->x509_obj option`; `xo:num->K`;
    `dhv:num->int64->bool`; `dho:num->K`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `mdr:num->int64->num->byte list->bool`;
    `aeadv:num->int64->(num#byte list)option`;
    `blkv:num->int64->num option`; `cipv:num->int64->C option`] k THEN
  W(fun (asl,w) ->
    let sv' = rand w in
    let kath = snd(find (fun (_,th) -> is_eq(concl th) &&
      lhand(concl th) = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,
                                sv')) asl) in
    let m1 = rand(concl kath) in
    RULE_ASSUM_TAC(fun th -> if concl th = concl kath then th
                             else REWRITE_RULE[kath] th) THEN
    S2N_CF_DROP_TAC (fun c -> free_in m1 c &&
      (free_in `kv:num->int64->kex_obj option` c ||
       free_in `xv:num->int64->x509_obj option` c ||
       free_in `dhv:num->int64->bool` c)) THEN
    MP_TAC(SPECL [`mdr:num->int64->num->byte list->bool`;
                  `aeadv:num->int64->(num#byte list)option`;
                  `blkv:num->int64->num option`;
                  `cipv:num->int64->C option`; `m:num`; m1]
                 S2N_CF_DEC_START) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    S2N_CF_DROP_TAC (fun c -> is_eq c && free_in m1 (lhs c) &&
      (match lhs c with Comb(f,x) -> x = m1 | _ -> false)));;

(* ------------------------------------------------------------------------- *)
(* The cumulative form of the live blocks: after a call with the post        *)
(* live H' = FILTER P (live H), with live H = FILTER (~MEM A) (live h), the  *)
(* live blocks of H' as FILTER (~MEM A') (live h), A' normalized.            *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_IS_LIVE_EQ hh t =
  is_eq t && (match lhs t with Comb(Var("live",_),x) -> x = hh | _ -> false);;

let S2N_CF_CUM_OF asl hh =
  S2N_CF_FIND asl (fun t -> S2N_CF_IS_LIVE_EQ hh t &&
    (match rhs t with
       Comb(Comb(Const("FILTER",_),_),Comb(Var("live",_),Var("h",_))) -> true
     | _ -> false));;

let S2N_CF_CUM_A th =
  match rhs(concl th) with
    Comb(Comb(Const("FILTER",_),p),_) ->
      let _,bod = dest_gabs p in rand(rand bod)
  | _ -> failwith "S2N_CF_CUM_A";;

let S2N_CF_CUM_TAC =
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    let pc = S2N_CF_FIND asl (fun t -> S2N_CF_IS_LIVE_EQ hh t &&
      (match rhs t with
         Comb(Comb(Const("FILTER",_),_),Comb(Var("live",_),h0)) ->
           not(h0 = `h:H`)
       | _ -> false)) in
    let h0 = rand(rand(rhs(concl pc))) in
    let cum = S2N_CF_CUM_OF asl h0 in
    let th = REWRITE_RULE[GSYM APPEND_ASSOC; APPEND]
              (REWRITE_RULE[S2N_CF_FILTER_NEXT1; S2N_CF_FILTER_NEXT]
                (REWRITE_RULE[cum] pc)) in
    S2N_CF_DROP_TAC (fun c -> c = concl pc || c = concl cum) THEN
    ASSUME_TAC th);;

(* The fact ~(d = word 0) ==> ~MEM d A for the call freeing d, from the      *)
(* cumulative form of the current heap                                       *)

let S2N_CF_CUR_DIST_TAC d =
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    let cum = S2N_CF_CUM_OF asl hh in
    S2N_CF_DIST_TAC (S2N_CF_CUM_A cum) d);;

(* A fact about the live blocks of the current heap (MEM or freeable),       *)
(* from that about live h under ~(d = word 0) and the distinctness fact      *)

let S2N_CF_LIVE_LIFT_TAC =
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    let cum = S2N_CF_CUM_OF asl hh in
    REWRITE_TAC[cum] THEN
    FIRST [MATCH_MP_TAC S2N_CF_FREEABLE_FILTER; MATCH_MP_TAC S2N_CF_MEM_FILTER]
    THEN CONJ_TAC);;

(* Offsets from the connection folded: word_add (word_add x (word a))        *)
(* (word b) as word_add x (word(a + b))                                      *)

let S2N_CF_ADDR_CONV =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
  DEPTH_CONV NUM_ADD_CONV;;

(* A callee theorem for the structure at x0, with the addresses folded       *)

let S2N_CF_AT x0 th = CONV_RULE S2N_CF_ADDR_CONV (SPEC x0 th);;

(* s2n_psk_parameters_wipe                                                   *)

let S2N_CF_PSK =
  `s2n_ppw_blobs ((cont:int64#num->num)(ad:int64,val(aal:int32)))
                 (val(es:int32)) (val(len:int32))`;;

let S2N_CF_PSKW_TAC k =
  let sv = S2N_CF_STATE k in
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    let cum = S2N_CF_CUM_OF asl hh in
    let a = S2N_CF_CUM_A cum in
    let pw = S2N_CF_FIND asl (fun t -> match t with
        Comb(Comb(Const("PAIRWISE",_),_),l) ->
          can (find_term (S2N_CF_IS_CONST "s2n_cwk_freed")) l
      | _ -> false) in
    let l = rand(concl pw) in
    let cwk,rest = dest_binop `APPEND:int64 list->int64 list->int64 list` l in
    let mp,tail = dest_binop `APPEND:int64 list->int64 list->int64 list`
                    rest in
    let nth = MATCH_MP S2N_CF_PW_NEXTL
      (EQ_MP (AP_TERM (rator(concl pw))
               (prove(mk_eq(l,mk_binop `APPEND:int64 list->int64 list->
                                         int64 list` cwk
                                (mk_binop `APPEND:int64 list->int64 list->
                                            int64 list` mp tail)),
                      REFL_TAC))) pw) in
    let d1 = CONJUNCT1 nth and d2 = CONJUNCT1(CONJUNCT2 nth) in
    ASSUME_TAC(REWRITE_RULE[ALL_MAP; o_DEF] d1) THEN
    ASSUME_TAC(REWRITE_RULE[PAIRWISE_MAP] d2) THEN
    S2N_CF_DIST_TAC (mk_binop `APPEND:int64 list->int64 list->int64 list`
                       a mp) `ad:int64` THEN
    let hyp1 = subst [hh,`hh:H`]
     `~(ad:int64 = word 0)
      ==> bit 0 (ag:byte) /\ MEM (ad,val(aal:int32))
                               ((live:H->(int64#num)list) hh) /\
          val(asz:int32) <= val aal`
    and hyp2 = subst [hh,`hh:H`; S2N_CF_PSK,`psk:num list`]
     `~(len:int32 = word 0)
      ==> ~(ad:int64 = word 0) /\ s2n_psk_size <= val(es:int32) /\
          val len * val es <= val(asz:int32) /\
          ALL (s2n_blob_freeable ((live:H->(int64#num)list) hh)) psk /\
          s2n_blobs_distinct psk /\
          ALL (\v. ~(s2n_blobv_data v = ad)) psk` in
    SUBGOAL_THEN hyp1 ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `bit 0 (ag:byte) /\
                    MEM (ad:int64,val(aal:int32))
                        ((live:H->(int64#num)list) h) /\
                    val(asz:int32) <= val aal` STRIP_ASSUME_TAC THENL
       [S2N_CF_MP_TAC `~(ad:int64 = word 0)` ORELSE
        (W(fun (asl,w) -> let ath = ASSUME `~(ad:int64 = word 0)` in
           let th = MP (S2N_CF_FIND asl (fun t -> is_imp t &&
                     lhand t = `~(ad:int64 = word 0)` &&
                     free_in `bit 0 (ag:byte)` t)) ath in
           ACCEPT_TAC th));
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN S2N_CF_LIVE_LIFT_TAC THEN
      ASM_REWRITE_TAC[] THEN
      W(fun (asl,w) -> let ath = ASSUME `~(ad:int64 = word 0)` in
        let th = MP (S2N_CF_FIND asl (fun t -> is_imp t &&
                  lhand t = `~(ad:int64 = word 0)` &&
                  (match rand t with
                     Comb(Const("~",_),Comb(Comb(Const("MEM",_),_),_)) -> true
                   | _ -> false))) ath in
        MP_TAC th THEN REWRITE_TAC[MEM_APPEND; DE_MORGAN_THM] THEN SIMP_TAC[]);
      ALL_TAC] THEN
    SUBGOAL_THEN hyp2 ASSUME_TAC THENL
     [DISCH_TAC THEN
      W(fun (asl,w) ->
        let lz = `~(len:int32 = word 0)` in
        let hth = MP (S2N_CF_FIND asl (fun t -> is_imp t && lhand t = lz &&
                    free_in `s2n_psk_size <= val(es:int32)` t)) (ASSUME lz) in
        let adz = CONJUNCT1 hth in
        let mth = MP (S2N_CF_FIND asl (fun t -> is_imp t &&
                    lhand t = `~(ad:int64 = word 0)` &&
                    (match rand t with
                       Comb(Const("~",_),Comb(Comb(Const("MEM",_),_),_))
                         -> true | _ -> false))) adz in
        REWRITE_TAC[hth] THEN
        REWRITE_TAC[CONJ_ASSOC] THEN CONJ_TAC THENL
         [ALL_TAC;
          MP_TAC mth THEN REWRITE_TAC[MEM_APPEND; DE_MORGAN_THM; MEM_MAP] THEN
          REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]] THEN
        CONJ_TAC THENL
         [ALL_TAC;
          REWRITE_TAC[s2n_blobs_distinct] THEN FIRST_ASSUM ACCEPT_TAC] THEN
        REWRITE_TAC[cum] THEN
        MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 hth))) THEN
        FIRST_ASSUM(MP_TAC o check (fun th -> match concl th with
            Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("==>",_),_),_))),_)
              -> free_in `s2n_blobv_data` (concl th) && free_in a (concl th)
          | _ -> false)) THEN
        REWRITE_TAC[IMP_IMP; AND_ALL] THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN
        X_GEN_TAC `x:num` THEN BETA_TAC THEN REPEAT STRIP_TAC THEN
        MATCH_MP_TAC S2N_CF_FREEABLE_FILTER THEN ASM_REWRITE_TAC[]);
      ALL_TAC] THEN
    S2N_CF_SUB_TAC (S2N_CF_EXEC,
                    S2N_CF_AT `word_add conn (word 1544):int64` S2N_CF_PSKW)
     [`ad:int64`; `asz:int32`;
      `aal:int32`; `ag:byte`; `len:int32`; `es:int32`; hh;
      `cont:int64#num->num`; `pc:num`; `read X30 s`; `read SP s`;
      `regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
      `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] k) THEN
  S2N_CF_CUM_TAC;;

(* ------------------------------------------------------------------------- *)
(* Forgetting the facts about the fields that later calls do not need (the   *)
(* simulation slows down with the number of assumptions), but not the list   *)
(* of the addresses freed, the live blocks and the snapshot                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_FORGET_TAC vs =
  let keep c =
    (match c with
       Comb(Comb(Const("PAIRWISE",_),_),l) ->
         can (find_term (S2N_CF_IS_CONST "s2n_cwk_freed")) l
     | _ -> false) ||
    (is_eq c && (match lhs c with Comb(Var("live",_),_) -> true
                                | _ -> false)) ||
    is_alloc_snapshot c ||
    S2N_CF_IS_CONST "s2n_cf_dec" c in
  S2N_CF_DROP_TAC (fun c -> not(keep c) && exists (fun v -> vfree_in v c) vs);;

(* ~MEM c X for a context c and contexts X before it in the list of the      *)
(* contexts, which are distinct                                              *)

let S2N_CF_NOTMEM_TAC =
  W(fun (asl,w) ->
    let pw = S2N_CF_FIND asl (fun t ->
      match t with
        Comb(Comb(Const("PAIRWISE",_),Abs(x,Abs(y,Comb(Const("~",_),
          Comb(Comb(Const("=",_),x'),y'))))),l) ->
          x' = x && y' = y && vfree_in `ictx:int64` l
      | _ -> false) in
    MP_TAC pw THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[PAIRWISE; ALL; APPEND; MEM; MEM_APPEND;
                s2n_handshake_hashes_ctxs_gcc13_O2; DE_MORGAN_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_REWRITE_TAC[]);;

(* The relation of the contexts cs at the region mm, from the decoder        *)
(* invariant s2n_cf_dec ... m mm X Y Z and their relation at m (in ths)      *)

let S2N_CF_MDR_TAC mm cs ths =
  W(fun (asl,w) ->
    let dec = S2N_CF_FIND asl (fun t -> S2N_CF_IS_CONST "s2n_cf_dec" t &&
                                        rand(rator(rator(rator t))) = mm) in
    let pures = flat(map CONJUNCTS ths) in
    MAP_EVERY (fun c ->
      SUBGOAL_THEN (vsubst [mm,`mm:num`; c,`c:int64`]
        `(mdr:num->int64->num->byte list->bool) mm c 0 []`) ASSUME_TAC
      THENL
       [MATCH_MP_TAC S2N_CF_DEC_MDR THEN
        MAP_EVERY EXISTS_TAC
         [`aeadv:num->int64->(num#byte list)option`;
          `blkv:num->int64->num option`; `cipv:num->int64->C option`;
          `m:num`] THEN
        EXISTS_TAC (rand(rator(rator(concl dec)))) THEN
        EXISTS_TAC (rand(rator(concl dec))) THEN
        EXISTS_TAC (rand(concl dec)) THEN
        REWRITE_TAC[dec] THEN CONJ_TAC THENL
         [S2N_CF_NOTMEM_TAC;
          W(fun (_,w) -> ACCEPT_TAC(find (fun th -> concl th = w) pures))];
        ALL_TAC]) cs);;

(* The PRF space as the callee needs it at the call state sv: from the       *)
(* frozen fact of s0 (in the pure part, the relation of the contexts at m)   *)

let S2N_CF_PRF_PRE_TAC sv =
  let pz = `~(ps:int64 = word 0)` in
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    let mm = S2N_CF_KA asl sv in
    SUBGOAL_THEN (subst [mm,`mm:num`] (vsubst [sv,`s:armstate`]
      `~(ps:int64 = word 0)
       ==> s2n_hmac_ctxs_gcc13_O2 pc mdr mm ps ictx ikctx octx okctx s`))
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      W(fun (asl,w) ->
        let fz = MP (S2N_CF_FIND asl (fun t -> is_imp t && lhand t = pz &&
                       free_in `s2n_hmac_ctxs_gcc13_O2` t &&
                       not(vfree_in `s0:armstate` t) &&
                       is_forall(rand(rand t)))) (ASSUME pz) in
        let pure = CONJUNCT1 fz and frz = CONJUNCT2 fz in
        MP_TAC(SPECL [mm; sv] frz) THEN DISCH_THEN MATCH_MP_TAC THEN
        S2N_CF_MDR_TAC mm [`ictx:int64`; `ikctx:int64`; `octx:int64`;
                           `okctx:int64`] [pure] THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC S2N_CF_BLOCK_READ THEN
        EXISTS_TAC (mk_comb(`live:H->(int64#num)list`,hh)) THEN
        ASM_SIMP_TAC[]);
      ALL_TAC]);;

(* The decoder invariant after a call whose post is s2n_hmac_frame           *)

let S2N_CF_DEC_HMAC_TAC =
  W(fun (asl,w) ->
    let sv' = rand w in
    let mm' = S2N_CF_KA asl sv' in
    let fr = S2N_CF_FIND asl (fun t -> S2N_CF_IS_CONST "s2n_hmac_frame" t &&
                                       rand t = mm') in
    let mm = rand(rator(rator(concl fr))) in
    let dec = S2N_CF_FIND asl (fun t -> S2N_CF_IS_CONST "s2n_cf_dec" t &&
                                        rand(rator(rator(rator t))) = mm) in
    let tie = S2N_CF_FIND asl (fun t -> is_forall t &&
      (match t with
         Comb(Const("!",_),Abs(_,Comb(Const("!",_),Abs(_,
           Comb(Comb(Const("==>",_),Comb(Comb(Const("=",_),Comb(k,_)),_)),
                c))))) -> k = `mo:num->K` && length(conjuncts c) = 3
       | _ -> false)) in
    ASSUME_TAC(REWRITE_RULE[APPEND]
      (MATCH_MP S2N_CF_DEC_HMAC (CONJ dec (CONJ fr tie)))) THEN
    S2N_CF_DROP_TAC (fun c -> c = concl dec || c = concl fr));;

(* s2n_prf_free                                                              *)

let S2N_CF_PRF1 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) S2N_CF_PRF;;

let S2N_CF_PRF_TAC k =
  let sv = S2N_CF_STATE k in
  S2N_CF_CUR_DIST_TAC `ps:int64` THEN
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    let mm = S2N_CF_KA asl sv in
    SUBGOAL_THEN (subst [hh,`hh:H`]
      `~(ps:int64 = word 0) ==> MEM (ps,560) ((live:H->(int64#num)list) hh)`)
    ASSUME_TAC THENL
     [DISCH_TAC THEN S2N_CF_LIVE_LIFT_TAC THEN
      S2N_CF_MP_TAC `~(ps:int64 = word 0)`;
      ALL_TAC] THEN
    S2N_CF_SUB_HOOK_TAC (S2N_CF_PRF_PRE_TAC sv) (S2N_CF_EXEC, S2N_CF_PRF1)
     [`conn:int64`; `ps:int64`; `ictx:int64`; `ikctx:int64`; `octx:int64`;
      `okctx:int64`; mm; hh; `cont:int64#num->num`; `pc:num`; `read X30 s`;
      `read SP s`; `regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
      `tga:int64`; `msf:int64`; `fcf:int64`; `ka:int64`; `kl:num`;
      `mdr:num->int64->num->byte list->bool`; `mo:num->K`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] k) THEN
  S2N_CF_CUM_TAC THEN S2N_CF_DEC_HMAC_TAC;;

(* ------------------------------------------------------------------------- *)
(* Keeping the assumptions few: the heap of the snapshot abbreviated by a    *)
(* variable (its definition is not needed), the facts about earlier states   *)
(* dropped.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_HEAP_ABBREV_TAC =
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    if is_var hh then ALL_TAC else
    let sn = match rand w with Var(n,_) -> n | _ -> "x" in
    let hv = mk_var("h"^sn,type_of hh) in
    ABBREV_TAC (mk_eq(hv,hh)) THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = mk_eq(hh,hv))));;

let S2N_CF_STALE_TAC =
  W(fun (asl,w) ->
    let snap = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let keep = insert (rand(concl snap)) (frees w) in
    S2N_CF_DROP_TAC (fun c ->
      exists (fun v -> type_of v = `:armstate` && not(mem v keep))
             (frees c)));;

(* The decoder invariant after a call whose post is a frame fact c mdr mo    *)
(* mi F mj (s2n_hmac_frame or s2n_handshake_hashes_frame_gcc13_O2)           *)

let S2N_CF_DEC_FRAME_TAC cname lemma =
  W(fun (asl,w) ->
    let sv' = rand w in
    let mm' = S2N_CF_KA asl sv' in
    let fr = S2N_CF_FIND asl (fun t -> S2N_CF_IS_CONST cname t &&
                                       rand t = mm') in
    let mm = rand(rator(rator(concl fr))) in
    let dec = S2N_CF_FIND asl (fun t -> S2N_CF_IS_CONST "s2n_cf_dec" t &&
                                        rand(rator(rator(rator t))) = mm) in
    let tie = S2N_CF_FIND asl (fun t -> is_forall t &&
      (match t with
         Comb(Const("!",_),Abs(_,Comb(Const("!",_),Abs(_,
           Comb(Comb(Const("==>",_),Comb(Comb(Const("=",_),Comb(k,_)),_)),
                c))))) -> k = `mo:num->K` && length(conjuncts c) = 3
       | _ -> false)) in
    ASSUME_TAC(REWRITE_RULE[APPEND]
      (MATCH_MP lemma (CONJ dec (CONJ fr tie)))) THEN
    S2N_CF_DROP_TAC (fun c -> c = concl dec || c = concl fr));;

(* A live block lies in a region, so it is apart from what the regions are   *)
(* apart from, and as it is apart from NULL it does not wrap                 *)

let S2N_CF_LIVE_BLOCK = prove
 (`!regions (l:(int64#num)list) (p:int64) n y.
     ALL (\b. EX (contained b) regions) l /\ MEM (p,n) l /\
     ALL (nonoverlapping y) regions
     ==> nonoverlapping (p,n) y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ALL (\b. EX (contained b) regions) (l:(int64#num)list)` THEN
  UNDISCH_TAC `MEM (p:int64,n:num) l` THEN
  REWRITE_TAC[IMP_CONJ; GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_CF_NOWRAP = prove
 (`!(p:int64) n. nonoverlapping (p,n) (word 0,1) ==> val p + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`2 EXP 64 - val(p:int64)`; `0`]) THEN
  MP_TAC(ISPEC `p:int64` VAL_BOUND_64) THEN
  REWRITE_TAC[ARITH_RULE `0 < 1`; WORD_ADD_0] THEN DISCH_TAC THEN
  SUBGOAL_THEN `word_add (p:int64) (word(2 EXP 64 - val p)) =
                word(val p + (2 EXP 64 - val p))` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD; WORD_VAL]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `x < 2 EXP 64 ==> x + (2 EXP 64 - x) = 2 EXP 64`]
  THEN
  SUBGOAL_THEN `word(2 EXP 64):int64 = word 0` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD; DIMINDEX_64] THEN
    CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* s2n_handshake_hashes_free                                                 *)

let S2N_CF_HASHES1 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
  (S2N_CF_AT `word_add conn (word 1912):int64` S2N_CF_HASHES);;

let S2N_CF_HASHES_PRE_TAC sv =
  let pz = `~(hsp:int64 = word 0)` in
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    let mm = S2N_CF_KA asl sv in
    SUBGOAL_THEN (subst [mm,`mm:num`] (vsubst [sv,`s:armstate`]
      `~(hsp:int64 = word 0)
       ==> s2n_handshake_hashes_live_gcc13_O2 pc mdr mm hsp hctx s`))
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      W(fun (asl,w) ->
        let fz = MP (S2N_CF_FIND asl (fun t -> is_imp t && lhand t = pz &&
                       free_in `s2n_handshake_hashes_live_gcc13_O2` t &&
                       not(vfree_in `s0:armstate` t) &&
                       is_forall(rand(rand t)))) (ASSUME pz) in
        let pure = REWRITE_RULE[s2n_handshake_hashes_ctxs_gcc13_O2; ALL]
                     (CONJUNCT1 fz)
        and frz = CONJUNCT2 fz in
        MP_TAC(SPECL [mm; sv] frz) THEN DISCH_THEN MATCH_MP_TAC THEN
        S2N_CF_MDR_TAC mm
          (map (fun i -> mk_comb(`hctx:num->int64`,mk_small_numeral i))
               (0--7)) [pure] THEN
        ASM_REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2; ALL] THEN
        MATCH_MP_TAC S2N_CF_BLOCK_READ THEN
        EXISTS_TAC (mk_comb(`live:H->(int64#num)list`,hh)) THEN
        ASM_SIMP_TAC[]);
      ALL_TAC]);;

let S2N_CF_HASHES_TAC k =
  let sv = S2N_CF_STATE k in
  let pz = `~(hsp:int64 = word 0)` in
  S2N_CF_CUR_DIST_TAC `hsp:int64` THEN
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    let mm = S2N_CF_KA asl sv in
    SUBGOAL_THEN (subst [hh,`hh:H`]
      `~(hsp:int64 = word 0)
       ==> MEM (hsp,496) ((live:H->(int64#num)list) hh) /\
           ALL (nonoverlapping (hsp,496)) [word(pc + 1016080),205832] /\
           val hsp + 496 <= 2 EXP 64`)
    ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `MEM (hsp:int64,496) ((live:H->(int64#num)list) h)`
      ASSUME_TAC THENL [S2N_CF_MP_TAC pz; ALL_TAC] THEN
      SUBGOAL_THEN
       `nonoverlapping (hsp:int64,496) (word(pc + 1016080),205832) /\
        nonoverlapping (hsp:int64,496) (word 0,1)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC S2N_CF_LIVE_BLOCK THEN
        MAP_EVERY EXISTS_TAC [`regions:(int64#num)list`;
                              `(live:H->(int64#num)list) h`] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [S2N_CF_LIVE_LIFT_TAC THEN S2N_CF_MP_TAC pz;
        ASM_REWRITE_TAC[ALL];
        MATCH_MP_TAC S2N_CF_NOWRAP THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    S2N_CF_SUB_HOOK_TAC (S2N_CF_HASHES_PRE_TAC sv)
     (S2N_CF_EXEC, S2N_CF_HASHES1)
     [`hsp:int64`; `hctx:num->int64`; hh; `cont:int64#num->num`; mm;
      `pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
      `align:num`; `heap_repr:H->armstate->bool`;
      `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
      `free:H->int64->H`; `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`;
      `fcf:int64`; `ka:int64`; `kl:num`;
      `mdr:num->int64->num->byte list->bool`; `mo:num->K`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] k) THEN
  S2N_CF_CUM_TAC THEN
  S2N_CF_DEC_FRAME_TAC "s2n_handshake_hashes_frame_gcc13_O2"
    S2N_CF_DEC_HASHES;;

let S2N_CF_WK_VARS =
 [`kv:num->int64->kex_obj option`; `xv:num->int64->x509_obj option`;
  `dhv:num->int64->bool`; `ko:num->K`; `xo:num->K`; `dho:num->K`;
  `pkf:int64`; `xcf:int64`; `xpf:int64`; `xff:int64`; `dff:int64`;
  `epk1:int64`; `epk2:int64`; `k1:int64`; `k2:int64`; `k3:int64`;
  `k4:int64`; `ctx:int64`; `ch:int64`; `dh:int64`; `crl:int64`; `v:num`;
  `b1:num`; `b2:num`; `b3:num`; `b4:num`; `b5:num`; `b6:num`; `kb1:num`;
  `kb2:num`; `kb3:num`; `cc:num`; `ct:num`; `ad:int64`; `asz:int32`;
  `aal:int32`; `ag:byte`; `es:int32`; `len:int32`; `ps:int64`];;

(* Facts about earlier heaps, and the distinctness facts of the calls done   *)

let S2N_CF_OLDHEAP_TAC =
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    let hty = type_of hh in
    S2N_CF_DROP_TAC (fun c ->
      exists (fun v -> type_of v = hty && not(v = hh) && not(v = `h:H`))
             (frees c)));;

let S2N_CF_DISTDROP_TAC =
  S2N_CF_DROP_TAC (fun c ->
    is_imp c &&
    (match rand c with
       Comb(Const("~",_),Comb(Comb(Const("MEM",_),_),l)) ->
         can (find_term (S2N_CF_IS_CONST "s2n_cwk_freed")) l
     | _ -> false));;

let S2N_CF_CLEAN_TAC vs =
  S2N_CF_HEAP_ABBREV_TAC THEN S2N_CF_STALE_TAC THEN S2N_CF_FORGET_TAC vs THEN
  S2N_CF_OLDHEAP_TAC THEN S2N_CF_DISTDROP_TAC;;

(* ------------------------------------------------------------------------- *)
(* The managed I/O (lemma S2N_CF_IO) at 0x59f30                              *)
(* ------------------------------------------------------------------------- *)

(* The PAIRWISE fact of the addresses freed as APPEND A (CONS d1 (CONS d2    *)
(* B)), for the list A of the cumulative form and its next element d1        *)

let S2N_CF_PW_SPLIT asl atm d1 =
  let pw = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("PAIRWISE",_),_),l) -> is_comb l &&
        (match strip_comb l with
           Const("APPEND",_),[a;_] ->
             (match a with Comb(Comb(Comb(Const("s2n_cwk_freed",_),_),_),_)
                             -> true
                         | _ -> false)
         | _ -> false)
    | _ -> false) asl) in
  let l = rand(concl pw) in
  let cwk,rest = dest_binop `APPEND:int64 list->int64 list->int64 list` l in
  let mp,tail = dest_binop `APPEND:int64 list->int64 list->int64 list` rest in
  let rec drop t = match t with
      Comb(Comb(Const("CONS",_),x),y) -> if x = d1 then t else drop y
    | _ -> failwith "S2N_CF_PW_SPLIT: no such element" in
  let t1 = drop tail in
  let d2 = rand(rator(rand t1)) and b = rand(rand t1) in
  let ap = `APPEND:int64 list->int64 list->int64 list` in
  let l' = mk_binop ap atm (mk_cons d1 (mk_cons d2 b)) in
  let eth = prove(mk_eq(l,l'),REWRITE_TAC[APPEND; GSYM APPEND_ASSOC]) in
  EQ_MP (AP_TERM (rator(concl pw)) eth) pw, b;;

(* The live blocks after the lemma, with the list of the addresses freed     *)
(* normalized                                                                *)

let S2N_CF_LIVE_NORM_TAC =
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    let th = S2N_CF_FIND asl (fun t -> S2N_CF_IS_LIVE_EQ hh t) in
    S2N_CF_DROP_TAC (fun c -> c = concl th) THEN
    ASSUME_TAC(REWRITE_RULE[GSYM APPEND_ASSOC; APPEND] th));;

(* The lemma with the stack pointer of the function body, sp + 304, and the  *)
(* stack addresses folded                                                    *)

let S2N_CF_IO304 =
  let vs,bod = strip_forall(concl S2N_CF_IO) in
  let spv = `sp:int64` and stv = `stackpointer:int64` in
  let th = INST [`word_add stackpointer (word 304):int64`,spv]
                (SPECL vs S2N_CF_IO) in
  GENL (map (fun v -> if v = spv then stv else v) vs)
       (CONV_RULE S2N_CF_ADDR_CONV th);;

let S2N_CF_IOCALL_TAC k =
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    let cum = S2N_CF_CUM_OF asl hh in
    let atm = S2N_CF_CUM_A cum in
    let d1 = `if bit 8 (fw:int32) then rctx:int64 else word 0` in
    let pw,b = S2N_CF_PW_SPLIT asl atm d1 in
    ASSUME_TAC pw THEN
    S2N_CF_SUB_TAC (S2N_CF_EXEC, S2N_CF_IO304)
     [`conn:int64`; `fw:int32`; `rctx:int64`; `sctx:int64`; `x19v:int64`;
      atm; b; `h:H`; hh; `cont:int64#num->num`; `pc:num`;
      `stackpointer:int64`;
      `regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
      `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] k THEN
    S2N_CF_DROP_TAC (fun c -> c = concl pw)) THEN
  S2N_CF_LIVE_NORM_TAC;;

(* ------------------------------------------------------------------------- *)
(* The blobs (s2n_free), the stuffers (s2n_stuffer_free) and the validator   *)
(* (s2n_x509_validator_wipe of an empty validator)                           *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_MEMVAL asl a n sv =
  S2N_CF_VALUE asl (vsubst [a,`a:int64`; n,`n:num`]
                     `read (memory :> bytes(a:int64,n))`) sv;;
let S2N_CF_STUF_TAC k =
  let sv = S2N_CF_STATE k in
  W(fun (asl,w) ->
    let st = S2N_CF_VALUE asl `read X0` sv in
    let t = S2N_CF_MEMVAL asl st `24` sv in
    let fa = rand(concl(S2N_CF_ADDR_CONV
               (vsubst [st,`a:int64`] `word_add (a:int64) (word 36)`))) in
    let f = S2N_CF_VALUE asl (vsubst [fa,`a:int64`]
              `read (memory :> bytes8 (a:int64))`) sv in
    let b0 = mk_comb(`bit 0:byte->bool`,f) in
    let d = mk_cond(b0,mk_comb(`s2n_blobv_data`,t),`word 0:int64`) in
    let dz = mk_neg(mk_eq(d,`word 0:int64`)) in
    S2N_CF_CUR_DIST_TAC d THEN
    W(fun (asl,w) ->
      let hh = S2N_CF_SNAP_HEAP asl in
      SUBGOAL_THEN (mk_imp(b0,list_mk_comb(`s2n_blob_freeable`,
                     [mk_comb(`live:H->(int64#num)list`,hh); t])))
      ASSUME_TAC THENL
       [DISCH_TAC THEN S2N_CF_LIVE_LIFT_TAC THENL
         [S2N_CF_MP_TAC b0;
          FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
            lhand(concl th) = dz)) THEN
          REWRITE_TAC[ASSUME b0]];
        ALL_TAC] THEN
      S2N_CF_SUB_TAC (S2N_CF_EXEC, S2N_CF_AT st S2N_CF_STUFFER)
       [t; f; hh; `cont:int64#num->num`; `pc:num`; `read X30 s`;
        `read SP s`; `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
        `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`] k)) THEN
  S2N_CF_CUM_TAC THEN S2N_CF_CLEAN_TAC [];;

(* word_sub (word_add x (word a)) (word b) for numerals a >= b as            *)
(* word_add x (word(a - b)), the form the frame tactics place in the stack   *)

let S2N_CF_WSUB_CONV tm =
  match tm with
    Comb(Comb(Const("word_sub",_),Comb(Comb(Const("word_add",_),x),
         Comb(Const("word",_),a))),Comb(Const("word",_),b))
      when is_numeral a && is_numeral b &&
           dest_numeral b <=/ dest_numeral a ->
      let c = mk_numeral(dest_numeral a -/ dest_numeral b) in
      let tm' = mk_binop `word_add:int64->int64->int64` x
                  (mk_comb(`word:num->int64`,c)) in
      prove(mk_eq(tm,tm'),CONV_TAC WORD_RULE)
  | _ -> failwith "S2N_CF_WSUB_CONV";;

let S2N_CF_VALIDATOR_TAC k =
  let sv = S2N_CF_STATE k in
  W(fun (asl,w) ->
    let ra = S2N_CF_VALUE asl `read X30` sv
    and spv = S2N_CF_VALUE asl `read SP` sv in
    let th = CONV_RULE(ONCE_DEPTH_CONV S2N_CF_WSUB_CONV)
      (SPECL [`pc:num`; ra; spv]
        (S2N_CF_AT `word_add conn (word 3592):int64`
          S2N_X509_VALIDATOR_WIPE_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
    S2N_CF_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_CF_EXEC, th) [] k);;

(* ------------------------------------------------------------------------- *)
(* s2n_async_offload_op_free (whose callback has a stack window of symbolic  *)
(* size), s2n_client_hello_free_raw_message, s2n_crypto_parameters_free      *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_WIN_CONTAINED = prove
 (`!sp:int64 sk n.
     n <= sk + 272 /\ sk + 352 <= 2 EXP 64
     ==> contained (word_sub (word_add sp (word 304)) (word(n + 32)),n + 32)
                   (word_sub sp (word sk),sk + 352)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub (word_add sp (word 304)) (word(n + 32)))
                         (word_sub sp (word sk)):int64 = word((sk + 272) - n)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 272) - n < 2 EXP 64` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[VAL_WORD_EQ; DIMINDEX_64] THEN ASM_ARITH_TAC);;

let S2N_CF_WIN_NONOV = prove
 (`!sp:int64 sk n a l.
     n <= sk + 272 /\ sk + 352 <= 2 EXP 64 /\
     nonoverlapping_modulo (2 EXP 64) (val(word_sub sp (word sk)),sk + 352)
                           (a,l)
     ==> nonoverlapping_modulo (2 EXP 64)
          (val(word_sub (word_add sp (word 304)) (word(n + 32))),n + 32)
          (a,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NONOVERLAPPING_MODULO_SUBREGIONS THEN
  MAP_EVERY EXISTS_TAC [`val(word_sub sp (word sk):int64)`; `sk + 352`;
                        `a:num`; `l:num`] THEN
  ASM_REWRITE_TAC[CONTAINED_MODULO_REFL; LE_REFL] THEN
  MP_TAC(SPECL [`sp:int64`; `sk:num`; `n:num`] S2N_CF_WIN_CONTAINED) THEN
  ASM_REWRITE_TAC[contained; DIMINDEX_64]);;

let S2N_CF_ASYNC_SIDE_TAC =
  REWRITE_TAC[ALL; NONOVERLAPPING_CLAUSES] THEN REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ALIGNED_WORD_TAC THEN NO_TAC;
         MATCH_MP_TAC S2N_CF_WIN_NONOV THEN EXISTS_TAC `sk:num` THEN
         ASM_REWRITE_TAC[] THEN NO_TAC;
         ONCE_REWRITE_TAC[NONOVERLAPPING_MODULO_SYM] THEN
         MATCH_MP_TAC S2N_CF_WIN_NONOV THEN EXISTS_TAC `sk:num` THEN
         ASM_REWRITE_TAC[] THEN NONOVERLAPPING_TAC;
         NONOVERLAPPING_TAC]
  ORELSE (PRINT_GOAL_TAC THEN FAIL_TAC "S2N_CF_ASYNC_SIDE_TAC");;

let S2N_CF_ASYNC_TAC k =
  let sv = S2N_CF_STATE k in
  let c = `~(fp:int64 = word 0) /\ ~(r:int32 = word 0)` in
  W(fun (asl,w) ->
    let ra = S2N_CF_VALUE asl `read X30` sv
    and spv = S2N_CF_VALUE asl `read SP` sv in
    let ith = SPECL [`fp:int64`; `r:int32`; `n:num`; `cr:int64`; `cl:num`;
                     `pc:num`; ra; spv; `tga:int64`; `tlsb:int64`;
                     `ea:int64`; `el:num`; `ev:num`]
               (S2N_CF_AT `word_add conn (word 3648):int64` S2N_CF_ASYNC) in
    let ant = lhand(concl ith) in
    SUBGOAL_THEN
     `contained (word_sub (word_add stackpointer (word 304)) (word(n + 32)):
                 int64,n + 32) (word_sub stackpointer (word sk),sk + 352)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_CF_WIN_CONTAINED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN ant ASSUME_TAC THENL [S2N_CF_ASYNC_SIDE_TAC; ALL_TAC] THEN
    S2N_CF_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_CF_EXEC,
                    MP ith (ASSUME ant)) [] k THEN
    S2N_CF_DROP_TAC (fun t -> t = ant)) THEN
  (* the window in the form that the frame tactics place in the stack *)
  SUBGOAL_THEN
   `word_sub (word_add stackpointer (word 304)) (word(n + 32)):int64 =
    word_add (word_sub stackpointer (word sk)) (word((sk + 272) - n))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN REWRITE_TAC[WORD_ADD] THEN
    CONV_TAC WORD_RULE;
    FIRST_X_ASSUM(fun eth -> RULE_ASSUM_TAC(REWRITE_RULE[eth]))] THEN
  ASM_CASES_TAC c THEN
  FIRST_X_ASSUM(fun cth ->
    FIRST_X_ASSUM(fun xth ->
      if is_eq(concl xth) && is_cond(rhs(concl xth)) &&
         vfree_in `r:int32` (concl xth)
      then ASSUME_TAC(REWRITE_RULE[cth] xth) else NO_TAC) THEN
    ASSUME_TAC cth);;

(* s2n_free and s2n_client_hello_free_raw_message on a blob                  *)

let S2N_CF_BLOBCALL_TAC th k =
  let sv = S2N_CF_STATE k in
  W(fun (asl,w) ->
    let b = S2N_CF_VALUE asl `read X0` sv in
    let u = S2N_CF_MEMVAL asl b `24` sv in
    let d = mk_comb(`s2n_blobv_data`,u) in
    S2N_CF_CUR_DIST_TAC d THEN
    W(fun (asl,w) ->
      let hh = S2N_CF_SNAP_HEAP asl in
      SUBGOAL_THEN (list_mk_comb(`s2n_blob_freeable`,
                     [mk_comb(`live:H->(int64#num)list`,hh); u]))
      ASSUME_TAC THENL
       [S2N_CF_LIVE_LIFT_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      S2N_CF_SUB_TAC (S2N_CF_EXEC, S2N_CF_AT b th)
       [u; hh; `cont:int64#num->num`; `pc:num`; `read X30 s`; `read SP s`;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
        `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`] k)) THEN
  S2N_CF_CUM_TAC THEN S2N_CF_CLEAN_TAC [];;

let S2N_CF_FREEB_TAC = S2N_CF_BLOBCALL_TAC S2N_CF_FREE;;

let S2N_CF_CHRAW_TAC = S2N_CF_BLOBCALL_TAC S2N_CF_CHRAW;;

(* The hypothesis of S2N_CF_CP at the current region mi of AWS-LC, from      *)
(* that of the spec at m                                                     *)

let S2N_CF_CP_HYP = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m mi X Y Z p (l:(int64#num)list) l'
    c1 a1 c2 a2 (ctxs:int64 list).
     s2n_cf_dec mdr aeadv blkv cipv m mi X Y Z /\
     (~(c1 = word 0) ==> ~MEM c1 Z) /\ (~(c2 = word 0) ==> ~MEM c2 Z) /\
     (~(a1 = word 0) ==> ~MEM a1 Y) /\ (~(a2 = word 0) ==> ~MEM a2 Y) /\
     (~(p = word 0) ==> MEM (p,952) l') /\
     PAIRWISE (\x y. ~(x = y)) ctxs /\
     (~(p = word 0)
      ==> MEM (p,952) l /\
          (~(c1 = word 0) ==> ~(cipv m c1 = NONE) /\ ~(c1 = c2)) /\
          (~(a1 = word 0)
           ==> ~(aeadv m a1 = NONE) /\ ~(blkv m a1 = NONE) /\ ~(a1 = a2)) /\
          (~(c2 = word 0) ==> ~(cipv m c2 = NONE)) /\
          (~(a2 = word 0) ==> ~(aeadv m a2 = NONE) /\ ~(blkv m a2 = NONE)))
     ==> (~(p = word 0)
          ==> MEM (p,952) l' /\ PAIRWISE (\x y. ~(x = y)) ctxs /\
              (~(c1 = word 0) ==> ~(cipv mi c1 = NONE) /\ ~(c1 = c2)) /\
              (~(a1 = word 0)
               ==> ~(aeadv mi a1 = NONE) /\ ~(blkv mi a1 = NONE) /\
                   ~(a1 = a2)) /\
              (~(c2 = word 0) ==> ~(cipv mi c2 = NONE)) /\
              (~(a2 = word 0)
               ==> ~(aeadv mi a2 = NONE) /\ ~(blkv mi a2 = NONE)))`,
  REWRITE_TAC[s2n_cf_dec] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_MESON_TAC[]);;

let S2N_CF_FIND_PW asl tm =
  S2N_CF_FIND asl (fun t -> match t with
      Comb(Comb(Const("PAIRWISE",_),_),l) -> vfree_in tm l
    | _ -> false);;

let S2N_CF_CTX_PW_TAC =
  W(fun (asl,w) ->
    let pw = S2N_CF_FIND_PW asl `ictx:int64` in
    MP_TAC pw THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[PAIRWISE; ALL; APPEND; s2n_handshake_hashes_ctxs_gcc13_O2]
    THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_CF_OBJ_DIST_TAC c =
  W(fun (asl,w) ->
    let pw = S2N_CF_FIND_PW asl c in
    MP_TAC pw THEN POP_ASSUM_LIST(K ALL_TAC) THEN
    REWRITE_TAC[PAIRWISE; ALL; MEM] THEN MESON_TAC[]);;

let S2N_CF_CP_PRE_TAC sv pz cs =
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    let mm = S2N_CF_KA asl sv in
    let fz0 = S2N_CF_FIND asl (fun t -> is_imp t && lhand t = pz &&
                not(vfree_in `s0:armstate` t) &&
                is_conj(rand t) && is_forall(rand(rand t))) in
    let pre = mk_imp(pz,rand(concl(SPECL [mm; sv]
                (CONJUNCT2(UNDISCH fz0))))) in
    SUBGOAL_THEN pre ASSUME_TAC THENL
     [DISCH_TAC THEN
      (let fz = MP fz0 (ASSUME pz) in
       let pure = REWRITE_RULE[ALL] (CONJUNCT1 fz) and frz = CONJUNCT2 fz in
       MP_TAC(SPECL [mm; sv] frz) THEN DISCH_THEN MATCH_MP_TAC THEN
       S2N_CF_MDR_TAC mm cs [pure] THEN
       ASM_REWRITE_TAC[ALL] THEN
       MATCH_MP_TAC S2N_CF_BLOCK_READ THEN
       EXISTS_TAC (mk_comb(`live:H->(int64#num)list`,hh)) THEN
       ASM_SIMP_TAC[]);
      ALL_TAC]);;

let S2N_CF_CP1 pp = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) (SPEC pp S2N_CF_CP);;

let S2N_CF_DEC_CP_TAC =
  W(fun (asl,w) ->
    let sv' = rand w in
    let mm' = S2N_CF_KA asl sv' in
    let cpp = S2N_CF_FIND asl (fun t -> S2N_CF_IS_CONST "s2n_cf_cp_post" t &&
                                        rand t = mm') in
    let mm = el 4 (snd(strip_comb(concl cpp))) in
    let dec = S2N_CF_FIND asl (fun t -> S2N_CF_IS_CONST "s2n_cf_dec" t &&
                                        rand(rator(rator(rator t))) = mm) in
    ASSUME_TAC(REWRITE_RULE[APPEND]
      (MATCH_MP S2N_CF_DEC_CP (CONJ dec cpp))) THEN
    S2N_CF_DROP_TAC (fun c -> c = concl dec));;

let S2N_CF_CP_TAC k =
  let sv = S2N_CF_STATE k in
  W(fun (asl,w) ->
    let pp = S2N_CF_VALUE asl `read X0` sv in
    let first = (pp = `word_add conn (word 168):int64`) in
    let p,c1,a1,c2,a2,cs =
      if first then
        `p1:int64`,`ca1:int64`,`aa1:int64`,`ca2:int64`,`aa2:int64`,
        [`i1:int64`; `ik1:int64`; `o1:int64`; `ok1:int64`; `i2:int64`;
         `ik2:int64`; `o2:int64`; `ok2:int64`]
      else
        `p2:int64`,`ca3:int64`,`aa3:int64`,`ca4:int64`,`aa4:int64`,
        [`i3:int64`; `ik3:int64`; `o3:int64`; `ok3:int64`; `i4:int64`;
         `ik4:int64`; `o4:int64`; `ok4:int64`] in
    let pz = mk_neg(mk_eq(p,`word 0:int64`)) in
    S2N_CF_CUR_DIST_TAC p THEN
    W(fun (asl,w) ->
      let hh = S2N_CF_SNAP_HEAP asl in
      let mm = S2N_CF_KA asl sv in
      let dec = S2N_CF_FIND asl (fun t -> S2N_CF_IS_CONST "s2n_cf_dec" t &&
                                          rand(rator(rator(rator t))) = mm) in
      let _,dargs = strip_comb(concl dec) in
      let xl = el 6 dargs and yl = el 7 dargs and zl = el 8 dargs in
      let lth = SPECL [`mdr:num->int64->num->byte list->bool`;
                       `aeadv:num->int64->(num#byte list)option`;
                       `blkv:num->int64->num option`;
                       `cipv:num->int64->C option`; `m:num`; mm; xl; yl; zl;
                       p; `(live:H->(int64#num)list) h`;
                       mk_comb(`live:H->(int64#num)list`,hh);
                       c1; a1; c2; a2; mk_list(cs,`:int64`)] S2N_CF_CP_HYP in
      MP_TAC lth THEN ANTS_TAC THENL
       [REPEAT CONJ_TAC THENL
         [ACCEPT_TAC dec;
          S2N_CF_OBJ_DIST_TAC c1; S2N_CF_OBJ_DIST_TAC c2;
          S2N_CF_OBJ_DIST_TAC a1; S2N_CF_OBJ_DIST_TAC a2;
          DISCH_TAC THEN S2N_CF_LIVE_LIFT_TAC THEN S2N_CF_MP_TAC pz;
          S2N_CF_CTX_PW_TAC;
          FIRST_ASSUM ACCEPT_TAC];
        DISCH_TAC] THEN
      S2N_CF_SUB_HOOK_TAC (S2N_CF_CP_PRE_TAC sv pz cs)
       (S2N_CF_EXEC, S2N_CF_CP1 pp)
       [p; c1; a1; c2; a2; el 0 cs; el 1 cs; el 2 cs; el 3 cs; el 4 cs;
        el 5 cs; el 6 cs; el 7 cs; mm; hh; `cont:int64#num->num`; `pc:num`;
        `read X30 s`; `read SP s`; `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
        `tga:int64`; `msf:int64`; `fcf:int64`; `cff:int64`; `aff:int64`;
        `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
        `mo:num->K`; `aeadv:num->int64->(num#byte list)option`;
        `blkv:num->int64->num option`; `cipv:num->int64->C option`;
        `ao:num->L`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k)) THEN
  S2N_CF_CUM_TAC THEN S2N_CF_DEC_CP_TAC THEN S2N_CF_CLEAN_TAC [];;

(* ------------------------------------------------------------------------- *)
(* The ends of phase 1                                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_DEC_ERR = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m m' X.
     s2n_cf_dec mdr aeadv blkv cipv m m' X [] []
     ==> (!q a bs. ~MEM q X /\ mdr m q a bs ==> mdr m' q a bs) /\
         aeadv m' = aeadv m /\ blkv m' = blkv m /\ cipv m' = cipv m`,
  REWRITE_TAC[s2n_cf_dec; MEM; FUN_EQ_THM] THEN MESON_TAC[]);;

let S2N_CF_FREED_TAC =
  REWRITE_TAC[s2n_cf_freed1; s2n_cf_freed2; MAP; APPEND; GSYM APPEND_ASSOC]
  THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV);;

let S2N_CF_ERR_END_TAC =
  S2N_CF_FINAL_TAC THEN TRY DISJ2_TAC THEN
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    let sv = rand(concl(snd(find (is_alloc_snapshot o concl o snd) asl))) in
    let mm = S2N_CF_KA asl sv in
    let dec = S2N_CF_FIND asl (S2N_CF_IS_CONST "s2n_cf_dec") in
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC hh THEN ASM_REWRITE_TAC[] THEN S2N_CF_FREED_TAC THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC mm THEN REWRITE_TAC[APPEND] THEN
      MP_TAC(MATCH_MP S2N_CF_DEC_ERR dec) THEN
      REWRITE_TAC[s2n_handshake_hashes_ctxs_gcc13_O2] THEN SIMP_TAC[]]);;

(* The AWS-LC facts of the success end, from the decoder invariant after     *)
(* the two crypto parameters and their posts                                 *)

let S2N_CF_PW4_LEMMA = prove
 (`!a b c d:int64.
     PAIRWISE (\p q. p = word 0 \/ ~(p = q)) [a; b; c; d]
     ==> (~(a = word 0) ==> ~(a = c) /\ ~(a = d)) /\
         (~(b = word 0) ==> ~(b = c) /\ ~(b = d))`,
  REWRITE_TAC[PAIRWISE; ALL] THEN MESON_TAC[]);;

let S2N_CF_AWSOK_DEC = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m mk X Y Z ctxs.
     s2n_cf_dec mdr aeadv blkv cipv m mk X Y Z /\
     (!q. MEM q X ==> MEM q ctxs)
     ==> (!q a bs. ~MEM q ctxs /\ mdr m q a bs ==> mdr mk q a bs) /\
         (!x. ~MEM x Y ==> aeadv mk x = aeadv m x /\ blkv mk x = blkv m x) /\
         (!x. ~MEM x Z ==> cipv mk x = cipv m x)`,
  REWRITE_TAC[s2n_cf_dec] THEN MESON_TAC[]);;

let S2N_CF_AWSOK_CP1 = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) mi mj mk p1 ca1 aa1 ca2 aa2
    p2 ca3 aa3 ca4 aa4 F1 F2.
     s2n_cf_cp_post mdr aeadv blkv cipv mi p1 ca1 aa1 ca2 aa2 F1 mj /\
     s2n_cf_cp_post mdr aeadv blkv cipv mj p2 ca3 aa3 ca4 aa4 F2 mk /\
     (~(ca1 = word 0) ==> ~(ca1 = ca3) /\ ~(ca1 = ca4)) /\
     (~(ca2 = word 0) ==> ~(ca2 = ca3) /\ ~(ca2 = ca4)) /\
     (~(aa1 = word 0) ==> ~(aa1 = aa3) /\ ~(aa1 = aa4)) /\
     (~(aa2 = word 0) ==> ~(aa2 = aa3) /\ ~(aa2 = aa4))
     ==> ~(p1 = word 0)
         ==> ALL (\x. ~(x = word 0) ==> cipv mk x = NONE) [ca1; ca2] /\
             ALL (\x. ~(x = word 0) ==> aeadv mk x = NONE /\ blkv mk x = NONE)
                 [aa1; aa2]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cf_cp_post; ALL] THEN
  ASM_CASES_TAC `p1:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `p2:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[]);;

let S2N_CF_AWSOK_CP2 = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) mj mk p2 ca3 aa3 ca4 aa4 F2.
     s2n_cf_cp_post mdr aeadv blkv cipv mj p2 ca3 aa3 ca4 aa4 F2 mk
     ==> ~(p2 = word 0)
         ==> ALL (\x. ~(x = word 0) ==> cipv mk x = NONE) [ca3; ca4] /\
             ALL (\x. ~(x = word 0) ==> aeadv mk x = NONE /\ blkv mk x = NONE)
                 [aa3; aa4]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_cf_cp_post; ALL] THEN
  ASM_CASES_TAC `p2:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[]);;

let S2N_CF_AWSOK_END = prove
 (`!(mdr:num->int64->num->byte list->bool)
    (aeadv:num->int64->(num#byte list)option) (blkv:num->int64->num option)
    (cipv:num->int64->C option) m mi mj mk X p1 ca1 aa1 ca2 aa2
    p2 ca3 aa3 ca4 aa4 F1 F2 ctxs.
     s2n_cf_dec mdr aeadv blkv cipv m mk X [aa1; aa2; aa3; aa4]
                [ca1; ca2; ca3; ca4] /\
     s2n_cf_cp_post mdr aeadv blkv cipv mi p1 ca1 aa1 ca2 aa2 F1 mj /\
     s2n_cf_cp_post mdr aeadv blkv cipv mj p2 ca3 aa3 ca4 aa4 F2 mk /\
     (!q. MEM q X ==> MEM q ctxs) /\
     PAIRWISE (\p q. p = word 0 \/ ~(p = q)) [ca1; ca2; ca3; ca4] /\
     PAIRWISE (\p q. p = word 0 \/ ~(p = q)) [aa1; aa2; aa3; aa4]
     ==> S2N_CF_AWSOK mdr aeadv blkv cipv m ctxs p1 ca1 aa1 ca2 aa2
                      p2 ca3 aa3 ca4 aa4 mk`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th ->
    let dth,rest = CONJ_PAIR th in
    let c1,rest = CONJ_PAIR rest in
    let c2,rest = CONJ_PAIR rest in
    let ith,rest = CONJ_PAIR rest in
    let pc,pa = CONJ_PAIR rest in
    let pcs = MATCH_MP S2N_CF_PW4_LEMMA pc
    and pas = MATCH_MP S2N_CF_PW4_LEMMA pa in
    let cp1 = MATCH_MP S2N_CF_AWSOK_CP1
      (end_itlist CONJ [c1; c2; CONJUNCT1 pcs; CONJUNCT2 pcs;
                        CONJUNCT1 pas; CONJUNCT2 pas]) in
    REWRITE_TAC[S2N_CF_AWSOK; MATCH_MP S2N_CF_AWSOK_DEC (CONJ dth ith);
                MATCH_MP S2N_CF_AWSOK_CP2 c2; cp1]));;

let S2N_CF_OK_END_TAC =
  FIRST_ASSUM(fun th ->
    if concl th = `~(~(fp:int64 = word 0) /\ ~(r:int32 = word 0))`
    then ASSUME_TAC(REWRITE_RULE[DE_MORGAN_THM] th) else NO_TAC) THEN
  S2N_CF_FINAL_TAC THEN TRY DISJ1_TAC THEN
  W(fun (asl,w) ->
    let hh = S2N_CF_SNAP_HEAP asl in
    let sv = rand(concl(snd(find (is_alloc_snapshot o concl o snd) asl))) in
    let mm = S2N_CF_KA asl sv in
    let dec = S2N_CF_FIND asl (S2N_CF_IS_CONST "s2n_cf_dec") in
    let cpp p = S2N_CF_FIND asl (fun t -> S2N_CF_IS_CONST "s2n_cf_cp_post" t
                   && el 5 (snd(strip_comb t)) = p) in
    let cp1 = cpp `p1:int64` and cp2 = cpp `p2:int64` in
    let pwc = S2N_CF_FIND_PW asl `ca1:int64`
    and pwa = S2N_CF_FIND_PW asl `aa1:int64` in
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC hh THEN ASM_REWRITE_TAC[] THEN S2N_CF_FREED_TAC THEN
      ASM_REWRITE_TAC[];
      EXISTS_TAC mm THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC S2N_CF_AWSOK_END THEN
      MAP_EVERY EXISTS_TAC [el 4 (snd(strip_comb(concl cp1)));
                            el 11 (snd(strip_comb(concl cp1)));
                            el 6 (snd(strip_comb(concl dec)));
                            el 10 (snd(strip_comb(concl cp1)));
                            el 10 (snd(strip_comb(concl cp2)))] THEN
      REWRITE_TAC[dec; cp1; cp2; pwc; pwa] THEN
      REWRITE_TAC[MEM; MEM_APPEND] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Phase 1                                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_PH1_SETUP_TAC =
  S2N_CF_PH1_INTRO_TAC THEN S2N_CF_PH1_PREP_TAC THEN S2N_CF_TIES_TAC THEN
  S2N_CF_EXPAND_FREED_TAC THEN S2N_CF_PH1_INIT_TAC THEN
  S2N_CF_CRL_FREEZE_TAC THEN S2N_CF_FREEZE_TAC;;

let S2N_CF_END_TAC =
  W(fun (asl,w) ->
    let pcv = S2N_CF_VALUE asl `read PC` (rand w) in
    if pcv = `returnaddress:int64` then S2N_CF_ERR_END_TAC
    else S2N_CF_OK_END_TAC);;

let S2N_CF_PHASE1_TAC =
  S2N_CF_PH1_SETUP_TAC THEN
  S2N_CF_RUN_TAC (S2N_CF_EXEC,
   [layout "s2n_connection_wipe_keys", S2N_CF_WK_TAC;
    layout "s2n_psk_parameters_wipe", S2N_CF_PSKW_TAC;
    layout "s2n_prf_free",
      (fun k -> S2N_CF_PRF_TAC k THEN S2N_CF_CLEAN_TAC S2N_CF_WK_VARS);
    layout "s2n_handshake_hashes_free", S2N_CF_HASHES_TAC;
    0x59f30,
      (fun k -> S2N_CF_CLEAN_TAC [`hsp:int64`] THEN S2N_CF_IOCALL_TAC k THEN
                S2N_CF_CLEAN_TAC []);
    layout "s2n_free", S2N_CF_FREEB_TAC;
    layout "s2n_stuffer_free", S2N_CF_STUF_TAC;
    layout "s2n_x509_validator_wipe", S2N_CF_VALIDATOR_TAC;
    layout "s2n_async_offload_op_free", S2N_CF_ASYNC_TAC;
    layout "s2n_client_hello_free_raw_message", S2N_CF_CHRAW_TAC;
    layout "s2n_crypto_parameters_free", S2N_CF_CP_TAC], [0x5a07c]) THEN
  S2N_CF_END_TAC;;

let S2N_CF_PHASE1 = prove(S2N_CF_PHASE1_STMT, S2N_CF_PHASE1_TAC);;

(* ------------------------------------------------------------------------- *)
(* The end of the function, from 0x5a07c in the model of the allocator in    *)
(* which the connection is a live block: s2n_free_object of the connection   *)
(* (the pointer to it on the stack), then the epilogue. The contents of the  *)
(* other live blocks are given by cont.                                      *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_FIN_STMT =
 `!conn h cont mk pc returnaddress stackpointer regions align
   (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea el ev
   ka kl x19v x29v.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     MEM (conn,s2n_connection_size) (live h) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 352)),sk + 352]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 352)),sk + 352))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + 0x5a07c) /\
               read SP s = word_sub stackpointer (word 48) /\
               read (memory :> bytes64(word_sub stackpointer (word 8))) s =
               conn /\
               read (memory :> bytes64(word_sub stackpointer (word 32))) s =
               x19v /\
               read (memory :> bytes64(word_sub stackpointer (word 48))) s =
               x29v /\
               read (memory :> bytes64(word_sub stackpointer (word 40))) s =
               returnaddress /\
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
               read (memory :> bytes(ka,kl)) s = mk /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (FILTER (\(q,n). ~(q = conn)) (live h)))
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read SP s = stackpointer /\
               read X19 s = x19v /\ read X29 s = x29v /\
               read X30 s = returnaddress /\
               read (memory :> bytes(ka,kl)) s = mk /\
               heap_repr (free h conn) s /\
               live (free h conn) = FILTER (\(q,n). ~(q = conn)) (live h) /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk)
                   (live (free h conn)))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [X19; X29; X30; SP] ,,
           MAYCHANGE [memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 352)),
                                      sk + 352)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`;;

(* The contents of the blocks in a memory m, as a constant (facts read       *)
(* (bytes b) m are dropped by the simulation, which takes m for a state)     *)

let s2n_cf_memcont = new_definition
 `s2n_cf_memcont (m:int64->byte) (b:int64#num) = read (bytes b) m`;;

let S2N_CF_ALL_TRANS = prove
 (`!(f:A->B) g k l.
     ALL (\b. f b = g b) l /\ ALL (\b. g b = k b) l ==> ALL (\b. f b = k b) l`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_CF_FREE_OBJECT_CONN =
  GEN `pdata:int64`
   (CONV_RULE(ONCE_DEPTH_CONV WORD_REDUCE_CONV)
     (SPECL [`pdata:int64`; `word 4280:int32`] S2N_CF_FREE_OBJECT));;

let S2N_CF_FINFREE_TAC k =
  let sv = S2N_CF_STATE k in
  S2N_CF_W1_TAC sv THEN
  W(fun (asl,w) ->
    let x0 = S2N_CF_VALUE asl `read X0` sv and hh = S2N_CF_SNAP_HEAP asl in
    S2N_CF_SUB_TAC (S2N_CF_EXEC, S2N_CF_FREE_OBJECT_CONN)
     [x0; `conn:int64`; hh; `s2n_cf_memcont (mem0:int64->byte)`;
      `pc:num`; `read X30 s`; `read SP s`; `regions:(int64#num)list`;
      `align:num`; `heap_repr:H->armstate->bool`;
      `live:H->(int64#num)list`; `alloc:H->num->int64#H`;
      `free:H->int64->H`; `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`;
      `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);;

let S2N_CF_FIN_TAC =
  let vs = fst(strip_forall S2N_CF_FIN_STMT) in
  let rec split l = match l with
      [] -> [],[]
    | v::t -> if fst(dest_var v) = "stackpointer" then [],l
              else let a,b = split t in v::a,b in
  let pre,post = split vs in
  MAP_EVERY X_GEN_TAC pre THEN WORD_FORALL_OFFSET_TAC 352 THEN
  MAP_EVERY X_GEN_TAC post THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  CONV_TAC(ONCE_DEPTH_CONV S2N_CF_WSUB_CONV) THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 352):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 352 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CF_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(word_add stackpointer (word 344):int64 = word 0)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`word_sub stackpointer (word sk):int64`; `sk + 352`;
                  `sk + 344`] S2N_CF_NZ) THEN
    ASM_REWRITE_TAC[ARITH_RULE `sk + 344 < sk + 352`] THEN
    SUBGOAL_THEN `word_add (word_sub stackpointer (word sk)) (word(sk + 344))
                  :int64 = word_add stackpointer (word 344)`
     (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE;
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(conn:int64 = word 0)` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `(conn:int64,4280)` o
      REWRITE_RULE[GSYM ALL_MEM] o check (fun th -> aconv (concl th)
      `ALL (\(p,n). ~(p = word 0)) ((live:H->(int64#num)list) h)`)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `mem0 = read memory s0` THEN
  SUBGOAL_THEN `ALL (\b. read (memory :> bytes b) s0 =
                         s2n_cf_memcont (mem0:int64->byte) b)
                    ((live:H->(int64#num)list) h)` ASSUME_TAC THENL
   [EXPAND_TAC "mem0" THEN
    REWRITE_TAC[s2n_cf_memcont; READ_COMPONENT_COMPOSE; GSYM ALL_MEM];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),_),Comb(Comb(Const("FILTER",_),_),_)) -> true
    | _ -> false)) THEN
  DISCH_THEN(ASSUME_TAC o REWRITE_RULE[GSYM s2n_cf_memcont] o
    REWRITE_RULE[ASSUME `read memory s0 = mem0:int64->byte`] o
    REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  S2N_CF_SNAPSHOT_TAC `s0:armstate` THEN
  SUBGOAL_THEN
   `~(conn:int64 = word 0) ==> MEM (conn,4280) ((live:H->(int64#num)list) h)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  S2N_CF_RUN_TAC (S2N_CF_EXEC,
    [layout "s2n_free_object", S2N_CF_FINFREE_TAC], []) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `~(conn:int64 = word 0)`]) THEN
  S2N_CF_FINAL_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      (match lhs(concl th) with Comb(Var("live",_),_) -> true | _ -> false)
    then SUBST_ALL_TAC th THEN ASSUME_TAC th else NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  W(fun (asl,w) ->
    let alls = filter (fun th -> match concl th with
        Comb(Comb(Const("ALL",_),_),Comb(Comb(Const("FILTER",_),_),_)) ->
          true
      | _ -> false) (map snd asl) in
    MP_TAC(end_itlist CONJ alls) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The main theorem: phase 1 for the model of the allocator with the         *)
(* connection's block carved out (ALLOC_IB_MODEL, ALLOC_IB_MALLOC_CARVE,     *)
(* ALLOC_IB_FREE_CARVE), its frame widened to the owned regions, then the    *)
(* end (S2N_CF_FIN) in the model itself, whose free contract follows from    *)
(* free_contract_ib (ALLOC_IB_FREE_OLD).                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_CF_POS = ARITH_RULE `0 < 4280`;;

let S2N_CF_MAYCHANGE_M5 = prove
 (`!a1 a2 a3 a4 a5 (L:(int64#num)list).
     MAYCHANGE [memory :> bytes a1; memory :> bytes a2; memory :> bytes a3;
                memory :> bytes a4; memory :> bytes a5] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) L) =
     MAYCHANGE (MAP (\r. memory :> bytes r)
                    (CONS a1 (CONS a2 (CONS a3 (CONS a4 (CONS a5 L))))))`,
  REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; SEQ_ASSOC]);;

let S2N_CF_MAYCHANGE_M4 = prove
 (`!a1 a2 a3 a4 (L:(int64#num)list).
     MAYCHANGE [memory :> bytes a1; memory :> bytes a2; memory :> bytes a3;
                memory :> bytes a4] ,,
     MAYCHANGE (MAP (\r. memory :> bytes r) L) =
     MAYCHANGE (MAP (\r. memory :> bytes r)
                    (CONS a1 (CONS a2 (CONS a3 (CONS a4 L)))))`,
  REWRITE_TAC[MAP; MAYCHANGE; SEQ_ID; SEQ_ASSOC]);;

(* The frame of the carved phase 1 inside that of the regions                *)

let S2N_CF_FRAME_WIDEN = prove
 (`!conn (regions:(int64#num)list) tlsb ka kl cr cl (sp:int64) sk.
     ALL (nonoverlapping (word 0,1)) regions /\
     EX (contained (conn,4280)) regions /\ val conn + 4280 <= 2 EXP 64
     ==> (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
          MAYCHANGE [X19; X29; X30; SP] ,,
          MAYCHANGE [memory :> bytes(conn,4280);
                     memory :> bytes(tlsb,36); memory :> bytes(ka,kl);
                     memory :> bytes(cr,cl);
                     memory :> bytes(word_sub sp (word(sk + 352)),
                                     sk + 352)] ,,
          MAYCHANGE (MAP (\r. memory :> bytes r)
                         (alloc_ib_carve conn 4280 regions)))
         subsumed
         (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
          MAYCHANGE [X19; X29; X30; SP] ,,
          MAYCHANGE [memory :> bytes(tlsb,36); memory :> bytes(ka,kl);
                     memory :> bytes(cr,cl);
                     memory :> bytes(word_sub sp (word(sk + 352)),
                                     sk + 352)] ,,
          MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[S2N_CF_MAYCHANGE_M5; S2N_CF_MAYCHANGE_M4] THEN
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
    ASM_REWRITE_TAC[S2N_CF_POS]]);;

(* The lists of live blocks, with the connection's block apart               *)

let S2N_CF_FILTER_CONN = prove
 (`!(l:(int64#num)list) A c.
     FILTER (\(q,n). ~MEM q A) (FILTER (\(q,n). ~(q = c)) l) =
     FILTER (\(q,n). ~MEM q (APPEND A [c])) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CF_FILTER_AND] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; MEM_APPEND; MEM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN CONV_TAC TAUT);;

(* The addresses freed before the connection's block are not conn            *)

let S2N_CF_PW_LAST = prove
 (`!(L:int64 list) c.
     PAIRWISE (\p q. p = word 0 \/ ~(p = q)) (APPEND L [c])
     ==> PAIRWISE (\p q. p = word 0 \/ ~(p = q)) L /\
         ALL (\d. d = word 0 \/ ~(d = c)) L`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIRWISE_APPEND; MEM; GSYM ALL_MEM] THEN
  MESON_TAC[]);;

(* A hypothesis of phase 1 about the live blocks other than the connection's *)
(* (alloc_ib_live live conn h), from the same about live h and the facts     *)
(* d = word 0 \/ ~(d = conn) for the addresses d freed                       *)

let S2N_CF_MEM_CARVE = prove
 (`!(l:(int64#num)list) c d k.
     MEM (d,k) (FILTER (\(q,n). ~(q = c)) l) <=> ~(d = c) /\ MEM (d,k) l`,
  REWRITE_TAC[MEM_FILTER] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[]);;

let S2N_CF_FREEABLE_CARVE = prove
 (`!(l:(int64#num)list) c v.
     s2n_blob_freeable (FILTER (\(q,n). ~(q = c)) l) v <=>
     s2n_blob_freeable l v /\
     (s2n_blobv_data v = word 0 \/ ~(s2n_blobv_data v = c))`,
  REWRITE_TAC[s2n_blob_freeable; S2N_CF_MEM_CARVE] THEN CONV_TAC TAUT);;

let S2N_CF_ALL_FREEABLE_CARVE = prove
 (`!(l:(int64#num)list) c bs.
     ALL (s2n_blob_freeable (FILTER (\(q,n). ~(q = c)) l)) bs <=>
     ALL (s2n_blob_freeable l) bs /\
     ALL (\x. s2n_blobv_data x = word 0 \/ ~(s2n_blobv_data x = c)) bs`,
  REWRITE_TAC[GSYM ALL_MEM; S2N_CF_FREEABLE_CARVE] THEN MESON_TAC[]);;

let S2N_CF_CARVE_LIVE_TAC pws hyp =
  let common = [`conn:int64`; `live:H->(int64#num)list`; `h:H`] in
  let fv = subtract (frees(concl hyp)) common in
  let rel = filter (fun th -> exists (fun v -> mem v fv) (frees(concl th)))
                   (CONJUNCTS pws) in
  MP_TAC(end_itlist CONJ (hyp::rel)) THEN
  REWRITE_TAC[alloc_ib_live; ALL] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[S2N_CF_MEM_CARVE; S2N_CF_FREEABLE_CARVE;
              S2N_CF_ALL_FREEABLE_CARVE] THEN
  CONV_TAC TAUT;;

let S2N_CF_PH1C =
  INST [`alloc_ib_carve conn 4280 regions:(int64#num)list`,
        `regions:(int64#num)list`;
        `alloc_ib_repr (heap_repr:H->armstate->bool) live conn 4280`,
        `heap_repr:H->armstate->bool`;
        `alloc_ib_live (live:H->(int64#num)list) conn`,
        `live:H->(int64#num)list`;
        `x19_init:int64`, `x19v:int64`; `x29_init:int64`, `x29v:int64`]
   (SPEC_ALL S2N_CF_PHASE1);;

let S2N_CF_FIN = prove(S2N_CF_FIN_STMT, S2N_CF_FIN_TAC);;

let S2N_CF_PH1C_ANT_TAC pws =
  REPEAT CONJ_TAC THEN
  (FIRST
   [FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC ALLOC_IB_MODEL THEN ASM_REWRITE_TAC[S2N_CF_POS] THEN NO_TAC;
    MATCH_MP_TAC ALLOC_IB_MALLOC_CARVE THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `free:H->int64->H`] THEN
    ASM_REWRITE_TAC[S2N_CF_POS] THEN NO_TAC;
    MATCH_MP_TAC ALLOC_IB_FREE_CARVE THEN
    MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`] THEN
    ASM_REWRITE_TAC[S2N_CF_POS] THEN NO_TAC;
    MATCH_MP_TAC ALLOC_IB_CARVE_ALLPAIRS THEN ASM_REWRITE_TAC[S2N_CF_POS] THEN
    NO_TAC;
    MATCH_MP_TAC ALLOC_IB_CARVE_INSIDE THEN
    ASM_REWRITE_TAC[CONTAINED_REFL; S2N_CF_POS] THEN NO_TAC;
    W(fun (asl,w) ->
      let w' = subst [`(live:H->(int64#num)list) h`,
                      `alloc_ib_live (live:H->(int64#num)list) conn h`] w in
      let hyp = snd(find (fun (_,th) -> concl th = w') asl) in
      S2N_CF_CARVE_LIVE_TAC pws hyp)]
   ORELSE (PRINT_GOAL_TAC THEN FAIL_TAC "S2N_CF_PH1C_ANT_TAC"));;

(* The frame of the function from those of the parts                         *)

let S2N_CF_FRAME_MAIN_TAC =
  W(fun (asl,w) ->
    let fmain = rator(rator w) and s0 = rand(rator w) and sv = rand w in
    let idem = S2N_CF_FRAME_IDEMPOT_RULE fmain in
    let sub t = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; fmain]),
                          S2N_CF_SUBSUMED_TAC idem) in
    try
      let f1 = snd(find (is_frame_between s0 sv o snd) asl) in
      ACCEPT_TAC(MP (SPECL [s0; sv] (REWRITE_RULE[subsumed]
                   (sub(rator(rator(concl f1)))))) f1)
    with Failure _ ->
      let f2 = snd(find (fun (_,th) -> match concl th with
          Comb(Comb(_,s1),s2) -> s2 = sv && not(s1 = s0) &&
                                 can (find (is_frame_between s0 s1 o snd)) asl
        | _ -> false) asl) in
      let s1 = rand(rator(concl f2)) in
      let f1 = snd(find (is_frame_between s0 s1 o snd) asl) in
      let t1 = rator(rator(concl f1)) and t2 = rator(rator(concl f2)) in
      let sth =
        MATCH_MP SUBSUMED_FOR_SEQ (CONJ idem (CONJ (sub t1) (sub t2))) in
      MATCH_MP_TAC(REWRITE_RULE[subsumed] sth) THEN
      GEN_REWRITE_TAC (RATOR_CONV o RATOR_CONV) [seq] THEN BETA_TAC THEN
      EXISTS_TAC s1 THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* The end of the error path at s1                                           *)

let S2N_CF_MAIN_ERR_TAC =
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[GSYM S2N_CF_FILTER_CONN];
      EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]];
    S2N_CF_FRAME_MAIN_TAC];;

(* The success path: the end of the function from s1                         *)

let S2N_CF_MAIN_OK_TAC =
  MP_TAC(SPECL [`conn:int64`; `h':H`; `cont:int64#num->num`; `m':num`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`; `ka:int64`; `kl:num`;
    `x19_init:int64`; `x29_init:int64`] S2N_CF_FIN) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ALLPAIRS; ALL] THEN REPEAT CONJ_TAC THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE
     (MATCH_MP_TAC ALLOC_IB_FREE_OLD THEN
      MAP_EVERY EXISTS_TAC [`align:num`; `alloc:H->num->int64#H`] THEN
      ASM_REWRITE_TAC[]));
    ALL_TAC] THEN
  MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
   [BETA_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `s2:armstate` THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `~(~(fp:int64 = word 0) /\ ~(r:int32 = word 0))`
       (fun th -> REWRITE_TAC[th]) THENL
       [ASM_REWRITE_TAC[DE_MORGAN_THM]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [EXISTS_TAC `(free:H->int64->H) h' conn` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[S2N_CF_FILTER_CONN; APPEND_ASSOC];
        EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[] THEN
        FIRST_ASSUM(fun th ->
          if S2N_CF_IS_CONST "S2N_CF_AWSOK" (concl th)
          then ACCEPT_TAC(REWRITE_RULE[S2N_CF_AWSOK] th) else NO_TAC)];
      S2N_CF_FRAME_MAIN_TAC]];;

let S2N_CF_MAIN_PRE_TAC =
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  REWRITE_TAC[ensures] THEN X_GEN_TAC `s0:armstate` THEN BETA_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC th) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ALLPAIRS; ALL] o check (fun th ->
    match concl th with
      Comb(Comb(Comb(Const("ALLPAIRS",_),_),_),_) -> true | _ -> false)) THEN
  W(fun (asl,w) -> MAP_EVERY (fun (_,th) -> match concl th with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),
           Comb(Comb(Const("CONS",_),_),_)) ->
        STRIP_ASSUME_TAC(REWRITE_RULE[ALL] th)
    | _ -> ALL_TAC) asl) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                `s0:armstate`; `conn:int64`; `4280`] ALLOC_IB_LIVE_FACTS) THEN
  ASM_REWRITE_TAC[S2N_CF_POS] THEN STRIP_TAC THEN
  W(fun (asl,w) ->
    let apth = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Comb(Const("ALLPAIRS",_),_),_),_) -> true | _ -> false) asl) in
    let l = rand(rator(concl apth)) in
    MP_TAC(SPECL [`conn:int64`; `4280`; `conn:int64`; `4280`;
                  `regions:(int64#num)list`; l] ALLOC_IB_INSIDE_APART) THEN
    ASM_REWRITE_TAC[CONTAINED_REFL] THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ALL] o check (fun th ->
      match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),c)),l') ->
          l' = l && c = `(conn:int64,4280)`
      | _ -> false))) THEN
  SUBGOAL_THEN `nonoverlapping (ea:int64,el) (conn,4280)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`conn:int64`; `regions:(int64#num)list`; `tlsb:int64`;
                `ka:int64`; `kl:num`; `cr:int64`; `cl:num`;
                `stackpointer:int64`; `sk:num`] S2N_CF_FRAME_WIDEN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC];;

let S2N_CF_MAIN_REST_TAC =
  FIRST_ASSUM(MP_TAC o MATCH_MP S2N_CF_PW_LAST o
    REWRITE_RULE[APPEND_ASSOC] o check (fun th ->
      match concl th with
        Comb(Comb(Const("PAIRWISE",_),_),l) ->
          can (find_term (S2N_CF_IS_CONST "s2n_cf_freed2")) l
      | _ -> false)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (fun pw ->
    let pws = REWRITE_RULE[COND_RAND; COND_RATOR; COND_EXPAND; ALL]
      (CONV_RULE(DEPTH_CONV GEN_BETA_CONV)
        (REWRITE_RULE[s2n_cf_freed1; s2n_cf_freed2; s2n_cwk_freed;
                      ALL_APPEND; ALL_MAP; ALL; o_DEF] pw)) in
    MP_TAC S2N_CF_PH1C THEN ANTS_TAC THENL
     [S2N_CF_PH1C_ANT_TAC pws; ALL_TAC])) THEN
  W(fun (asl,w) ->
    let wth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("subsumed",_),_),_) -> true | _ -> false) asl) in
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP ENSURES_FRAME_SUBSUMED
                                 (CONJ wth th)))) THEN
  MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
   [BETA_TAC THEN REWRITE_TAC[alloc_ib_repr; alloc_ib_live] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_CF_ALL_FILTER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s1:armstate` THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[alloc_ib_repr; alloc_ib_live] THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
  W(fun (asl,w) ->
    if S2N_CF_VALUE asl `read PC` `s1:armstate` = `returnaddress:int64`
    then S2N_CF_MAIN_ERR_TAC else S2N_CF_MAIN_OK_TAC);;

let S2N_CF_MAIN_TAC = S2N_CF_MAIN_PRE_TAC THEN S2N_CF_MAIN_REST_TAC;;

(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CONNECTION_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_CF_MAIN_TAC);;
