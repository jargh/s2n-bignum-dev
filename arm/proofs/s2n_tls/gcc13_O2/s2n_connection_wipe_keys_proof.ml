(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_wipe_keys_spec.ml: the error       *)
(* report for a NULL conn, and the eleven calls in a row, through            *)
(* S2N_RUN_TAC with handlers keyed by the entries of the callees. The calls  *)
(* that do not use the allocator (s2n_pkey_free, s2n_pkey_zero_init,         *)
(* s2n_dh_params_free) go through S2N_CWK_SIM_TAC (copied from               *)
(* s2n_connection_wipe_all_keyshares_proof.ml), the others through the heap  *)
(* tactics of s2n_psk_parameters_wipe_proof.ml, with corollaries of their    *)
(* theorems that keep the contents of the list bl0 of the live blocks that   *)
(* stay live (S2N_CWK_X509, S2N_CWK_WAK, S2N_CWK_KEM and S2N_CWK_FREE; the   *)
(* first also has the two frames of s2n_x509_validator_wipe in one). The     *)
(* facts about the blobs come in the forms of the calls from                 *)
(* S2N_CWK_BLOB_FACTS, the preconditions of the frees of AWS-LC objects from *)
(* the frames of the earlier frees (the decoders of the other kinds kept,    *)
(* S2N_CWK_KEEP_TAC), and the region at the end from S2N_CWK_AWS_FINAL. The  *)
(* proof splits on a NULL CRL lookup list, whose memory is read only if it   *)
(* is not NULL.                                                              *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_wipe_keys_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_psk_parameters_wipe_proof.ml (copies of the helpers there, with *)
(* the prefix of this file).                                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CWK_FRAME_SPLIT_CONV =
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

let S2N_CWK_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_CWK_FRAME_SPLIT_CONV tm in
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

let S2N_CWK_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_CWK_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_CWK_STACK_BOUND = prove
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

let S2N_CWK_STACK_NORM_CONV =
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

let S2N_CWK_SNAPSHOT_TAC sv =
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

let S2N_CWK_SIDE_TAC =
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
(* (S2N_CWK_ASSIGNS_MEMORY_BYTES), so that MAYCHANGE_REGIONS_SUBSUMED        *)
(* applies; S2N_CWK_SUBSUMED_TAC and S2N_CWK_REBASE_TAC are                  *)
(* ALLOC_SUBSUMED_TAC and ALLOC_REBASE_TAC of utils/alloc_call.ml with that  *)
(* case; then the snapshot of the allocator across the stores of the         *)
(* function and the calls (S2N_CWK_SUB_TAC: the call of the function of     *)
(* subth after the bl at step n - 1, with the arguments ilist of subth, in   *)
(* which s is the state before the call).                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_CWK_ASSIGNS_COMPOSE_EQ = prove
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

let S2N_CWK_ASSIGNS_MEMORY_BYTES = prove
 (`(!a:int64. ASSIGNS (memory :> bytes64 a) =
              ASSIGNS (memory :> bytes(a,8))) /\
   (!a:int64. ASSIGNS (memory :> bytes32 a) =
              ASSIGNS (memory :> bytes(a,4))) /\
   (!a:int64. ASSIGNS (memory :> bytes128 a) =
              ASSIGNS (memory :> bytes(a,16)))`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  MATCH_MP_TAC S2N_CWK_ASSIGNS_COMPOSE_EQ THEN
  REWRITE_TAC[ASSIGNS_BYTES64; ASSIGNS_BYTES32; ASSIGNS_BYTES128]);;

let S2N_CWK_SUBSUMED_LEAF_TAC =
  ALLOC_SUBSUMED_LEAF_TAC ORELSE
  (GEN_REWRITE_TAC LAND_CONV [S2N_CWK_ASSIGNS_MEMORY_BYTES] THEN
   ALLOC_SUBSUMED_LEAF_TAC);;

let S2N_CWK_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_CWK_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CWK_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_CWK_SUBSUMED_TAC idem_th) in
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

let S2N_CWK_SNAPSHOT_FRAME_TAC =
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
      | _ -> failwith "S2N_CWK_SNAPSHOT_FRAME_TAC: unexpected frame" in
    let rec tac g =
      ((MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) ORELSE
       leaf_tac) g in
    CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
      (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
    tac);;

let S2N_CWK_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_CWK_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_CWK_FINAL_STATE_TAC sv =
  S2N_CWK_IDEMPOT_TAC THEN
  S2N_CWK_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_CWK_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

let S2N_CWK_SUB_HOOK_TAC (pre:tactic) (execth,subth) =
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
    S2N_CWK_IDEMPOT_TAC THEN
    S2N_CWK_SNAPSHOT_UPDATE_TAC sv THEN pre THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_CWK_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_CWK_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_CWK_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_CWK_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_CWK_SUB_TAC = S2N_CWK_SUB_HOOK_TAC ALL_TAC;;


(* ------------------------------------------------------------------------- *)
(* S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml, with the addresses relative   *)
(* to registers normalized in the precondition and postcondition but not in  *)
(* the frame, so that the stack region keeps the form that the frame of the  *)
(* caller contains (ALLOC_CONTAINED_TAC); copied from                        *)
(* s2n_connection_wipe_all_keyshares_proof.ml.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CWK_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  fun ilist0 n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl = SPECL ilist subth in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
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
            "S2N_CWK_SIM_TAC: could not discharge the precondition"));;

(* ------------------------------------------------------------------------- *)
(* Corollaries of the theorems of the callees in the forms that the function *)
(* needs: the contents of a list bl of live blocks kept (with a ghost mb for *)
(* the whole memory, S2N_CWK_CONT_EXTEND and S2N_CWK_CONT_RESTRICT), the     *)
(* addresses relative to the connection, and frames without conditions.     *)
(* ------------------------------------------------------------------------- *)

let S2N_CWK_ENSURES_PREPOST = prove
 (`!P Q C P' Q'.
     ensures arm P Q C
     ==> (!s. P' s ==> P s) /\ (!s. Q s ==> Q' s) ==> ensures arm P' Q' C`,
  MESON_TAC[ENSURES_PREPOSTCONDITION_THM]);;

let S2N_CWK_CONT_EXTEND = prove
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

let S2N_CWK_CONT_RESTRICT = prove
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

let S2N_CWK_HYP_TAC =
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  REWRITE_TAC[ALLPAIRS; ALL] THEN REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   W(fun (asl,w) -> match w with
       Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) ->
         ALL_NONOVERLAPPING_TAC
     | _ -> NO_TAC) ORELSE
   (REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN NONOVERLAPPING_TAC));;

let S2N_CWK_NZ = prove
 (`!p:int64 n k. nonoverlapping (p,n) (word 0,1) /\ k < n
                 ==> ~(word_add p (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* Offsets from the connection folded: word_add (word_add x (word a))        *)
(* (word b) as word_add x (word(a + b))                                      *)

let S2N_CWK_ADDR_CONV =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC] THENC REWRITE_CONV[GSYM WORD_ADD] THENC
  DEPTH_CONV NUM_ADD_CONV;;

let S2N_CWK_BLOB_FIELDS = prove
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

(* ------------------------------------------------------------------------- *)
(* s2n_free for a blob, given by the number v of its 24 bytes at b, that     *)
(* s2n_blob_freeable covers: the blob becomes 0, the allocator goes to the   *)
(* state with the blob's block freed (h if it is empty), and the blocks in  *)
(* bl, live blocks other than the blob's, keep their contents (as           *)
(* S2N_PSKW_FREE of s2n_psk_wipe_proof.ml).                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CWK_FREE = prove
 (`!b v bl h cont pc returnaddress stackpointer regions align
    (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     ~(b = word 0) /\ s2n_blob_freeable (live h) v /\
     (!x. MEM x bl ==> MEM x (live h) /\ ~(FST x = s2n_blobv_data v)) /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes(b,24)) s = 0 /\
               heap_repr (if s2n_blobv_data v = word 0 then h
                          else free h (s2n_blobv_data v)) s /\
               live (if s2n_blobv_data v = word 0 then h
                     else free h (s2n_blobv_data v)) =
               FILTER (\(q,n). ~(q = s2n_blobv_data v)) (live h) /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(b,24);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 80)),
                                      sk + 80)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS; ALL] THEN STRIP_TAC THEN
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
  GHOST_INTRO_TAC `mb:int64#num->num`
   `\s:armstate. \x:int64#num. read (memory :> bytes x) s` THEN
  MP_TAC(SPECL
   [`b:int64`; `s2n_blobv_data v`; `s2n_blobv_size v`; `s2n_blobv_alloc v`;
    `s2n_blobv_flags v`; `h:H`;
    `\x:int64#num. if MEM x bl then (cont:int64#num->num) x
                   else (mb:int64#num->num) x`;
    `if s2n_blobv_data v = word 0 then h:H
     else (free:H->int64->H) h (s2n_blobv_data v)`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_CWK_HYP_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_CWK_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP S2N_CWK_BLOB_FIELDS o
      check (fun th -> is_eq(concl th) &&
                       lhand(concl th) = `read (memory :> bytes(b,24)) s`))
    THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC S2N_CWK_CONT_EXTEND THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `if s2n_blobv_data v = word 0 then h:H
                 else (free:H->int64->H) h (s2n_blobv_data v)`;
                `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(live:H->(int64#num)list)
      (if s2n_blobv_data v = word 0 then h:H
       else (free:H->int64->H) h (s2n_blobv_data v)) =
    FILTER (\(q,n). ~(q = s2n_blobv_data v)) (live h)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `s2n_blobv_data v = word 0` THEN ASM_SIMP_TAC[] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC FILTER_ALL THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ASSUME `s2n_blobv_data v = word 0`]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_CWK_CONT_RESTRICT THEN
  MAP_EVERY EXISTS_TAC
   [`mb:int64#num->num`; `bl:(int64#num)list`;
    `(live:H->(int64#num)list)
       (if s2n_blobv_data v = word 0 then h:H
        else (free:H->int64->H) h (s2n_blobv_data v))`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_MESON_TAC[FST]);;

(* ------------------------------------------------------------------------- *)
(* s2n_kem_free for the KEM parameters of the connection, with the addresses *)
(* relative to the connection.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CWK_KEM = prove
 (`!conn kb1 kb2 kb3 bl h cont pc returnaddress stackpointer regions align
    (heap_repr:H->armstate->bool) live alloc free ff sk tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     (!x. MEM x bl ==> MEM x (live h)) /\
     ALL (s2n_blob_freeable (live h)) [kb1; kb2; kb3] /\
     s2n_blobs_distinct [kb1; kb2; kb3] /\
     ALL (\x. ~MEM (FST x) (MAP s2n_blobv_data [kb1; kb2; kb3])) bl /\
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
     ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size;
       word_sub stackpointer (word(sk + 112)),sk + 112]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_kem_free) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s =
               word_add conn (word s2n_connection__kex_params__kem_params) /\
               read (memory :> bytes(word_add conn (word s2n_cwk_kpub),24)) s =
               kb1 /\
               read (memory :> bytes(word_add conn (word s2n_cwk_kpriv),24))
                    s = kb2 /\
               read (memory :> bytes(word_add conn (word s2n_cwk_kss),24)) s =
               kb3 /\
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
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl /\
               read (memory :> bytes(word_add conn (word s2n_cwk_kpub),24)) s =
               (if s2n_blobv_data kb1 = word 0 then kb1 else 0) /\
               read (memory :> bytes(word_add conn (word s2n_cwk_kpriv),24))
                    s = (if s2n_blobv_data kb2 = word 0 then kb2 else 0) /\
               read (memory :> bytes(word_add conn (word s2n_cwk_kss),24)) s =
               (if s2n_blobv_data kb3 = word 0 then kb3 else 0) /\
               ?h'. heap_repr h' s /\
                    live h' =
                    FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                             [kb1; kb2; kb3]))
                           (live h))
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add conn (word s2n_cwk_kpub),24);
                      memory :> bytes(word_add conn (word s2n_cwk_kpriv),24);
                      memory :> bytes(word_add conn (word s2n_cwk_kss),24);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 112)),
                                      sk + 112)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS; ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(word_add conn (word 904):int64 = word 0)` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CWK_NZ THEN EXISTS_TAC `4280` THEN
    ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  MP_TAC(CONV_RULE S2N_CWK_ADDR_CONV (SPECL
   [`word_add conn (word 904):int64`; `kb1:num`; `kb2:num`; `kb3:num`;
    `bl:(int64#num)list`; `h:H`; `cont:int64#num->num`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_KEM_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [S2N_CWK_HYP_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_CWK_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* s2n_connection_wipe_all_keyshares with the contents of a list bl of live  *)
(* blocks other than those of the blobs, for a connection that is not NULL.  *)
(* ------------------------------------------------------------------------- *)

let S2N_CWK_WAK = prove
 (`!conn k1 k2 k3 k4 b1 b2 b3 b4 b5 b6 m bl h cont pc returnaddress
    stackpointer regions align (heap_repr:H->armstate->bool) live alloc free
    ff sk tga msf pff ka kl (kv:num->int64->kex_obj option) (ko:num->K) tlsb
    ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     evp_pkey_free_contract pff ea el ev sk ka kl kv ko /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 144)),sk + 144]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 144)),sk + 144))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 144)),sk + 144] /\
     s2n_evp_keys_freeable kv m [k1; k2; k3; k4] /\
     ALL (s2n_blob_freeable (live h)) [b1; b2; b3; b4; b5; b6] /\
     s2n_blobs_distinct [b1; b2; b3; b4; b5; b6] /\
     (!x. MEM x bl
          ==> MEM x (live h) /\
              ~MEM (FST x) (MAP s2n_blobv_data [b1; b2; b3; b4; b5; b6]))
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_connection_wipe_all_keyshares) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = conn /\
               read (memory :> bytes64(word_add conn
                      (word s2n_wak_sekey))) s = k1 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_wak_cekey))) s = k2 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_wak_skkey))) s = k3 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_wak_ckkey))) s = k4 /\
               read (memory :> bytes(word_add conn (word s2n_wak_spub),
                                     24)) s = b1 /\
               read (memory :> bytes(word_add conn (word s2n_wak_spriv),
                                     24)) s = b2 /\
               read (memory :> bytes(word_add conn (word s2n_wak_sss),
                                     24)) s = b3 /\
               read (memory :> bytes(word_add conn (word s2n_wak_cpub),
                                     24)) s = b4 /\
               read (memory :> bytes(word_add conn (word s2n_wak_cpriv),
                                     24)) s = b5 /\
               read (memory :> bytes(word_add conn (word s2n_wak_css),
                                     24)) s = b6 /\
               read (memory :> bytes64(word(pc + got_EVP_PKEY_free))) s =
               pff /\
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
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_wak_sekey))) s = word 0 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_wak_cekey))) s = word 0 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_wak_skkey))) s = word 0 /\
               read (memory :> bytes64(word_add conn
                      (word s2n_wak_ckkey))) s = word 0 /\
               read (memory :> bytes(word_add conn (word s2n_wak_spub),24))
                    s = (if s2n_blobv_data b1 = word 0 then b1 else 0) /\
               read (memory :> bytes(word_add conn (word s2n_wak_spriv),24))
                    s = (if s2n_blobv_data b2 = word 0 then b2 else 0) /\
               read (memory :> bytes(word_add conn (word s2n_wak_sss),24))
                    s = (if s2n_blobv_data b3 = word 0 then b3 else 0) /\
               read (memory :> bytes(word_add conn (word s2n_wak_cpub),24))
                    s = (if s2n_blobv_data b4 = word 0 then b4 else 0) /\
               read (memory :> bytes(word_add conn (word s2n_wak_cpriv),24))
                    s = (if s2n_blobv_data b5 = word 0 then b5 else 0) /\
               read (memory :> bytes(word_add conn (word s2n_wak_css),24))
                    s = (if s2n_blobv_data b6 = word 0 then b6 else 0) /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     s2n_evp_keys_frame kv ko m [k1; k2; k3; k4] m') /\
               (?h'. heap_repr h' s /\
                     live h' =
                     FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                              [b1; b2; b3; b4; b5; b6]))
                            (live h)) /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add conn (word s2n_wak_sekey),8);
                      memory :> bytes(word_add conn (word s2n_wak_cekey),8);
                      memory :> bytes(word_add conn (word s2n_wak_skkey),8);
                      memory :> bytes(word_add conn (word s2n_wak_ckkey),8);
                      memory :> bytes(word_add conn (word s2n_wak_spub),24);
                      memory :> bytes(word_add conn (word s2n_wak_spriv),24);
                      memory :> bytes(word_add conn (word s2n_wak_sss),24);
                      memory :> bytes(word_add conn (word s2n_wak_cpub),24);
                      memory :> bytes(word_add conn (word s2n_wak_cpriv),24);
                      memory :> bytes(word_add conn (word s2n_wak_css),24);
                      memory :> bytes(ka,kl);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 144)),
                                      sk + 144)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS; ALL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(conn:int64 = word 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`conn:int64`; `4280`; `0`] S2N_CWK_NZ) THEN
    ASM_REWRITE_TAC[WORD_ADD_0; ARITH];
    ALL_TAC] THEN
  GHOST_INTRO_TAC `mb:int64#num->num`
   `\s:armstate. \x:int64#num. read (memory :> bytes x) s` THEN
  MP_TAC(SPECL
   [`conn:int64`; `k1:int64`; `k2:int64`; `k3:int64`; `k4:int64`;
    `b1:num`; `b2:num`; `b3:num`; `b4:num`; `b5:num`; `b6:num`; `m:num`;
    `h:H`;
    `\x:int64#num. if MEM x bl then (cont:int64#num->num) x
                   else (mb:int64#num->num) x`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `pff:int64`;
    `ka:int64`; `kl:num`; `kv:num->int64->kex_obj option`; `ko:num->K`;
    `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   S2N_CONNECTION_WIPE_ALL_KEYSHARES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [S2N_CWK_HYP_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_CWK_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC S2N_CWK_CONT_EXTEND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [EXISTS_TAC `h':H` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC S2N_CWK_CONT_RESTRICT THEN
  MAP_EVERY EXISTS_TAC
   [`mb:int64#num->num`; `bl:(int64#num)list`;
    `(live:H->(int64#num)list) h'`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_PAIR_THM; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN ASM_MESON_TAC[FST]);;

(* ------------------------------------------------------------------------- *)
(* s2n_x509_validator_wipe for the validator of the connection: the state of *)
(* the allocator after the release of the CRL lookup list (s2n_cwk_xheap),   *)
(* the addresses of its blocks (s2n_cwk_xfreed), the contents of a list bl   *)
(* of live blocks other than those kept, and the two frames of the theorem   *)
(* in one (the stack of 32 bytes in that of sk + 176, S2N_CWK_STACK32).      *)
(* ------------------------------------------------------------------------- *)

let s2n_cwk_xheap = new_definition
 `s2n_cwk_xheap (free:H->int64->H) h (crl:int64) v =
    if crl = word 0 then h
    else if s2n_blobv_data v = word 0 then free h crl
    else free (free h (s2n_blobv_data v)) crl`;;

let s2n_cwk_xfreed = new_definition
 `s2n_cwk_xfreed (crl:int64) v =
    if crl = word 0 then [] else [crl; s2n_blobv_data v]`;;

let S2N_CWK_STACK32 = prove
 (`!(sp:int64) sk. word_sub sp (word 32) =
                   word_add (word_sub sp (word(sk + 176))) (word(sk + 144))`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_CWK_X509 = prove
 (`!conn ctx ch crl v m bl h cont pc returnaddress stackpointer xcf xpf xff
    sk ka kl (xv:num->int64->x509_obj option) (xo:num->K) regions align
    (heap_repr:H->armstate->bool) live alloc free ff tga msf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     allocator_model regions align heap_repr live alloc free /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\
     x509_store_ctx_free_contract xcf ea el ev sk ka kl xv xo /\
     openssl_sk_pop_free_ex_contract xpf ea el ev sk ka kl xv xo pc xff /\
     (ctx = word 0 \/ xv m ctx = SOME X509_store_ctx) /\
     (ch = word 0 \/ ?n. xv m ch = SOME(X509_cert_stack n)) /\
     (~(crl = word 0)
      ==> MEM (crl,s2n_array_size) (live h) /\
          s2n_blob_freeable (live h) v /\ ~(s2n_blobv_data v = crl)) /\
     (!x. MEM x bl
          ==> MEM x (live h) /\ ~MEM (FST x) (s2n_cwk_xfreed crl v)) /\
     ALLPAIRS nonoverlapping
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 176)),sk + 176]
      regions /\
     ALL (nonoverlapping (word_sub stackpointer (word(sk + 176)),sk + 176))
      [word 0,1; word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el;
       ka,kl] /\
     ALL (nonoverlapping (ka,kl))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size; ea,el] /\
     ALL (nonoverlapping (conn,s2n_connection_size)) regions /\
     ALL (nonoverlapping (conn,s2n_connection_size))
      [word pc,libs2n_size; word(pc + libs2n_data),libs2n_data_size;
       ea,el; tlsb,libs2n_tls_size; ka,kl;
       word_sub stackpointer (word(sk + 176)),sk + 176]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_x509_validator_wipe) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s =
               word_add conn (word s2n_connection__x509_validator) /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_vctx)))
                    s = ctx /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_vch)))
                    s = ch /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_vcrl)))
                    s = crl /\
               (~(crl = word 0)
                ==> read (memory :> bytes(crl,24)) s = v) /\
               read (memory :> bytes64(word(pc + got_X509_STORE_CTX_free))) s =
               xcf /\
               read (memory :> bytes64(word(pc + got_OPENSSL_sk_pop_free_ex)))
                    s = xpf /\
               read (memory :> bytes64(word(pc + got_globdat_X509_free))) s =
               xff /\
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
               read (memory :> bytes(ka,kl)) s = m /\
               heap_repr h s /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0 /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_vts))) s =
               word 0 /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_vctx))) s =
               word 0 /\
               read (memory :> bytes8(word_add conn (word s2n_cwk_vskip))) s =
               word 0 /\
               read (memory :> bytes16(word_add conn (word s2n_cwk_vdepth)))
                    s = word 0 /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_vch))) s =
               word 0 /\
               read (memory :> bytes32(word_add conn (word s2n_cwk_vstate)))
                    s = word 0 /\
               read (memory :> bytes64(word_add conn (word s2n_cwk_vcrl))) s =
               word 0 /\
               (?m'. read (memory :> bytes(ka,kl)) s = m' /\
                     x509_frame xv xo m [ctx; ch] m' /\
                     (~(ctx = word 0) ==> xv m' ctx = NONE) /\
                     (~(ch = word 0) ==> xv m' ch = NONE)) /\
               heap_repr (s2n_cwk_xheap free h crl v) s /\
               live (s2n_cwk_xheap free h crl v) =
               FILTER (\(q,n). ~MEM q (s2n_cwk_xfreed crl v)) (live h) /\
               ALL (\blk. read (memory :> bytes blk) s = cont blk) bl)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_add conn (word s2n_cwk_vts),17);
                      memory :> bytes(word_add conn (word s2n_cwk_vdepth),2);
                      memory :> bytes(word_add conn (word s2n_cwk_vch),12);
                      memory :> bytes(word_add conn (word s2n_cwk_vcrl),8);
                      memory :> bytes(tlsb,libs2n_tls_size);
                      memory :> bytes(word_sub stackpointer (word(sk + 176)),
                                      sk + 176);
                      memory :> bytes(ka,kl)] ,,
           MAYCHANGE (MAP (\r. memory :> bytes r) regions))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALLPAIRS; ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  GHOST_INTRO_TAC `mb:int64#num->num`
   `\s:armstate. \x:int64#num. read (memory :> bytes x) s` THEN
  MP_TAC(CONV_RULE S2N_CWK_ADDR_CONV (SPECL
   [`word_add conn (word 3592):int64`; `ctx:int64`; `ch:int64`;
    `crl:int64`; `v:num`; `m:num`; `h:H`;
    `\x:int64#num. if MEM x bl then (cont:int64#num->num) x
                   else (mb:int64#num->num) x`;
    `s2n_cwk_xheap (free:H->int64->H) h crl v`;
    `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
    `xcf:int64`; `xpf:int64`; `xff:int64`; `sk:num`; `ka:int64`; `kl:num`;
    `xv:num->int64->x509_obj option`; `xo:num->K`;
    `regions:(int64#num)list`; `align:num`; `heap_repr:H->armstate->bool`;
    `live:H->(int64#num)list`; `alloc:H->num->int64#H`; `free:H->int64->H`;
    `ff:int64`; `tga:int64`; `msf:int64`; `tlsb:int64`;
    `ea:int64`; `el:num`; `ev:num`]
   S2N_X509_VALIDATOR_WIPE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) THEN
  REWRITE_TAC[GSYM s2n_cwk_xheap; WORD_ADD_0] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN S2N_CWK_HYP_TAC; ALL_TAC] THEN
  (* The frame of the theorem, conditional on the objects, in that of the  *)
  (* statement                                                             *)
  DISCH_TAC THEN MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN
  FIRST_X_ASSUM(fun th -> EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL [ALL_TAC; ASSUME_TAC th]) THENL
   [COND_CASES_TAC THENL
     [REWRITE_TAC[ISPECL [`stackpointer:int64`; `sk:num`]
                         S2N_CWK_STACK32] THEN
      W(fun (asl,w) ->
        S2N_CWK_SUBSUMED_TAC (S2N_CWK_FRAME_IDEMPOT_RULE (rand w)));
      REWRITE_TAC[SUBSUMED_REFL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MATCH_MP_TAC(MATCH_MP S2N_CWK_ENSURES_PREPOST th)) THEN
  CONJ_TAC THEN X_GEN_TAC `s:armstate` THEN REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC S2N_CWK_CONT_EXTEND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [EXISTS_TAC `m':num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(live:H->(int64#num)list) (s2n_cwk_xheap free h crl v) =
    FILTER (\(q,n). ~MEM q (s2n_cwk_xfreed crl v)) (live h)`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `crl:int64 = word 0` THENL
     [ASM_REWRITE_TAC[s2n_cwk_xheap; s2n_cwk_xfreed; MEM] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC FILTER_ALL THEN
      REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM];
      FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
        lhand(concl th) = `~(crl:int64 = word 0)` &&
        is_eq(rand(concl th)))) THEN
      ASM_REWRITE_TAC[s2n_cwk_xfreed; MEM; DE_MORGAN_THM]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_CWK_CONT_RESTRICT THEN
  MAP_EVERY EXISTS_TAC
   [`mb:int64#num->num`; `bl:(int64#num)list`;
    `if crl:int64 = word 0 then (live:H->(int64#num)list) h
     else FILTER (\(q,n). ~(q = crl) /\ ~(q = s2n_blobv_data v)) (live h)`]
  THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:int64#num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:int64#num` o check (fun th ->
    is_forall(concl th) &&
    can (find_term ((=) `s2n_cwk_xfreed crl v`)) (concl th))) THEN
  ASM_REWRITE_TAC[s2n_cwk_xfreed] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM; MEM_FILTER; DE_MORGAN_THM] THEN
  SPEC_TAC(`x:int64#num`,`x:int64#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FST] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* AWS-LC's region across the frees: a call that frees an object of one kind *)
(* keeps the decoders of the other kinds (by the ties of the statement), and *)
(* the region at the end from the five frames.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_CWK_KEX_KEEP = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K)
    (xv:num->int64->x509_obj option) (dhv:num->int64->bool) m p m'.
     evp_kex_frame kv ko m p m' /\
     (!m1 m2. ko m1 = ko m2 ==> xv m1 = xv m2 /\ dhv m1 = dhv m2)
     ==> xv m' = xv m /\ dhv m' = dhv m`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let S2N_CWK_X509_KEEP = prove
 (`!(kv:num->int64->kex_obj option) (xv:num->int64->x509_obj option)
    (xo:num->K) (dhv:num->int64->bool) m ps m'.
     x509_frame xv xo m ps m' /\
     (!m1 m2. xo m1 = xo m2 ==> kv m1 = kv m2 /\ dhv m1 = dhv m2)
     ==> kv m' = kv m /\ dhv m' = dhv m`,
  REWRITE_TAC[x509_frame] THEN MESON_TAC[]);;

let S2N_CWK_DH_KEEP = prove
 (`!(kv:num->int64->kex_obj option) (xv:num->int64->x509_obj option)
    (dhv:num->int64->bool) (dho:num->K) m p m'.
     dh_frame dhv dho m p m' /\
     (!m1 m2. dho m1 = dho m2 ==> kv m1 = kv m2 /\ xv m1 = xv m2)
     ==> kv m' = kv m /\ xv m' = xv m`,
  REWRITE_TAC[dh_frame] THEN MESON_TAC[]);;

let S2N_CWK_KEYS_KEEP = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K)
    (xv:num->int64->x509_obj option) (dhv:num->int64->bool) m ks m'.
     s2n_evp_keys_frame kv ko m ks m' /\
     (!m1 m2. ko m1 = ko m2 ==> xv m1 = xv m2 /\ dhv m1 = dhv m2)
     ==> xv m' = xv m /\ dhv m' = dhv m`,
  REWRITE_TAC[s2n_evp_keys_frame] THEN MESON_TAC[]);;

let S2N_CWK_AWS_FINAL = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K)
    (xv:num->int64->x509_obj option) (xo:num->K) (dhv:num->int64->bool)
    (dho:num->K) m m1 m2 m3 m4 m5 epk1 epk2 k1 k2 k3 k4 ctx ch dh.
     (!m1 m2. ko m1 = ko m2 ==> xv m1 = xv m2 /\ dhv m1 = dhv m2) /\
     (!m1 m2. xo m1 = xo m2 ==> kv m1 = kv m2 /\ dhv m1 = dhv m2) /\
     (!m1 m2. dho m1 = dho m2 ==> kv m1 = kv m2 /\ xv m1 = xv m2) /\
     evp_kex_frame kv ko m epk1 m1 /\
     (~(epk1 = word 0) ==> kv m1 epk1 = NONE) /\
     evp_kex_frame kv ko m1 epk2 m2 /\
     (~(epk2 = word 0) ==> kv m2 epk2 = NONE) /\
     x509_frame xv xo m2 [ctx; ch] m3 /\
     (~(ctx = word 0) ==> xv m3 ctx = NONE) /\
     (~(ch = word 0) ==> xv m3 ch = NONE) /\
     dh_frame dhv dho m3 dh m4 /\ (~(dh = word 0) ==> ~dhv m4 dh) /\
     s2n_evp_keys_frame kv ko m4 [k1; k2; k3; k4] m5 /\
     PAIRWISE (\p q. p = word 0 \/ ~(p = q)) [epk1; epk2; k1; k2; k3; k4]
     ==> (!q. ~(q = word 0) /\ ~MEM q [epk1; epk2; k1; k2; k3; k4]
              ==> kv m5 q = kv m q) /\
         ALL (\q. ~(q = word 0) ==> kv m5 q = NONE)
             [epk1; epk2; k1; k2; k3; k4] /\
         (!q. ~(q = word 0) /\ ~MEM q [ctx; ch] ==> xv m5 q = xv m q) /\
         (~(ctx = word 0) ==> xv m5 ctx = NONE) /\
         (~(ch = word 0) ==> xv m5 ch = NONE) /\
         (!q. ~(q = word 0) /\ ~(q = dh) ==> (dhv m5 q <=> dhv m q)) /\
         (~(dh = word 0) ==> ~dhv m5 dh)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`kv:num->int64->kex_obj option`; `ko:num->K`;
                 `xv:num->int64->x509_obj option`; `dhv:num->int64->bool`;
                 `m:num`; `epk1:int64`; `m1:num`] S2N_CWK_KEX_KEEP) THEN
  MP_TAC(ISPECL [`kv:num->int64->kex_obj option`; `ko:num->K`;
                 `xv:num->int64->x509_obj option`; `dhv:num->int64->bool`;
                 `m1:num`; `epk2:int64`; `m2:num`] S2N_CWK_KEX_KEEP) THEN
  MP_TAC(ISPECL [`kv:num->int64->kex_obj option`;
                 `xv:num->int64->x509_obj option`; `xo:num->K`;
                 `dhv:num->int64->bool`; `m2:num`; `[ctx:int64; ch]`;
                 `m3:num`] S2N_CWK_X509_KEEP) THEN
  MP_TAC(ISPECL [`kv:num->int64->kex_obj option`;
                 `xv:num->int64->x509_obj option`; `dhv:num->int64->bool`;
                 `dho:num->K`; `m3:num`; `dh:int64`; `m4:num`]
                S2N_CWK_DH_KEEP) THEN
  MP_TAC(ISPECL [`kv:num->int64->kex_obj option`; `ko:num->K`;
                 `xv:num->int64->x509_obj option`; `dhv:num->int64->bool`;
                 `m4:num`; `[k1:int64; k2; k3; k4]`; `m5:num`]
                S2N_CWK_KEYS_KEEP) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[evp_kex_frame; x509_frame; dh_frame;
                              s2n_evp_keys_frame; PAIRWISE; ALL; MEM;
                              DE_MORGAN_THM]) THEN
  (* The decoders of a state as those of an earlier one *)
  REPEAT(FIRST_X_ASSUM(fun th ->
    let c = concl th in
    if is_eq c && is_comb(lhs c) && is_var(rand(lhs c)) &&
       is_comb(rhs c) && is_var(rand(rhs c)) && rator(lhs c) = rator(rhs c)
    then RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]
    else NO_TAC)) THEN
  REWRITE_TAC[ALL; MEM; DE_MORGAN_THM] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The blobs that are released after others: a freeable blob stays freeable *)
(* in the live blocks that a filter keeps if its block passes the filter     *)
(* (S2N_CWK_FREEABLE_KEEP), and a blob of a list of distinct blobs does not  *)
(* have the block of one before it (S2N_CWK_DISTINCT_LATER).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CWK_FREEABLE_KEEP = prove
 (`!l (P:int64#num->bool) v.
     s2n_blob_freeable l v /\
     (~(s2n_blobv_data v = word 0)
      ==> P(s2n_blobv_data v,val(s2n_blobv_alloc v)))
     ==> s2n_blob_freeable (FILTER P l) v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blob_freeable; MEM_FILTER] THEN
  ASM_CASES_TAC `s2n_blobv_data v = word 0` THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_CWK_DISTINCT_LATER = prove
 (`!A b B. s2n_blobs_distinct (APPEND A (CONS b B)) /\
           ~(s2n_blobv_data b = word 0)
           ==> ~MEM (s2n_blobv_data b) (MAP s2n_blobv_data A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blobs_distinct; PAIRWISE_APPEND] THEN
  REWRITE_TAC[MEM; MEM_MAP; NOT_EXISTS_THM] THEN STRIP_TAC THEN
  X_GEN_TAC `x:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:num`; `b:num`] o check (fun th ->
    is_forall(concl th) &&
    can (find_term (fun t -> t = `A:num list`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The facts about the blobs in the forms that the calls take: each blob is  *)
(* freeable in the live blocks that remain after the frees before it, and    *)
(* the blocks kept are among them.                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_CWK_DISTINCT_SUB = prove
 (`!A B. s2n_blobs_distinct (APPEND A B)
         ==> s2n_blobs_distinct A /\ s2n_blobs_distinct B`,
  REWRITE_TAC[s2n_blobs_distinct; PAIRWISE_APPEND] THEN MESON_TAC[]);;

let S2N_CWK_XFREED_ALL = prove
 (`!crl v l.
     (~(crl = word 0)
      ==> ALL (\b. ~(s2n_blobv_data b = crl) /\
                   (s2n_blobv_data b = word 0 \/
                    ~(s2n_blobv_data b = s2n_blobv_data v))) l)
     ==> ALL (\b. ~(s2n_blobv_data b = word 0)
                  ==> ~MEM (s2n_blobv_data b) (s2n_cwk_xfreed crl v)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; s2n_cwk_xfreed] THEN
  COND_CASES_TAC THEN REWRITE_TAC[MEM] THEN MESON_TAC[]);;

let rec S2N_CWK_FREEABLE_TAC g =
  ((MATCH_MP_TAC S2N_CWK_FREEABLE_KEEP THEN CONJ_TAC THENL
     [S2N_CWK_FREEABLE_TAC;
      CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
      REWRITE_TAC[MAP; MEM; DE_MORGAN_THM] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[]]) ORELSE
   FIRST_ASSUM ACCEPT_TAC) g;;

let S2N_CWK_BF_GOAL_TAC =
  FIRST_ASSUM ACCEPT_TAC ORELSE
  FIRST_ASSUM(fun th -> MATCH_ACCEPT_TAC(MATCH_MP (TAUT
    `(p ==> a /\ b /\ c /\ d) ==> (p ==> a /\ b /\ c)`) th)) ORELSE
  (REWRITE_TAC[FORALL_PAIR_THM; GSYM ALL_MEM; MEM_FILTER; s2n_cwk_freed;
               s2n_cwk_xfreed; MEM_APPEND; MAP; MEM; FST] THEN
   CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[DE_MORGAN_THM] THEN
   MESON_TAC[] THEN NO_TAC) ORELSE
  S2N_CWK_FREEABLE_TAC;;

let S2N_CWK_BLOB_FACTS = prove
 (`!(live:H->(int64#num)list) h crl v b1 b2 b3 b4 b5 b6 kb1 kb2 kb3 cc ct
    bl0.
     (~(crl = word 0)
      ==> MEM (crl,s2n_array_size) (live h) /\
          s2n_blob_freeable (live h) v /\ ~(s2n_blobv_data v = crl) /\
          ALL (\b. ~(s2n_blobv_data b = crl) /\
                   (s2n_blobv_data b = word 0 \/
                    ~(s2n_blobv_data b = s2n_blobv_data v)))
              [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct]) /\
     ALL (s2n_blob_freeable (live h))
         [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct] /\
     s2n_blobs_distinct [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct] /\
     FILTER (\(q,n). ~MEM q (s2n_cwk_freed crl v
                [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct]))
            (live h) = bl0
     ==> (~(crl = word 0)
          ==> MEM (crl,s2n_array_size) (live h) /\
              s2n_blob_freeable (live h) v /\ ~(s2n_blobv_data v = crl)) /\
         (!x. MEM x bl0
              ==> MEM x (live h) /\ ~MEM (FST x) (s2n_cwk_xfreed crl v)) /\
         ALL (s2n_blob_freeable
               (FILTER (\(q,n). ~MEM q (s2n_cwk_xfreed crl v)) (live h)))
             [b1; b2; b3; b4; b5; b6] /\
         s2n_blobs_distinct [b1; b2; b3; b4; b5; b6] /\
         (!x. MEM x bl0
              ==> MEM x (FILTER (\(q,n). ~MEM q (s2n_cwk_xfreed crl v))
                                (live h)) /\
                  ~MEM (FST x)
                       (MAP s2n_blobv_data [b1; b2; b3; b4; b5; b6])) /\
         (!x. MEM x bl0
              ==> MEM x (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                                  [b1; b2; b3; b4; b5; b6]))
                          (FILTER (\(q,n). ~MEM q (s2n_cwk_xfreed crl v))
                                  (live h)))) /\
         ALL (s2n_blob_freeable
               (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                         [b1; b2; b3; b4; b5; b6]))
                 (FILTER (\(q,n). ~MEM q (s2n_cwk_xfreed crl v)) (live h))))
             [kb1; kb2; kb3] /\
         s2n_blobs_distinct [kb1; kb2; kb3] /\
         ALL (\x. ~MEM (FST x) (MAP s2n_blobv_data [kb1; kb2; kb3])) bl0 /\
         s2n_blob_freeable
          (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data [kb1; kb2; kb3]))
            (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                      [b1; b2; b3; b4; b5; b6]))
              (FILTER (\(q,n). ~MEM q (s2n_cwk_xfreed crl v)) (live h))))
          cc /\
         (!x. MEM x bl0
              ==> MEM x
                   (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                             [kb1; kb2; kb3]))
                     (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                               [b1; b2; b3; b4; b5; b6]))
                       (FILTER (\(q,n). ~MEM q (s2n_cwk_xfreed crl v))
                               (live h)))) /\
                  ~(FST x = s2n_blobv_data cc)) /\
         s2n_blob_freeable
          (FILTER (\(q,n). ~(q = s2n_blobv_data cc))
            (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data [kb1; kb2; kb3]))
              (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                        [b1; b2; b3; b4; b5; b6]))
                (FILTER (\(q,n). ~MEM q (s2n_cwk_xfreed crl v))
                        (live h)))))
          ct /\
         (!x. MEM x bl0
              ==> MEM x
                   (FILTER (\(q,n). ~(q = s2n_blobv_data cc))
                     (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                               [kb1; kb2; kb3]))
                       (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                                 [b1; b2; b3; b4; b5; b6]))
                         (FILTER (\(q,n). ~MEM q (s2n_cwk_xfreed crl v))
                                 (live h))))) /\
                  ~(FST x = s2n_blobv_data ct))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  (* The blobs' blocks are not those of the CRL list *)
  FIRST_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = `~(crl:int64 = word 0)`
    then MP_TAC(MATCH_MP S2N_CWK_XFREED_ALL (MATCH_MP (TAUT
      `(p ==> a /\ b /\ c /\ d) ==> (p ==> d)`) th))
    else NO_TAC) THEN
  REWRITE_TAC[ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_X_ASSUM(fun th -> match concl th with
      Comb(Comb(Const("ALL",_),Comb(Const("s2n_blob_freeable",_),_)),_) ->
        MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ALL] th))
    | _ -> NO_TAC) THEN
  (* Each blob's block is not that of a blob before it *)
  MAP_EVERY (fun (a,b,bb) ->
    MP_TAC(REWRITE_RULE[APPEND; MAP; MEM; DE_MORGAN_THM]
      (ISPECL [a; b; bb] S2N_CWK_DISTINCT_LATER)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC)
   [`[b1:num; b2; b3; b4; b5; b6]`, `kb1:num`, `[kb2:num; kb3; cc; ct]`;
    `[b1:num; b2; b3; b4; b5; b6; kb1]`, `kb2:num`, `[kb3:num; cc; ct]`;
    `[b1:num; b2; b3; b4; b5; b6; kb1; kb2]`, `kb3:num`, `[cc:num; ct]`;
    `[b1:num; b2; b3; b4; b5; b6; kb1; kb2; kb3]`, `cc:num`, `[ct:num]`;
    `[b1:num; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc]`, `ct:num`,
    `[]:num list`] THEN
  (* The sublists of distinct blobs *)
  MP_TAC(REWRITE_RULE[APPEND] (ISPECL [`[b1:num; b2; b3; b4; b5; b6]`;
     `[kb1:num; kb2; kb3; cc; ct]`] S2N_CWK_DISTINCT_SUB)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[APPEND] (ISPECL [`[kb1:num; kb2; kb3]`;
     `[cc:num; ct]`] S2N_CWK_DISTINCT_SUB)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
    rhs(concl th) = `bl0:(int64#num)list`)) THEN
  ASM_REWRITE_TAC[ALL] THEN REPEAT CONJ_TAC THEN S2N_CWK_BF_GOAL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The live blocks at the end: the filters of the five frees in one.         *)
(* ------------------------------------------------------------------------- *)

let S2N_CWK_FILTER_FILTER = prove
 (`!P Q (l:A list). FILTER P (FILTER Q l) = FILTER (\x. Q x /\ P x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[FILTER] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let S2N_CWK_FILTERS = prove
 (`!(l:(int64#num)list) crl v b1 b2 b3 b4 b5 b6 kb1 kb2 kb3 cc ct.
     FILTER (\(q,n). ~(q = s2n_blobv_data ct))
      (FILTER (\(q,n). ~(q = s2n_blobv_data cc))
        (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data [kb1; kb2; kb3]))
          (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data
                                    [b1; b2; b3; b4; b5; b6]))
            (FILTER (\(q,n). ~MEM q (s2n_cwk_xfreed crl v)) l)))) =
     FILTER (\(q,n). ~MEM q (s2n_cwk_freed crl v
                     [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct])) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[S2N_CWK_FILTER_FILTER] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM; s2n_cwk_freed; s2n_cwk_xfreed;
              MEM_APPEND; MAP; MEM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[DE_MORGAN_THM] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The calls. S2N_CWK_KEY_TAC proves k = word 0 \/ ?v. kv M k = SOME ...     *)
(* from the same fact for the contents before the frees of keys whose frames *)
(* lead to M (as S2N_WAK_KEY_TAC of                                          *)
(* s2n_connection_wipe_all_keyshares_proof.ml); the handlers take the        *)
(* parameters by the address in X0 and the current state of the allocator   *)
(* and of AWS-LC's region.                                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_CWK_KEY_KEEP = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m p m'.
     evp_kex_frame kv ko m p m'
     ==> !q. (q = word 0 \/ ?v. kv m q = SOME(Kex_pkey v)) /\
             (p = word 0 \/ ~(p = q))
             ==> (q = word 0 \/ ?v. kv m' q = SOME(Kex_pkey v))`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let rec S2N_CWK_KEY_TAC (asl,w as g) =
  (FIRST_ASSUM(fun th -> if aconv (concl th) w then ACCEPT_TAC th
                         else NO_TAC) ORELSE
   (fun g ->
     let mm = rand(rator(lhand(snd(dest_exists(rand w))))) in
     let fr = snd(find (fun (_,th) -> match concl th with
         Comb(Comb(Comb(Comb(Comb(Const("evp_kex_frame",_),_),_),_),_),m')
           -> m' = mm
       | _ -> false) asl) in
     (MATCH_MP_TAC (MATCH_MP S2N_CWK_KEY_KEEP fr) THEN
      CONJ_TAC THENL [S2N_CWK_KEY_TAC; FIRST_ASSUM ACCEPT_TAC]) g)) g;;

let S2N_CWK_VALUE asl c sv =
  rhs(concl(snd(find (fun (_,th) ->
    is_eq(concl th) && lhand(concl th) = mk_comb(c,sv)) asl)));;

let S2N_CWK_SNAP_HEAP asl =
  match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),_),_) -> hh
  | _ -> failwith "S2N_CWK_SNAP_HEAP";;

let S2N_CWK_OFFSET x0 =
  match x0 with
    Comb(Comb(Const("word_add",_),_),Comb(Const("word",_),n)) ->
      dest_small_numeral n
  | _ -> failwith "S2N_CWK_OFFSET";;

(* The decoders of AWS-LC after a call, from the frame that it gives         *)

let S2N_CWK_KEEP_TAC =
  let keeps = [S2N_CWK_KEX_KEEP; S2N_CWK_X509_KEEP; S2N_CWK_DH_KEEP] in
  W(fun (asl,w) ->
    let fr = mapfilter (fun (_,th) ->
      match concl th with
        Comb(Comb(Comb(Comb(Comb(Const(c,_),_),_),_),_),_)
          when mem c ["evp_kex_frame"; "x509_frame"; "dh_frame"] -> th
      | _ -> fail()) asl in
    let ties = filter (fun th -> is_forall(concl th) &&
      (match concl th with
         Comb(Const("!",_),Abs(m1,Comb(Const("!",_),Abs(m2,b)))) ->
           is_imp b && is_eq(lhand b)
       | _ -> false)) (map snd asl) in
    let news = mapfilter (fun f ->
      tryfind (fun k -> tryfind (fun t ->
        MATCH_MP k (CONJ f t)) ties) keeps) fr in
    let news' = filter (fun th ->
      not(exists (fun (_,th') -> concl th' = concl th) asl)) news in
    MAP_EVERY (fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) news');;

(* ------------------------------------------------------------------------- *)
(* The handlers of the calls, keyed by the entries of the callees.           *)
(* ------------------------------------------------------------------------- *)

let S2N_CWK_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_connection_wipe_keys"; "plt_tls_get_addr"];;

let S2N_CWK_ALL_SUB = prove
 (`!(P:A->bool) l l'. ALL P l /\ (!x. MEM x l' ==> MEM x l) ==> ALL P l'`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_CWK_CALL_SIM th k =
  S2N_CWK_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, S2N_CWK_EXEC, th) [] k;;

let S2N_CWK_STATE k = mk_var("s"^string_of_int(k-1),`:armstate`);;

let S2N_CWK_AWS asl sv =
  S2N_CWK_VALUE asl `read (memory :> bytes(ka:int64,kl:num))` sv;;

(* s2n_pkey_free for the two public keys *)

let S2N_CWK_PKF_TAC k =
  let sv = S2N_CWK_STATE k in
  W(fun (asl,w) ->
    let x0 = S2N_CWK_VALUE asl `read X0` sv in
    let epk = assoc (S2N_CWK_OFFSET x0)
                [1032,`epk1:int64`; 1080,`epk2:int64`] in
    let mm = S2N_CWK_AWS asl sv in
    let th = CONV_RULE(ONCE_DEPTH_CONV S2N_CWK_STACK_NORM_CONV)
      (SPECL [x0; epk; mm; `pc:num`; S2N_CWK_VALUE asl `read X30` sv;
              S2N_CWK_VALUE asl `read SP` sv; `pkf:int64`; `sk:num`;
              `ka:int64`; `kl:num`; `kv:num->int64->kex_obj option`;
              `ko:num->K`; `ea:int64`; `el:num`; `ev:num`]
             S2N_PKEY_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
    SUBGOAL_THEN
     (vsubst [epk,`k:int64`; mm,`mm:num`]
       `k = word 0 \/
        ?v. (kv:num->int64->kex_obj option) mm k = SOME(Kex_pkey v)`)
    ASSUME_TAC THENL [S2N_CWK_KEY_TAC; ALL_TAC] THEN
    S2N_CWK_CALL_SIM th k) THEN
  S2N_CWK_KEEP_TAC;;

(* s2n_pkey_zero_init *)

let S2N_CWK_PZI_TAC k =
  let sv = S2N_CWK_STATE k in
  W(fun (asl,w) ->
    let x0 = S2N_CWK_VALUE asl `read X0` sv in
    S2N_CWK_CALL_SIM
     (SPECL [x0; `pc:num`; S2N_CWK_VALUE asl `read X30` sv]
            S2N_PKEY_ZERO_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) k);;

(* s2n_x509_validator_wipe *)

let S2N_CWK_X509_TAC k =
  let sv = S2N_CWK_STATE k in
  W(fun (asl,w) ->
    let mm = S2N_CWK_AWS asl sv and hh = S2N_CWK_SNAP_HEAP asl
    and crl = S2N_CWK_VALUE asl
      `read (memory :> bytes64(word_add conn (word 3632)))` sv in
    S2N_CWK_SUB_TAC (S2N_CWK_EXEC, S2N_CWK_X509)
     [`conn:int64`; `ctx:int64`; `ch:int64`; crl; `v:num`; mm;
      `bl0:(int64#num)list`; hh; `cont:int64#num->num`; `pc:num`;
      `read X30 s`; `read SP s`; `xcf:int64`; `xpf:int64`; `xff:int64`;
      `sk:num`; `ka:int64`; `kl:num`; `xv:num->int64->x509_obj option`;
      `xo:num->K`; `regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `tga:int64`;
      `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k) THEN
  S2N_CWK_KEEP_TAC;;

(* s2n_dh_params_free *)

let S2N_CWK_DH_TAC k =
  let sv = S2N_CWK_STATE k in
  W(fun (asl,w) ->
    let x0 = S2N_CWK_VALUE asl `read X0` sv in
    let mm = S2N_CWK_AWS asl sv in
    let th = CONV_RULE(ONCE_DEPTH_CONV S2N_CWK_STACK_NORM_CONV)
      (SPECL [x0; `dh:int64`; mm; `pc:num`; S2N_CWK_VALUE asl `read X30` sv;
              S2N_CWK_VALUE asl `read SP` sv; `dff:int64`; `sk:num`;
              `ka:int64`; `kl:num`; `dhv:num->int64->bool`; `dho:num->K`;
              `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
             S2N_DH_PARAMS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
    S2N_CWK_CALL_SIM th k) THEN
  S2N_CWK_KEEP_TAC;;

(* s2n_connection_wipe_all_keyshares *)

let S2N_CWK_WAK_TAC k =
  let sv = S2N_CWK_STATE k in
  W(fun (asl,w) ->
    let mm = S2N_CWK_AWS asl sv and hh = S2N_CWK_SNAP_HEAP asl in
    SUBGOAL_THEN
     (vsubst [mm,`mm:num`]
       `s2n_evp_keys_freeable (kv:num->int64->kex_obj option) mm
          [k1; k2; k3; k4]`)
    ASSUME_TAC THENL
     [REWRITE_TAC[s2n_evp_keys_freeable; ALL; PAIRWISE] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN S2N_CWK_KEY_TAC;
      ALL_TAC] THEN
    S2N_CWK_SUB_TAC (S2N_CWK_EXEC, S2N_CWK_WAK)
     [`conn:int64`; `k1:int64`; `k2:int64`; `k3:int64`; `k4:int64`;
      `b1:num`; `b2:num`; `b3:num`; `b4:num`; `b5:num`; `b6:num`; mm;
      `bl0:(int64#num)list`; hh; `cont:int64#num->num`; `pc:num`;
      `read X30 s`; `read SP s`; `regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
      `tga:int64`; `msf:int64`; `pkf:int64`; `ka:int64`; `kl:num`;
      `kv:num->int64->kex_obj option`; `ko:num->K`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`] k);;

(* s2n_kem_free *)

let S2N_CWK_KEM_TAC k =
  W(fun (asl,w) ->
    let hh = S2N_CWK_SNAP_HEAP asl in
    S2N_CWK_SUB_TAC (S2N_CWK_EXEC, S2N_CWK_KEM)
     [`conn:int64`; `kb1:num`; `kb2:num`; `kb3:num`; `bl0:(int64#num)list`;
      hh; `cont:int64#num->num`; `pc:num`; `read X30 s`; `read SP s`;
      `regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
      `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] k);;

(* s2n_free for the client's chain and the CT response *)

let S2N_CWK_FREE_TAC k =
  let sv = S2N_CWK_STATE k in
  W(fun (asl,w) ->
    let x0 = S2N_CWK_VALUE asl `read X0` sv and hh = S2N_CWK_SNAP_HEAP asl in
    let v = assoc (S2N_CWK_OFFSET x0) [1128,`cc:num`; 2680,`ct:num`] in
    S2N_CWK_SUB_TAC (S2N_CWK_EXEC, S2N_CWK_FREE)
     [x0; v; `bl0:(int64#num)list`; hh; `cont:int64#num->num`; `pc:num`;
      `read X30 s`; `read SP s`; `regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
      `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
      `ev:num`] k);;

(* ------------------------------------------------------------------------- *)
(* The main proof: the introduction, with bl0 the live blocks that are kept, *)
(* the stack and the preserved registers, and the initial snapshot.          *)
(* ------------------------------------------------------------------------- *)

let S2N_CWK_INTRO_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `epk1:int64`; `epk2:int64`; `ctx:int64`; `ch:int64`;
    `crl:int64`; `v:num`; `dh:int64`; `k1:int64`; `k2:int64`; `k3:int64`;
    `k4:int64`; `b1:num`; `b2:num`; `b3:num`; `b4:num`; `b5:num`; `b6:num`;
    `kb1:num`; `kb2:num`; `kb3:num`; `cc:num`; `ct:num`; `m:num`; `h:H`;
    `cont:int64#num->num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 208 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `pkf:int64`; `xcf:int64`; `xpf:int64`;
    `xff:int64`; `dff:int64`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`;
    `xv:num->int64->x509_obj option`; `xo:num->K`;
    `dhv:num->int64->bool`; `dho:num->K`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  ABBREV_TAC
   `bl0 = FILTER (\(q,n). ~MEM q (s2n_cwk_freed crl v
                    [b1; b2; b3; b4; b5; b6; kb1; kb2; kb3; cc; ct]))
                 ((live:H->(int64#num)list) h)` THEN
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
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest));;

let S2N_CWK_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 208):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 208 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CWK_STACK_BOUND THEN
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
  SUBGOAL_THEN `ALL (\b. EX (contained b) regions) (bl0:(int64#num)list)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CWK_ALL_SUB THEN
    EXISTS_TAC `(live:H->(int64#num)list) h` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "bl0" THEN REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
    ALL_TAC] THEN
  S2N_CWK_SNAPSHOT_TAC `s0:armstate`;;

let S2N_CWK_RUN_TAC =
  let cs = S2N_CALCULATE_STACKTRACE_TAC S2N_CWK_EXEC in
  S2N_RUN_TAC (S2N_CWK_EXEC,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_pkey_free", S2N_CWK_PKF_TAC;
    layout "s2n_pkey_zero_init", S2N_CWK_PZI_TAC;
    layout "s2n_x509_validator_wipe", S2N_CWK_X509_TAC;
    layout "s2n_dh_params_free", S2N_CWK_DH_TAC;
    layout "s2n_connection_wipe_all_keyshares", S2N_CWK_WAK_TAC;
    layout "s2n_kem_free", S2N_CWK_KEM_TAC;
    layout "s2n_free", S2N_CWK_FREE_TAC]);;

let S2N_CWK_FINAL_TAC =
  W(fun (asl,w) -> S2N_CWK_FINAL_STATE_TAC (rand w)) THEN
  ASM_REWRITE_TAC[];;

(* The facts for a connection that is not NULL: its fields, the keys of     *)
(* AWS-LC, the blobs in the forms of the calls, and the pointers into the    *)
(* connection not NULL                                                       *)

let S2N_CWK_FACTS_TAC =
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  (* The keys of AWS-LC *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> match concl th with
      Comb(Comb(Comb(Const("s2n_evp_keys_freeable",_),_),_),_) -> true
    | _ -> false)) THEN
  REWRITE_TAC[s2n_evp_keys_freeable; ALL; PAIRWISE] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  (* The blobs, in the forms of the calls *)
  MP_TAC(SPECL
   [`live:H->(int64#num)list`; `h:H`; `crl:int64`; `v:num`; `b1:num`;
    `b2:num`; `b3:num`; `b4:num`; `b5:num`; `b6:num`; `kb1:num`;
    `kb2:num`; `kb3:num`; `cc:num`; `ct:num`; `bl0:(int64#num)list`]
   S2N_CWK_BLOB_FACTS) THEN
  ANTS_TAC THENL [REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MAP_EVERY ASSUME_TAC (CONJUNCTS(REWRITE_RULE[ALL] th))) THEN
  (* The pointers into the connection are not NULL *)
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      if concl th = `nonoverlapping (conn:int64,4280) (word 0,1)`
      then ASSUME_TAC(MATCH_MP S2N_CWK_NZ (CONJ th (EQT_ELIM(NUM_LT_CONV
             (mk_binop `(<):num->num->bool` (mk_small_numeral k)
                       `4280`)))))
      else NO_TAC)) [1032; 1080; 592; 1128; 2680];;

(* A path: run, with the branches that the simulation leaves open resolved  *)
(* by S2N_PC_TAC with ths                                                    *)

let S2N_CWK_DRIVE_TAC run ths =
  let rec loop n =
    if n = 0 then ALL_TAC else
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let pcv = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                    lhand(concl th) = pct) asl))) in
      if is_cond pcv then S2N_PC_TAC ths THEN run THEN loop (n - 1)
      else ALL_TAC) in
  run THEN loop 20;;

(* The end: AWS-LC's region from the five frames (with the states of the    *)
(* region found from them) and the state of the allocator from the snapshot *)

let S2N_CWK_FRAME_NEXT asl c m0 =
  rand(concl(snd(find (fun (_,th) ->
    match strip_comb(concl th) with
      Const(c',_),args -> c' = c && el 2 args = m0
    | _ -> false) asl)));;
let S2N_CWK_END_TAC =
  W(fun (asl,w) ->
    let m1 = S2N_CWK_FRAME_NEXT asl "evp_kex_frame" `m:num` in
    let m2 = S2N_CWK_FRAME_NEXT asl "evp_kex_frame" m1 in
    let m3 = S2N_CWK_FRAME_NEXT asl "x509_frame" m2 in
    let m4 = S2N_CWK_FRAME_NEXT asl "dh_frame" m3 in
    let m5 = S2N_CWK_FRAME_NEXT asl "s2n_evp_keys_frame" m4 in
    let hh = S2N_CWK_SNAP_HEAP asl in
    CONJ_TAC THENL
     [EXISTS_TAC m5 THEN REWRITE_TAC[] THEN
      MP_TAC(SPECL [`kv:num->int64->kex_obj option`; `ko:num->K`;
                    `xv:num->int64->x509_obj option`; `xo:num->K`;
                    `dhv:num->int64->bool`; `dho:num->K`; `m:num`;
                    m1; m2; m3; m4; m5; `epk1:int64`; `epk2:int64`;
                    `k1:int64`; `k2:int64`; `k3:int64`; `k4:int64`;
                    `ctx:int64`; `ch:int64`; `dh:int64`]
                   S2N_CWK_AWS_FINAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[PAIRWISE; ALL]; ALL_TAC] THEN
      REWRITE_TAC[ALL] THEN SIMP_TAC[];
      EXISTS_TAC hh THEN ASM_REWRITE_TAC[S2N_CWK_FILTERS]]);;

(* ------------------------------------------------------------------------- *)
(* The statement.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_CONNECTION_WIPE_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CONNECTION_WIPE_KEYS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_CWK_INTRO_TAC THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [(* A NULL conn: the error report *)
    S2N_CWK_PREP_TAC THEN S2N_CWK_RUN_TAC THEN S2N_CWK_FINAL_TAC;
    ALL_TAC] THEN
  S2N_CWK_FACTS_TAC THEN
  ASM_CASES_TAC `crl:int64 = word 0` THENL
   [(* No CRL lookup list *)
    FIRST_X_ASSUM(fun th -> if concl th = `crl:int64 = word 0`
                            then SUBST_ALL_TAC th else NO_TAC) THEN
    S2N_CWK_PREP_TAC;
    (* A CRL lookup list: its memory is read, and its block is apart from  *)
    (* what the function and its callees write before                     *)
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = `~(crl:int64 = word 0)`
      then MAP_EVERY ASSUME_TAC
             (CONJUNCTS(MP th (ASSUME `~(crl:int64 = word 0)`)))
      else NO_TAC)) THEN
    ASM_REWRITE_TAC[WORD_ADD_0] THEN
    S2N_CWK_PREP_TAC THEN
    SUBGOAL_THEN `EX (contained (crl:int64,32)) regions` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `(crl:int64,32)` o
        REWRITE_RULE[GSYM ALL_MEM] o check (fun th -> match concl th with
          Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("EX",_),_),_))),
               Comb(Var("live",_),Var("h",_))) -> true
        | _ -> false)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ALLOC_BLOCK_NONOVERLAPPING_TAC `EX (contained (crl:int64,32)) regions`]
  THEN
  S2N_CWK_DRIVE_TAC S2N_CWK_RUN_TAC [VAL_EQ_0] THEN
  S2N_CWK_FINAL_TAC THEN S2N_CWK_END_TAC);;
