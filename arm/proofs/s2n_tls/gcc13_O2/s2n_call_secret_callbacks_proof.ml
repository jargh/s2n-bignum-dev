(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_call_secret_callbacks_spec.ml and of the      *)
(* corrected contract from it. The stack region is the window of sk + 560    *)
(* bytes below the frame of 48 (the form of the heap tactics of              *)
(* utils/alloc_call.ml, whose helpers are copies of those of                 *)
(* s2n_tls13_generate_unsigned_cert_verify_content_proof.ml). The paths are  *)
(* split before the simulation on the NULL pointers, the secret callback,    *)
(* the flags of QUIC (of the connection and of its configuration) and of the *)
(* unit tests; the callback is called by its contract (with the separation   *)
(* facts of its window and the length byte of the secret) and its result is  *)
(* split on its sign; s2n_key_log_tls13_secret goes through the heap.        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_call_secret_callbacks_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_CALL_SECRET_CALLBACKS_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_call_secret_callbacks"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap and the snapshot of the allocator.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_CSC_WIN_INSIDE = prove
 (`!(sp:int64) c d.
     c <= d /\ d <= 2 EXP 64
     ==> contained (word_sub sp (word c),c) (word_sub sp (word d),d)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_sub sp (word c)) (word_sub sp (word d)):int64 =
    word_sub (word d) (word c)`] THEN
  SUBGOAL_THEN `word_sub (word d) (word c):int64 = word(d - c)` SUBST1_TAC
  THENL [ASM_SIMP_TAC[WORD_SUB]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[LE_REFL] (ISPECL [`d - c:num`; `d - c:num`]
    (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
  ASM_ARITH_TAC);;

let S2N_CSC_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let t = list_mk_icomb "word_sub" [a;b] in
        let fvs = filter (fun v -> type_of v = `:int64` || type_of v = `:num`)
                    (frees t) in
        let t0 = subst (map (fun v -> (if type_of v = `:num` then `0`
                                       else `word 0:int64`),v) fvs) t in
        let dth = DEPTH_CONV(NUM_RED_CONV ORELSEC WORD_RED_CONV) t0 in
        let d = rand(rhs(concl dth)) in
        let eth = prove(mk_eq(t,mk_comb(`word:num->int64`,d)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
        ARITH_TAC
    | _ -> failwith "S2N_CSC_CONTAINED_TAC");;

let S2N_CSC_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_CSC_CONTAINED_TAC ORELSE
     (MATCH_MP_TAC CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC
      [`word_sub stackpointer (word(sk + 560)):int64`; `sk + 560`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_CSC_WIN_INSIDE THEN
        UNDISCH_TAC `(sk + 560) + 48 <= 2 EXP 64` THEN ARITH_TAC;
        S2N_CSC_CONTAINED_TAC])) in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (MATCH_MP_TAC MAYCHANGE_REGIONS_SUBSUMED THEN
     ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

let S2N_CSC_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_CSC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_CSC_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_CSC_ALLOC_SUBSUMED_TAC idem_th) in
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
(* Calls through the heap, with the tactics of utils/alloc_call.ml.          *)
(* ------------------------------------------------------------------------- *)

let S2N_CSC_IS_STACK tm =
  can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm;;

let S2N_CSC_FRAME_SPLIT_CONV =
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

let S2N_CSC_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_CSC_FRAME_SPLIT_CONV tm in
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

let S2N_CSC_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_CSC_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_CSC_STACK_BOUND = prove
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

let S2N_CSC_STACK_NORM_CONV =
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

let S2N_CSC_SNAPSHOT_TAC sv =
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

let S2N_CSC_HSIDE_TAC =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
  ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
  TRY(CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC) THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   (ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
   (CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[MEM; LE_REFL] THEN NO_TAC) ORELSE
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

let S2N_CSC_SUB_TAC (execth,subth) =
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
    S2N_CSC_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   ALL_APPEND;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_CSC_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_CSC_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_CSC_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_CSC_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* The value v of a component c in the state s, from an assumption read c s  *)
(* = v, and the snapshot through writes that the snapshot does not record.   *)
(* ------------------------------------------------------------------------- *)

let s2n_csc_value c s (asl,w) =
  let l = mk_comb(c,s) in
  try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l)
                         asl)))
  with Failure _ -> failwith("s2n_csc_value: no value of "^string_of_term l);;

let S2N_CSC_ASSIGNS_IN_BLOCK = prove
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

let S2N_CSC_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_CSC_ASSIGNS_IN_BLOCK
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

let S2N_CSC_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_CSC_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_CSC_FINAL_STATE_TAC sv =
  S2N_CSC_IDEMPOT_TAC THEN
  S2N_CSC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_CSC_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* A range inside a block contained in an owned region                       *)

(* ------------------------------------------------------------------------- *)
(* Small facts: the low byte of a 32-bit field, and the callee theorems.     *)
(* ------------------------------------------------------------------------- *)

let S2N_CSC_BYTE8_OF_32 = prove
 (`!(a:int64) (x:int32) s.
     read (memory :> bytes32 a) s = x
     ==> read (memory :> bytes8 a) s = word(val x MOD 256)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytes8; bytes32; asword; through;
              read] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN REWRITE_TAC[read] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN
  MP_TAC(ISPECL [`a:int64`; `4`; `read memory s`] READ_BYTES_BOUND) THEN
  SIMP_TAC[MOD_LT; ARITH_RULE `2 EXP (8 * 4) = 2 EXP 32`] THEN
  DISCH_TAC THEN
  REWRITE_TAC[ARITH_RULE `256 = 2 EXP (8 * 1)`; READ_BYTES_MOD] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let s2n_csc_ex = S2N_CALL_SECRET_CALLBACKS_GCC13_O2_EXEC;;
let s2n_csc_lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC;;

(* The value of a W register from that of the X register                     *)

let S2N_CSC_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

(* The window of sk bytes of the callback below the stack pointer, inside    *)
(* the window of sk + 560 bytes of the stack region and the region itself:   *)
(* its separation facts from those of the stack (in the modular form)        *)

let S2N_CSC_WIN_INSIDE2 = prove
 (`!(sp:int64) c d e.
     c <= d /\ d + e <= 2 EXP 64
     ==> contained (word_sub sp (word c),c) (word_sub sp (word d),d + e)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_sub sp (word c)) (word_sub sp (word d)):int64 =
    word_sub (word d) (word c)`] THEN
  SUBGOAL_THEN `word_sub (word d) (word c):int64 = word(d - c)` SUBST1_TAC
  THENL [ASM_SIMP_TAC[WORD_SUB]; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[LE_REFL] (ISPECL [`d - c:num`; `d - c:num`]
    (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
  ASM_ARITH_TAC);;

let S2N_CSC_SUB_MOD = prove
 (`(!a n b m x k.
      contained (b,m) (a:int64,n) /\
      nonoverlapping_modulo (2 EXP 64) (val a,n) (x,k)
      ==> nonoverlapping_modulo (2 EXP 64) (val b,m) (x,k)) /\
   (!a n b m x k.
      contained (b,m) (a:int64,n) /\
      nonoverlapping_modulo (2 EXP 64) (x,k) (val a,n)
      ==> nonoverlapping_modulo (2 EXP 64) (x,k) (val b,m))`,
  REWRITE_TAC[contained; DIMINDEX_64] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NONOVERLAPPING_MODULO_SUBREGIONS THENL
   [MAP_EVERY EXISTS_TAC [`val(a:int64)`; `n:num`; `x:num`; `k:num`];
    MAP_EVERY EXISTS_TAC [`x:num`; `k:num`; `val(a:int64)`; `n:num`]] THEN
  ASM_REWRITE_TAC[CONTAINED_MODULO_REFL; LE_REFL]);;

let S2N_CSC_ZXB = prove
 (`!n. word_zx(word_zx(word(n MOD 256):byte):int32):int64 = word(n MOD 256)`,
  GEN_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_32] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[MOD_MOD_REFL] THEN
  MATCH_MP_TAC MOD_LT THEN
  MP_TAC(SPECL [`n:num`; `256`] MOD_LT_EQ) THEN ARITH_TAC);;

let S2N_CSC_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_CSC_CB_PREP_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let bth = snd(find (fun (_,th) ->
      concl th = `(sk + 560) + 48 <= 2 EXP 64`) asl) in
    let mk d e =
      MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`; d; e]
                      S2N_CSC_WIN_INSIDE2)
       (CONJ (ARITH_RULE(mk_binop `(<=):num->num->bool` `sk:num` d))
             (CONV_RULE(LAND_CONV(REWRITE_CONV[ADD_CLAUSES])) bth)) in
    let c1 = REWRITE_RULE[ADD_CLAUSES]
              (MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`; `sk + 560`;
                                `0`] S2N_CSC_WIN_INSIDE2)
                (CONJ (ARITH_RULE `sk <= sk + 560`)
                      (MP (ARITH_RULE `(sk + 560) + 48 <= 2 EXP 64
                                       ==> (sk + 560) + 0 <= 2 EXP 64`)
                          bth)))
    and c2 = MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`; `sk + 560`;
                              `48`] S2N_CSC_WIN_INSIDE2)
              (CONJ (ARITH_RULE `sk <= sk + 560`) bth) in
    let w1 = `(val(word_sub stackpointer (word(sk + 560)):int64),sk + 560)`
    and w2 =
      `(val(word_sub stackpointer (word(sk + 560)):int64),(sk + 560) + 48)` in
    let m1,m2 = CONJ_PAIR S2N_CSC_SUB_MOD in
    let derive th =
      match concl th with
        Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),r),_)
          when r = w1 -> [MATCH_MP m1 (CONJ c1 th)]
      | Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),r),_)
          when r = w2 -> [MATCH_MP m1 (CONJ c2 th)]
      | Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),_),r)
          when r = w1 -> [MATCH_MP m2 (CONJ c1 th)]
      | Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),_),r)
          when r = w2 -> [MATCH_MP m2 (CONJ c2 th)]
      | _ -> [] in
    let _ = mk in
    let wins = flat(map (derive o snd) asl) in
    let lth = map (fun (_,th) -> MATCH_MP S2N_CSC_LENGTH th)
      (filter (fun (_,th) -> is_eq(concl th) &&
         rand(concl th) = `sb:byte list` &&
         (match lhand(concl th) with
            Comb(Comb(Const("read",_),_),s') -> s' = s
          | _ -> false)) asl) in
    MAP_EVERY ASSUME_TAC (wins @ lth) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[S2N_CSC_ZXB]));;

(* The call of the secret callback (blr to scb) at the step k, by its        *)
(* contract from the hypothesis and the case fact that scb is not NULL       *)

let s2n_csc_cb k =
  W(fun (asl,w) ->
    let is_scb t = match strip_comb t with
        Const("s2n_secret_cb_contract_gcc13_O2",_),_ -> true
      | _ -> false in
    let kth =
      try snd(find (fun (_,th) -> is_scb(concl th)) asl) with Failure _ ->
      let hth = snd(find (fun (_,th) -> is_imp(concl th) &&
                                        is_scb(rand(concl th))) asl) in
      let nth = snd(find (fun (_,th) ->
        concl th = lhand(concl hth)) asl) in
      MP hth nth in
    let cth = REWRITE_RULE[s2n_secret_cb_contract_gcc13_O2] kth in
    S2N_CSC_WREG_TAC `read W2` `word_zx(x2:int64):int32` THEN
    S2N_SUBROUTINE_SIM_TAC (s2n_csc_lth,s2n_csc_ex,cth)
     [`sctx:int64`; `conn:int64`; `sdata:int64`; `read X30 s`; `read SP s`]
     k);;

(* ------------------------------------------------------------------------- *)
(* The set-up: the stack region as the window of sk + 560 bytes below the    *)
(* frame of 48 (ALLOC_STACK_TAC), the contracts, and the initial state.      *)
(* ------------------------------------------------------------------------- *)

let s2n_csc_vars1 =
  [`conn:int64`; `secret:int64`; `stype:int32`; `scb:int64`; `sctx:int64`;
   `qflags:byte`; `config:int64`; `fflags:byte`; `u:byte`; `kcb:int64`;
   `kctx:int64`; `cr:byte list`; `sdata:int64`; `ssize:int32`;
   `sb:byte list`; `h:H`; `cont:int64#num->num`; `p:int64`; `h1:H`;
   `pc:num`; `returnaddress:int64`];;

let s2n_csc_vars2 =
  [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
   `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`; `fr:int64`; `frl:num`];;

let s2n_csc_setup_tac =
  MAP_EVERY X_GEN_TAC s2n_csc_vars1 THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC s2n_csc_vars2 THEN
  REWRITE_TAC[ARITH_RULE `sk + 608 = (sk + 560) + 48`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; ALL_APPEND] THEN
  DISCH_THEN(fun th ->
    let rec first k rest acc =
      if k = 0 then acc,rest else
      let c,rest' = CONJ_PAIR rest in first (k - 1) rest' (acc @ [c]) in
    let fs,rest = first 9 th [] in
    MAP_EVERY ASSUME_TAC fs THEN
    S2N_TLS_CONTRACTS_TAC (el 6 fs) THEN
    STRIP_ASSUME_TAC rest) THEN
  RULE_ASSUM_TAC(fun th -> match concl th with
      Comb(Comb(Const("nonoverlapping",_),_),r) when S2N_CSC_IS_STACK r ->
        ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th
    | _ -> th) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 48):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 560) + 48 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_CSC_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]);;

let S2N_CSC_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;

let s2n_csc_init_tac =
  S2N_CSC_VALS_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x2:int64` `read X2` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_CSC_SNAPSHOT_TAC `s0:armstate` THEN
  S2N_WARG_TAC `stype:int32` `x2:int64` THEN
  TRY(FIRST_ASSUM(fun th ->
    if concl th =
       `read (memory :> bytes32(word_add secret (word 8))) s0 = ssize`
    then ASSUME_TAC(MATCH_MP S2N_CSC_BYTE8_OF_32 th) else NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The callees: s2n_connection_is_quic_enabled, s2n_in_unit_test and         *)
(* s2n_key_log_tls13_secret (through the heap), the error reports, and the   *)
(* run (which stops at the call of the secret callback, a pointer).          *)
(* ------------------------------------------------------------------------- *)

let S2N_CSC_KL_TH =
  REWRITE_RULE[s2n_key_log_line_gcc13_O2]
   S2N_KEY_LOG_TLS13_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let s2n_csc_snapshot asl =
  let sth = snd(find (is_alloc_snapshot o concl o snd) asl) in
  match concl sth with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),cc),_) ->
      hh,cc
  | _ -> failwith "s2n_csc_snapshot";;

let s2n_csc_kl k =
  S2N_CSC_WREG_TAC `read W2` `word_zx(x2:int64):int32` THEN
  W(fun (asl,w) ->
    let hh,cc = s2n_csc_snapshot asl in
    S2N_CSC_SUB_TAC
     (s2n_csc_ex,S2N_KEY_LOG_TLS13_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
     [`conn:int64`; `secret:int64`; `word_zx(x2:int64):int32`;
      `config:int64`; `kcb:int64`; `kctx:int64`; `cr:byte list`;
      `sdata:int64`; `ssize:int32`; `sb:byte list`; hh; cc; `p:int64`;
      `h1:H`; `pc:num`; `read X30 s`; `read SP s`;
      `regions:(int64#num)list`; `align:num`;
      `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
      `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
      `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
      `ea:int64`; `el:num`; `ev:num`; `fr:int64`; `frl:num`] k);;

let S2N_CSC_RUN_TAC =
  let cs = S2N_CALCULATE_STACKTRACE_TAC s2n_csc_ex in
  S2N_RUN_TAC (s2n_csc_ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_is_quic_enabled",
    (fun k -> S2N_SUBROUTINE_SIM_TAC (s2n_csc_lth,s2n_csc_ex,
       S2N_CONNECTION_IS_QUIC_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
       [`conn:int64`; `qflags:byte`; `config:int64`; `fflags:byte`;
        `pc:num`; `read X30 s`] k);
    layout "s2n_in_unit_test",
    (fun k -> S2N_SUBROUTINE_SIM_TAC (s2n_csc_lth,s2n_csc_ex,
       S2N_IN_UNIT_TEST_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
       [`u:byte`; `pc:num`; `read X30 s`] k);
    layout "s2n_key_log_tls13_secret", s2n_csc_kl]);;

(* The state number of the current state, and the call of the callback at    *)
(* the current state with its result named and split on its sign             *)

let s2n_csc_state_number w =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "s2n_csc_state_number";;

let S2N_CSC_CB_TAC =
  W(fun (asl,w) ->
    let k = s2n_csc_state_number w + 1 in
    let sk' = mk_var("s"^string_of_int k,`:armstate`) in
    S2N_CSC_CB_PREP_TAC THEN s2n_csc_cb k THEN
    ABBREV_TAC
     (mk_eq(`cbres:int64`,mk_comb(`read X0:armstate->int64`,sk'))) THEN
    ASM_CASES_TAC `bit 31 (word_zx(cbres:int64):int32)`);;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the snapshot of the allocator to the final state, and  *)
(* the postcondition.                                                        *)
(* ------------------------------------------------------------------------- *)

let s2n_csc_fin =
  W(fun (asl,w) -> S2N_CSC_FINAL_STATE_TAC (rand w)) THEN
  W(fun (asl,w) ->
    let hh,_ = s2n_csc_snapshot asl in
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(EXISTS_TAC hh THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ASM_REWRITE_TAC[s2n_scb_called_gcc13_O2] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN ASM_REWRITE_TAC[]);;

let S2N_CSC_RESOLVE_PC_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    if exists (fun (_,th) -> is_eq(concl th) && lhand(concl th) = pct &&
                             is_cond(rand(concl th))) asl
    then S2N_PC_TAC[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
                    ARITH] THEN S2N_CSC_RUN_TAC
    else ALL_TAC);;

let s2n_csc_path =
  s2n_csc_init_tac THEN S2N_CSC_RUN_TAC THEN S2N_CSC_RESOLVE_PC_TAC THEN
  W(fun (asl,w) ->
    if exists (fun (_,th) -> is_eq(concl th) &&
         lhand(concl th) = mk_comb(`read PC:armstate->int64`,rand w) &&
         rand(concl th) = `scb:int64`) asl
    then S2N_CSC_CB_TAC THEN S2N_CSC_RUN_TAC else ALL_TAC) THEN
  s2n_csc_fin;;

(* ------------------------------------------------------------------------- *)
(* The proof: the cases of NULL pointers, of the callback and of the tests   *)
(* for QUIC and the unit tests, before the simulation.                       *)
(* ------------------------------------------------------------------------- *)

let s2n_csc_resolve t =
  W(fun (asl,w) ->
    let tth = TAC_PROOF((asl,t),ASM_REWRITE_TAC[]) in
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = t
      then STRIP_ASSUME_TAC(MP th tth) else NO_TAC)));;

let S2N_CALL_SECRET_CALLBACKS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_CALL_SECRET_CALLBACKS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let unit_cases =
    ASM_CASES_TAC `bit 0 (u:byte)` THEN ASM_REWRITE_TAC[] THEN s2n_csc_path in
  s2n_csc_setup_tac THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [s2n_csc_path; ALL_TAC] THEN
  s2n_csc_resolve `~(conn:int64 = word 0)` THEN
  ASM_CASES_TAC `secret:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [s2n_csc_path; ALL_TAC] THEN
  s2n_csc_resolve `~(secret:int64 = word 0)` THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `scb:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [s2n_csc_path;
      s2n_csc_resolve `~(scb:int64 = word 0)` THEN
      ASM_CASES_TAC `bit 2 (qflags:byte)` THEN ASM_REWRITE_TAC[] THENL
       [s2n_csc_path; unit_cases]];
    s2n_csc_resolve `~(conn:int64 = word 0) /\ ~(config:int64 = word 0)` THEN
    ASM_CASES_TAC `scb:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
     [s2n_csc_path;
      s2n_csc_resolve `~(scb:int64 = word 0)` THEN
      ASM_CASES_TAC `bit 2 (qflags:byte)` THEN ASM_REWRITE_TAC[] THENL
       [s2n_csc_path;
        ASM_CASES_TAC `bit 1 (fflags:byte)` THEN ASM_REWRITE_TAC[] THENL
         [s2n_csc_path; unit_cases]]]]);;

(* ------------------------------------------------------------------------- *)
(* The corrected contract of s2n_call_secret_callbacks_spec.ml from the      *)
(* theorem.                                                                  *)
(* ------------------------------------------------------------------------- *)

let S2N_CALL_SECRET_CALLBACKS_XCONTRACT_GCC13_O2 = prove
 (`!pc regions align (heap_repr:H->armstate->bool) live alloc free fm ff sk
    tga msf mmf tlsb ea el ev fr frl.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     allocator_model regions align heap_repr live alloc free /\
     malloc_contract fm ea el ev sk regions heap_repr live alloc /\
     free_contract ff ea el ev sk regions heap_repr live free /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memset_contract msf ea el ev /\ memmove_contract mmf ea el ev
     ==> s2n_call_secret_callbacks_xcontract_gcc13_O2 pc regions align
           heap_repr live alloc free fm ff sk tga msf mmf tlsb ea el ev
           fr frl`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[s2n_call_secret_callbacks_xcontract_gcc13_O2] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(SPEC_ALL
    S2N_CALL_SECRET_CALLBACKS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;
