(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_quic_write_handshake_message_spec.ml: the     *)
(* error report for a NULL connection, the call of                           *)
(* s2n_stuffer_resize_if_empty (with the size 8087) by SUB_TAC, the          *)
(* adaptation in s2n_collect_client_hello_proof.ml of the tactics of         *)
(* utils/alloc_call.ml, and the call of s2n_stuffer_copy by one of three     *)
(* corollaries of its theorem (the bytes do not fit, the source is NULL, or  *)
(* the copy is done), whose frames are not conditional. The paths (out with  *)
(* a buffer or not, the flags, the allocation failing or not, the cases of   *)
(* the copy) are split before the simulation. When out gets the new block p, *)
(* the copy writes inside it, which the snapshot frame tactic of the         *)
(* allocator covers (ASSIGNS_IN_BLOCK). The helpers are named S2N_QWHM_.     *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_quic_write_handshake_message_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_QUIC_WRITE_HANDSHAKE_MESSAGE_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_quic_write_handshake_message";
                         "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_collect_client_hello_proof.ml (copies of its helpers, from      *)
(* FRAME_SPLIT_CONV to SUB_TAC, and of its lemmas about the model).          *)
(* ------------------------------------------------------------------------- *)

let S2N_QWHM_FRAME_SPLIT_CONV =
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

let S2N_QWHM_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_QWHM_FRAME_SPLIT_CONV tm in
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

let S2N_QWHM_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_QWHM_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_QWHM_STACK_BOUND = prove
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

let S2N_QWHM_STACK_NORM_CONV =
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
(* the copy of the bytes of the stuffer into the blob after s2n_realloc      *)
(* writes a part of a live block. ASSIGNS_IN_BLOCK keeps the snapshot over a *)
(* write of a range contained in some live block of its state and disjoint   *)
(* from its blocks, and SNAPSHOT_FRAME_TAC, SNAPSHOT_UPDATE_TAC and          *)
(* FINAL_STATE_TAC are ALLOC_SNAPSHOT_FRAME_TAC, ALLOC_SNAPSHOT_UPDATE_TAC   *)
(* and ALLOC_FINAL_STATE_TAC with that case added; it needs the facts        *)
(* EX (contained (a,k)) (live h) and ALL (nonoverlapping (a,k)) blocks among *)
(* the assumptions, for the range (a,k) of the frame.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_QWHM_ASSIGNS_IN_BLOCK = prove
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

let S2N_QWHM_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_QWHM_ASSIGNS_IN_BLOCK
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

let S2N_QWHM_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_QWHM_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_QWHM_FINAL_STATE_TAC sv =
  S2N_QWHM_IDEMPOT_TAC THEN
  S2N_QWHM_SNAPSHOT_UPDATE_TAC sv THEN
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

let S2N_QWHM_SNAPSHOT_TAC sv =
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

let S2N_QWHM_SIDE_TAC =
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

let S2N_QWHM_SUB_TAC (execth,subth) =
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
    S2N_QWHM_IDEMPOT_TAC THEN
    S2N_QWHM_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_QWHM_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_QWHM_SIDE_TAC; ALL_TAC]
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
    TRY(S2N_QWHM_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;


(* A range contained in a block contained in the owned regions               *)

let S2N_QWHM_EX_CONTAINED = prove
 (`!(r:int64#num) l regions.
     EX (contained r) l /\ ALL (\b. EX (contained b) regions) l
     ==> EX (contained r) regions`,
  REWRITE_TAC[GSYM EX_MEM; GSYM ALL_MEM; FORALL_PAIR_THM; EXISTS_PAIR_THM]
  THEN MESON_TAC[CONTAINED_TRANS]);;

(* ------------------------------------------------------------------------- *)
(* Lemmas: addresses inside the connection are not NULL, and a range         *)
(* disjoint from 0 does not wrap around.                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_QWHM_NONZERO_OFFSET = prove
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

let S2N_QWHM_NOWRAP = prove
 (`!(p:int64) n. nonoverlapping (p,n) (word 0,1) ==> val p + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[nonoverlapping; nonoverlapping_modulo; DIMINDEX_64;
              VAL_WORD_0] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LE] THEN
  DISCH_TAC THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`2 EXP 64 - val(p:int64)`; `0`] THEN
  MP_TAC(ISPEC `p:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ARITH_TAC;
    SUBGOAL_THEN `val(p:int64) + (2 EXP 64 - val p) = 2 EXP 64` SUBST1_TAC
    THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CONG; ADD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_copy of all the unread bytes of a stuffer (len = fwc - frc),  *)
(* with its outcomes as separate corollaries whose frames are not            *)
(* conditional: the bytes do not fit (FULL), they fit but the source data    *)
(* pointer is NULL (NULL), or the copy is done (OK).                         *)
(* ------------------------------------------------------------------------- *)

let S2N_QWHM_ADD_SUB = WORD_RULE
 `!x y:int32. word_add x (word_sub y x) = y`;;

let S2N_QWHM_NOT_OUT = prove
 (`!frc fwc:int32.
     val frc <= val fwc ==> ~(val fwc < val frc + val(word_sub fwc frc))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[VAL_WORD_SUB_CASES] THEN ASM_ARITH_TAC);;

let S2N_QWHM_COPY_INST fdata =
  SPECL [`from:int64`; `to:int64`; `word_sub fwc frc:int32`; fdata;
         `frc:int32`; `fwc:int32`; `x:num`; `tdata:int64`; `tsize:int32`;
         `twc:int32`; `thwm:int32`; `tfl:byte`; `pc:num`;
         `returnaddress:int64`; `stackpointer:int64`; `tga:int64`;
         `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
        S2N_STUFFER_COPY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

(* A precondition without the ghost of the bytes to copy (for NULL)          *)

let S2N_QWHM_DROP_GHOST = prove
 (`!(P:armstate->bool) Q C (f:armstate->num).
     (!x. ensures arm (\s. P s /\ f s = x) Q C) ==> ensures arm P Q C`,
  REWRITE_TAC[ensures; BETA_THM] THEN MESON_TAC[]);;

(* The frame part of the corollaries: the conditional frame of               *)
(* s2n_stuffer_copy is subsumed by the larger of its two branches, or        *)
(* equal to the smaller one when the condition holds.                        *)

let S2N_QWHM_COPY_FRAME_TAC =
  REPEAT(MATCH_MP_TAC SUBSUMED_SEQ THEN REWRITE_TAC[SUBSUMED_REFL]) THEN
  ASM_REWRITE_TAC[SUBSUMED_REFL] THEN
  TRY(COND_CASES_TAC THEN REWRITE_TAC[SUBSUMED_REFL] THEN
      SUBSUMED_MAYCHANGE_TAC);;

let S2N_QWHM_COPY_TAC fdata =
  let inst = S2N_QWHM_COPY_INST fdata in
  let args = snd(strip_comb(rand(concl inst))) in
  let p = el 1 args and q = el 2 args and c = el 3 args in
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`frc:int32`; `fwc:int32`] S2N_QWHM_NOT_OUT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  TRY(SUBGOAL_THEN
   `~(val(tsize:int32) < val(twc:int32) + val(word_sub (fwc:int32) frc))`
   ASSUME_TAC THENL [ASM_REWRITE_TAC[NOT_LT] THEN NO_TAC; ALL_TAC]) THEN
  TRY(SUBGOAL_THEN
   `~(val(twc:int32) + val(word_sub (fwc:int32) frc) <= val(tsize:int32))`
   ASSUME_TAC THENL [ASM_REWRITE_TAC[NOT_LE] THEN NO_TAC; ALL_TAC]) THEN
  (if fdata = `word 0:int64` then
     MATCH_MP_TAC S2N_QWHM_DROP_GHOST THEN
     EXISTS_TAC `read (memory :> bytes(word_add (word 0) (word(val frc)),
                                       val(word_sub (fwc:int32) frc)))` THEN
     X_GEN_TAC `x:num`
   else ALL_TAC) THEN
  MATCH_MP_TAC ENSURES_FRAME_SUBSUMED THEN EXISTS_TAC c THEN CONJ_TAC THENL
   [S2N_QWHM_COPY_FRAME_TAC;
    MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
    EXISTS_TAC p THEN EXISTS_TAC q THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC[S2N_QWHM_ADD_SUB] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC inst THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[VAL_WORD_0; ADD_CLAUSES] THEN
      MP_TAC(ISPEC `fwc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
      ASM_ARITH_TAC]];;

let S2N_QWHM_COPY_FULL = prove
 (`!from to fdata frc fwc x tdata tsize twc thwm tfl pc returnaddress
    stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(from = word 0) /\ ~(to = word 0) /\
     val frc <= val fwc /\ val twc <= val tsize /\
     val tsize < val twc + val(word_sub fwc frc) /\ ~bit 1 tfl /\
     val fdata + val fwc <= 2 EXP 64 /\ val tdata + val tsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 144),144))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALLPAIRS nonoverlapping [from,40; to,40]
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size; ea,el] /\
     nonoverlapping (from,40) (to,40) /\
     ALL (nonoverlapping (word_add fdata (word(val frc)),
                          val(word_sub fwc frc)))
      [word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size;
       from,40; to,40]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_copy) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = from /\ read X1 s = to /\
               read W2 s = word_sub fwc frc /\
               read (memory :> bytes64 from) s = fdata /\
               read (memory :> bytes32(word_add from (word 24))) s = frc /\
               read (memory :> bytes32(word_add from (word 28))) s = fwc /\
               read (memory :> bytes(word_add fdata (word(val frc)),
                                     val(word_sub fwc frc))) s = x /\
               read (memory :> bytes64 to) s = tdata /\
               read (memory :> bytes32(word_add to (word 8))) s = tsize /\
               read (memory :> bytes32(word_add to (word 28))) s = twc /\
               read (memory :> bytes32(word_add to (word 32))) s = thwm /\
               read (memory :> bytes8(word_add to (word 36))) s = tfl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read X0 s = word 0xffffffff /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                    s = word S2N_ERR_STUFFER_IS_FULL /\
               read (memory :> bytes32(word_add from (word 24))) s = frc /\
               read (memory :> bytes32(word_add to (word 28))) s = twc)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),144)]
           ,,
           MAYCHANGE [memory :> bytes(word_add from (word 24),4);
                      memory :> bytes(word_add to (word 28),8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  S2N_QWHM_COPY_TAC `fdata:int64`);;

let S2N_QWHM_COPY_OK = prove
 (`!from to fdata frc fwc x tdata tsize twc thwm tfl pc returnaddress
    stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(from = word 0) /\ ~(to = word 0) /\ ~(tdata = word 0) /\
     ~(~(word_sub fwc frc = word 0) /\ fdata = word 0) /\
     val frc <= val fwc /\ val twc + val(word_sub fwc frc) <= val tsize /\
     val fdata + val fwc <= 2 EXP 64 /\ val tdata + val tsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 144),144))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALLPAIRS nonoverlapping [from,40; to,40]
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size; ea,el] /\
     nonoverlapping (from,40) (to,40) /\
     ALL (nonoverlapping (word_add fdata (word(val frc)),
                          val(word_sub fwc frc)))
      [word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size;
       from,40; to,40] /\
     ALL (nonoverlapping (word_add tdata (word(val twc)),
                          val(word_sub fwc frc)))
      [word pc,libs2n_size; word_sub stackpointer (word 144),144;
       ea,el; from,40; to,40]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_copy) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = from /\ read X1 s = to /\
               read W2 s = word_sub fwc frc /\
               read (memory :> bytes64 from) s = fdata /\
               read (memory :> bytes32(word_add from (word 24))) s = frc /\
               read (memory :> bytes32(word_add from (word 28))) s = fwc /\
               read (memory :> bytes(word_add fdata (word(val frc)),
                                     val(word_sub fwc frc))) s = x /\
               read (memory :> bytes64 to) s = tdata /\
               read (memory :> bytes32(word_add to (word 8))) s = tsize /\
               read (memory :> bytes32(word_add to (word 28))) s = twc /\
               read (memory :> bytes32(word_add to (word 32))) s = thwm /\
               read (memory :> bytes8(word_add to (word 36))) s = tfl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read (memory :> bytes32(word_add to (word 32))) s =
               (if val(word_add twc (word_sub fwc frc)) <= val thwm then thwm
                else word_add twc (word_sub fwc frc)) /\
               read X0 s = word 0 /\
               read (memory :> bytes32(word_add from (word 24))) s = fwc /\
               read (memory :> bytes32(word_add to (word 28))) s =
               word_add twc (word_sub fwc frc) /\
               read (memory :> bytes(word_add tdata (word(val twc)),
                                     val(word_sub fwc frc))) s = x)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),144)]
           ,,
           MAYCHANGE [memory :> bytes(word_add from (word 24),4);
                      memory :> bytes(word_add to (word 28),8);
                      memory :> bytes(word_add tdata (word(val twc)),
                                      val(word_sub fwc frc));
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  S2N_QWHM_COPY_TAC `fdata:int64`);;

let S2N_QWHM_COPY_NULL = prove
 (`!from to frc fwc tdata tsize twc thwm tfl pc returnaddress
    stackpointer tga mmf tlsb ea el ev.
     aligned 4096 (word pc:int64) /\ pc + libs2n_size <= 2 EXP 64 /\
     aligned 16 stackpointer /\
     tls_get_addr_contract tga ea el ev (s2n_tls_vars_gcc13_O2 pc tlsb) /\
     memmove_contract mmf ea el ev /\
     ~(from = word 0) /\ ~(to = word 0) /\ ~(tdata = word 0) /\
     ~(word_sub fwc frc = word 0) /\
     val frc <= val fwc /\ val twc + val(word_sub fwc frc) <= val tsize /\
     val tdata + val tsize <= 2 EXP 64 /\
     ALL (nonoverlapping (word_sub stackpointer (word 144),144))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1;
          tlsb,libs2n_tls_size; ea,el] /\
     ALL (nonoverlapping (tlsb,libs2n_tls_size))
         [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
          word(pc + got_memmove),8;
          word(pc + data_s_s2n_stack_traces_enabled),1; ea,el] /\
     ALLPAIRS nonoverlapping [from,40; to,40]
      [word pc,libs2n_size; word(pc + got_tls_get_addr),8;
       word(pc + got_memmove),8;
       word(pc + data_s_s2n_stack_traces_enabled),1;
       word_sub stackpointer (word 144),144; tlsb,libs2n_tls_size; ea,el] /\
     nonoverlapping (from,40) (to,40) /\
     ALL (nonoverlapping (word_add tdata (word(val twc)),
                          val(word_sub fwc frc)))
      [word pc,libs2n_size; word_sub stackpointer (word 144),144;
       ea,el; from,40; to,40]
     ==> ensures arm
          (\s. aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc /\
               read PC s = word(pc + s2n_stuffer_copy) /\
               read X30 s = returnaddress /\
               read SP s = stackpointer /\
               read X0 s = from /\ read X1 s = to /\
               read W2 s = word_sub fwc frc /\
               read (memory :> bytes64 from) s = word 0 /\
               read (memory :> bytes32(word_add from (word 24))) s = frc /\
               read (memory :> bytes32(word_add from (word 28))) s = fwc /\
               read (memory :> bytes64 to) s = tdata /\
               read (memory :> bytes32(word_add to (word 8))) s = tsize /\
               read (memory :> bytes32(word_add to (word 28))) s = twc /\
               read (memory :> bytes32(word_add to (word 32))) s = thwm /\
               read (memory :> bytes8(word_add to (word 36))) s = tfl /\
               read (memory :> bytes64(word(pc + got_tls_get_addr))) s = tga /\
               read (memory :> bytes64(word(pc + got_memmove))) s = mmf /\
               read (memory :> bytes8
                      (word(pc + data_s_s2n_stack_traces_enabled))) s =
               word 0 /\
               read (memory :> bytes(ea,el)) s = ev)
          (\s. read PC s = returnaddress /\
               read (memory :> bytes32(word_add to (word 32))) s =
               (if val(word_add twc (word_sub fwc frc)) <= val thwm then thwm
                else word_add twc (word_sub fwc frc)) /\
               read X0 s = word 0xffffffff /\
               read (memory :> bytes32(word_add tlsb (word tls_s2n_errno)))
                    s = word S2N_ERR_NULL /\
               read (memory :> bytes32(word_add from (word 24))) s = frc /\
               read (memory :> bytes32(word_add to (word 28))) s = twc)
          (MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,, MAYCHANGE [X18] ,,
           MAYCHANGE [memory :> bytes(word_sub stackpointer (word 144),144)]
           ,,
           MAYCHANGE [memory :> bytes(word_add from (word 24),4);
                      memory :> bytes(word_add to (word 28),8);
                      memory :> bytes(tlsb,libs2n_tls_size)])`,
  S2N_QWHM_COPY_TAC `word 0:int64`);;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_resize_if_empty with the size 8087.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_QWHM_RESIZE =
  let th = INST [`word 8087:int32`,`n:int32`]
    (SPEC_ALL S2N_STUFFER_RESIZE_IF_EMPTY_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  and nth = prove
   (`(word 8087:int32 = word 0 <=> F) /\ val(word 8087:int32) = 8087`,
    CONV_TAC(DEPTH_CONV WORD_RED_CONV)) in
  GENL [`stuffer:int64`; `data:int64`; `size:int32`; `allocated:int32`;
        `g:byte`; `fl:byte`; `h:H`; `cont:int64#num->num`; `p:int64`;
        `h1:H`; `pc:num`; `returnaddress:int64`; `stackpointer:int64`;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`;
        `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`;
        `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`]
   (REWRITE_RULE[nth] th);;

(* ------------------------------------------------------------------------- *)
(* The simulation of a path, with the calls on it keyed by their entry       *)
(* addresses ((od,os,oa) are the data pointer, the size and the allocated    *)
(* size of the blob of out at the start, cp the corollary of                 *)
(* s2n_stuffer_copy for the path and cpargs its arguments), and S2N_PC_TAC   *)
(* for the branches, up to the return.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_QWHM_WREG_TAC tm k =
  let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
  SUBGOAL_THEN (vsubst [s,`s:armstate`] tm) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC];;

let S2N_QWHM_COPY_ARGS tdata tsize =
  [`word_add conn (word 1872):int64`; `word_add conn (word 1752):int64`;
   `iodata:int64`; `irc:int32`; `iwc:int32`; `x:num`; tdata; tsize;
   `owc:int32`; `ohwm:int32`; `ofl:byte`; `pc:num`; `read X30 s`;
   `read SP s`; `tga:int64`; `mmf:int64`; `tlsb:int64`; `ea:int64`;
   `el:num`; `ev:num`];;

let S2N_QWHM_NULL_ARGS tdata tsize =
  [`word_add conn (word 1872):int64`; `word_add conn (word 1752):int64`;
   `irc:int32`; `iwc:int32`; tdata; tsize; `owc:int32`; `ohwm:int32`;
   `ofl:byte`; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
   `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`];;

let S2N_QWHM_DRIVE_TAC (od,os,oa) (cpth,cpargs) =
  let ex = S2N_QUIC_WRITE_HANDSHAKE_MESSAGE_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let rz = S2N_QWHM_SUB_TAC (ex, S2N_QWHM_RESIZE)
  and cp = S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex,
                                   cpth) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_resize_if_empty",
    (fun k -> S2N_QWHM_WREG_TAC `read W1 s = word 8087:int32` k THEN
              rz [`word_add conn (word 1752):int64`; od; os; oa; `og:byte`;
                  `ofl:byte`; `h:H`; `cont:int64#num->num`; `p:int64`;
                  `h1:H`; `pc:num`; `read X30 s`; `read SP s`;
                  `regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`;
                  `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`;
                  `mmf:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
                  `ev:num`] k);
    layout "s2n_stuffer_copy",
    (fun k -> S2N_QWHM_WREG_TAC `read W2 s = word_sub iwc irc:int32` k THEN
              cp cpargs k)]) in
  let rec loop k =
    if k = 0 then ALL_TAC else
    run THEN
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      let v = rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl))) in
      if v = `returnaddress:int64` then ALL_TAC
      else S2N_PC_TAC[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64;
                      ARITH; VAL_EQ_0; WORD_ZX_ZX_32_64] THEN
           loop (k - 1)) in
  loop 6;;

let S2N_QWHM_PREP_TAC =
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 224):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sk + 224 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_QWHM_STACK_BOUND THEN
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
  S2N_QWHM_SNAPSHOT_TAC `s0:armstate`;;

let S2N_QWHM_FINAL_TAC =
  W(fun (asl,w) -> S2N_QWHM_FINAL_STATE_TAC (rand w)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN
  REPEAT CONJ_TAC THEN TRY(CONV_TAC WORD_RULE);;

(* ------------------------------------------------------------------------- *)
(* The facts about the new block p (at s0, from the model) when out gets it: *)
(* it is outside everything that the owned regions do not overlap, it does   *)
(* not wrap around, and the bytes of the copy at the write cursor owc lie in *)
(* it, in the owned regions and outside the other live blocks.               *)
(* ------------------------------------------------------------------------- *)

let S2N_QWHM_BLOCK_TAC =
  let rg = `(word_add p (word(val(owc:int32))):int64,
             val(word_sub (iwc:int32) irc))`
  and pm = `(p:int64,8087)` in
  let cont_tm = `contained:int64#num->int64#num->bool`
  and nonov_tm = `nonoverlapping:int64#num->int64#num->bool` in
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                `s0:armstate`; `8087`; `p:int64`; `h1:H`]
               ALLOCATOR_MODEL_ALLOC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC `EX (contained (p:int64,8087)) regions` THEN
  SUBGOAL_THEN `val(p:int64) + 8087 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_QWHM_NOWRAP THEN
    MATCH_MP_TAC EX_CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `regions:(int64#num)list` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_icomb "contained" [rg; pm]) ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE `word_sub (word_add (a:int64) b) a = b`] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    MP_TAC(ISPEC `owc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `val(owc:int32) MOD 2 EXP 64 = val owc` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(owc:int32) < 2 EXP 32` THEN
      ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_icomb "EX"
     [mk_comb(cont_tm,rg); `(live:H->(int64#num)list) h1`]) ASSUME_TAC
  THENL [ASM_REWRITE_TAC[EX]; ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_icomb "EX"
     [mk_comb(cont_tm,rg); `regions:(int64#num)list`]) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_QWHM_EX_CONTAINED THEN
    EXISTS_TAC `[p:int64,8087]` THEN ASM_REWRITE_TAC[EX; ALL];
    ALL_TAC] THEN
  SUBGOAL_THEN (list_mk_icomb "ALL"
     [mk_comb(nonov_tm,rg); `(live:H->(int64#num)list) h`]) ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (nonoverlapping (p:int64,8087))
                     ((live:H->(int64#num)list) h)` THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC pm THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_QUIC_WRITE_HANDSHAKE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_QUIC_WRITE_HANDSHAKE_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let path ozs cpp extra =
    S2N_QWHM_PREP_TAC THEN extra THEN S2N_QWHM_DRIVE_TAC ozs cpp THEN
    S2N_QWHM_FINAL_TAC in
  let od0 = (`odata:int64`,`osize:int32`,`oalloc:int32`)
  and odz = (`word 0:int64`,`osize:int32`,`oalloc:int32`)
  and odzz = (`word 0:int64`,`word 0:int32`,`word 0:int32`) in
  let full td ts = (S2N_QWHM_COPY_FULL, S2N_QWHM_COPY_ARGS td ts)
  and nul td ts = (S2N_QWHM_COPY_NULL, S2N_QWHM_NULL_ARGS td ts)
  and ok td ts = (S2N_QWHM_COPY_OK, S2N_QWHM_COPY_ARGS td ts) in
  let nulltm = `~(word_sub (iwc:int32) irc = word 0) /\
                iodata:int64 = word 0`
  and fulltm = `val(osize:int32) < val(owc:int32) +
                val(word_sub (iwc:int32) irc)`
  and letm = `val(owc:int32) + val(word_sub (iwc:int32) irc) <=
              val(osize:int32)` in
  let copy2 ozs td ts extra =
    ASM_CASES_TAC nulltm THENL
     [REWRITE_TAC[EQT_INTRO(ASSUME nulltm)] THEN
      path ozs (nul td ts) extra;
      REWRITE_TAC[ASSUME(mk_neg nulltm)] THEN path ozs (ok td ts) extra] in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `odata:int64`; `osize:int32`; `oalloc:int32`; `og:byte`;
    `owc:int32`; `ohwm:int32`; `ofl:byte`; `iodata:int64`; `irc:int32`;
    `iwc:int32`; `x:num`; `h:H`; `cont:int64#num->num`; `p:int64`;
    `h1:H`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 224 THEN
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
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  ASSUME_TAC(CONV_RULE(RAND_CONV(DEPTH_CONV WORD_RED_CONV))
    (REFL `val(word 8087:int32)`)) THEN
  (* A NULL connection: the error report *)
  ASM_CASES_TAC `conn:int64 = word 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    path od0 (ok `odata:int64` `osize:int32`) ALL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(conn:int64 = word 0)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  REWRITE_TAC[ASSUME `~(conn:int64 = word 0)`] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MAP_EVERY (fun k ->
    SUBGOAL_THEN (mk_neg(mk_eq(mk_binop `word_add:int64->int64->int64`
       `conn:int64` (mk_comb(`word:num->int64`,mk_small_numeral k)),
       `word 0:int64`))) ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_QWHM_NONZERO_OFFSET THEN EXISTS_TAC `4280` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC])
   [1752; 1872] THEN
  ASM_CASES_TAC `odata:int64 = word 0` THENL
   [ALL_TAC;
    (* out has a buffer: s2n_stuffer_resize_if_empty does nothing *)
    REWRITE_TAC[ASSUME `~(odata:int64 = word 0)`] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_imp(concl th) && lhand(concl th) = `~(odata:int64 = word 0)`)) THEN
    REWRITE_TAC[ASSUME `~(odata:int64 = word 0)`] THEN
    DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
    ASM_CASES_TAC fulltm THENL
     [SUBGOAL_THEN `~bit 1 (ofl:byte)` ASSUME_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
          rand(concl th) = `~bit 1 (ofl:byte)`)) THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN (mk_neg letm) ASSUME_TAC THENL
       [ASM_REWRITE_TAC[NOT_LE]; ALL_TAC] THEN
      REWRITE_TAC[ASSUME fulltm] THEN
      path od0 (full `odata:int64` `osize:int32`) ALL_TAC;
      SUBGOAL_THEN letm ASSUME_TAC THENL
       [ASM_REWRITE_TAC[GSYM NOT_LT]; ALL_TAC] THEN
      REWRITE_TAC[ASSUME(mk_neg fulltm)] THEN
      copy2 od0 `odata:int64` `osize:int32` ALL_TAC]] THEN
  (* An empty out: the flags, and the allocation *)
  FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  ASM_CASES_TAC `bit 2 (ofl:byte)` THENL
   [REWRITE_TAC[ASSUME `bit 2 (ofl:byte)`] THEN
    path odz (ok `word 0:int64` `osize:int32`) ALL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~bit 2 (ofl:byte)`] THEN
  ASM_CASES_TAC `bit 1 (ofl:byte)` THENL
   [ALL_TAC;
    REWRITE_TAC[ASSUME `~bit 1 (ofl:byte)`] THEN
    path odz (ok `word 0:int64` `osize:int32`) ALL_TAC] THEN
  REWRITE_TAC[ASSUME `bit 1 (ofl:byte)`] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp(concl th) &&
    lhand(concl th) = `~bit 2 (ofl:byte) /\ bit 1 ofl`)) THEN
  REWRITE_TAC[ASSUME `~bit 2 (ofl:byte)`; ASSUME `bit 1 (ofl:byte)`] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
  ASM_CASES_TAC `p:int64 = word 0` THENL
   [REWRITE_TAC[ASSUME `p:int64 = word 0`] THEN
    path odzz (ok `word 0:int64` `word 0:int32`) ALL_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `~(p:int64 = word 0)`] THEN
  SUBGOAL_THEN `~(8087 < val(owc:int32) + val(word_sub (iwc:int32) irc))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[NOT_LT]; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `val(word 8087:int32) = 8087`;
              ASSUME `~(8087 < val(owc:int32) +
                               val(word_sub (iwc:int32) irc))`] THEN
  copy2 odzz `p:int64` `word 8087:int32` S2N_QWHM_BLOCK_TAC);;
