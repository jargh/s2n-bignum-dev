(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_derive_secret_ext_spec.ml. The paths of *)
(* the committed proof of s2n_tls13_derive_secret_proof.ml (the type stype   *)
(* at most the type est of the extract secret: s2n_tls13_extract_secret      *)
(* returns 0 and writes nothing) are kept: the cases of the type and the     *)
(* mode, with the 32-bit arguments given by facts about the ghosts of the    *)
(* registers, the extract secret already of the type (est = stype) or of a   *)
(* later one (est above stype, the method reports the state error), the      *)
(* calls of the method through the relocated slot of the table (in a window  *)
(* of the stack region) and of s2n_call_secret_callbacks through the heap by *)
(* the corrected contract of s2n_call_secret_callbacks_spec.ml. The new      *)
(* paths are those of est below stype, in which s2n_tls13_extract_secret     *)
(* does work: the Early Secret (est 0, stype 1; the pre-shared key absent,   *)
(* or present with another or the same hash as the cipher suite), the Master *)
(* Secret (est 2, stype 3; the pre-shared key absent or present) and the     *)
(* steps through the Handshake Secret (est below 2, stype 2 or 3), with the  *)
(* allocator, AWS-LC's region and the key shares changed by the extraction:  *)
(* the facts about the initial state that are conditional (SAVE, RECOVER, as *)
(* in s2n_tls13_extract_secret_proof.ml) are rebuilt at the call, the        *)
(* postcondition is split after the call, and AWS-LC's region is chained     *)
(* from the frame of the extraction through those of the digest calls of the *)
(* method. The generic helpers are copies of those of                        *)
(* s2n_derive_secret_without_context_proof.ml, s2n_derive_secret_proof.ml    *)
(* and s2n_extract_master_secret_proof.ml, and of the heap tactics of        *)
(* s2n_call_secret_callbacks_proof.ml, with the prefixes S2N_TDX_ and        *)
(* S2N_TDXH_.                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_derive_secret_ext_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TDX_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_tls13_derive_secret"; "plt_tls_get_addr"];;

(* The variables of the statement: the arguments of the call, the stack      *)
(* pointer and the rest.                                                     *)

let tdx_stmt = S2N_TLS13_DERIVE_SECRET_EXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT;;
let tdx_vs = fst(strip_forall tdx_stmt);;
let tdx_vs1 =
  let rec take l = match l with
      v::t -> if fst(dest_var v) = "returnaddress" then [v] else v::take t
    | [] -> failwith "tdx_vs1" in take tdx_vs;;
let tdx_vs2 =
  let rec drop l = match l with
      v::t -> if fst(dest_var v) = "returnaddress" then t else drop t
    | [] -> failwith "tdx_vs2" in drop tdx_vs;;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap and the snapshot of the allocator.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_TDXH_CONTAINED_TAC =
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
    | _ -> failwith "S2N_TDXH_CONTAINED_TAC");;

let S2N_TDXH_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_TDXH_CONTAINED_TAC) in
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

let S2N_TDXH_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_TDXH_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_TDXH_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_TDXH_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_TDXH_IS_STACK tm =
  can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm;;

let S2N_TDXH_FRAME_SPLIT_CONV =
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

let S2N_TDXH_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_TDXH_FRAME_SPLIT_CONV tm in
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

let S2N_TDXH_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_TDXH_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_TDXH_STACK_NORM_CONV =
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

let S2N_TDXH_SNAPSHOT_TAC sv =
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

let S2N_TDXH_HSIDE_TAC =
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

let S2N_TDXH_SUB_TAC (execth,subth) =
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
    S2N_TDXH_IDEMPOT_TAC THEN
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
        S2N_TDXH_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_TDXH_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_TDXH_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_TDXH_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* The value v of a component c in the state s, from an assumption read c s  *)
(* = v, and the snapshot through writes that the snapshot does not record.   *)
(* ------------------------------------------------------------------------- *)

let s2n_tdxh_value c s (asl,w) =
  let l = mk_comb(c,s) in
  try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l)
                         asl)))
  with Failure _ -> failwith("s2n_tdxh_value: "^string_of_term l);;

let S2N_TDXH_ASSIGNS_IN_BLOCK = prove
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

let S2N_TDXH_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_TDXH_ASSIGNS_IN_BLOCK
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

let S2N_TDXH_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_TDXH_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_TDXH_FINAL_STATE_TAC sv =
  S2N_TDXH_IDEMPOT_TAC THEN
  S2N_TDXH_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_TDXH_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* contained (a,m) (b,n) for addresses a and b that are sums and differences *)
(* of a common base, numerals and sk, and the leaves of a frame with it (as  *)
(* in s2n_hmac_new_proof.ml).                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TDX_CONTAINED_TAC =
  let skv = `sk:num` in
  let rec off t =
    match t with
      Comb(Comb(Const("word_add",_),x),y) ->
        let (b1,c1,e1) = off x and (b2,c2,e2) = off y in
        if b1 <> None && b2 <> None then failwith "off" else
        ((if b1 = None then b2 else b1), c1 + c2, e1 + e2)
    | Comb(Comb(Const("word_sub",_),x),y) ->
        let (b1,c1,e1) = off x and (b2,c2,e2) = off y in
        if b2 <> None then failwith "off" else (b1, c1 - c2, e1 - e2)
    | Comb(Const("word",_),n) ->
        if is_numeral n then (None, dest_small_numeral n, 0)
        else if n = skv then (None, 0, 1)
        else (match n with
                Comb(Comb(Const("+",_),x),y) when x = skv && is_numeral y ->
                  (None, dest_small_numeral y, 1)
              | _ -> failwith "off")
    | Var(_,_) -> (Some t, 0, 0)
    | _ -> failwith "off" in
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        let (ba,ca,ea) = off a and (bb,cb,eb) = off b in
        if ba <> bb then failwith "S2N_TDX_CONTAINED_TAC" else
        let c = ca - cb and e = ea - eb in
        if c < 0 || (e <> 0 && e <> 1) then
          failwith "S2N_TDX_CONTAINED_TAC" else
        let t = if e = 0 then mk_small_numeral c
                else mk_binop `(+):num->num->num` skv (mk_small_numeral c) in
        let eth = prove(mk_eq(list_mk_icomb "word_sub" [a;b],
                              mk_comb(`word:num->int64`,t)),
                        REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE) in
        MATCH_MP_TAC CONTAINED_VAL_SUB THEN REWRITE_TAC[eth] THEN
        MP_TAC(REWRITE_RULE[LE_REFL]
          (ISPECL [t; t] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
        (ARITH_TAC ORELSE
         (REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
            let c = concl th in
            (is_binary "<" c || is_binary "<=" c) &&
            type_of(lhand c) = `:num`))) THEN
          ARITH_TAC))
    | _ -> failwith "S2N_TDX_CONTAINED_TAC");;

let S2N_TDX_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN S2N_TDX_CONTAINED_TAC in
  let base_tac =
    MATCH_ACCEPT_TAC SUBSUMED_REFL ORELSE
    (SUBSUMED_ASSIGNS_TAC THEN NO_TAC) ORELSE
    (mem_tac THEN NO_TAC) in
  let rec tac g =
   ((MATCH_MP_TAC SUBSUMED_SEQ_LEFT THEN CONJ_TAC THENL
      [tac; ALLOC_SUBSUMED_ID_TAC]) ORELSE
    (MATCH_MP_TAC SUBSUMED_SEQ_RIGHT THEN CONJ_TAC THENL
      [ALLOC_SUBSUMED_ID_TAC; tac]) ORELSE
    base_tac) g in
  tac;;

(* The frame at the end of a path: R s0 s with R the frame of the steps (an  *)
(* assumption) and R subsumed by the frame of the statement                  *)

let S2N_TDX_SUBSUMED_TAC =
  W(fun (asl,w) ->
    let d = rand w in
    let cth = ALLOC_FRAME_CANON_CONV d in
    let d' = rhs(concl cth) in
    let idem = prove(mk_eq(mk_binop seq_armstate d' d',d'),
                     MAYCHANGE_IDEMPOT_TAC) in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem; CONJ_TAC THEN tac]) g
      | _ -> S2N_TDX_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_TDX_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_TDX_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_TDX_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_TDX_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_TDX_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_TDX_SUBSTACK_TAC k k' =
  let mk_region j =
    mk_pair(`word_sub stackpointer (word sk):int64`,
            mk_binop `(+):num->num->num` `sk:num`
                     (mk_small_numeral j)) in
  let big = mk_region k and small = mk_region k' in
  let le =
    ARITH_RULE(mk_binop `(<=):num->num->bool` (rand small) (rand big)) in
  ASSUM_LIST(fun ths ->
    let left th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),_) when a = big ->
          MATCH_MP S2N_TDX_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_TDX_FLIP (MATCH_MP S2N_TDX_SUBREGION
                         (CONJ (S2N_TDX_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_TDX_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_TDX_STACK_BOUND = prove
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

let S2N_TDX_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_TDX_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_TDX_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_TDX_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* A callee whose stack region of sk + l bytes ends j + l bytes above the    *)
(* bottom of the region of the statement: its theorem for the stack pointer  *)
(* word_add stackpointer (word(j + l)) with the window                       *)
(* (word_sub (word_add stackpointer (word j)) (word sk),sk + l) (REBASE2),   *)
(* and the facts about the window (GWINDOW_TAC) and about the frame of the   *)
(* caller above it (ABOVE2_TAC), as in s2n_custom_hkdf_extract_proof.ml.     *)
(* ------------------------------------------------------------------------- *)

let S2N_TDX_NORM = prove
 (`!x:int64 a b y. word_sub (word_add x (word(a + b))) (word(y + b)) =
                   word_sub (word_add x (word a)) (word y)`,
  REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE);;

let S2N_TDX_REBASE2 j l th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,
                            mk_binop `(+):num->num->num`
                              (mk_small_numeral j) (mk_small_numeral l))) in
  GENL vs (CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[S2N_TDX_NORM] (INST [sp',spv] (SPEC_ALL th))));;

let S2N_TDX_GWINDOW = prove
 (`!(sp:int64) sk j l k b n.
     j + l <= k /\ nonoverlapping (word_sub sp (word sk),sk + k) (b,n)
     ==> nonoverlapping (word_sub (word_add sp (word j)) (word sk),sk + l)
                        (b,n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word sk):int64,sk + k)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_RULE
     `word_sub (word_sub (word_add sp (word j)) (word sk))
               (word_sub sp (word sk)):int64 = word j`] THEN
    MP_TAC(REWRITE_RULE[LE_REFL]
     (ISPECL [`j:num`; `j:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
    ASM_ARITH_TAC;
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_TDX_GWINDOW_TAC j l k =
  let th = REWRITE_RULE[ARITH_RULE(mk_binop `(<=):num->num->bool`
             (mk_binop `(+):num->num->num` (mk_small_numeral j)
                (mk_small_numeral l)) (mk_small_numeral k))]
    (SPECL [`stackpointer:int64`; `sk:num`; mk_small_numeral j;
            mk_small_numeral l; mk_small_numeral k]
       S2N_TDX_GWINDOW) in
  ASSUM_LIST(fun ths ->
    let one t = try MATCH_MP th t with Failure _ ->
                S2N_TDX_FLIP (MATCH_MP th (S2N_TDX_FLIP t)) in
    MAP_EVERY (fun t -> try ASSUME_TAC(one t) with Failure _ -> ALL_TAC)
              ths);;

let S2N_TDX_ABOVE2_TAC j l k =
  let jt = mk_small_numeral j and lt = mk_small_numeral l in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,
                            `stackpointer:int64`),
                    mk_comb(`word:num->int64`,jt)) in
  MP_TAC(SPECL [sp'; `sk:num`; lt; mk_small_numeral(k - j)]
          S2N_TDX_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC (mk_binop `(<=):num->num->bool`
        (mk_binop `(+):num->num->num` `sk:num` (mk_small_numeral k))
        `2 EXP 64`) THEN ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV];
    REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
    CONV_TAC(LAND_CONV(DEPTH_CONV NUM_ADD_CONV THENC
                       DEPTH_CONV NUM_SUB_CONV)) THEN
    DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* A callee theorem specialized to numerals for some of its variables, with  *)
(* val of numerals, the tables of digest lengths and the comparisons of      *)
(* numerals evaluated (leaving 2 EXP 64 alone); addresses in the writable    *)
(* data of the library are not NULL; the fact read wr s = v for a 32-bit     *)
(* register, and the substitution of a 32-bit argument.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_TDX_SPEC_RULE ilist th =
  let vs = fst(strip_forall(concl th)) in
  let pick (v,t) = (t, find (fun x -> fst(dest_var x) = v) vs) in
  let theta = map pick ilist in
  let vs' = filter (fun x -> not(mem x (map snd theta))) vs in
  let th1 = INST theta (SPEC_ALL th) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) th1 in
  let th3 = REWRITE_RULE[s2n_hmac_digest_sizes_gcc13_O2;
                         s2n_hash_digest_sizes_gcc13_O2] th2 in
  let th4 = CONV_RULE(ONCE_DEPTH_CONV EL_CONV THENC
                      DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_LT_CONV ORELSEC
                                 NUM_LE_CONV ORELSEC NUM_EQ_CONV) THENC
                      DEPTH_CONV WORD_RED_CONV) th3 in
  GENL vs' (REWRITE_RULE[WORD_ADD_0] th4);;

let S2N_TDX_SPEC0_RULE ilist th =
  let vs = fst(strip_forall(concl th)) in
  let pick (v,t) = (t, find (fun x -> fst(dest_var x) = v) vs) in
  let theta = map pick ilist in
  let vs' = filter (fun x -> not(mem x (map snd theta))) vs in
  let th1 = INST theta (SPEC_ALL th) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
                      ONCE_DEPTH_CONV NUM_ADD_CONV) th1 in
  GENL vs' (REWRITE_RULE[WORD_ADD_0] th2);;

let S2N_TDX_PCNONZERO = prove
 (`!pc k n i. nonoverlapping (word(pc + k):int64,n) (word 0,1) /\ i < n
              ==> ~(word(pc + k + i):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`word(pc + k):int64`; `n:num`; `i:num`]
                S2N_TDX_NONZERO) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC]);;

let S2N_TDX_PCNONZERO_TAC off =
  let i = off - layout "libs2n_data" in
  MP_TAC(SPECL [`pc:num`; `libs2n_data:num`; `libs2n_data_size:num`;
                mk_small_numeral i] S2N_TDX_PCNONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV))];;

let S2N_TDX_SPNONZERO_TAC n ks =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral n;
                  mk_small_numeral k] S2N_TDX_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) ks;;

let S2N_TDX_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_TDX_WARG_TAC r w x =
  SUBGOAL_THEN (mk_eq(w,mk_comb(`word_zx:int64->int32`,x)))
   SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = r)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the frame, the stack pointer, the contents of AWS-LC's *)
(* region (KA) and the result.                                               *)
(* ------------------------------------------------------------------------- *)

let S2N_TDX_KA_TAC =
  (REWRITE_TAC[UNWIND_THM1] THEN ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL] THEN
   NO_TAC) ORELSE
  W(fun (asl,w) ->
    if not(is_exists w) then NO_TAC else
    let x,body = dest_exists w in
    let c1 = fst(dest_conj body) in
    let s = rand(lhand c1) in
    let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,s) in
    let v = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                               lhand(concl th) = ka) asl))) in
    EXISTS_TAC v THEN ASM_REWRITE_TAC[EVP_MD_CTX_FRAME_REFL]);;

let S2N_TDX_END_TAC =
  ENSURES_FINAL_STATE_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM WORD_ADD] THEN REPEAT CONJ_TAC THEN
  FIRST [S2N_TDX_FRAME_TAC;
         CONV_TAC WORD_RULE;
         S2N_TDX_KA_TAC;
         ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                          READ_ZEROTOP_32; GSYM VAL_EQ_0] THEN NO_TAC;
         ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC];;

(* ------------------------------------------------------------------------- *)
(* The facts word_zx x = v for a 32-bit register given by a fact read Wn s0  *)
(* = v with a numeral v; the folded form of the comparison with 3.           *)
(* ------------------------------------------------------------------------- *)

let S2N_TDX_WFACT_TAC r x =
  FIRST_ASSUM(fun th ->
    if is_eq(concl th) && lhand(concl th) = r then
      let v = rand(concl th) in
      SUBGOAL_THEN (mk_eq(mk_comb(`word_zx:int64->int32`,x),v)) ASSUME_TAC
      THENL
       [MP_TAC th THEN
        REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
        ASM_REWRITE_TAC[];
        ALL_TAC]
    else NO_TAC);;

let S2N_TDX_HI3 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 3:int32`] S2N_WORD_HI_LEMMA));;

(* ------------------------------------------------------------------------- *)
(* The frames of AWS-LC's region composed (CHAIN), and the removal of the    *)
(* facts about a callee's stack window after its call (DROP).                *)
(* ------------------------------------------------------------------------- *)

let S2N_TDX_DROP_TAC t =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_comb(concl th) &&
    (match strip_comb(concl th) with
       (Const("nonoverlapping",_),_) -> free_in t (concl th)
     | _ -> false))));;

let rec S2N_TDX_CHAIN_TAC (asl,w) =
  match strip_comb w with
    (Const("evp_md_ctx_frame",_),[_;_;a;p;b]) ->
      if a = b then MATCH_ACCEPT_TAC EVP_MD_CTX_FRAME_REFL (asl,w) else
      let th = snd(find (fun (_,th) ->
        match strip_comb(concl th) with
          (Const("evp_md_ctx_frame",_),[_;_;a';p';_]) -> a' = a && p' = p
        | _ -> false) asl) in
      let x = rand(concl th) in
      if x = b then ACCEPT_TAC th (asl,w) else
      (MATCH_MP_TAC EVP_MD_CTX_FRAME_TRANS THEN EXISTS_TAC x THEN
       CONJ_TAC THENL [ACCEPT_TAC th; S2N_TDX_CHAIN_TAC]) (asl,w)
  | _ -> failwith "S2N_TDX_CHAIN_TAC";;

let S2N_TDX_KA2_TAC =
  W(fun (asl,w) ->
    if not(is_exists w) then NO_TAC else
    (REWRITE_TAC[UNWIND_THM1] THEN S2N_TDX_CHAIN_TAC) ORELSE
    W(fun (asl,w) ->
     let x,body = dest_exists w in
     let c1 = fst(dest_conj body) in
     let s = rand(lhand c1) in
     let ka = mk_comb(`read (memory :> bytes(ka:int64,kl))`,s) in
     let v = rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                lhand(concl th) = ka) asl))) in
     EXISTS_TAC v THEN ASM_REWRITE_TAC[] THEN S2N_TDX_CHAIN_TAC));;

let S2N_TDX_END2_TAC =
  W(fun (asl,w) -> S2N_TDXH_FINAL_STATE_TAC (rand w)) THEN
  W(fun (asl,w) ->
    let hh = match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
        Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),h),_),_),_)
          -> h
      | _ -> failwith "S2N_TDX_END2_TAC" in
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM WORD_ADD] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           EXISTS_TAC hh THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           CONV_TAC WORD_RULE;
           S2N_TDX_KA2_TAC;
           ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                           READ_ZEROTOP_32; GSYM VAL_EQ_0] THEN NO_TAC;
           ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                           READ_ZEROTOP_32] THEN
           CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The entry addresses of functions of the image (offsets k with 0 < k <     *)
(* libs2n_size) are not NULL (CODENZ), for the tests of the methods read     *)
(* from the table.                                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_TDX_CODENONZERO = prove
 (`!pc k. pc + libs2n_size <= 2 EXP 64 /\ ~(k = 0) /\ k < libs2n_size
          ==> ~(word(pc + k):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISCH_THEN(MP_TAC o AP_TERM `val:int64->num`) THEN
  REWRITE_TAC[VAL_WORD; VAL_WORD_0; DIMINDEX_64] THEN
  SUBGOAL_THEN `pc + k < 2 EXP 64` (fun th -> SIMP_TAC[MOD_LT; th]) THEN
  ASM_ARITH_TAC);;

let S2N_TDX_CODENZ_TAC names =
  MAP_EVERY (fun n ->
    MP_TAC(SPECL [`pc:num`; mk_small_numeral(layout n)]
                 S2N_TDX_CODENONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) names;;

(* ------------------------------------------------------------------------- *)
(* The resolution of a callee's conditional postcondition: the fact (about   *)
(* the last state) that is a conditional, with the numerals evaluated and    *)
(* the assumptions, or a disjunction of outcomes split (COND).               *)
(* ------------------------------------------------------------------------- *)

let S2N_TDX_COND_TAC =
  (FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
   CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
   CONV_TAC(DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC
                       NUM_LE_CONV)) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC) ORELSE
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (fun th ->
    is_disj(concl th) && can (find_term ((=) `X0`)) (concl th))) ORELSE
  ALL_TAC;;

(* ------------------------------------------------------------------------- *)
(* The callees: s2n_tls13_extract_secret at the stack pointer of the frame   *)
(* (its region the stack region of the statement less 48 bytes), the        *)
(* methods in windows of the stack region, and s2n_call_secret_callbacks by  *)
(* its contract.                                                             *)
(* ------------------------------------------------------------------------- *)

let S2N_TDX_SPECK_RULE ilist th =
  let vs = fst(strip_forall(concl th)) in
  let pick (v,t) = (t, find (fun x -> fst(dest_var x) = v) vs) in
  let theta = map pick ilist in
  let vs' = filter (fun x -> not(mem x (map snd theta))) vs in
  let th1 = INST theta (SPEC_ALL th) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
                      DEPTH_CONV(NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC
                                 NUM_EQ_CONV)) th1 in
  GENL vs' (REWRITE_RULE[] th2);;

(* The state predicates of the callees' preconditions (the hashes of the    *)
(* empty string and the labels) expanded, as in the goal (EXPAND)          *)

let S2N_TDX_EXPAND th =
  CONV_RULE(ONCE_DEPTH_CONV LENGTH_CONV THENC ONCE_DEPTH_CONV NUM_ADD_CONV)
   (REWRITE_RULE[s2n_tls13_empty_digests_gcc13_O2; s2n_tls13_label_gcc13_O2;
                 WORD_ADD_0]
     th);;

let S2N_TDX_DCETS_TH =
  S2N_TDX_REBASE2 192 1728 (S2N_TDX_EXPAND
   S2N_DERIVE_CLIENT_EARLY_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_TDX_DCATS_TH =
  S2N_TDX_REBASE2 192 1728 (S2N_TDX_EXPAND
   S2N_DERIVE_CLIENT_APPLICATION_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_TDX_DSATS_TH =
  S2N_TDX_REBASE2 192 1728 (S2N_TDX_EXPAND
   S2N_DERIVE_SERVER_APPLICATION_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_TDX_DCHTS_TH =
  S2N_TDX_REBASE2 144 1776 (S2N_TDX_EXPAND
   S2N_DERIVE_CLIENT_HANDSHAKE_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_TDX_DSHTS_TH =
  S2N_TDX_REBASE2 144 1776 (S2N_TDX_EXPAND
   S2N_DERIVE_SERVER_HANDSHAKE_TRAFFIC_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let S2N_TDX_AWS =
  [`tga:int64`; `nwf:int64`; `fcf:int64`; `dif:int64`; `mdf:int64`;
   `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`; `cpf:int64`;
   `mmf:int64`; `msf:int64`; `sk:num`; `ka:int64`; `kl:num`;
   `mdr:num->int64->num->byte list->bool`; `ko:num->K`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`];;

let S2N_TDX_MARGS =
  [`conn:int64`; `out:int64`; `sec:int64`; `cs:int64`; `alg:int32`;
   `est:int32`; `hs:int64`; `sb:byte list`; `ms:(byte list)list`;
   `odata:int64`; `osize:int32`; `olen:num`; `sm:int32`; `htype:int32`;
   `mn:int32`; `hs12:num`; `fips:byte`];;

let S2N_TDX_MTAIL mv =
  [`mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
   mv; `pc:num`; `read X30 s`];;

(* ------------------------------------------------------------------------- *)
(* The stack region of s2n_call_secret_callbacks (sk + 608 bytes below the   *)
(* stack pointer of the frame, stackpointer + 1920) inside the stack region  *)
(* of the statement: the facts about the latter carried to it, added before  *)
(* the call and removed after it.                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_TDX_ALL_SUB = prove
 (`!(a:int64) m b n l.
     contained (a,m) (b,n) /\ ALL (nonoverlapping (b,n)) l
     ==> ALL (nonoverlapping (a,m)) l`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`c:int64`; `k:num`] THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(b:int64,n:num)` THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[]]);;

let S2N_TDX_CSCWIN_CONTAINED = prove
 (`!(sp:int64) sk.
     contained (word_sub (word_add sp (word 1312)) (word sk),sk + 608)
               (word_sub sp (word sk),sk + 1968)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_sub (word_add sp (word 1312)) (word sk))
             (word_sub sp (word sk)):int64 = word 1312`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let s2n_tdx_cscwin = `(word_sub (word_add stackpointer (word 1312))
                                (word sk):int64,sk + 608)`;;

let S2N_TDX_CSCWIN_TAC =
  let c = SPECL [`stackpointer:int64`; `sk:num`] S2N_TDX_CSCWIN_CONTAINED in
  let big = `(word_sub stackpointer (word sk):int64,sk + 1968)` in
  ASSUM_LIST(fun ths ->
    let one th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b) when a = big ->
          MATCH_MP CONTAINED_NONOVERLAPPING
           (CONJ c (S2N_TDX_FLIP th))
      | Comb(Comb(Const("nonoverlapping",_),a),b) when b = big ->
          S2N_TDX_FLIP (MATCH_MP CONTAINED_NONOVERLAPPING (CONJ c th))
      | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_)
          when r = big -> MATCH_MP S2N_TDX_ALL_SUB (CONJ c th)
      | _ -> failwith "one" in
    MAP_EVERY ASSUME_TAC (mapfilter one ths));;

let S2N_TDX_CSCWIN_UNTAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("nonoverlapping",_),r),r') ->
        r = s2n_tdx_cscwin || r' = s2n_tdx_cscwin
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_) ->
        r = s2n_tdx_cscwin
    | _ -> false)));;

(* ------------------------------------------------------------------------- *)
(* s2n_call_secret_callbacks(conn, out, t) through the heap, by the          *)
(* corrected contract: its variables are the connection's and               *)
(* configuration's fields of the statement, the type t in w2, the blob out   *)
(* with its size and bytes from the state, the snapshot's heap, and the      *)
(* allocation of the line named (pk,h1k); the callbacks' contracts for this  *)
(* secret from those for any; the result named (cbres) and split on.         *)
(* ------------------------------------------------------------------------- *)

let s2n_tdx_snapshot asl =
  let sth = snd(find (is_alloc_snapshot o concl o snd) asl) in
  match concl sth with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),cc),_) ->
      hh,cc
  | _ -> failwith "s2n_tdx_snapshot";;

let S2N_TDX_XC_TAC k =
  let ex = S2N_TDX_EXEC in
  let sv = mk_var("s"^string_of_int(k - 1),`:armstate`) in
  let hl = `hl:num` in
  SUBGOAL_THEN `val(word hl:int32) = hl /\ hl < 80` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MOD_LT; ALL_TAC] THEN
    UNDISCH_TAC `hl <= 48` THEN ARITH_TAC;
    ALL_TAC] THEN
  W(fun (asl,w as g) ->
    let hh,cc = s2n_tdx_snapshot asl in
    let t = try s2n_tdxh_value `read W2` sv g
            with Failure _ -> mk_comb(`read W2:armstate->int32`,sv) in
    let sbv = s2n_tdxh_value
      (subst [hl,`n:num`] `read (memory :> bytelist(odata:int64,n))`) sv g in
    let line = list_mk_icomb "s2n_key_log_line_gcc13_O2"
                 [mk_comb(`val:int32->num`,t); `cr:byte list`; sbv] in
    let n = mk_comb(`LENGTH:byte list->num`,line) in
    let at = list_mk_comb(`alloc:H->num->int64#H`,[hh; n]) in
    let pk = `pk:int64` and h1k = `h1k:H` in
    let ex_th = prove(list_mk_exists([pk;h1k],mk_eq(at,mk_pair(pk,h1k))),
                      MAP_EVERY EXISTS_TAC [mk_comb(`FST:int64#H->int64`,at);
                                            mk_comb(`SND:int64#H->H`,at)] THEN
                      REWRITE_TAC[PAIR]) in
    let inst_cb th =
      match concl th with
        Comb(Comb(Const("==>",_),a),b) when is_forall b ->
          let vs,bod = strip_forall b in
          (match strip_comb bod with
             Const("s2n_secret_cb_contract_gcc13_O2",_),_ ->
               [DISCH a (SPECL [t; sbv] (UNDISCH th))]
           | Const("s2n_key_log_cb_contract_gcc13_O2",_),_ ->
               [DISCH a (SPEC line (UNDISCH th))]
           | _ -> [])
      | _ -> [] in
    X_CHOOSE_THEN pk (X_CHOOSE_TAC h1k) ex_th THEN
    MAP_EVERY ASSUME_TAC (itlist (fun (_,th) l -> inst_cb th @ l) asl [])) THEN
  S2N_TDX_CSCWIN_TAC THEN
  W(fun (asl,w as g) ->
    let hh,cc = s2n_tdx_snapshot asl in
    let t = try s2n_tdxh_value `read W2` sv g
            with Failure _ -> mk_comb(`read W2:armstate->int32`,sv) in
    let sbv = s2n_tdxh_value
      (subst [hl,`n:num`] `read (memory :> bytelist(odata:int64,n))`) sv g in
    let osz = s2n_tdxh_value
      `read (memory :> bytes32(word_add (out:int64) (word 8)))` sv g in
    let xth = snd(find (fun (_,th) -> match strip_comb(concl th) with
        Const("s2n_call_secret_callbacks_xcontract_gcc13_O2",_),_ -> true
      | _ -> false) asl) in
    let xth' = REWRITE_RULE[s2n_call_secret_callbacks_xcontract_gcc13_O2]
                 xth in
    let ith = SPECL
      [`conn:int64`; `out:int64`; t; `scb:int64`; `sctx:int64`;
       `qflags:byte`; `config:int64`; `fflags:byte`; `u:byte`; `kcb:int64`;
       `kctx:int64`; `cr:byte list`; `odata:int64`; osz; sbv; hh; cc;
       `pk:int64`; `h1k:H`; mk_comb(`read X30:armstate->int64`,sv);
       mk_comb(`read SP:armstate->int64`,sv)] xth' in
    S2N_TDXH_SUB_TAC (ex,ith) [] k) THEN
  S2N_TDX_CSCWIN_UNTAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `val(word hl:int32) = hl`)) THEN
  W(fun (asl,w) ->
    ABBREV_TAC (mk_eq(`cbres:int64`,
                      mk_comb(`read X0:armstate->int64`,rand w)))) THEN
  ASM_CASES_TAC `val(word_zx(cbres:int64):int32) = 0`;;

(* The current contents of AWS-LC's region (the variable of the last        *)
(* callee's postcondition), as the ghost of the next callee that changes it *)

let S2N_TDX_KAV asl =
  rand(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
    (match lhand(concl th) with
       Comb(Comb(Const("read",_),c),_) -> c = `memory :> bytes(ka:int64,kl)`
     | _ -> false)) asl)));;

let S2N_TDX_METHOD_TAC th j l spv args k =
  S2N_TDX_GWINDOW_TAC j l 1968 THEN S2N_TDX_ABOVE2_TAC j l 1968 THEN
  W(fun (asl,_) -> let mv = S2N_TDX_KAV asl in
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
                            S2N_TDX_EXEC,th)
     (args mv @ [spv] @ S2N_TDX_AWS) k) THEN
  S2N_TDX_DROP_TAC
    (subst [mk_small_numeral j,`j:num`]
       `word_sub (word_add (stackpointer:int64) (word j)) (word sk)`) THEN
  S2N_TDX_COND_TAC;;

(* The type k of the path, from the fact word_zx x1 = word k *)

let S2N_TDX_TYPE_OF asl =
  let th = snd(find (fun (_,th) -> is_eq(concl th) &&
                       lhand(concl th) = `word_zx(x1:int64):int32`) asl) in
  dest_small_numeral(rand(rand(concl th)));;


(* Facts about the initial state that are conditional (an implication whose  *)
(* conclusion reads the state): the simulation drops them at the first step, *)
(* so they are kept aside (SAVE) and rebuilt for a later state from the      *)
(* frame of the steps since the initial state (RECOVER), each read by a      *)
(* frame invariant proved component by component (READ_FRAME_TAC), with the  *)
(* separation facts that the conditions give (as in the proof of             *)
(* s2n_tls13_extract_secret).                                                *)

let TDX_READ_FRAME_TAC =
  let leaf_tac (asl,w as g) =
    match rator(rator(rand(lhand(snd(strip_forall w))))) with
      Const("=",_) -> MATCH_ACCEPT_TAC FRAME_INVARIANT_ID g
    | Comb(Const("ASSIGNS",_),d) ->
        (CONV_TAC(TOP_DEPTH_CONV BETA_CONV) THEN
         REWRITE_TAC[ASSIGNS_THM] THEN REPEAT GEN_TAC THEN
         DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
           (CHOOSE_THEN (SUBST1_TAC o SYM))) THEN
         MATCH_MP_TAC READ_WRITE_ORTHOGONAL_COMPONENTS THEN
         ORTHOGONAL_COMPONENTS_TAC) g
    | _ -> failwith "TDX_READ_FRAME_TAC: unexpected frame" in
  let rec tac (asl,w as g) =
    match rator(rator(rand(lhand(snd(strip_forall w))))) with
      Comb(Comb(Const(",,",_),_),_) ->
        (MATCH_MP_TAC FRAME_INVARIANT_SEQ THEN CONJ_TAC THEN tac) g
    | _ -> leaf_tac g in
  CONV_TAC(funpow 2 BINDER_CONV (LAND_CONV(RAND_CONV
    (RATOR_CONV(RATOR_CONV ALLOC_FRAME_CANON_CONV))))) THEN
  tac;;

let tdx_cond0 = ref ([]:thm list);;

let TDX_SAVE_TAC =
  W(fun (asl,w) ->
    let s0 = `s0:armstate` in
    tdx_cond0 := mapfilter (fun (_,th) ->
      if is_imp(concl th) && vfree_in s0 (concl th) then th else fail()) asl;
    ALL_TAC);;

let tdx_is_read_of s tm =
  is_eq tm &&
  (match lhand tm with
     Comb(Comb(Const("read",_),_),s') -> s' = s
   | _ -> false);;

let rec TDX_KEEP_RULE asl tr_th th =
  let s0 = rand(rator(concl tr_th)) and sn = rand(concl tr_th) in
  let tm = concl th in
  if is_imp tm then
    let c = lhand tm in
    let cth = ASSUME c in
    let res = mapfilter (fun th' ->
      if is_imp(concl th') && lhand(concl th') = c then MP th' cth
      else fail()) (map snd asl) in
    let rths = flat(map CONJUNCTS res) in
    let blks = mapfilter (fun th' ->
      match concl th' with
        Comb(Comb(Const("MEM",_),b),Comb(Var("live",_),_)) ->
          let eth = snd(find (fun (_,t) -> match concl t with
              Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("EX",_),_),_))),
                   l) -> l = rand(concl th')
            | _ -> false) asl) in
          BETA_RULE(MP (SPEC b (REWRITE_RULE[GSYM ALL_MEM] eth)) th')
      | _ -> fail()) rths in
    let bnons = flat(map (fun eth ->
      let regions = rand(concl eth) in
      mapfilter (fun t ->
        match concl t with
          Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),l)
            when l = regions ->
            REWRITE_RULE[NONOVERLAPPING_CLAUSES]
              (MATCH_MP EX_CONTAINED_NONOVERLAPPING (CONJ eth t))
        | _ -> fail()) (map snd asl)) blks) in
    let asl' = map (fun t -> ("",t)) (rths @ blks @ bnons) @ asl in
    DISCH c (TDX_KEEP_RULE asl' tr_th (MP th cth))
  else if is_conj tm then
    CONJ (TDX_KEEP_RULE asl tr_th (CONJUNCT1 th))
         (TDX_KEEP_RULE asl tr_th (CONJUNCT2 th))
  else if tdx_is_read_of s0 tm &&
          (match lhand tm with
             Comb(Comb(Const("read",_),Comb(Comb(Const(":>",_),_),
                  Comb(Const("bytelist",_),_))),_) -> true
           | _ -> false) then
    let th' = REWRITE_RULE[READ_BYTELIST_EQ_BYTES] th in
    let l1,l2 = CONJ_PAIR th' in
    REWRITE_RULE[GSYM READ_BYTELIST_EQ_BYTES]
     (CONJ l1 (TDX_KEEP_RULE asl tr_th l2))
  else if tdx_is_read_of s0 tm then
    let c = rator(lhand tm) and v = rand tm in
    let s = `s:armstate` and s' = `s':armstate` in
    let p = mk_abs(s,mk_eq(mk_comb(c,s),v)) in
    let t = rator(rator(concl tr_th)) in
    let g = list_mk_forall([s;s'],
      mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(t,[s;s'])),mk_comb(p,s'))) in
    let lth = TAC_PROOF((asl,g),TDX_READ_FRAME_TAC) in
    let pth = EQ_MP (SYM(BETA_CONV(mk_comb(p,s0)))) th in
    BETA_RULE(MP (SPECL [s0; sn] lth) (CONJ pth tr_th))
  else th;;

let TDX_RECOVER_TAC sn =
  W(fun (asl,w) ->
    let s0 = `s0:armstate` in
    let tr_th = snd(find (is_frame_between s0 sn o snd) asl) in
    MAP_EVERY (fun th -> ASSUME_TAC(TDX_KEEP_RULE asl tr_th th))
              !tdx_cond0);;

(* the side conditions of a heap callee, with the guarded implications       *)
(* (~(p = word 0) ==> ...) discharged by assuming the guard, resolving the   *)
(* implications of the assumptions with it, and the windows of the stack     *)

let tdx_resolve_all =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
        else NO_TAC)
    else NO_TAC));;

let rec TDX_HSIDE_TAC g =
  let is_all_nonov tm =
    match tm with
      Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
    | _ -> false in
  (CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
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
    W(fun (asl,w) ->
      if is_imp w
      then DISCH_TAC THEN tdx_resolve_all THEN
           S2N_TDX_SUBSTACK_TAC 1968 1920 THEN TDX_HSIDE_TAC
      else NO_TAC) ORELSE
    (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"))) g;;

(* Facts about the state before the callbacks that nothing after them needs  *)
(* (the facts that only their precondition reads: the tables, the labels,    *)
(* the GOT slots, the fields of the connection and the configuration) are    *)
(* dropped before the frame of the call is carried over the facts            *)

let tdx_keep_offsets =
  [184; 572; 1929; 1977; 2025; 608; 656; 760; 864; 680; 704; 728; 784; 808;
   832];;

let tdx_keep_fact sv th =
  let c = concl th in
  match c with
    Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),comp),s)),_)
      when s = sv ->
        (match comp with
           Comb(Comb(Const(":>",_),Const("memory",_)),cc) ->
             let a = (try rand cc with Failure _ -> cc) in
             let a = (match cc with
                        Comb(Const(("bytes"|"bytelist"),_),
                             Comb(Comb(Const(",",_),a'),_)) -> a'
                      | Comb(_,a') -> a'
                      | _ -> cc) in
             let has v = can (find_term (fun t -> t = v)) a in
             has `stackpointer:int64` || has `out:int64` ||
             has `odata:int64` ||
             has `ka:int64` || has `tlsb:int64` ||
             (match a with
                Comb(Comb(Const("word_add",_),Var("conn",_)),
                     Comb(Const("word",_),n)) when is_numeral n ->
                  mem (dest_small_numeral n) tdx_keep_offsets
              | _ -> false)
         | _ -> true)
    | _ -> true;;

let tdx_prune_tac sv =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o
    check (fun th -> not(tdx_keep_fact sv th))));;

let tdx_do_prune = ref true;;
let tdx_prune_next = ref false;;
(* the contents of the blocks also for the list that an equation             *)
(* live h' = kept ... gives (the callee's precondition is rewritten by it)  *)

let tdx_kept_tac sv' =
  W(fun (asl,w) ->
    let ths = map snd asl in
    let eqs = filter (fun th -> match concl th with
        Comb(Comb(Const("=",_),Comb(Var("live",_),_)),_) -> true
      | _ -> false) ths in
    let alls = filter (fun th -> match concl th with
        Comb(Comb(Const("ALL",_),_),Comb(Var("live",_),_)) -> true
      | _ -> false) ths in
    MAP_EVERY (fun a -> MAP_EVERY (fun e ->
      let a' = REWRITE_RULE[e] a in
      if concl a' = concl a || mem (concl a') (map concl ths) then ALL_TAC
      else ASSUME_TAC a') eqs) alls);;

let tdx_eta_rule th =
  let f = lhand(concl th) in
  let b,bod = dest_abs f in
  let e = rhs bod in
  let eqth = SYM(BETA_CONV(mk_comb(mk_abs(b,e),b))) in
  CONV_RULE(RATOR_CONV(RAND_CONV(ABS_CONV(RAND_CONV(K eqth))))) th;;

let tdx_eta_tac sv' =
  FIRST_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("ALL",_),Abs(_,Comb(Comb(Const("=",_),
           Comb(Comb(Const("read",_),_),s)),_))),_)
        when s = sv' -> ASSUME_TAC(tdx_eta_rule th)
    | _ -> NO_TAC);;

let rec tdx_strip_keep th : tactic =
  let c = concl th in
  if is_conj c then
    tdx_strip_keep (CONJUNCT1 th) THEN tdx_strip_keep (CONJUNCT2 th)
  else if is_exists c then CHOOSE_THEN tdx_strip_keep th
  else ASSUME_TAC th;;

let TDX_SUB_TAC (execth,subth) =
  let subth = REWRITE_RULE[LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC] subth in
  let is_contract th =
    let bod = snd(strip_forall(concl th)) in
    is_imp bod &&
    (match fst(strip_comb(rand bod)) with
       Const("ensures",_) -> true
     | _ -> false) in
  fun ilist0 n post_tac ->
    let sv = mk_var("s"^string_of_int(n-1),`:armstate`)
    and sv' = mk_var("s"^string_of_int n,`:armstate`) in
    let tv = mk_var(fst(dest_var sv')^"_call",`:armstate`) in
    let ilist = map (vsubst[sv,`s:armstate`]) ilist0 in
    let th0 = SPECL ilist subth in
    S2N_TDXH_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    tdx_kept_tac sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   ALL_APPEND;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_TDXH_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [TDX_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 tdx_strip_keep ASSUME_TAC) THEN
    (fun g -> if !tdx_prune_next then (tdx_prune_next := false;
                                       tdx_prune_tac sv g)
              else ALL_TAC g) THEN
    S2N_TDXH_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(tdx_eta_tac sv') THEN TRY(S2N_TDXH_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th)))) THEN
    post_tac;;

let tdx_xc_post =
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (fun th ->
    is_disj(concl th) && can (find_term ((=) `X0`)) (concl th)));;

let TDX_XC_TAC k =
  let ex = S2N_TDX_EXEC in
  let sv = mk_var("s"^string_of_int(k - 1),`:armstate`) in
  let hl = `hl:num` in
  SUBGOAL_THEN `val(word hl:int32) = hl /\ hl < 80` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN CONJ_TAC THENL
     [MATCH_MP_TAC MOD_LT; ALL_TAC] THEN
    UNDISCH_TAC `hl <= 48` THEN ARITH_TAC;
    ALL_TAC] THEN
  W(fun (asl,w as g) ->
    let hh,cc = s2n_tdx_snapshot asl in
    let t = try s2n_tdxh_value `read W2` sv g
            with Failure _ -> mk_comb(`read W2:armstate->int32`,sv) in
    let sbv = s2n_tdxh_value
      (subst [hl,`n:num`] `read (memory :> bytelist(odata:int64,n))`) sv g in
    let line = list_mk_icomb "s2n_key_log_line_gcc13_O2"
                 [mk_comb(`val:int32->num`,t); `cr:byte list`; sbv] in
    let n = mk_comb(`LENGTH:byte list->num`,line) in
    let at = list_mk_comb(`alloc:H->num->int64#H`,[hh; n]) in
    let pk = `pk:int64` and h1k = `h1k:H` in
    let ex_th = prove(list_mk_exists([pk;h1k],mk_eq(at,mk_pair(pk,h1k))),
                      MAP_EVERY EXISTS_TAC [mk_comb(`FST:int64#H->int64`,at);
                                            mk_comb(`SND:int64#H->H`,at)] THEN
                      REWRITE_TAC[PAIR]) in
    let inst_cb th =
      match concl th with
        Comb(Comb(Const("==>",_),a),b) when is_forall b ->
          let vs,bod = strip_forall b in
          (match strip_comb bod with
             Const("s2n_secret_cb_contract_gcc13_O2",_),_ ->
               [DISCH a (SPECL [t; sbv] (UNDISCH th))]
           | Const("s2n_key_log_cb_contract_gcc13_O2",_),_ ->
               [DISCH a (SPEC line (UNDISCH th))]
           | _ -> [])
      | _ -> [] in
    X_CHOOSE_THEN pk (X_CHOOSE_TAC h1k) ex_th THEN
    MAP_EVERY ASSUME_TAC (itlist (fun (_,th) l -> inst_cb th @ l) asl [])) THEN
  S2N_TDX_CSCWIN_TAC THEN
  W(fun (asl,w as g) ->
    let hh,cc = s2n_tdx_snapshot asl in
    let t = try s2n_tdxh_value `read W2` sv g
            with Failure _ -> mk_comb(`read W2:armstate->int32`,sv) in
    let sbv = s2n_tdxh_value
      (subst [hl,`n:num`] `read (memory :> bytelist(odata:int64,n))`) sv g in
    let osz = s2n_tdxh_value
      `read (memory :> bytes32(word_add (out:int64) (word 8)))` sv g in
    let xth = snd(find (fun (_,th) -> match strip_comb(concl th) with
        Const("s2n_call_secret_callbacks_xcontract_gcc13_O2",_),_ -> true
      | _ -> false) asl) in
    let xth' = REWRITE_RULE[s2n_call_secret_callbacks_xcontract_gcc13_O2]
                 xth in
    let ith = SPECL
      [`conn:int64`; `out:int64`; t; `scb:int64`; `sctx:int64`;
       `qflags:byte`; `config:int64`; `fflags:byte`; `u:byte`; `kcb:int64`;
       `kctx:int64`; `cr:byte list`; `odata:int64`; osz; sbv; hh; cc;
       `pk:int64`; `h1k:H`; mk_comb(`read X30:armstate->int64`,sv);
       mk_comb(`read SP:armstate->int64`,sv)] xth' in
    (fun g -> tdx_prune_next := !tdx_do_prune; ALL_TAC g) THEN
    TDX_SUB_TAC (ex,ith) [] k tdx_xc_post) THEN
  S2N_TDX_CSCWIN_UNTAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `val(word hl:int32) = hl`)) THEN
  W(fun (asl,w) ->
    ABBREV_TAC (mk_eq(`cbres:int64`,
                      mk_comb(`read X0:armstate->int64`,rand w)))) THEN
  ASM_CASES_TAC `val(word_zx(cbres:int64):int32) = 0`;;


(* The core tactics of the proof: the paths, the handlers of the extraction *)
(* and the end of a path.                                                    *)

let tm (name:string) (tac:tactic) : tactic = tac;;

let tdx_noctx (tac:tactic) : tactic = fun (asl,w) ->
  let (meta,gl,just) = tac ([],w) in
  (meta, map (fun (a,w') -> (a @ asl, w')) gl, just);;

let tdx_pres =
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
    ALLOC_PRESERVED_TAC "x22_init" `X22`;;

let tdx_prep =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 1968):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_TDX_STACK_TAC 1968 1920 THEN S2N_TDX_SUBSTACK_TAC 1968 1920 THEN
    SUBGOAL_THEN `~(val(conn:int64) = 0) /\ ~(val(out:int64) = 0) /\
                  ~(val(sec:int64) = 0) /\ ~(val(cs:int64) = 0) /\
                  ~(val(hs:int64) = 0)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    tdx_noctx tdx_pres THEN
    GHOST_INTRO_TAC `x1:int64` `read X1` THEN
    GHOST_INTRO_TAC `x2:int64` `read X2` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_TDXH_SNAPSHOT_TAC `s0:armstate` THEN
    S2N_TDX_CODENZ_TAC ["s2n_derive_client_early_traffic_secret";
                       "s2n_derive_server_handshake_traffic_secret";
                       "s2n_derive_client_handshake_traffic_secret";
                       "s2n_derive_server_application_traffic_secret";
                       "s2n_derive_client_application_traffic_secret"] THEN
    S2N_TDX_WFACT_TAC `read W1 s0` `x1:int64` THEN
    S2N_TDX_WFACT_TAC `read W2 s0` `x2:int64` THEN
    TDX_SAVE_TAC;;

let tdx_resolve t =
    W(fun (asl,w) ->
      let tth = TAC_PROOF((asl,t),ASM_REWRITE_TAC[]) in
      REPEAT(FIRST_X_ASSUM(fun th ->
        if is_imp(concl th) && lhand(concl th) = t
        then STRIP_ASSUME_TAC(MP th tth) else NO_TAC)));;

(* Implications whose antecedent is decided by numerals are reduced,        *)
(* true numeral facts dropped.                                               *)

let tdx_clean_tac1 =
  let numc = DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC NUM_LE_CONV) in
  let has_read a = can (find_term (fun t -> match t with
      Const("read",_) -> true | _ -> false)) a in
  RULE_ASSUM_TAC(fun th ->
    match concl th with
      Comb(Comb(Const("==>",_),a),_) when not(has_read a) ->
        PURE_REWRITE_RULE[IMP_CLAUSES]
          (CONV_RULE(LAND_CONV(numc THENC REWRITE_CONV[])) th)
    | Comb(Comb(Const(("<="|"<"|"="),_),x),y)
        when is_numeral x && is_numeral y && type_of x = `:num` ->
        let th1 = CONV_RULE numc th in th1
    | _ -> th) THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> concl th = `T`))) THEN
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_conj(concl th) then MAP_EVERY ASSUME_TAC (CONJUNCTS th)
    else NO_TAC));;

let tdx_clean_tac = tdx_clean_tac1 THEN tdx_clean_tac1 THEN tdx_clean_tac1;;

let tdx_emt_fix =
  let emt = `s2n_tls13_derive_emt_gcc13_O2` in
  RULE_ASSUM_TAC(fun th ->
    if can (find_term ((=) emt)) (concl th)
    then CONV_RULE(REWRITE_CONV[s2n_tls13_derive_emt_gcc13_O2] THENC
                   DEPTH_CONV NUM_EQ_CONV THENC REWRITE_CONV[]) th
    else th);;

(* Hiding the separation facts that the prologue stores do not need.        *)

let tdx_hidden = ref ([]:thm list);;

let tdx_is_nonov th =
  match concl th with
    Comb(Comb(Const("nonoverlapping",_),_),_) -> true
  | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),_)),_) -> true
  | _ -> false;;

let tdx_hide_tac =
  let t = `word_sub stackpointer (word sk):int64` in
  let hide th = tdx_is_nonov th && not(free_in t (concl th)) in
  W(fun (asl,w) ->
    tdx_hidden := map snd (filter (fun (_,th) -> hide th) asl);
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check hide)));;

let tdx_unhide_tac =
  W(fun _ -> let ths = !tdx_hidden in
             tdx_hidden := []; MAP_EVERY ASSUME_TAC ths);;

(* The conditional postconditions of callees: numerals and words evaluated, *)
(* or the disjunction of the outcomes split.                                 *)

let TDX_COND_TAC =
  (FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond(concl th))) THEN
   CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
   CONV_TAC(DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC
                       NUM_LE_CONV ORELSEC WORD_RED_CONV)) THEN
   ASM_REWRITE_TAC[] THEN STRIP_TAC) ORELSE
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (fun th ->
    is_disj(concl th) && can (find_term ((=) `X0`)) (concl th))) ORELSE
  ALL_TAC;;

let TDX_METHOD_TAC th j l spv args k =
  S2N_TDX_GWINDOW_TAC j l 1968 THEN S2N_TDX_ABOVE2_TAC j l 1968 THEN
  W(fun (asl,_) -> let mv = S2N_TDX_KAV asl in
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
                            S2N_TDX_EXEC,th)
     (args mv @ [spv] @ S2N_TDX_AWS) k) THEN
  S2N_TDX_DROP_TAC
    (subst [mk_small_numeral j,`j:num`]
       `word_sub (word_add (stackpointer:int64) (word j)) (word sk)`) THEN
  TDX_COND_TAC;;

let tdx_wnum t = mk_comb(`word:num->int32`,mk_small_numeral t);;

(* extract_secret instances and handlers *)

let tdx_tes_th_j k j =
  let th0 =
    S2N_TDX_REBASE 1920
     (S2N_TDX_SPECK_RULE
       ["stype",mk_comb(`word:num->int32`,mk_small_numeral k);
        "est",mk_comb(`word:num->int32`,mk_small_numeral j)]
       (S2N_TDX_EXPAND
         S2N_TLS13_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
  let vs = fst(strip_forall(concl th0)) in
  let th1 = REWRITE_RULE[MAP] (SPEC_ALL th0) in
  GENL (filter (fun v -> vfree_in v (concl th1)) vs) th1;;

let tdx_extract_handler = ref (fun (k:int) -> (ALL_TAC:tactic));;
let tdx_estt = ref `est:int32`;;
let tdx_sbt = ref `sb:byte list`;;
let tdx_margs () =
  [`conn:int64`; `out:int64`; `sec:int64`; `cs:int64`; `alg:int32`; !tdx_estt;
   `hs:int64`; !tdx_sbt; `ms:(byte list)list`; `odata:int64`; `osize:int32`;
   `olen:num`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
   `fips:byte`];;

let tdx_xc_tac = ref (fun (k:int) -> (ALL_TAC:tactic));;

let TDX_RUN_TAC =
  let ex = S2N_TDX_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let m3 th = fun k ->
    tm "METHOD" (TDX_METHOD_TAC th 192 1728 `stackpointer:int64`
      (fun mv -> tdx_margs () @ S2N_TDX_MTAIL mv) k) in
  let m2 th = fun k ->
    tm "METHOD" (TDX_METHOD_TAC th 144 1776 `stackpointer:int64`
      (fun mv -> tdx_margs () @ [`fl:byte`] @ S2N_TDX_MTAIL mv) k) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> tm "STACKTRACE" (cs [`pc:num`; `read X30 s`] k));
    layout "s2n_tls13_extract_secret",
    (fun k -> tm "EXTRACT" (!tdx_extract_handler k));
    layout "s2n_derive_client_early_traffic_secret", m3 S2N_TDX_DCETS_TH;
    layout "s2n_derive_client_application_traffic_secret",
    m3 S2N_TDX_DCATS_TH;
    layout "s2n_derive_server_application_traffic_secret",
    m3 S2N_TDX_DSATS_TH;
    layout "s2n_derive_client_handshake_traffic_secret", m2 S2N_TDX_DCHTS_TH;
    layout "s2n_derive_server_handshake_traffic_secret", m2 S2N_TDX_DSHTS_TH;
    layout "s2n_call_secret_callbacks", (fun k -> tm "XC" (TDX_XC_TAC k))]);;

let TDX_LOOP_TAC =
  let rec loop n =
    if n = 0 then ALL_TAC else
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      if exists (fun (_,th) -> is_eq(concl th) && lhand(concl th) = pct &&
                               is_cond(rand(concl th))) asl
      then S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0;
                       NOCARRY_WORD_SUB; S2N_TDX_HI3] THEN
           TDX_RUN_TAC THEN loop (n - 1)
      else ALL_TAC) in
  TDX_RUN_TAC THEN loop 8;;

let tdx_loop_cur = ref TDX_LOOP_TAC;;
let tdx_end_cur = ref S2N_TDX_END2_TAC;;
let tdx_path = tdx_prep THEN tdx_hide_tac THEN
               ARM_STEPS_TAC S2N_TDX_EXEC (1--8) THEN tdx_unhide_tac THEN
               (fun g -> !tdx_loop_cur g) THEN
               (fun g -> tm "END2" !tdx_end_cur g);;
let TDX_ALL_SUBREGION = prove
 (`!(a:int64) n m (l:(int64#num)list).
     m <= n /\ ALL (nonoverlapping (a,n)) l ==> ALL (nonoverlapping (a,m)) l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ALL (nonoverlapping (a:int64,n)) (l:(int64#num)list)` THEN
  MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_TDX_SUBREGION THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

(* (config,552) apart from the regions gives (config,1) apart from them *)

let tdx_config_regions =
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) ->
      concl th = `ALL (nonoverlapping (config:int64,552)) regions`) asl) in
    ASSUME_TAC(MATCH_MP TDX_ALL_SUBREGION (CONJ (ARITH_RULE `1 <= 552`) th)));;

let tdx_path_ok =
    ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
    TRY(tdx_resolve `~(config:int64 = word 0)`) THEN
    TRY tdx_config_regions THEN tdx_path;;

(* handler: est = j >= stype (nothing is extracted) *)

let tdx_alist estt =
  ["conn",`conn:int64`; "sec",`sec:int64`; "cs",`cs:int64`;
   "alg",`alg:int32`; "est",estt; "hs",`hs:int64`;
   "sb",`sb:byte list`; "mode",`word 0:int32`; "eds",`word 0:int32`;
   "psk",`word 0:int64`; "palg",`word 0:int32`;
   "edata",`word 0:int64`; "esize",`word 0:int32`;
   "eb",`[]:byte list`; "fips",`fips:byte`; "mds",`mds:num->int64`;
   "H",`H:num->byte list->byte list`; "HL",`HL:num->num`;
   "m",`m:num`; "pc",`pc:num`; "returnaddress",`read X30 s`;
   "stackpointer",`stackpointer:int64`] @
  map (fun v -> fst(dest_var v),v) S2N_TDX_AWS;;

let tdx_handler_noextract j =
  fun k -> W(fun (asl,w) ->
    let t = S2N_TDX_TYPE_OF asl in
    S2N_TDX_WREG_TAC `read W1`
      (mk_comb(`word:num->int32`,mk_small_numeral t)) THEN
    let th = tdx_tes_th_j t j in
    let alist = tdx_alist (mk_comb(`word:num->int32`,mk_small_numeral j)) in
    let ilist = map (fun v -> assoc (fst(dest_var v)) alist)
                    (fst(strip_forall(concl th))) in
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,S2N_TDX_EXEC,th)
      ilist k THEN
    TDX_COND_TAC);;

(* handler: est = j below stype = t, nothing heap; the arguments psk, palg,  *)
(* esize named by the goal's terms (substituted before), overrides           *)

let tdx_alist_x estt overrides =
  overrides @
  ["conn",`conn:int64`; "sec",`sec:int64`; "cs",`cs:int64`;
   "alg",`alg:int32`; "est",estt; "hs",`hs:int64`;
   "sb",`sb:byte list`; "mode",`cmode:int32`; "eds",`eds:int32`;
   "psk",`psk:int64`; "palg",`palg:int32`;
   "edata",`edata:int64`; "esize",`esize:int32`;
   "eb",`eb:byte list`; "fips",`fips:byte`; "mds",`mds:num->int64`;
   "H",`H:num->byte list->byte list`; "HL",`HL:num->num`;
   "m",`m:num`; "pc",`pc:num`; "returnaddress",`read X30 s`;
   "stackpointer",`stackpointer:int64`] @
  map (fun v -> fst(dest_var v),v) S2N_TDX_AWS;;

let tdx_valhl_th (asl,w) =
  TAC_PROOF((asl,`val(word hl:int32) = hl`),
    MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `hl <= 48` THEN ARITH_TAC);;

let tdx_handler_extract t j overrides =
  fun k -> W(fun (asl,w) ->
    TDX_RECOVER_TAC (mk_var("s"^string_of_int(k-1),`:armstate`)) THEN
    S2N_TDX_WREG_TAC `read W1` (tdx_wnum t) THEN
    let th = tdx_tes_th_j t j in
    let th = if can (assoc "esize") overrides then
      let vs = fst(strip_forall(concl th)) in
      let v = find (fun v -> fst(dest_var v) = "esize") vs in
      let vs' = filter (fun x -> x <> v) vs in
      GENL vs' (REWRITE_RULE[tdx_valhl_th (asl,w)]
                 (INST [assoc "esize" overrides,v] (SPEC_ALL th)))
      else th in
    let overrides = filter (fun (n,_) -> n <> "esize") overrides in
    let alist = tdx_alist_x (tdx_wnum j) overrides in
    let ilist = map (fun v -> assoc (fst(dest_var v)) alist)
                    (fst(strip_forall(concl th))) in
    S2N_SUBROUTINE_SIM_TAC (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,S2N_TDX_EXEC,th)
      ilist k THEN
    TDX_COND_TAC);;

(* the frames of AWS-LC's region: the Handshake Secret extraction's frame    *)
(* followed by the frame of a digest call                                    *)

let TDX_KV_FRAME = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K)
    (kv:num->int64->kex_obj option) (ko2:num->K) (rest:num->K) m w m'.
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     evp_md_ctx_frame mdr ko m w m'
     ==> kv m' = kv m /\ rest m' = rest m`,
  REWRITE_TAC[s2n_ehs_decoders_gcc13_O2; evp_md_ctx_frame] THEN
  MESON_TAC[]);;

let TDX_EHS_TRANS = prove
 (`!(mdr:num->int64->num->byte list->bool) (ko:num->K)
    (kv:num->int64->kex_obj option) (ko2:num->K) (rest:num->K) m ks m' m''.
     s2n_ehs_decoders_gcc13_O2 mdr ko kv ko2 rest /\
     s2n_ehs_frame_gcc13_O2 mdr kv rest m ks m' /\
     evp_md_ctx_frame mdr ko m' (word 0) m''
     ==> s2n_ehs_frame_gcc13_O2 mdr kv rest m ks m''`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    let dec,rest = CONJ_PAIR th in
    let ehs,evp = CONJ_PAIR rest in
    let kvf = MATCH_MP TDX_KV_FRAME (CONJ dec evp) in
    MP_TAC ehs THEN MP_TAC evp THEN MP_TAC kvf) THEN
  REWRITE_TAC[s2n_ehs_frame_gcc13_O2; evp_md_ctx_frame] THEN
  STRIP_TAC THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

(* the end of a path through the heap extraction: AWS-LC's region as the     *)
(* frame of the extraction followed by those of the methods, the heap as the *)
(* snapshot of the last call, the outcome of the extraction as facts         *)

let tdx_snap_heap asl =
  match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),_),_) -> hh
  | _ -> failwith "tdx_snap_heap";;

(* s2n_ehs_frame mdr kv rest m ks mf from the frame of the extraction and   *)
(* the chain of digest frames after it                                      *)

let TDX_EHS_CHAIN_TAC =
  W(fun (asl,w) ->
    match strip_comb w with
      (Const("s2n_ehs_frame_gcc13_O2",_),[mdr;kv;rest;m;ks;mf]) ->
        let e = snd(find (fun (_,th) ->
          match strip_comb(concl th) with
            (Const("s2n_ehs_frame_gcc13_O2",_),[mdr';kv';rest';m';ks';m1]) ->
              mdr' = mdr && kv' = kv && rest' = rest && m' = m && ks' = ks
          | _ -> false) asl) in
        let m1 = last(snd(strip_comb(concl e))) in
        let d = snd(find (fun (_,th) ->
          match strip_comb(concl th) with
            (Const("s2n_ehs_decoders_gcc13_O2",_),_) -> true
          | _ -> false) asl) in
        let ko = el 1 (snd(strip_comb(concl d))) in
        let ftm = list_mk_icomb "evp_md_ctx_frame"
                    [mdr; ko; m1; `word 0:int64`; mf] in
        let f = TAC_PROOF((asl,ftm),S2N_TDX_CHAIN_TAC) in
        ACCEPT_TAC(MATCH_MP TDX_EHS_TRANS (CONJ d (CONJ e f)))
    | _ -> failwith "TDX_EHS_CHAIN_TAC");;

(* the heap part of the post: the existential over the contents of AWS-LC's  *)
(* region and the heap, with the outcome of the extraction (A) or the heap   *)
(* unchanged (B)                                                             *)

let tdx_heap_conj_tac mv hh =
  EXISTS_TAC mv THEN EXISTS_TAC hh THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST
   [DISJ1_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [TDX_EHS_CHAIN_TAC;
           REWRITE_TAC[s2n_tcss_wiped_gcc13_O2] THEN REPEAT CONJ_TAC THEN
           FIRST_ASSUM ACCEPT_TAC;
           FIRST_ASSUM ACCEPT_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC];
    DISJ2_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [TDX_EHS_CHAIN_TAC;
           FIRST_ASSUM ACCEPT_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC]];;

let TDX_HEND_TAC =
  W(fun (asl,w) -> S2N_TDXH_FINAL_STATE_TAC (rand w)) THEN
  W(fun (asl,w) ->
    let mv = S2N_TDX_KAV asl in
    let hh = tdx_snap_heap asl in
    REWRITE_TAC[GSYM WORD_ADD] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           W(fun (asl,w) ->
             if is_exists w then tdx_heap_conj_tac mv hh else NO_TAC);
           CONV_TAC WORD_RULE;
           ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                           READ_ZEROTOP_32; GSYM VAL_EQ_0] THEN NO_TAC;
           ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                           READ_ZEROTOP_32] THEN
           CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC]);;

(* The paths of the proof.                                                   *)



let wsub v t = SUBST_ALL_TAC(REWRITE_RULE[t] (ISPEC v (GSYM WORD_VAL)));;
let red_tac =
    REWRITE_TAC[s2n_tls13_derive_label_gcc13_O2;
                s2n_tls13_derive_emt_gcc13_O2;
                s2n_tls13_derive_finished_gcc13_O2] THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV)) THEN
    CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
    CONV_TAC(DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC
                        NUM_LE_CONV)) THEN
    REWRITE_TAC[];;

let TDX_SETUP_TAC =
  MAP_EVERY X_GEN_TAC tdx_vs1 THEN
  WORD_FORALL_OFFSET_TAC 1968 THEN
  MAP_EVERY X_GEN_TAC tdx_vs2 THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; ALL_APPEND; WORD_ADD_0;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  REWRITE_TAC[s2n_tls13_empty_digests_gcc13_O2; s2n_tls13_label_gcc13_O2] THEN
  CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  (SUBGOAL_THEN `EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2 <= 48`
   ASSUME_TAC THENL
    [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (fun th ->
       concl th = `val(alg:int32) = 4 \/ val alg = 5`)) THEN
     REWRITE_TAC[s2n_hmac_digest_sizes_gcc13_O2] THEN
     CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN CONV_TAC NUM_REDUCE_CONV;
     ALL_TAC]) THEN
  ABBREV_TAC `hl = EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2`;;

let TDX_SPLIT_TAC =
  SUBGOAL_THEN `val(stype:int32) = 1 \/ val stype = 2 \/ val stype = 3`
  MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`1 <= val(stype:int32)`;
                           `val(stype:int32) <= 3`] THEN
    ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (wsub `stype:int32`)) THEN
  red_tac THEN
  (SUBGOAL_THEN `val(mode:int32) = 0 \/ val mode = 1` MP_TAC THENL
   [UNDISCH_TAC `val(mode:int32) <= 1` THEN ARITH_TAC; ALL_TAC]) THEN
  DISCH_THEN(DISJ_CASES_THEN (wsub `mode:int32`)) THEN red_tac THEN
  tdx_emt_fix;;

(* est = j, substituted; sb2 from the antecedent *)

let tdx_wsub_est j =
  FIRST_X_ASSUM(wsub `est:int32` o check (fun th ->
    concl th = mk_eq(`val(est:int32)`,mk_small_numeral j))) THEN
  red_tac THEN tdx_emt_fix;;

let tdx_sb2_noextract =
  FIRST_X_ASSUM(fun th ->
    match concl th with
      Comb(Comb(Const("=",_),l),r)
        when (match fst(strip_comb l) with
                Const("s2n_tdx_secret_gcc13_O2",_) -> true | _ -> false) &&
             is_var r ->
        let th1 = CONV_RULE(LAND_CONV(REWRITE_CONV[s2n_tdx_secret_gcc13_O2]
                    THENC DEPTH_CONV(NUM_LE_CONV ORELSEC NUM_EQ_CONV)
                    THENC REWRITE_CONV[])) th in
        SUBST_ALL_TAC (SYM th1)
    | _ -> NO_TAC);;

let tdx_sbv = ref `[]:byte list`;;
let tdx_sb2_tac extras =
  FIRST_ASSUM(fun hleq ->
    if concl hleq <> `EL (val(alg:int32)) s2n_hmac_digest_sizes_gcc13_O2 = hl`
    then NO_TAC else
    FIRST_X_ASSUM(fun th ->
      match concl th with
        Comb(Comb(Const("=",_),l),r)
          when (match fst(strip_comb l) with
                  Const("s2n_tdx_secret_gcc13_O2",_) -> true
                | _ -> false) && is_var r ->
          let th1 = CONV_RULE(LAND_CONV(
             REWRITE_CONV([s2n_tdx_secret_gcc13_O2; s2n_tes_next_gcc13_O2;
                           hleq] @ extras) THENC
             DEPTH_CONV(NUM_LE_CONV ORELSEC NUM_EQ_CONV) THENC
             REWRITE_CONV([hleq] @ extras))) th in
          tdx_sbv := lhand(concl th1);
          SUBST_ALL_TAC (SYM th1)
      | _ -> NO_TAC));;

(* est = j >= k: the extraction is a no-op *)

let tdx_est_num_tac k j =
  tdx_wsub_est j THEN tdx_sb2_noextract THEN tdx_clean_tac THEN
  (fun g -> tdx_extract_handler := tdx_handler_noextract j;
            tdx_end_cur := S2N_TDX_END2_TAC;
            tdx_estt := tdx_wnum j; tdx_sbt := `sb:byte list`; ALL_TAC g);;

let tdx_ok_tac k = tdx_est_num_tac k k THEN tdx_path_ok;;
let tdx_err_tac k j = tdx_est_num_tac k j THEN tdx_path;;

(* k = 1, est = 0: the Early Secret; the pre-shared key psk absent (a),     *)
(* present with another hash (b) or with that of the cipher suite (c)       *)

let tdx_case_rewrite t =
  FIRST_ASSUM(fun th -> if concl th = t then REWRITE_TAC[th] else NO_TAC);;

let tdx_val_word_hl =
  SUBGOAL_THEN `val(word hl:int32) = hl` ASSUME_TAC THENL
   [MATCH_MP_TAC VAL_WORD_EQ THEN REWRITE_TAC[DIMINDEX_32] THEN
    UNDISCH_TAC `hl <= 48` THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if concl th = `val(word hl:int32) = hl` then
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th] else NO_TAC);;

let tdx_early_a =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `psk:int64 = word 0`)) THEN
  REWRITE_TAC[] THEN tdx_clean_tac THEN tdx_sb2_tac [] THEN
  (fun g -> tdx_extract_handler := tdx_handler_extract 1 0
              ["psk",`word 0:int64`];
            tdx_end_cur := S2N_TDX_END2_TAC;
            tdx_estt := tdx_wnum 1; tdx_sbt := !tdx_sbv; ALL_TAC g) THEN
  tdx_path_ok;;

let tdx_early_b =
  tdx_case_rewrite `~(psk:int64 = word 0)` THEN
  tdx_resolve `~(psk:int64 = word 0)` THEN
  FIRST_X_ASSUM(wsub `esize:int32` o check (fun th ->
    concl th = `val(esize:int32) = hl`)) THEN
  tdx_val_word_hl THEN tdx_clean_tac THEN
  (fun g -> tdx_extract_handler := tdx_handler_extract 1 0
              ["esize",`word hl:int32`];
            tdx_end_cur := S2N_TDX_END2_TAC;
            tdx_estt := tdx_wnum 1; tdx_sbt := `sb:byte list`; ALL_TAC g) THEN
  tdx_path;;

let tdx_early_c =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `palg:int32 = alg`)) THEN
  tdx_case_rewrite `~(psk:int64 = word 0)` THEN
  tdx_resolve `~(psk:int64 = word 0)` THEN
  FIRST_X_ASSUM(wsub `esize:int32` o check (fun th ->
    concl th = `val(esize:int32) = hl`)) THEN
  tdx_val_word_hl THEN tdx_clean_tac THEN
  (let pskf = `~(psk:int64 = word 0)` in
   FIRST_ASSUM(fun pth -> if concl pth = pskf
     then tdx_sb2_tac [pth] else NO_TAC)) THEN
  (fun g -> tdx_extract_handler := tdx_handler_extract 1 0
              ["palg",`alg:int32`; "esize",`word hl:int32`];
            tdx_end_cur := S2N_TDX_END2_TAC;
            tdx_estt := tdx_wnum 1; tdx_sbt := !tdx_sbv; ALL_TAC g) THEN
  tdx_path_ok;;

let tdx_early_tac d =
  tdx_wsub_est 0 THEN tdx_clean_tac THEN
  (ASM_CASES_TAC `psk:int64 = word 0` THENL
    [tdx_early_a;
     ASM_CASES_TAC `palg:int32 = alg` THENL
      [tdx_early_c;
       tdx_early_b]]);;

let tdx_est4 =
  (SUBGOAL_THEN
   `val(est:int32) = 0 \/ val est = 1 \/ val est = 2 \/ val est = 3`
   MP_TAC THENL
   [UNDISCH_TAC `val(est:int32) <= 3` THEN ARITH_TAC; ALL_TAC]) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC);;

let tdx_est3 =
  (SUBGOAL_THEN `val(est:int32) < 2 \/ val est = 2 \/ val est = 3`
   MP_TAC THENL
   [UNDISCH_TAC `val(est:int32) <= 3` THEN ARITH_TAC; ALL_TAC]) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC);;

let tdx_k1 d =
  tdx_est4 THENL
   [(tdx_early_tac d);
    (tdx_ok_tac 1);
    (tdx_err_tac 1 2);
    (tdx_err_tac 1 3)];;


(* k = 3, est = 2: the Master Secret from the Handshake Secret              *)

let tdx_master_a =
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    concl th = `psk:int64 = word 0`)) THEN
  REWRITE_TAC[] THEN tdx_clean_tac THEN tdx_sb2_tac [] THEN
  (fun g -> tdx_extract_handler := tdx_handler_extract 3 2
              ["psk",`word 0:int64`];
            tdx_end_cur := S2N_TDX_END2_TAC;
            tdx_estt := tdx_wnum 3; tdx_sbt := !tdx_sbv; ALL_TAC g) THEN
  tdx_path_ok;;

let tdx_master_c =
  tdx_case_rewrite `~(psk:int64 = word 0)` THEN
  tdx_resolve `~(psk:int64 = word 0)` THEN tdx_clean_tac THEN
  (let pskf = `~(psk:int64 = word 0)` in
   FIRST_ASSUM(fun pth -> if concl pth = pskf
     then tdx_sb2_tac [pth] else NO_TAC)) THEN
  (fun g -> tdx_extract_handler := tdx_handler_extract 3 2 [];
            tdx_end_cur := S2N_TDX_END2_TAC;
            tdx_estt := tdx_wnum 3; tdx_sbt := !tdx_sbv; ALL_TAC g) THEN
  tdx_path_ok;;

let tdx_master_tac d =
  tdx_wsub_est 2 THEN tdx_clean_tac THEN
  (ASM_CASES_TAC `psk:int64 = word 0` THENL
    [tdx_master_a;
     tdx_master_c]);;

(* k = 2 or 3, est below 2: the Handshake Secret (and the Master Secret)    *)
(* through the heap tactics; psk absent (a) or present (c)                  *)

let tdx_ilist_overrides = ref ([]:(string*term) list);;

let tdx_heap_ilist th hh cc =
  let tbl = map (fun v -> fst(dest_var v),v) tdx_vs in
  let ovr = !tdx_ilist_overrides @
            ["mode",`cmode:int32`; "h",hh; "cont",cc;
             "returnaddress",`read X30 s`;
             "stackpointer",`stackpointer:int64`] in
  map (fun v -> let n = fst(dest_var v) in
                try assoc n ovr with Failure _ -> assoc n tbl)
      (fst(strip_forall(concl th)));;

let tdx_wiped_tac =
  TRY(FIRST_X_ASSUM(fun th ->
    match strip_comb(concl th) with
      Const("s2n_tcss_wiped_gcc13_O2",_),_ ->
        MAP_EVERY ASSUME_TAC
          (CONJUNCTS(REWRITE_RULE[s2n_tcss_wiped_gcc13_O2] th))
    | _ -> NO_TAC));;

let tdx_tes_th_h k =
  let th0 =
    S2N_TDX_REBASE 1920
     (S2N_TDX_SPECK_RULE
       ["stype",mk_comb(`word:num->int32`,mk_small_numeral k)]
       (S2N_TDX_EXPAND
         S2N_TLS13_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)) in
  let vs = fst(strip_forall(concl th0)) in
  let th1 = SPEC_ALL th0 in
  GENL (filter (fun v -> vfree_in v (concl th1)) vs) th1;;

let tdx_handler_heap k =
  fun n -> W(fun (asl,w) ->
    TDX_RECOVER_TAC (mk_var("s"^string_of_int(n-1),`:armstate`)) THEN
    S2N_TDX_WREG_TAC `read W1` (tdx_wnum k) THEN
    let th = tdx_tes_th_h k in
    let hh,cc = s2n_tdx_snapshot asl in
    let ilist = tdx_heap_ilist th hh cc in
    let sv' = mk_var("s"^string_of_int n,`:armstate`) in
    TDX_SUB_TAC (S2N_TDX_EXEC,th) ilist n
      (FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (fun th ->
         is_disj(concl th) && can (find_term ((=) `X0`)) (concl th))) THEN
       TRY(tdx_eta_tac sv' THEN S2N_TDXH_SNAPSHOT_TAC sv') THEN
       tdx_wiped_tac THEN tdx_kept_tac sv'));;

let tdx_heap_facts k =
  W(fun (asl,w) ->
    let kt = mk_small_numeral k in
    let nle = TAC_PROOF((asl,mk_neg(mk_binop `(<=):num->num->bool` kt
                                      `val(est:int32)`)),
      UNDISCH_TAC `val(est:int32) < 2` THEN ARITH_TAC) in
    let neq2 = TAC_PROOF((asl,`~(val(est:int32) = 2)`),
      UNDISCH_TAC `val(est:int32) < 2` THEN ARITH_TAC) in
    let le = TAC_PROOF((asl,mk_binop `(<=):num->num->bool`
                              `val(est:int32)` kt),
      UNDISCH_TAC `val(est:int32) < 2` THEN ARITH_TAC) in
    MAP_EVERY ASSUME_TAC [nle; neq2; le]);;

let tdx_heap_est2 =
  tdx_case_rewrite `val(est:int32) < 2` THEN
  tdx_resolve `val(est:int32) < 2` THEN
  (FIRST_ASSUM(fun e2 ->
     if concl e2 = `val(est:int32) < 2` then
       RULE_ASSUM_TAC(fun th ->
         if is_imp(concl th) &&
            can (find_term ((=) `val(est:int32) < 2`)) (lhand(concl th)) &&
            concl th <> `val(est:int32) < 2`
         then REWRITE_RULE[e2] th else th)
     else NO_TAC)) THEN
  tdx_clean_tac;;

(* for the type 3 the guarded facts of the statement have the antecedent    *)
(* val est < 3 (val est < val stype), resolved like those of val est < 2    *)

let tdx_heap_est3 k =
  if k <> 3 then ALL_TAC else
  SUBGOAL_THEN `val(est:int32) < 3` ASSUME_TAC THENL
   [UNDISCH_TAC `val(est:int32) < 2` THEN ARITH_TAC; ALL_TAC] THEN
  tdx_case_rewrite `val(est:int32) < 3` THEN
  tdx_resolve `val(est:int32) < 3` THEN
  (FIRST_ASSUM(fun e3 ->
     if concl e3 = `val(est:int32) < 3` then
       RULE_ASSUM_TAC(fun th ->
         if is_imp(concl th) &&
            can (find_term ((=) `val(est:int32) < 3`)) (lhand(concl th)) &&
            concl th <> `val(est:int32) < 3`
         then REWRITE_RULE[e3] th else th)
     else NO_TAC)) THEN
  tdx_clean_tac;;

let tdx_heap_sb2 k extra =
  W(fun (asl,w) ->
    let want = [`~(val(est:int32) = 2)`;
                mk_neg(mk_binop `(<=):num->num->bool` (mk_small_numeral k)
                         `val(est:int32)`)] @ extra in
    tdx_sb2_tac (map (fun c -> snd(find (fun (_,th) -> concl th = c) asl))
                     want));;

let tdx_heap_tac k d =
  ABBREV_TAC `policy = if override:int64 = word 0 then cpolicy else override`
  THEN
  tdx_clean_tac THEN tdx_heap_est2 THEN tdx_heap_est3 k THEN
  tdx_heap_facts k THEN
  tdx_heap_sb2 k [] THEN
  (fun g -> tdx_extract_handler := tdx_handler_heap k;
            tdx_end_cur := TDX_HEND_TAC;
            tdx_ilist_overrides := [];
            tdx_estt := tdx_wnum k; tdx_sbt := !tdx_sbv; ALL_TAC g) THEN
  tdx_path_ok;;

let tdx_k2 d =
  tdx_est3 THENL
   [(tdx_heap_tac 2 d);
    (tdx_ok_tac 2);
    (tdx_err_tac 2 3)];;

let tdx_k3 d =
  tdx_est3 THENL
   [(tdx_heap_tac 3 d);
    (tdx_master_tac d);
    (tdx_ok_tac 3)];;

let TDX_MAIN_TAC =
  TDX_SETUP_TAC THEN TDX_SPLIT_TAC THENL
   [tdx_k1 0; tdx_k1 1; tdx_k2 0; tdx_k2 1; tdx_k3 0; tdx_k3 1];;


(* ------------------------------------------------------------------------- *)
(* The theorem.                                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_DERIVE_SECRET_EXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_TLS13_DERIVE_SECRET_EXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  TDX_MAIN_TAC);;
