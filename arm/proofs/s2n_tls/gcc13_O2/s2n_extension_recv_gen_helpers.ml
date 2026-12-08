(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Helpers of the proofs of the generalized receive chain                    *)
(* (s2n_extension_recv_gen_proof.ml, s2n_client_key_share_recv_gen_proof.ml  *)
(* and the files above them): lemmas and tactics, no statements. The first   *)
(* part is the tactics of utils/alloc_call.ml for the calls whose frame has  *)
(* the owned regions of the allocator, as adapted in                         *)
(* s2n_extension_send_gen_proof.ml (copies, with the prefix S2N_ERGA_); the  *)
(* second part has the lemmas about the bytes of the connection as a number *)
(* (reads of parts of a region, the bytes of s2n_elp_put_gcc13_O2), the      *)
(* separation of the stack windows and of the structures of the library, and *)
(* the snapshot of the allocator at the start of a proof.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extension_recv_gen_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

(* ------------------------------------------------------------------------- *)
(* The tactics of utils/alloc_call.ml for the calls whose frame has the     *)
(* owned regions of the allocator, as adapted in                           *)
(* s2n_server_key_share_send_proof.ml (copied with the prefix S2N_ERGA_).  *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGA_CONTAINED_SUB = prove
 (`!(sp:int64) k1 m k2 n.
     k1 <= k2 /\ (k2 - k1) + m <= n /\ k2 < 2 EXP 64
     ==> contained (word_sub sp (word k1),m) (word_sub sp (word k2),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)) =
                (word(k2 - k1):int64)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word k1)) (word_sub sp (word k2)):int64 =
      word_sub (word k2) (word k1)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(k2 - k1) MOD 2 EXP 64 = k2 - k1` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let S2N_ERGA_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        (match a,b with
           Comb(Comb(Const("word_sub",_),sp),Comb(Const("word",_),k1)),
           Comb(Comb(Const("word_sub",_),sp'),Comb(Const("word",_),k2))
             when sp = sp' && not(is_numeral k1 && is_numeral k2) ->
             MATCH_MP_TAC S2N_ERGA_CONTAINED_SUB THEN
             REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
               let c = concl th in
               (is_binary "<" c || is_binary "<=" c) &&
               type_of(lhand c) = `:num` &&
               not(can (find_term (fun t -> is_const t &&
                   fst(dest_const t) = "val")) c)))) THEN
             ARITH_TAC
         | _ ->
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
        ARITH_TAC)
    | _ -> failwith "S2N_ERGA_CONTAINED_TAC");;

(* Regions after the write cursor inside the region of the stuffer's data    *)
(* that the frame allows to change                                           *)

let S2N_ERGA_CONTAINED_DATA = prove
 (`!(a:int64) w k n b.
     w + k + n <= b
     ==> contained (word_add a (word(w + k)),n) (word_add a (word w),b - w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add a (word(w + k))) (word_add a (word w)):int64 =
    word k`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(SPECL [`k:num`; `2 EXP 64`] MOD_LE) THEN ASM_ARITH_TAC);;

let S2N_ERGA_CONTAINED_DATA_TAC =
  MATCH_MP_TAC S2N_ERGA_CONTAINED_DATA THEN
  W(fun (asl,w) ->
    let fs = filter (fun (_,th) ->
      let c = concl th in
      is_binary "<=" c && rand c = `val(bsize:int32)` &&
      not(can (find_term (fun t -> match t with
                 Const("MAX",_) -> true | _ -> false)) c)) asl in
    MAP_EVERY (MP_TAC o snd) fs THEN ARITH_TAC);;

(* A region at an offset from a base inside one at a smaller offset from the *)
(* same base, by the arithmetic of the numeric facts (as for the regions of  *)
(* the stuffer's data after the write cursors)                               *)

let S2N_ERGA_CONTAINED_ADD = prove
 (`!(a:int64) x y n m.
     y <= x /\ (x - y) + n <= m
     ==> contained (word_add a (word x),n) (word_add a (word y),m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_add a (word x)) (word_add a (word y)):int64 =
                word(x - y)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[WORD_SUB] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  MP_TAC(ISPECL [`x - y:num`; `x - y:num`]
    (INST_TYPE [`:64`,`:N`] VAL_WORD_LE)) THEN
  REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC);;

let S2N_ERGA_CONTAINED_ADD_TAC =
  MATCH_MP_TAC S2N_ERGA_CONTAINED_ADD THEN
  W(fun (asl,w) ->
    let fs = filter (fun (_,th) ->
      let c = concl th in
      let c' = if is_neg c then dest_neg c else c in
      (is_binary "<=" c' || is_binary "<" c') &&
      type_of(lhand c') = `:num` &&
      not(can (find_term (fun t -> match t with
                 Const("MAX",_) -> true | _ -> false)) c)) asl in
    MAP_EVERY (MP_TAC o snd) fs THEN ARITH_TAC);;

let S2N_ERGA_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_ERGA_CONTAINED_TAC ORELSE
     S2N_ERGA_CONTAINED_DATA_TAC ORELSE S2N_ERGA_CONTAINED_ADD_TAC) in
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

let S2N_ERGA_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_ERGA_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_ERGA_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_ERGA_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_ERGA_ALLOC_FINAL_STATE_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_ERGA_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees inside the stack region (as in                 *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGA_SUB_NONOV = prove
 (`(!a n b m c k.
      contained (b,m) (a:int64,n) /\ nonoverlapping (a,n) (c:int64,k)
      ==> nonoverlapping (b,m) (c,k)) /\
   (!a n b m l:(int64#num)list.
      contained (b,m) (a:int64,n) /\ ALL (nonoverlapping (a,n)) l
      ==> ALL (nonoverlapping (b,m)) l)`,
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(a:int64,n:num)` THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT GEN_TAC THEN
    REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_stuffer_alloc_proof.ml (copies of its helpers).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGA_FRAME_SPLIT_CONV =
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

let S2N_ERGA_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_ERGA_FRAME_SPLIT_CONV tm in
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

let S2N_ERGA_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_ERGA_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_ERGA_FINAL_TAC sv =
  S2N_ERGA_IDEMPOT_TAC THEN S2N_ERGA_ALLOC_FINAL_STATE_TAC sv;;

let S2N_ERGA_STACK_BOUND = prove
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

let S2N_ERGA_STACK_NORM_CONV =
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

let S2N_ERGA_SNAPSHOT_TAC sv =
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

let S2N_ERGA_HSIDE_TAC =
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
   W(fun (asl,w) ->
     if is_all_nonov w then ALL_NONOVERLAPPING_TAC else NO_TAC) ORELSE
   NONOVERLAPPING_TAC ORELSE
   (DISJ1_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (DISJ2_TAC THEN NONOVERLAPPING_TAC) ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_ERGA_SUB_TAC (execth,subth) =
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
    S2N_ERGA_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(ONCE_DEPTH_CONV S2N_ERGA_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_ERGA_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_ERGA_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_ERGA_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

let S2N_ERGA_PLAIN_SUBSUMED_TAC =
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
      | _ -> S2N_ERGA_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_ERGA_PLAIN_FRAME_TAC =
  let pth = prove
   (`(R:armstate->armstate->bool) s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_ERGA_PLAIN_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* Swap the two regions of a goal nonoverlapping x y (ONCE_REWRITE_TAC does  *)
(* not rewrite with a permutative theorem when the order is not right)       *)

let S2N_ERGA_NONOV_SYM = prove
 (`!(x:int64#num) (y:int64#num). nonoverlapping x y <=> nonoverlapping y x`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM]);;

let S2N_ERGA_FLIP_TAC =
  MATCH_MP_TAC(GEN_ALL(fst(EQ_IMP_RULE(SPEC_ALL S2N_ERGA_NONOV_SYM))));;

(* Bytes of the connection as a number, and the snapshot of the allocator.   *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGA_READ_BYTES = prove
 (`!(a:int64) n X k m s.
     read (memory :> bytes(a,n)) s = X /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         s2n_elp_bytes_gcc13_O2 X k m`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_elp_bytes_gcc13_O2; READ_COMPONENT_COMPOSE;
              READ_BYTES_DIV; READ_BYTES_MOD] THEN
  SUBGOAL_THEN `MIN (n - k) m = m` (fun th -> REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

(* The blocks whose contents are carried are in the owned regions, and the   *)
(* snapshot of the allocator at s0 with them                                 *)

let S2N_ERGA_BLOCKS_CONTAINED = prove
 (`!regions align heap_repr live alloc free (h:H) s blocks.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (!b. MEM b blocks ==> MEM b (live h))
     ==> ALL (\b. EX (contained b) regions) blocks`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL ALLOCATOR_MODEL_LIVE) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_ERGA_SNAP0_TAC =
  S2N_ERGA_SNAPSHOT_TAC `s0:armstate` THEN
  MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                 `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                 `alloc:H->num->int64#H`; `free:H->int64->H`; `h:H`;
                 `s0:armstate`; `blocks:(int64#num)list`]
                S2N_ERGA_BLOCKS_CONTAINED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC;;

(* The bytes of a region of n bytes at a, after the l bytes from the byte k  *)
(* have been replaced by v and the bytes around them are as in c             *)

let S2N_ERGA_SPLICE = prove
 (`!(a:int64) n c k l v s.
     c < 2 EXP (8 * n) /\ k + l <= n /\ v < 2 EXP (8 * l) /\
     read (memory :> bytes(a,k)) s = s2n_elp_bytes_gcc13_O2 c 0 k /\
     read (memory :> bytes(word_add a (word k),l)) s = v /\
     read (memory :> bytes(word_add a (word(k + l)),n - (k + l))) s =
     s2n_elp_bytes_gcc13_O2 c (k + l) (n - (k + l))
     ==> read (memory :> bytes(a,n)) s = s2n_elp_put_gcc13_O2 c k l v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k + (n - k) = n /\ l + (n - (k + l)) = n - k`
   STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  MP_TAC(ISPECL [`a:int64`; `k:num`; `n - k:num`; `read memory (s:armstate)`]
                READ_BYTES_COMBINE) THEN
  MP_TAC(ISPECL [`word_add (a:int64) (word k)`; `l:num`; `n - (k + l):num`;
                 `read memory (s:armstate)`] READ_BYTES_COMBINE) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
                  READ_COMPONENT_COMPOSE] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[s2n_elp_put_gcc13_O2; s2n_elp_bytes_gcc13_O2] THEN
  SUBGOAL_THEN `c DIV 2 EXP (8 * (k + l)) < 2 EXP (8 * (n - (k + l)))`
   ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
    SUBGOAL_THEN `2 EXP (8 * (k + l)) * 2 EXP (8 * (n - (k + l))) =
                  2 EXP (8 * n)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT; MULT_CLAUSES; EXP; DIV_1; ARITH_RULE `8 * 0 = 0`] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; EXP_ADD] THEN CONV_TAC NUM_RING);;

(* The parts of a region of n bytes at a around the l bytes from the byte k  *)

let S2N_ERGA_PIECES_NONOV = prove
 (`!(a:int64) n k l.
     val a + n <= 2 EXP 64 /\ k + l <= n
     ==> nonoverlapping (a,k) (word_add a (word k),l) /\
         nonoverlapping (word_add a (word(k + l)),n - (k + l))
                        (word_add a (word k),l)`,
  REPEAT STRIP_TAC THEN NONOVERLAPPING_TAC);;

let S2N_ERGA_READ_BOUND = prove
 (`!(a:int64) n v s. read (memory :> bytes(a,n)) s = v ==> v < 2 EXP (8 * n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_BOUND]);;

let S2N_ERGA_ENSURES_PHI = prove
 (`!step (P:A->bool) Q C (phi:bool).
     (!s. P s ==> phi) /\ (phi ==> ensures step P Q C)
     ==> ensures step P Q C`,
  REWRITE_TAC[ensures] THEN MESON_TAC[]);;

let S2N_ERGA_ALL_CONTAINED = prove
 (`!(a:int64) n (b:int64) m l.
     contained (a,n) (b,m) /\ ALL (nonoverlapping (b,m)) l
     ==> ALL (nonoverlapping (a,n)) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`c:int64`; `k:num`] THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(b:int64,m:num)` THEN ASM_REWRITE_TAC[] THEN
  S2N_ERGA_FLIP_TAC THEN ASM_SIMP_TAC[]);;

(* MATCH_MP_TAC with S2N_ERGA_ALL_CONTAINED: the region (b,m) that contains  *)
(* the goal's region (the order of the existential variables varies)         *)

let S2N_ERGA_ALLC_TAC b m =
  MATCH_MP_TAC S2N_ERGA_ALL_CONTAINED THEN
  FIRST [MAP_EVERY EXISTS_TAC [b;m]; MAP_EVERY EXISTS_TAC [m;b]];;

(* The window of the callee's stack inside that of the contract              *)

let S2N_ERGA_STACK_CONTAINED = prove
 (`!(sp:int64) sk.
     sk <= 65536
     ==> contained (word_sub sp (word sk),sk)
                   (word_sub sp (word 65536),65536)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC S2N_ERGA_CONTAINED_SUB THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC; ASM_ARITH_TAC; CONV_TAC NUM_REDUCE_CONV]);;

let S2N_ERGA_WIN_NONOV = prove
 (`!(sp:int64) sk (y:int64#num).
     sk <= 65536 /\ nonoverlapping (word_sub sp (word 65536),65536) y
     ==> nonoverlapping (word_sub sp (word sk),sk) y`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(word_sub sp (word 65536):int64,65536)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC S2N_ERGA_STACK_CONTAINED THEN ASM_REWRITE_TAC[];
    S2N_ERGA_FLIP_TAC THEN ASM_REWRITE_TAC[]]);;

let S2N_ERGA_NONOV_SHRINK = prove
 (`!(x:int64#num) (b:int64) m k.
     nonoverlapping x (b,m) /\ k <= m ==> nonoverlapping x (b,k)`,
  REPEAT STRIP_TAC THEN S2N_ERGA_FLIP_TAC THEN
  MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(b:int64,m:num)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let S2N_ERGA_NONOV_DIRECT_TAC =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (MATCH_MP_TAC S2N_ERGA_WIN_NONOV THEN CONJ_TAC THENL
           [ARITH_TAC; FIRST_ASSUM ACCEPT_TAC]);
         (MATCH_MP_TAC S2N_ERGA_WIN_NONOV THEN CONJ_TAC THENL
           [ARITH_TAC;
            MATCH_MP_TAC S2N_ERGA_NONOV_SHRINK THEN EXISTS_TAC `4096` THEN
            CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ARITH_TAC]])];;

let S2N_ERGA_NONOV_TAC =
  FIRST [S2N_ERGA_NONOV_DIRECT_TAC;
         (S2N_ERGA_FLIP_TAC THEN S2N_ERGA_NONOV_DIRECT_TAC);
         NONOVERLAPPING_TAC];;

let S2N_ERGA_CONTAINED_SAME = prove
 (`!(b:int64) k m. k <= m ==> contained (b,k) (b,m)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0] THEN ASM_ARITH_TAC);;

let S2N_ERGA_ALLREG_TAC =
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         (S2N_ERGA_ALLC_TAC `word 0:int64` `4096` THEN CONJ_TAC THENL
           [MATCH_MP_TAC S2N_ERGA_CONTAINED_SAME THEN ARITH_TAC;
            FIRST_ASSUM ACCEPT_TAC]);
         (S2N_ERGA_ALLC_TAC `word_sub stackpointer (word 65536):int64`
                            `65536` THEN CONJ_TAC THENL
           [MATCH_MP_TAC S2N_ERGA_STACK_CONTAINED THEN ARITH_TAC;
            FIRST_ASSUM ACCEPT_TAC])];;

(* Words from the bytes of a region                                          *)

let S2N_ERGA_BYTES_WORD = prove
 (`(!(a:int64) s. read (memory :> bytes64 a) s =
                  word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s. read (memory :> bytes32 a) s =
                  word(read (memory :> bytes(a,4)) s)) /\
   (!(a:int64) s. read (memory :> bytes16 a) s =
                  word(read (memory :> bytes(a,2)) s)) /\
   (!(a:int64) s. read (memory :> bytes8 a) s =
                  word(read (memory :> bytes(a,1)) s))`,
  REWRITE_TAC[bytes64; bytes32; bytes16; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE]);;

(* The frame of a callee inside that of the contract: helpers                *)

let S2N_ERGA_LEFT_ASSOC_CONV = REPEATC(GEN_REWRITE_CONV I [SEQ_ASSOC]);;

let S2N_ERGA_SUBSUMED_SEQ = prove
 (`!(a:A->A->bool) b (c:A->B->bool).
     a subsumed b ==> (a ,, c) subsumed (b ,, c)`,
  REWRITE_TAC[subsumed; seq] THEN MESON_TAC[]);;

let S2N_ERGA_W0 = prove
 (`!s. read W0 s = word_zx (read X0 s)`,
  REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE; READ_ZEROTOP_32]);;
(* ------------------------------------------------------------------------- *)
(* The contents m' of AWS-LC's region at the end of a path, for a goal whose *)
(* last conjunct is  ?m'. read (memory :> bytes(ka,kl)) s = m' /\            *)
(* ko m' = ko mka /\ OUT m': with the fact read ... s = mv and ko mv = ko    *)
(* mka among the assumptions, the conjunct is OUT mv.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_ERGA_GHOST_EX = prove
 (`!(P:num->bool) (kf:num->K) (x:num) (mka:num) (v:num).
     x = v /\ kf v = kf mka
     ==> ((?m'. x = m' /\ kf m' = kf mka /\ P m') <=> P v)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN ASM_MESON_TAC[];
    DISCH_TAC THEN EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[]]);;

let S2N_ERGA_GHOST_M_TAC =
  W(fun (asl,w) ->
    let is_target t =
      is_exists t &&
      (let m',body = dest_exists t in
       is_conj body &&
       (let c1,rest = dest_conj body in
        is_conj rest &&
        (let c2,_ = dest_conj rest in
         is_eq c1 && rand c1 = m' && is_eq c2 && is_comb(lhand c2) &&
         rand(lhand c2) = m'))) in
    let t = find_term is_target w in
    let m',body = dest_exists t in
    let c1,rest = dest_conj body in
    let c2,out = dest_conj rest in
    let x = lhand c1 in
    let kf = rator(lhand c2) and mka = rand(rand c2) in
    let p = mk_abs(m',out) in
    let cands = mapfilter (fun (_,th) ->
        if is_eq(concl th) && lhand(concl th) = x then rand(concl th)
        else failwith "no") asl in
    let try_v v =
      let th = ISPECL [p; kf; x; mka; v] S2N_ERGA_GHOST_EX in
      let ant = lhand(concl th) in
      let ath = TAC_PROOF((asl,ant),ASM_REWRITE_TAC[]) in
      CONV_RULE(DEPTH_CONV BETA_CONV) (MP th ath) in
    let th = tryfind try_v cands in
    let rec conv tm =
      if tm = t then REWR_CONV th tm
      else if is_conj tm then BINOP_CONV conv tm
      else REFL tm in
    CONV_TAC conv);;
