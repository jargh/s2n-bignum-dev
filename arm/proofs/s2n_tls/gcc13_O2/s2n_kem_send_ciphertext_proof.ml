(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_kem_send_ciphertext_spec.ml: the NULL tests,  *)
(* the room in the stuffer and its data pointer, and then the cases of       *)
(* s2n_kem_encapsulate (the encapsulation function, the size of the public   *)
(* key and the allocation) are split on before the simulation, which         *)
(* S2N_RUN_TAC does, with the stuffer functions (s2n_stuffer_raw_write in a  *)
(* form with the 16-bit length) by their theorems and s2n_kem_encapsulate    *)
(* through the heap (the tactics of s2n_kem_encapsulate_proof.ml, copied     *)
(* with the prefix S2N_KSC_); its result is split on after the call.         *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_kem_send_ciphertext_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_KEM_SEND_CIPHERTEXT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_kem_send_ciphertext"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The frame with stack regions at symbolic offsets, the windows of the      *)
(* callees inside the stack region and the calls through the heap (copies of *)
(* the tactics of s2n_ecc_evp_compute_shared_secret_proof.ml).               *)
(* ------------------------------------------------------------------------- *)

let S2N_KSC_CONTAINED_SUB = prove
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

let S2N_KSC_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        (match a,b with
           Comb(Comb(Const("word_sub",_),sp),Comb(Const("word",_),k1)),
           Comb(Comb(Const("word_sub",_),sp'),Comb(Const("word",_),k2))
             when sp = sp' && not(is_numeral k1 && is_numeral k2) ->
             MATCH_MP_TAC S2N_KSC_CONTAINED_SUB THEN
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
    | _ -> failwith "S2N_KSC_CONTAINED_TAC");;

let S2N_KSC_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_KSC_CONTAINED_TAC) in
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

let S2N_KSC_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_KSC_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_KSC_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_KSC_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_KSC_ALLOC_FINAL_STATE_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_KSC_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees inside the stack region (as in                 *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_KSC_SUB_NONOV = prove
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

let S2N_KSC_SUBREGION_TAC (b,m) (a,n) d =
  let cth = prove
   (list_mk_comb(`contained:int64#num->int64#num->bool`,
                 [mk_pair(b,m); mk_pair(a,n)]),
    MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    SUBGOAL_THEN (mk_eq(list_mk_icomb "word_sub" [b;a],
                        mk_comb(`word:num->int64`,mk_small_numeral d)))
     SUBST1_TAC THENL
     [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ARITH_TAC) in
  let r1,r2 = CONJ_PAIR S2N_KSC_SUB_NONOV in
  let reg = mk_pair(a,n) in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    match concl th with
      Comb(Comb(Const("nonoverlapping",_),r),_) when r = reg ->
        ASSUME_TAC(MATCH_MP r1 (CONJ cth th))
    | Comb(Comb(Const("nonoverlapping",_),_),r) when r = reg ->
        ASSUME_TAC(ONCE_REWRITE_RULE[NONOVERLAPPING_SYM]
          (MATCH_MP r1 (CONJ cth (ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th))))
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_)
        when r = reg ->
        ASSUME_TAC(MATCH_MP r2 (CONJ cth th))
    | _ -> ALL_TAC) ths);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_stuffer_alloc_proof.ml (copies of its helpers).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_KSC_FRAME_SPLIT_CONV =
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

let S2N_KSC_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_KSC_FRAME_SPLIT_CONV tm in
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

let S2N_KSC_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_KSC_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_KSC_FINAL_TAC sv =
  S2N_KSC_IDEMPOT_TAC THEN S2N_KSC_ALLOC_FINAL_STATE_TAC sv;;

let S2N_KSC_STACK_BOUND = prove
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

let S2N_KSC_STACK_NORM_CONV =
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

let S2N_KSC_SNAPSHOT_TAC sv =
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

let S2N_KSC_HSIDE_TAC =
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
   ASM_MESON_TAC[] ORELSE
   (PRINT_GOAL_TAC THEN FAIL_TAC "SIDE_TAC"));;

(* SUB_TAC (execth,subth) ilist n: the call of the function of subth after   *)
(* the bl (or blr) at step n - 1, with the arguments ilist of subth (in      *)
(* which s is the state before the call)                                     *)

let S2N_KSC_SUB_TAC (execth,subth) =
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
    S2N_KSC_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(ONCE_DEPTH_CONV S2N_KSC_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_KSC_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_KSC_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_KSC_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Small helpers: the val forms of the facts that values are not 0, the      *)
(* zero extensions of the 16-bit lengths, the address of the blob of the     *)
(* secret is not NULL, W1 as the zero-extended length for s2n_alloc, and the *)
(* conditional result of a callee resolved by a split.                       *)
(* ------------------------------------------------------------------------- *)

let S2N_KSC_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) &&
         (let z = rand(dest_neg c) in
          z = `word 0:int64` || z = `word 0:int32` || z = `word 0:int16`)
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;

let S2N_KSC_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_KSC_ZX16 = prove
 (`(!x:int16. word_zx(word_zx x:int32):int64 = word_zx x) /\
   (!x:int16. word_zx(word_zx x:int64):int32 = word_zx x)`,
  CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC S2N_KSC_ZX_GEN THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_KSC_VAL_ZX16 = prove
 (`!x:int16. val(word_zx x:int64) = val x /\ val(word_zx x:int32) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_16; DIMINDEX_32;
                           DIMINDEX_64] THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  MP_TAC(ISPEC `x:int16` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_16] THEN
  ARITH_TAC);;

let S2N_KSC_NZ = prove
 (`!a:int64. nonoverlapping (a,1) (word 0,1) ==> ~(a = word 0)`,
  GEN_TAC THEN MATCH_MP_TAC(TAUT `(q ==> ~p) ==> p ==> ~q`) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; NONOVERLAPPING_MODULO_SIMPLE;
              nonoverlapping_modulo] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN REWRITE_TAC[ARITH; CONG_REFL]);;

(* The fields of the blob of the secret, at params + 56, in the form of the  *)
(* statement                                                                 *)

let S2N_KSC_BLOB_ADDR = prove
 (`!params:int64.
     word_add (word_add params (word 56)) (word 8) =
     word_add params (word 64) /\
     word_add (word_add params (word 56)) (word 12) =
     word_add params (word 68) /\
     word_add (word_add params (word 56)) (word 16) =
     word_add params (word 72)`,
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  CONV_TAC(DEPTH_CONV NUM_RED_CONV) THEN REWRITE_TAC[]);;

let S2N_KSC_RESOLVE_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
        else NO_TAC)
    else NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The 16-bit length of the ciphertext: the W registers of the calls, the    *)
(* cursor after s2n_stuffer_raw_write, and the theorem of that function with *)
(* the length given as a 16-bit value.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_KSC_ADD_ZX16 = prove
 (`!(w:int32) (c:int16). word_add w (word_zx c) = word(val w + val c)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_ADD; VAL_WORD; S2N_KSC_VAL_ZX16]);;

let S2N_KSC_RAW_WRITE =
  let th = SPECL [`stuffer:int64`; `word_zx(c:int16):int32`]
             S2N_STUFFER_RAW_WRITE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  GEN `stuffer:int64` (GEN `c:int16`
   (REWRITE_RULE[S2N_KSC_VAL_ZX16; S2N_KSC_ADD_ZX16] th));;

let S2N_KSC_WREG_TAC wreg k =
  let sv = mk_var("s"^string_of_int k,`:armstate`) in
  RULE_ASSUM_TAC(REWRITE_RULE[CONJUNCT1 S2N_KSC_ZX16]) THEN
  SUBGOAL_THEN (vsubst [sv,`s:armstate`]
    (mk_eq(mk_comb(mk_comb(`read:(armstate,int32)component->armstate->int32`,
                           wreg),`s:armstate`),
           `word_zx(ctlen:int16):int32`))) ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32] THEN
    ASM_REWRITE_TAC[CONJUNCT2 S2N_KSC_ZX16];
    ALL_TAC];;

(* The address of the ciphertext in the stuffer is not NULL                  *)

let S2N_KSC_DATA_NZ = prove
 (`!(bdata:int64) (bsize:int32) (wc:int32) (ctlen:int16).
     ~(bdata = word 0) /\ val bdata + val bsize <= 2 EXP 64 /\
     val wc + val ctlen <= val bsize /\ ~(val ctlen = 0)
     ==> ~(word_add bdata (word(val wc)) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ_0; VAL_WORD_ADD; VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(ISPEC `wc:int32` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_32] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `val(wc:int32) MOD 2 EXP 64 = val wc` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `val(wc:int32) < 2 EXP 32` THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(val(bdata:int64) + val(wc:int32)) MOD 2 EXP 64 =
                val bdata + val wc` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN
    MAP_EVERY UNDISCH_TAC
     [`val(bdata:int64) + val(bsize:int32) <= 2 EXP 64`;
      `val(wc:int32) + val(ctlen:int16) <= val(bsize:int32)`;
      `~(val(ctlen:int16) = 0)`] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `~(bdata:int64 = word 0)` THEN REWRITE_TAC[GSYM VAL_EQ_0] THEN
  ARITH_TAC);;

(* A stack region at the top of a bigger one                                 *)

let S2N_KSC_STACK_TOP = prove
 (`!(sp:int64) k n. k <= n /\ n <= 2 EXP 64
                    ==> contained (word_sub sp (word k),k)
                                  (word_sub sp (word n),n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub (word_sub sp (word k)) (word_sub sp (word n)) =
                (word(n - k):int64)` SUBST1_TAC THENL
   [REWRITE_TAC[WORD_RULE
     `word_sub (word_sub sp (word k)) (word_sub sp (word n)):int64 =
      word_sub (word n) (word k)`] THEN
    ASM_SIMP_TAC[WORD_SUB];
    ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(SPECL [`n - k:num`; `2 EXP 64`] MOD_LE) THEN ASM_ARITH_TAC);;

let S2N_KSC_SUBREGION_TH_TAC cth =
  let r1,r2 = CONJ_PAIR S2N_KSC_SUB_NONOV in
  let reg = rand(concl cth) in
  ASSUM_LIST(fun ths -> MAP_EVERY (fun th ->
    match concl th with
      Comb(Comb(Const("nonoverlapping",_),r),_) when r = reg ->
        ASSUME_TAC(MATCH_MP r1 (CONJ cth th))
    | Comb(Comb(Const("nonoverlapping",_),_),r) when r = reg ->
        ASSUME_TAC(ONCE_REWRITE_RULE[NONOVERLAPPING_SYM]
          (MATCH_MP r1 (CONJ cth (ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th))))
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_)
        when r = reg ->
        ASSUME_TAC(MATCH_MP r2 (CONJ cth th))
    | _ -> ALL_TAC) ths);;

(* A split on the result of a callee whose postcondition is a conditional    *)
(* on X0 = 0                                                                 *)

let S2N_KSC_RESULT_TAC k =
  let x0 = mk_comb(`read X0:armstate->int64`,
                   mk_var("s"^string_of_int k,`:armstate`)) in
  W(fun (asl,w) ->
    if exists (fun (_,th) -> is_eq(concl th) && lhs(concl th) = x0) asl
    then ALL_TAC else
    ASM_CASES_TAC (mk_eq(x0,`word 0:int64`)) THEN
    FIRST_X_ASSUM(fun c -> FIRST_X_ASSUM(fun th ->
      if is_cond(concl th) then
        STRIP_ASSUME_TAC(REWRITE_RULE[c] th) THEN ASSUME_TAC c
      else NO_TAC)));;

let S2N_KSC_COND_TAC =
  TRY(FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_KSC_RUN_TAC =
  let ex = S2N_KEM_SEND_CIPHERTEXT_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and rw = sim S2N_KSC_RAW_WRITE
  and bi = sim S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let ke = S2N_KSC_SUB_TAC
   (ex,S2N_KEM_ENCAPSULATE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let rw_call k =
    S2N_KSC_WREG_TAC `W1` (k - 1) THEN
    rw [`out:int64`; `ctlen:int16`; `bdata:int64`; `bsize:int32`;
        `wc:int32`; `hwm:int32`; `fl:byte`; `pc:num`; `read X30 s`;
        `read SP s`; `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`] k THEN
    S2N_KSC_COND_TAC
  and bi_call k =
    S2N_KSC_WREG_TAC `W2` (k - 1) THEN
    bi [`word_add stackpointer (word 40):int64`; `read X1 s`;
        `word_zx(ctlen:int16):int32`; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
    S2N_KSC_COND_TAC
  and ke_call k =
    ke [`params:int64`; `word_add stackpointer (word 40):int64`;
        `kem:int64`; `enc:int64`; `pkdata:int64`; `pksz:int32`;
        `word_add bdata (word(val(wc:int32))):int64`;
        `word_zx(ctlen:int16):int32`; `nid:int32`; `pklen:int16`;
        `sslen:int16`; `ctlen:int16`; `pkb:byte list`; `m:num`; `h:H`;
        `cont:int64#num->num`; `p:int64`; `h1:H`; `pc:num`; `read X30 s`;
        `read SP s`; `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`;
        `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`;
        `nrf:int64`; `cxf:int64`; `enf:int64`; `cff:int64`; `pff:int64`;
        `ka:int64`; `kl:num`; `kv:num->int64->kex_obj option`;
        `ko:num->K`; `kct:num->byte list->num->byte list`;
        `kss:num->byte list->num->byte list`; `tlsb:int64`; `ea:int64`;
        `el:num`; `ev:num`] k THEN
    S2N_KSC_COND_TAC THEN S2N_KSC_RESULT_TAC k in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_stuffer_raw_write", rw_call;
    layout "s2n_blob_init", bi_call;
    layout "s2n_kem_encapsulate", ke_call]);;

let S2N_KSC_PATH_TAC final =
  let run = S2N_KSC_RUN_TAC in
  let pc_tac = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64;
                          S2N_KSC_ZX16] in
  S2N_KSC_VALS_TAC THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_KSC_SNAPSHOT_TAC `s0:armstate` THEN
  run THEN TRY(pc_tac THEN run) THEN TRY(pc_tac THEN run) THEN
  TRY(pc_tac THEN run) THEN final;;

let S2N_KSC_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`out:int64`; `params:int64`; `kem:int64`; `enc:int64`; `pkdata:int64`;
    `pksz:int32`; `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`;
    `fl:byte`; `nid:int32`; `pklen:int16`; `sslen:int16`; `ctlen:int16`;
    `pkb:byte list`; `m:num`; `h:H`; `cont:int64#num->num`; `p:int64`;
    `h1:H`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `nrf:int64`;
    `cxf:int64`; `enf:int64`; `cff:int64`; `pff:int64`; `ka:int64`;
    `kl:num`; `kv:num->int64->kex_obj option`; `ko:num->K`;
    `kct:num->byte list->num->byte list`;
    `kss:num->byte list->num->byte list`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 288 = (sk + 224) + 64`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let rec first k rest acc =
      if k = 0 then acc,rest else
      let c,rest' = CONJ_PAIR rest in first (k - 1) rest' (acc @ [c]) in
    let fs,rest = first 14 th [] in
    MAP_EVERY ASSUME_TAC fs THEN
    S2N_TLS_CONTRACTS_TAC (el 6 fs) THEN STRIP_ASSUME_TAC rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 64):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 224) + 64 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KSC_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let bth = snd(find (fun (_,th) ->
      concl th = `(sk + 224) + 64 <= 2 EXP 64`) asl) in
    let top k =
      MATCH_MP (SPECL [`stackpointer:int64`; mk_small_numeral k; `sk + 224`]
                  S2N_KSC_STACK_TOP)
       (MP (ARITH_RULE(mk_imp(concl bth,
          mk_conj(mk_binary "<=" (mk_small_numeral k,`sk + 224`),
                  `sk + 224 <= 2 EXP 64`)))) bth) in
    S2N_KSC_SUBREGION_TH_TAC (top 112) THEN
    S2N_KSC_SUBREGION_TH_TAC (top 16)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  SUBGOAL_THEN `~(word_add stackpointer (word 40):int64 = word 0)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KSC_NZ THEN NONOVERLAPPING_TAC; ALL_TAC];;

let S2N_KSC_SPLIT_TAC t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[];;

let S2N_KSC_RESOLVE_IMP_TAC t =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = t
    then STRIP_ASSUME_TAC(MP th (ASSUME t)) else NO_TAC);;

(* The end of a path: the frame and the snapshot, then the postcondition,    *)
(* with the randomness of the encapsulation as the witness.                  *)

let S2N_KSC_END_TAC =
  W(fun (asl,w) -> S2N_KSC_FINAL_TAC (rand w)) THEN
  ASM_REWRITE_TAC[] THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
              UNWIND_THM2; EVP_KEX_FRAME_REFL] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [ASM_REWRITE_TAC[] THEN NO_TAC;
    W(fun (asl,w) ->
      let x = fst(dest_exists w) in
      let xs = mapfilter (fun (_,th) -> match concl th with
          Comb(Comb(Const("=",_),Comb(Const("LENGTH",_),
               Comb(_,x'))),_) when type_of x' = type_of x -> x'
        | _ -> fail()) asl in
      EXISTS_TAC (hd xs)) THEN ASM_REWRITE_TAC[] THEN NO_TAC];;

let S2N_KSC_MAIN_TAC final =
  let path = S2N_KSC_PATH_TAC final
  and split = S2N_KSC_SPLIT_TAC and resolve = S2N_KSC_RESOLVE_IMP_TAC in
  let calls =
    split `enc:int64 = word 0` THENL
     [path;
      resolve `~(enc:int64 = word 0)` THEN
      split `pksz:int32 = word_zx(pklen:int16)` THENL
       [split `p:int64 = word 0` THENL [path; path]; path]] in
  let room =
    split `val(bsize:int32) < val(wc:int32) + val(ctlen:int16)` THENL
     [path;
      SUBGOAL_THEN `val(wc:int32) + val(ctlen:int16) <= val(bsize:int32)`
       ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      split `bdata:int64 = word 0` THENL
       [path;
        SUBGOAL_THEN `~(word_add bdata (word(val(wc:int32))):int64 = word 0)`
         ASSUME_TAC THENL
         [MATCH_MP_TAC S2N_KSC_DATA_NZ THEN
          EXISTS_TAC `bsize:int32` THEN EXISTS_TAC `ctlen:int16` THEN
          ASM_REWRITE_TAC[VAL_EQ_0];
          ALL_TAC] THEN
        calls]] in
  S2N_KSC_SETUP_TAC THEN
  split `out:int64 = word 0` THENL
   [path;
    resolve `~(out:int64 = word 0)` THEN
    split `params:int64 = word 0` THENL
     [path;
      resolve `~(params:int64 = word 0)` THEN
      SUBGOAL_THEN `~(word_add params (word 56):int64 = word 0)`
       ASSUME_TAC THENL
       [MATCH_MP_TAC S2N_KSC_NZ THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
      split `kem:int64 = word 0` THENL
       [path;
        resolve `~(kem:int64 = word 0)` THEN
        SUBGOAL_THEN `~(word_zx(ctlen:int16):int32 = word 0)` ASSUME_TAC THENL
         [REWRITE_TAC[GSYM VAL_EQ_0; S2N_KSC_VAL_ZX16] THEN
          ASM_REWRITE_TAC[VAL_EQ_0];
          ALL_TAC] THEN
        split `pkdata:int64 = word 0` THENL [path; room]]]];;

let S2N_KEM_SEND_CIPHERTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_KEM_SEND_CIPHERTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_KSC_MAIN_TAC S2N_KSC_END_TAC);;
