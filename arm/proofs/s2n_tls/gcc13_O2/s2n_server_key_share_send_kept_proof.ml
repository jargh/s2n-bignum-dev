(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorems of s2n_server_key_share_send_kept_spec.ml: the      *)
(* statements of s2n_server_key_share_send_spec.ml and of its variants _fl   *)
(* and _live with the 8 bytes at conn + 760 and the 24 bytes at conn + 832   *)
(* kept in the ECDHE case.                                                   *)
(*                                                                           *)
(* THE CORE (S2N_SERVER_KEY_SHARE_SEND_ECDHE_KEPT_...): the statement of the *)
(* FL variant with the new clauses and with the facts that select the ECDHE  *)
(* case among its hypotheses (a connection and a stuffer that are not NULL,  *)
(* a curve, no KEM group, no HelloRetryRequest), proved by the simulation of *)
(* the paths of that case: the check of the connection passes or fails, and  *)
(* after it s2n_ecdhe_parameters_send. The tactics are those of the proof of *)
(* s2n_server_key_share_send_proof.ml (copied with the prefix S2N_KSSK_, and *)
(* with the tactics for the KEM groups, which this file does not use): the   *)
(* two new facts of the precondition (the 8 bytes at conn + 760 are zero and *)
(* the 24 bytes at conn + 832 are ss0) are kept by the simulation across the *)
(* calls of the callees, whose frames do not contain them, and the end of    *)
(* each path closes the two new conjuncts from them.                         *)
(*                                                                           *)
(* THE VARIANTS (FL_KEPT, KEPT and LIVE_KEPT), at the level of ensures with  *)
(* no simulation: the ghosts that select the case are split on (the NULL     *)
(* tests, the group state, the HelloRetryRequest, the curve), the cases      *)
(* other than the ECDHE case follow from the committed theorem of the        *)
(* variant (its precondition is implied by the one of the variant and its    *)
(* postcondition by the postcondition of the variant in those cases) and the *)
(* ECDHE case from the core, with the conjuncts of the FL variant dropped    *)
(* where the variant has none (as in the end of s2n_server_key_share_send_   *)
(* fl_proof.ml). The theorem of the main variant follows from that of the FL *)
(* variant in the same way, with the same hypotheses.                        *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_server_key_share_send_kept_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_SERVER_KEY_SHARE_SEND_KEPT_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_server_key_share_send"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The frame with stack regions at symbolic offsets, the windows of the      *)
(* callees inside the stack region and the calls through the heap (copies of *)
(* the tactics of s2n_kem_send_ciphertext_proof.ml).                         *)
(* ------------------------------------------------------------------------- *)

let S2N_KSSK_CONTAINED_SUB = prove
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

let S2N_KSSK_CONTAINED_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("contained",_),Comb(Comb(Const(",",_),a),m)),
           Comb(Comb(Const(",",_),b),n)) ->
        (match a,b with
           Comb(Comb(Const("word_sub",_),sp),Comb(Const("word",_),k1)),
           Comb(Comb(Const("word_sub",_),sp'),Comb(Const("word",_),k2))
             when sp = sp' && not(is_numeral k1 && is_numeral k2) ->
             MATCH_MP_TAC S2N_KSSK_CONTAINED_SUB THEN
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
    | _ -> failwith "S2N_KSSK_CONTAINED_TAC");;

(* Regions after the write cursor inside the region of the stuffer's data    *)
(* that the frame allows to change                                           *)

let S2N_KSSK_CONTAINED_DATA = prove
 (`!(a:int64) w k n b.
     w + k + n <= b
     ==> contained (word_add a (word(w + k)),n) (word_add a (word w),b - w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_add a (word(w + k))) (word_add a (word w)):int64 =
    word k`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(SPECL [`k:num`; `2 EXP 64`] MOD_LE) THEN ASM_ARITH_TAC);;

let S2N_KSSK_CONTAINED_DATA_TAC =
  MATCH_MP_TAC S2N_KSSK_CONTAINED_DATA THEN
  W(fun (asl,w) ->
    let fs = filter (fun (_,th) ->
      let c = concl th in
      is_binary "<=" c && rand c = `val(bsize:int32)` &&
      not(can (find_term (fun t -> match t with
                 Const("MAX",_) -> true | _ -> false)) c)) asl in
    MAP_EVERY (MP_TAC o snd) fs THEN ARITH_TAC);;

let S2N_KSSK_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_KSSK_CONTAINED_TAC ORELSE
     S2N_KSSK_CONTAINED_DATA_TAC) in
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

let S2N_KSSK_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_KSSK_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_KSSK_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_KSSK_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_KSSK_ALLOC_FINAL_STATE_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_KSSK_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* The windows of the callees inside the stack region (as in                 *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml).                             *)
(* ------------------------------------------------------------------------- *)

let S2N_KSSK_SUB_NONOV = prove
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

let S2N_KSSK_FRAME_SPLIT_CONV =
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

let S2N_KSSK_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_KSSK_FRAME_SPLIT_CONV tm in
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

let S2N_KSSK_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_KSSK_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_KSSK_FINAL_TAC sv =
  S2N_KSSK_IDEMPOT_TAC THEN S2N_KSSK_ALLOC_FINAL_STATE_TAC sv;;

let S2N_KSSK_STACK_BOUND = prove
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

let S2N_KSSK_STACK_NORM_CONV =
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

let S2N_KSSK_SNAPSHOT_TAC sv =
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

let S2N_KSSK_HSIDE_TAC =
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

let S2N_KSSK_SUB_TAC (execth,subth) =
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
    S2N_KSSK_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
        (CONV_RULE(ONCE_DEPTH_CONV S2N_KSSK_STACK_NORM_CONV) th1))) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_KSSK_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_KSSK_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_KSSK_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Small helpers: the val forms of the facts that values are not 0, the      *)
(* zero extensions of the 16-bit lengths, addresses that are not NULL,       *)
(* implications resolved by their antecedents, facts for subregions, and     *)
(* the conditional result of a callee resolved by a split.                   *)
(* ------------------------------------------------------------------------- *)

let S2N_KSSK_VALS_TAC =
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

let S2N_KSSK_ZX_GEN = prove
 (`!x:M word.
     dimindex(:M) <= dimindex(:N)
     ==> (word_zx(word_zx x:N word):P word = word_zx x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD] THEN MATCH_MP_TAC MOD_LT THEN
  MATCH_MP_TAC LTE_TRANS THEN EXISTS_TAC `2 EXP dimindex(:M)` THEN
  ASM_REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ARITH_TAC);;

let S2N_KSSK_ZX16 = prove
 (`(!x:int16. word_zx(word_zx x:int32):int64 = word_zx x) /\
   (!x:int16. word_zx(word_zx x:int64):int32 = word_zx x)`,
  CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC S2N_KSSK_ZX_GEN THEN
  REWRITE_TAC[DIMINDEX_16; DIMINDEX_32; DIMINDEX_64] THEN ARITH_TAC);;

let S2N_KSSK_NZ = prove
 (`!a:int64. nonoverlapping (a,1) (word 0,1) ==> ~(a = word 0)`,
  GEN_TAC THEN MATCH_MP_TAC(TAUT `(q ==> ~p) ==> p ==> ~q`) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; NONOVERLAPPING_MODULO_SIMPLE;
              nonoverlapping_modulo] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN REWRITE_TAC[ARITH; CONG_REFL]);;

let S2N_KSSK_RESOLVE_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
        else NO_TAC)
    else NO_TAC));;

let S2N_KSSK_SUBREGION_TH_TAC cth =
  let r1,r2 = CONJ_PAIR S2N_KSSK_SUB_NONOV in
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

let S2N_KSSK_RESULT_TAC k =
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

let S2N_KSSK_COND_TAC =
  TRY(FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC);;

(* ------------------------------------------------------------------------- *)
(* The frame of a path (with no call through the heap since s0) subsumed by  *)
(* a frame with the stack region at symbolic offsets.                        *)
(* ------------------------------------------------------------------------- *)

let S2N_KSSK_PLAIN_SUBSUMED_TAC =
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
      | _ -> S2N_KSSK_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_KSSK_PLAIN_FRAME_TAC =
  let pth = prove
   (`R s s' ==> R subsumed R' ==> R' s s'`,
    REWRITE_TAC[subsumed] THEN MESON_TAC[]) in
  FIRST_ASSUM
   (MATCH_MP_TAC o MATCH_MP pth o check (maychange_term o concl)) THEN
  REWRITE_TAC[ETA_AX] THEN S2N_KSSK_PLAIN_SUBSUMED_TAC;;

(* ------------------------------------------------------------------------- *)
(* The KEM preferences of check_pq as a predicate of the state (as in        *)
(* s2n_server_key_share_send_check_pq_proof.ml), preserved by a frame that   *)
(* writes the stack and the thread-local block only.                         *)
(* ------------------------------------------------------------------------- *)

let s2n_kssk_prefs_gcc13_O2 = new_definition
 `s2n_kssk_prefs_gcc13_O2 (prefs:int64) (cnt:byte) (groups:int64)
     (g:num->int64) (ids:num->int16) (s:armstate) <=>
    read (memory :> bytes8(word_add prefs
           (word s2n_kem_preferences__tls13_kem_group_count))) s = cnt /\
    read (memory :> bytes64(word_add prefs
           (word s2n_kem_preferences__tls13_kem_groups))) s = groups /\
    (!j. j < val cnt
         ==> read (memory :> bytes64(word_add groups (word(8 * j)))) s =
             g j /\
             read (memory :> bytes16(word_add (g j)
                    (word s2n_kem_group__iana_id))) s = ids j)`;;

let s2n_kssk_frame_gcc13_O2 = new_definition
 `s2n_kssk_frame_gcc13_O2 (stackpointer:int64) (sk:num) (tlsb:int64) =
   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI ,,
   MAYCHANGE [X18; X19; X20; X21; X22; X29; X30; SP] ,,
   MAYCHANGE [memory :> bytes(word_sub stackpointer (word(sk + 288)),
                              (sk + 288) + 64);
              memory :> bytes(tlsb,libs2n_tls_size)]`;;

let S2N_KSSK_READ_FRAME_TAC =
  W(fun (asl,w) ->
    let thl = map snd asl in
    CONV_TAC(COMPONENTS_READ_OVER_WRITE_ORTHOGONAL_CONV
              (NONOVERLAPPING_DRIVERS thl,FILTER_CANONIZE_ASSUMPTIONS thl)));;

let S2N_KSSK_PREFS_PRESERVED = prove
 (`!prefs cnt groups g ids stackpointer sk tlsb.
     ALL (nonoverlapping (prefs,32))
         [word_sub stackpointer (word(sk + 288)),(sk + 288) + 64;
          tlsb,libs2n_tls_size] /\
     (!j. j < val(cnt:byte)
          ==> ALL (nonoverlapping (word_add groups (word(8 * j)),8))
               [word_sub stackpointer (word(sk + 288)),(sk + 288) + 64;
                tlsb,libs2n_tls_size] /\
              ALL (nonoverlapping
                    (word_add (g j) (word s2n_kem_group__iana_id),2))
               [word_sub stackpointer (word(sk + 288)),(sk + 288) + 64;
                tlsb,libs2n_tls_size])
     ==> !s s'.
           s2n_kssk_prefs_gcc13_O2 prefs cnt groups g ids s /\
           s2n_kssk_frame_gcc13_O2 stackpointer sk tlsb s s'
           ==> s2n_kssk_prefs_gcc13_O2 prefs cnt groups g ids s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  REWRITE_TAC[s2n_kssk_frame_gcc13_O2;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [MAYCHANGE; SEQ_ID] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [GSYM SEQ_ASSOC] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_SEQ] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ASSIGNS_THM] THEN
  CONV_TAC(LAND_CONV(TOP_DEPTH_CONV BETA_CONV)) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[s2n_kssk_prefs_gcc13_O2] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [S2N_KSSK_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    S2N_KSSK_READ_FRAME_TAC THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> if is_forall(concl th) &&
      can (find_term (fun t -> is_const t &&
            fst(dest_const t) = "nonoverlapping")) (concl th)
      then MP_TAC(SPEC `j:num` th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `t = (g:num->int64) j` THEN
    S2N_KSSK_READ_FRAME_TAC THEN EXPAND_TAC "t" THEN ASM_SIMP_TAC[]]);;

let S2N_KSSK_PREFS_TAC =
  let fold0 = `s2n_kssk_prefs_gcc13_O2 kprefs cnt groups g ids s0` in
  W(fun (asl,w) ->
    if not(exists (fun (_,th) -> concl th = fold0) asl) then ALL_TAC else
    let s = rand w in
    let tm = list_mk_comb(
      `s2n_kssk_prefs_gcc13_O2 kprefs cnt groups g ids`,[s]) in
    SUBGOAL_THEN tm MP_TAC THENL
     [MP_TAC(SPECL [`kprefs:int64`; `cnt:byte`; `groups:int64`;
                    `g:num->int64`; `ids:num->int16`; `stackpointer:int64`;
                    `sk:num`; `tlsb:int64`] S2N_KSSK_PREFS_PRESERVED) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[ALL] THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[] THEN NO_TAC;
          FIRST_ASSUM ACCEPT_TAC ORELSE (ASM_REWRITE_TAC[] THEN NO_TAC)];
        ALL_TAC] THEN
      DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `s0:armstate` THEN
      CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC;
        REWRITE_TAC[s2n_kssk_frame_gcc13_O2;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
        S2N_KSSK_PLAIN_FRAME_TAC];
      REWRITE_TAC[s2n_kssk_prefs_gcc13_O2] THEN STRIP_TAC]);;
(* ------------------------------------------------------------------------- *)
(* Corollaries of the statements of the two checks with their outcomes       *)
(* merged: the result is 0 if the check passes and -1 otherwise, where the   *)
(* conditions are the predicates below (kept folded during the simulation).  *)
(* ------------------------------------------------------------------------- *)

let s2n_kssk_ecdhe_ok_gcc13_O2 = new_definition
 `s2n_kssk_ecdhe_ok_gcc13_O2 (conn:int64) (config:int64) (override:int64)
     (cpolicy:int64) (prefs:int64) (scurve:int64) (ccurve:int64)
     (cpkey:int64) <=>
    ~(conn = word 0 \/ config = word 0) /\
    ~(override = word 0 /\ cpolicy = word 0) /\
    ~(prefs = word 0 \/ scurve = word 0) /\
    ~(~(ccurve = scurve) \/ cpkey = word 0)`;;

let s2n_kssk_pq_ok_gcc13_O2 = new_definition
 `s2n_kssk_pq_ok_gcc13_O2 (conn:int64) (skg:int64) (skem:int64)
     (config:int64) (override:int64) (cpolicy:int64) (prefs:int64)
     (cnt:byte) (ids:num->int16) (iana:int16) (kgkem:int64) (ckg:int64)
     (ckem:int64) (pklen:int16) (cpkdata:int64) (cpksz:int32) <=>
    ~(conn = word 0 \/ skg = word 0 \/ skem = word 0 \/ config = word 0) /\
    ~(override = word 0 /\ cpolicy = word 0) /\
    ~(prefs = word 0) /\
    ~(~(?j. j < val cnt /\ ids j = iana)) /\
    ~(~(ckg = skg) \/ ~(ckem = kgkem) \/
      ~(cpksz = word_zx pklen) \/ cpkdata = word 0)`;;

let S2N_KSSK_WEAKEN th newq defs =
  let vs,_ = strip_forall(concl th) in
  let th1 = SPECL vs th in
  let h,e = dest_imp(concl th1) in
  let q = rand(rator e) in
  let x = mk_var("s",`:armstate`) in
  let ith = prove
   (mk_forall(x,mk_imp(mk_comb(q,x),mk_comb(newq,x))),
    GEN_TAC THEN BETA_TAC THEN REWRITE_TAC defs THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN SIMP_TAC[]) in
  GENL vs (DISCH h (MATCH_MP ENSURES_POSTCONDITION_THM
                      (CONJ ith (UNDISCH th1))));;

let S2N_KSSK_CHECK_ECDHE =
  S2N_KSSK_WEAKEN
   S2N_SERVER_KEY_SHARE_SEND_CHECK_ECDHE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   `\s. read PC s = returnaddress /\
        read X0 s =
        (if s2n_kssk_ecdhe_ok_gcc13_O2 conn config override cpolicy prefs
              scurve ccurve cpkey
         then word 0 else word 0xffffffff)`
   [s2n_kssk_ecdhe_ok_gcc13_O2];;

let S2N_KSSK_CHECK_PQ =
  S2N_KSSK_WEAKEN
   S2N_SERVER_KEY_SHARE_SEND_CHECK_PQ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   `\s. read PC s = returnaddress /\
        read X0 s =
        (if s2n_kssk_pq_ok_gcc13_O2 conn skg skem config override cpolicy
              prefs cnt ids iana kgkem ckg ckem pklen cpkdata cpksz
         then word 0 else word 0xffffffff)`
   [s2n_kssk_pq_ok_gcc13_O2];;

(* ------------------------------------------------------------------------- *)
(* The stuffer after a write: the write cursor and the high water mark put   *)
(* in the forms word(val wc + n) and word(MAX (val hwm) (val wc + n)), with  *)
(* the val facts from the room in the stuffer (S2N_KSSK_STUFFER_TAC).        *)
(* ------------------------------------------------------------------------- *)

let S2N_KSSK_ADD = prove
 (`!(w:int32) k. word_add w (word k) = word(val w + k)`,
  REWRITE_TAC[WORD_ADD; WORD_VAL]);;

let S2N_KSSK_MAX2 = prove
 (`!a b c. b <= c ==> MAX (MAX a b) c = MAX a c`,
  REWRITE_TAC[MAX] THEN ARITH_TAC);;

let S2N_KSSK_MAX2_CONV tm =
  match tm with
    Comb(Comb(Const("MAX",_),Comb(Comb(Const("MAX",_),a),b)),c) ->
      MATCH_MP (SPECL [a;b;c] S2N_KSSK_MAX2) (ARITH_RULE(mk_binary "<=" (b,c)))
  | _ -> failwith "S2N_KSSK_MAX2_CONV";;

let S2N_KSSK_STUFFER_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let vths = filter (fun th ->
      let c = concl th in
      is_eq c &&
      (match lhs c with
         Comb(Const("val",_),Comb(Const("word",_),_)) -> true
       | _ -> false)) (map snd asl) in
    let targets = map (fun k -> vsubst [s,`s:armstate`]
      (mk_comb(mk_comb(`read:(armstate,int32)component->armstate->int32`,
        mk_comb(mk_comb(`(:>):(armstate,int64->byte)component->
                         (int64->byte,int32)component->
                         (armstate,int32)component`,`memory`),
                mk_comb(`bytes32`,
                  mk_comb(mk_comb(`word_add:int64->int64->int64`,`out:int64`),
                          mk_comb(`word:num->int64`,mk_small_numeral k))))),
               `s:armstate`))) [28;32] in
    let conv = TOP_DEPTH_CONV
                (REWR_CONV S2N_KSSK_ADD ORELSEC
                 GEN_REWRITE_CONV I vths ORELSEC
                 S2N_KSSK_MAX2_CONV) THENC
               REWRITE_CONV[GSYM ADD_ASSOC] THENC
               DEPTH_CONV NUM_ADD_CONV THENC
               TOP_DEPTH_CONV S2N_KSSK_MAX2_CONV in
    RULE_ASSUM_TAC(fun th ->
      let c = concl th in
      if is_eq c && mem (lhs c) targets
      then CONV_RULE(RAND_CONV conv) th else th));;

(* ------------------------------------------------------------------------- *)
(* Bytes read in two parts, and the KeyShareEntry from the group, the length *)
(* that s2n_stuffer_write_vector_size wrote and the key_exchange.            *)
(* ------------------------------------------------------------------------- *)

let S2N_KSSK_BYTELIST_APPEND = prove
 (`!m (a:int64) n s.
     read (memory :> bytelist(a,m + n)) s =
     APPEND (read (memory :> bytelist(a,m)) s)
            (read (memory :> bytelist(word_add a (word m),n)) s)`,
  INDUCT_TAC THEN
  REWRITE_TAC[ADD_CLAUSES; READ_COMPONENT_COMPOSE; bytelist_clauses;
              APPEND; WORD_ADD_0] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[READ_COMPONENT_COMPOSE]) THEN
  ASM_REWRITE_TAC[CONS_11; GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ADD1; ADD_SYM]);;

let S2N_KSSK_ENTRY = prove
 (`!(bdata:int64) w (iana:int16) (l:byte list) n s.
     LENGTH l = n /\
     read (memory :> bytelist(word_add bdata (word w),2)) s =
     tls_u16 iana /\
     read (memory :> bytelist(word_add bdata (word(w + 2)),2)) s =
     tls_uint 2 n /\
     read (memory :> bytelist(word_add bdata (word(w + 4)),n)) s = l
     ==> read (memory :> bytelist(word_add bdata (word w),4 + n)) s =
         tls_key_share_server (iana,l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[tls_key_share_server; tls_key_share_entry; tls_vector] THEN
  REWRITE_TAC[ARITH_RULE `4 + n = 2 + (2 + n)`] THEN
  REWRITE_TAC[S2N_KSSK_BYTELIST_APPEND] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN
  REWRITE_TAC[ARITH_RULE `x + 2 + 2 = x + 4`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_KSSK_APPEND2 = prove
 (`!(a:int64) w (l1:byte list) (l2:byte list) n1 n2 s.
     LENGTH l1 = n1 /\ LENGTH l2 = n2 /\
     read (memory :> bytelist(word_add a (word w),n1)) s = l1 /\
     read (memory :> bytelist(word_add a (word(w + n1)),n2)) s = l2
     ==> read (memory :> bytelist(word_add a (word w),n1 + n2)) s =
         APPEND l1 l2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[S2N_KSSK_BYTELIST_APPEND] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THEN ASM_REWRITE_TAC[]);;

(* s2n_stuffer_write_vector_size for a reservation of 2 bytes (as in         *)
(* s2n_extension_send_proof.ml)                                              *)

let S2N_KSSK_VECTOR_SIZE =
  let th = SPECL [`reservation:int64`; `st:int64`; `rwc:int32`; `word 2:byte`]
             S2N_STUFFER_WRITE_VECTOR_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let nth = prove(`val(word 2:byte) = 2 /\ ~(word 2:byte = word 0) /\
                   (4 < 2 <=> F) /\ 2 EXP (8 * 2) = 65536`,
                  CONV_TAC(DEPTH_CONV WORD_RED_CONV THENC NUM_REDUCE_CONV)) in
  GENL [`reservation:int64`; `st:int64`; `rwc:int32`] (REWRITE_RULE[nth] th);;

(* The 16-bit argument in W1 of s2n_stuffer_write_uint16, from X1            *)

let S2N_KSSK_SUBWORD_ZX = prove
 (`(!x:int16. word_subword (word_zx (word_zx (word_zx x:int32):int64):int32)
                           (0,16) = x) /\
   (!x:int16. word_subword (word_zx (word_zx x:int64):int32) (0,16) = x) /\
   (!x:int16. word_subword (word_zx x:int32) (0,16) = x)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN CONV_TAC WORD_BLAST);;

let S2N_KSSK_U16_TAC =
  W(fun (asl,w) ->
    let s = rand w in
    let x1 = mk_comb(`read X1:armstate->int64`,s) in
    let v = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                lhs(concl th) = x1) asl))) in
    let u = find_term (fun t -> type_of t = `:int16` && is_var t) v in
    SUBGOAL_THEN (vsubst [s,`s:armstate`; u,`u:int16`]
                   `read (W1 :> bottom_16) s = u`) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32; bottom_16; bottomhalf; READ_SUBWORD;
                  DIMINDEX_16] THEN
      ASM_REWRITE_TAC[S2N_KSSK_SUBWORD_ZX; WORD_ZX_ZX; DIMINDEX_16;
                      DIMINDEX_32; DIMINDEX_64; ARITH] THEN
      TRY(CONV_TAC WORD_BLAST) THEN NO_TAC;
      ALL_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The simulation of the paths.                                              *)
(* ------------------------------------------------------------------------- *)

(* The cases of a callee's conditional postcondition that the assumptions    *)
(* do not decide (the encapsulation function, the allocation, the generation *)
(* function), split on during the simulation, after the shared steps         *)

let S2N_KSSK_CASES_TAC =
  let is_read t =
    match t with Comb(Const("read",_),_) -> true | _ -> false in
  let rec tac n (asl,w as g) =
    if n = 0 then ALL_TAC g else
    match filter (fun (_,th) ->
            let c = concl th in
            is_cond c && not(can (find_term is_read) (lhand(rator c)))) asl
    with
      [] -> ALL_TAC g
    | (_,th)::_ ->
        let c = lhand(rator(concl th)) in
        (ASM_CASES_TAC c THEN
         FIRST_X_ASSUM(fun th' ->
           if concl th' = concl th then MP_TAC th' else NO_TAC) THEN
         ASM_REWRITE_TAC[] THEN STRIP_TAC THEN tac (n - 1)) g in
  S2N_KSSK_COND_TAC THEN tac 4;;

(* The block of the secret (after a successful allocation) is apart from     *)
(* what does not overlap the owned regions, so that its contents survive the *)
(* later calls                                                               *)

let S2N_KSSK_BLOCK_TAC k =
  let sk = mk_var("s"^string_of_int k,`:armstate`) in
  let ex = `EX (contained (p:int64,val(ksslen:int16))) regions` in
  W(fun (asl,w) ->
    let model_th = snd(find (fun (_,th) ->
      match strip_comb(concl th) with
        Const("allocator_model",_),_ -> true | _ -> false) asl) in
    let hth = snd(find (fun (_,th) ->
      concl th = vsubst [sk,`s:armstate`]
                   `(heap_repr:H->armstate->bool) h1 s`) asl) in
    let lth = CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model_th hth)) in
    SUBGOAL_THEN ex ASSUME_TAC THENL
     [MP_TAC lth THEN ASM_REWRITE_TAC[ALL] THEN SIMP_TAC[]; ALL_TAC] THEN
    ALLOC_BLOCK_NONOVERLAPPING_TAC ex);;

let S2N_KSSK_RUN_TAC =
  let ex = S2N_SERVER_KEY_SHARE_SEND_KEPT_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and hrr = sim S2N_IS_HELLO_RETRY_MESSAGE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and wu = sim S2N_STUFFER_WRITE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ce = sim S2N_KSSK_CHECK_ECDHE
  and ep = sim S2N_ECDHE_PARAMETERS_SEND_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and cq = sim S2N_KSSK_CHECK_PQ
  and pq = sim S2N_PQ_IS_ENABLED_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ru = sim S2N_STUFFER_RESERVE_UINT16_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and hp = sim
   S2N_SERVER_KEY_SHARE_SEND_HYBRID_PARTIAL_ECC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and vs = sim S2N_KSSK_VECTOR_SIZE in
  let kc = S2N_KSSK_SUB_TAC
   (ex,S2N_KEM_SEND_CIPHERTEXT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
  let cur k = `read (memory :> bytes32(word_add out (word 28))) s`
  and hcur k = `read (memory :> bytes32(word_add out (word 32))) s`
  and fcur k = `read (memory :> bytes8(word_add out (word 36))) s`
  and kcur = `read (memory :> bytes(ka:int64,kl:num)) s` in
  let after = S2N_KSSK_COND_TAC THEN S2N_KSSK_STUFFER_TAC in
  let hrr_call k =
    hrr [`conn:int64`; `sm:int32`; `htype:int32`; `mn:int32`; `hs12:num`;
         `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
         `ea:int64`; `el:num`; `ev:num`] k
  and wu_call k =
    S2N_KSSK_U16_TAC THEN
    W(fun (asl,w) ->
      let s = rand w in
      let x1 = mk_comb(`read X1:armstate->int64`,s) in
      let v = rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                  lhs(concl th) = x1) asl))) in
      let u = find_term (fun t -> type_of t = `:int16` && is_var t) v in
      wu [`out:int64`; u; `bdata:int64`; `bsize:int32`; cur k; hcur k;
          fcur k; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
          `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k) THEN after
  and ce_call k =
    ce [`conn:int64`; `config:int64`; `override:int64`; `cpolicy:int64`;
        `eprefs:int64`; `curve:int64`; `ccurve:int64`; `cpkey:int64`;
        `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`] k THEN S2N_KSSK_COND_TAC
  and ep_call k =
    ep [`word_add conn (word s2n_ecdhe_server_curve):int64`; `out:int64`;
        `curve:int64`; `ciana:int16`; `cgk:int64`; `cnid:int32`; `ccs:byte`;
        `bdata:int64`; `bsize:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
        kcur; `pc:num`; `read X30 s`; `read SP s`; `tga:int64`; `cnf:int64`;
        `pif:int64`; `scf:int64`; `pgf:int64`; `cxf:int64`; `kif:int64`;
        `kgf:int64`; `pff:int64`; `cff:int64`; `mmf:int64`; `gef:int64`;
        `osf:int64`; `sk:num`; `ka:int64`; `kl:num`;
        `kv:num->int64->kex_obj option`; `ko:num->K`;
        `pub:num->num->byte list`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`] k THEN
    S2N_KSSK_CASES_TAC THEN S2N_KSSK_RESULT_TAC k
  and cq_call k =
    S2N_KSSK_PREFS_TAC THEN
    cq [`conn:int64`; `kg:int64`; `skem:int64`; `config:int64`;
        `override:int64`; `cpolicy:int64`; `kprefs:int64`; `cnt:byte`;
        `groups:int64`; `g:num->int64`; `ids:num->int16`; `kgiana:int16`;
        `kgkem:int64`; `ckg:int64`; `ckem:int64`; `pklen:int16`;
        `cpkdata:int64`; `cpksz:int32`; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
    S2N_KSSK_COND_TAC
  and pq_call k = pq [`pc:num`; `read X30 s`] k
  and ru_call k =
    ru [`out:int64`; `word_add stackpointer (word 48):int64`; `bdata:int64`;
        `bsize:int32`; cur k; hcur k; fcur k; `pc:num`; `read X30 s`;
        `read SP s`; `tga:int64`; `msf:int64`; `tlsb:int64`; `ea:int64`;
        `el:num`; `ev:num`] k THEN after
  and kc_call k =
    kc [`out:int64`; `word_add conn (word 776):int64`; `ckem:int64`;
        `enc:int64`; `cpkdata:int64`; `cpksz:int32`; `bdata:int64`;
        `bsize:int32`; cur k; hcur k; fcur k; `knid:int32`; `pklen:int16`;
        `ksslen:int16`; `kctlen:int16`; `pkb:byte list`; kcur; `h:H`;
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
    S2N_KSSK_CASES_TAC THEN S2N_KSSK_RESULT_TAC k THEN S2N_KSSK_CASES_TAC THEN
    TRY(S2N_KSSK_SNAPSHOT_TAC (mk_var("s"^string_of_int k,`:armstate`))) THEN
    TRY(S2N_KSSK_BLOCK_TAC k) THEN S2N_KSSK_STUFFER_TAC
  and hp_call k =
    hp [`conn:int64`; `out:int64`; `hcurve:int64`; `word 0:int64`;
        `hgk:int64`; `hnid:int32`; `hcs:byte`; `bdata:int64`; `bsize:int32`;
        cur k; hcur k; fcur k; kcur; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `cnf:int64`; `pif:int64`; `scf:int64`; `pgf:int64`;
        `cxf:int64`; `kif:int64`; `kgf:int64`; `pff:int64`; `cff:int64`;
        `mmf:int64`; `gef:int64`; `osf:int64`; `sk:num`; `ka:int64`;
        `kl:num`; `kv:num->int64->kex_obj option`; `ko:num->K`;
        `pub:num->num->byte list`; `tlsb:int64`; `ea:int64`; `el:num`;
        `ev:num`] k THEN
    S2N_KSSK_CASES_TAC THEN S2N_KSSK_RESULT_TAC k THEN S2N_KSSK_STUFFER_TAC
  and vs_call k =
    vs [`word_add stackpointer (word 48):int64`; `out:int64`;
        `word(val(wc:int32) + 2):int32`; `bdata:int64`; `bsize:int32`;
        `rc:int32`; cur k; hcur k; `pc:num`; `read X30 s`; `read SP s`;
        `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
    S2N_KSSK_COND_TAC in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_is_hello_retry_message", hrr_call;
    layout "s2n_stuffer_write_uint16", wu_call;
    layout "s2n_server_key_share_send_check_ecdhe", ce_call;
    layout "s2n_ecdhe_parameters_send", ep_call;
    layout "s2n_server_key_share_send_check_pq", cq_call;
    layout "s2n_pq_is_enabled", pq_call;
    layout "s2n_stuffer_reserve_uint16", ru_call;
    layout "s2n_kem_send_ciphertext", kc_call;
    layout "s2n_server_key_share_send_hybrid_partial_ecc", hp_call;
    layout "s2n_stuffer_write_vector_size", vs_call]);;

(* The frame of the function at the top of the stack region: its             *)
(* nonoverlapping facts make the stores of the frame much faster             *)

let S2N_KSSK_FRAME_TOP = prove
 (`!(sp:int64) n. n + 64 <= 2 EXP 64
                  ==> contained (sp,64) (word_sub sp (word n),n + 64)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN `word_sub sp (word_sub sp (word n)):int64 = word n`
   SUBST1_TAC THENL [CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  MP_TAC(SPECL [`n:num`; `2 EXP 64`] MOD_LE) THEN ASM_ARITH_TAC);;

let S2N_KSSK_FRAME_FACTS_TAC =
  W(fun (asl,w) ->
    let bth = snd(find (fun (_,th) ->
      concl th = `(sk + 288) + 64 <= 2 EXP 64`) asl) in
    let cth = MATCH_MP (SPECL [`stackpointer:int64`; `sk + 288`]
                          S2N_KSSK_FRAME_TOP) bth in
    S2N_KSSK_SUBREGION_TH_TAC cth);;

(* The quantified nonoverlapping facts about the KEM preferences, with the   *)
(* window of check_pq in place of the stack region (as its precondition      *)
(* takes them; NONOVERLAPPING_TAC does not work under the quantifier)        *)

let S2N_KSSK_SUB_NONOV_R = prove
 (`!a n b m c k.
     contained (b,m) (a:int64,n) /\ nonoverlapping (c:int64,k) (a,n)
     ==> nonoverlapping (c,k) (b,m)`,
  MESON_TAC[S2N_KSSK_SUB_NONOV; NONOVERLAPPING_SYM]);;

let S2N_KSSK_PREFS_WINDOW_TAC =
  let target =
   `!j. j < val(cnt:byte)
        ==> ALL (nonoverlapping (word_add groups (word(8 * j)),8))
                [word_sub stackpointer (word 64),64;
                 tlsb:int64,libs2n_tls_size] /\
            ALL (nonoverlapping (word_add ((g:num->int64) j) (word 8),2))
                [word_sub stackpointer (word 64),64;
                 tlsb,libs2n_tls_size]` in
  W(fun (asl,w) ->
    let src = snd(find (fun (_,th) ->
      let c = concl th in
      is_forall c && can (find_term ((=) `groups:int64`)) c &&
      can (find_term ((=) `(sk + 288) + 64`)) c) asl) in
    SUBGOAL_THEN target ASSUME_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(MP (SPEC `j:num` src) (ASSUME `j < val(cnt:byte)`)) THEN
      STRIP_TAC THEN REWRITE_TAC[ALL] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC S2N_KSSK_SUB_NONOV_R THEN
      MAP_EVERY EXISTS_TAC
       [`word_sub stackpointer (word(sk + 288)):int64`; `(sk + 288) + 64`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC S2N_KSSK_CONTAINED_SUB THEN
      UNDISCH_TAC `(sk + 288) + 64 <= 2 EXP 64` THEN ARITH_TAC;
      ALL_TAC]);;

let S2N_KSSK_PATH_TAC final =
  let run = S2N_KSSK_RUN_TAC in
  let pc_tac = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64;
                          S2N_KSSK_ZX16; WORD_ZX_0; WORD_SUB_REFL;
                          WORD_SUB_0; BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32;
                          DIMINDEX_64; ARITH] in
  let pcred =
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      RULE_ASSUM_TAC(fun th ->
        let c = concl th in
        if is_eq c && lhand c = pct
        then CONV_RULE(RAND_CONV(DEPTH_CONV WORD_NUM_RED_CONV THENC
                                 REWRITE_CONV[])) th
        else th)) in
  let stage =
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      if exists (fun (_,th) -> let c = concl th in
                   is_eq c && lhand c = pct && is_cond(rand c)) asl
      then pc_tac THEN pcred THEN pc_tac THEN run else ALL_TAC) in
  let fold =
    W(fun (asl,w) ->
      if exists (fun (_,th) -> concl th = `~(kprefs:int64 = word 0)`) asl &&
         exists (fun (_,th) -> concl th = `~(kg:int64 = word 0)`) asl
      then
        SUBGOAL_THEN `s2n_kssk_prefs_gcc13_O2 kprefs cnt groups g ids s0`
         ASSUME_TAC THENL
         [REWRITE_TAC[s2n_kssk_prefs_gcc13_O2] THEN ASM_REWRITE_TAC[];
          ALL_TAC]
      else ALL_TAC) in
  S2N_KSSK_FRAME_FACTS_TAC THEN TRY S2N_KSSK_PREFS_WINDOW_TAC THEN
  MP_TAC(ISPEC `pklen:int16` VAL_BOUND) THEN
  MP_TAC(ISPEC `ksslen:int16` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_16; ARITH] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(word_add stackpointer (word 48):int64 = word 0)`
   ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KSSK_NZ THEN NONOVERLAPPING_TAC; ALL_TAC] THEN
  S2N_KSSK_VALS_TAC THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  ENSURES_INIT_TAC "s0" THEN fold THEN S2N_PCREL_MEMORY_TAC THEN
  S2N_KSSK_SNAPSHOT_TAC `s0:armstate` THEN
  run THEN stage THEN stage THEN stage THEN final;;

let S2N_KSSK_SETUP_TAC =
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `out:int64`; `curve:int64`; `kg:int64`; `sm:int32`;
    `htype:int32`; `mn:int32`; `hs12:num`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `eprefs:int64`; `ccurve:int64`;
    `cpkey:int64`; `ciana:int16`; `cnid:int32`; `ccs:byte`; `cgk:int64`;
    `skem:int64`; `kprefs:int64`; `cnt:byte`; `groups:int64`;
    `g:num->int64`; `ids:num->int16`; `kgiana:int16`; `kgkem:int64`;
    `ckg:int64`; `ckem:int64`; `pklen:int16`; `cpkdata:int64`;
    `cpksz:int32`; `kgcurve:int64`; `kfirst:byte`; `enc:int64`;
    `knid:int32`; `ksslen:int16`; `kctlen:int16`; `pkb:byte list`;
    `hcurve:int64`; `hnid:int32`; `hcs:byte`; `hgk:int64`; `bdata:int64`;
    `bsize:int32`; `rc:int32`; `wc:int32`; `hwm:int32`; `fl:byte`;
    `m:num`; `h:H`; `cont:int64#num->num`; `p:int64`; `h1:H`; `pc:num`;
    `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 64 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `cnf:int64`;
    `pif:int64`; `scf:int64`; `pgf:int64`; `cxf:int64`; `kif:int64`;
    `kgf:int64`; `pff:int64`; `cff:int64`; `gef:int64`; `osf:int64`;
    `nrf:int64`; `enf:int64`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`;
    `pub:num->num->byte list`; `kct:num->byte list->num->byte list`;
    `kss:num->byte list->num->byte list`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`; `ss0:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 352 = (sk + 288) + 64`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let rec first k rest acc =
      if k = 0 then acc,rest else
      let c,rest' = CONJ_PAIR rest in first (k - 1) rest' (acc @ [c]) in
    let fs,rest = first 22 th [] in
    MAP_EVERY ASSUME_TAC fs THEN
    S2N_TLS_CONTRACTS_TAC (el 6 fs) THEN STRIP_ASSUME_TAC rest) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 64):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 288) + 64 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KSSK_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  ALL_TAC;;

let S2N_KSSK_SPLIT_TAC t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[];;

let S2N_KSSK_RESOLVE_IMP_TAC t =
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && lhand(concl th) = t
    then STRIP_ASSUME_TAC(MP th (ASSUME t)) else NO_TAC);;

let S2N_KSSK_NZ_TAC t =
  SUBGOAL_THEN (mk_neg(mk_eq(t,`word 0:int64`))) ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KSSK_NZ THEN NONOVERLAPPING_TAC; ALL_TAC];;

let S2N_KSSK_HRR_TERM =
  `s2n_conn_message_type_gcc13_O2 sm hs12 (val(htype:int32)) (val(mn:int32))
   = HELLO_RETRY_MSG`;;

let S2N_KSSK_OK_ECDHE =
  `s2n_kssk_ecdhe_ok_gcc13_O2 conn config override cpolicy eprefs curve
    ccurve cpkey`;;

let S2N_KSSK_OK_PQ =
  `s2n_kssk_pq_ok_gcc13_O2 conn kg skem config override cpolicy kprefs cnt
    ids kgiana kgkem ckg ckem pklen cpkdata cpksz`;;

(* Facts that follow from a passed check (S2N_KSSK_OK_ECDHE or               *)
(* S2N_KSSK_OK_PQ), with the goal simplified by them                         *)

let S2N_KSSK_DERIVE_TAC okdef okterm t =
  SUBGOAL_THEN t STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o check (fun th -> concl th = okterm)) THEN
    REWRITE_TAC[okdef; TAUT `~(a \/ b) <=> ~a /\ ~b`; NOT_CLAUSES] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[];;

(* The security policy, once it is known not to be NULL                      *)

let S2N_KSSK_POLICY_TAC =
  S2N_KSSK_RESOLVE_IMP_TAC `~(config:int64 = word 0)` THEN
  S2N_KSSK_RESOLVE_IMP_TAC
   `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)` THEN
  ABBREV_TAC `pol = if override:int64 = word 0 then cpolicy else override`;;

(* The room in the stuffer, in the forms that the conditions of the callees  *)
(* take after their cursors are rewritten: from the facts srcs of the        *)
(* precondition, the facts tms                                               *)

let S2N_KSSK_ROOM_TAC srcs tms =
  let th = prove
   (mk_imp(list_mk_conj srcs,list_mk_conj tms),
    STRIP_TAC THEN MP_TAC(ISPEC `bsize:int32` VAL_BOUND) THEN
    MP_TAC(ISPEC `hwm:int32` VAL_BOUND) THEN
    MP_TAC(ISPEC `kctlen:int16` VAL_BOUND) THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_16; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC MOD_LT) THEN
    REWRITE_TAC[MAX] THEN ASM_ARITH_TAC) in
  MP_TAC th THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC];;

let S2N_KSSK_ROOM_KEM_TAC =
  SUBGOAL_THEN `val(wc:int32) + 4 <= val(bsize:int32)` ASSUME_TAC THENL
   [ASM_CASES_TAC `kgcurve:int64 = word(pc + data_s2n_ecc_curve_none)` THEN
    FIRST_X_ASSUM(fun c -> FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = concl c
      then MP_TAC(MP th c) else NO_TAC)) THEN
    TRY(DISCH_THEN(MP_TAC o CONJUNCT1)) THEN ARITH_TAC;
    ALL_TAC] THEN
  S2N_KSSK_ROOM_TAC [`val(wc:int32) + 4 <= val(bsize:int32)`;
                    `val(hwm:int32) <= val(bsize:int32)`]
   [`~(val(bsize:int32) < val(wc:int32) + 2)`;
    `val(wc:int32) <= val(bsize:int32)`;
    `val(word(MAX (val(hwm:int32)) (val(wc:int32) + 2)):int32) =
     MAX (val hwm) (val wc + 2)`];;

let S2N_KSSK_ROOM_PURE_TAC =
  S2N_KSSK_ROOM_TAC
   [`val(wc:int32) + 4 + val(kctlen:int16) <= val(bsize:int32)`;
    `val(hwm:int32) <= val(bsize:int32)`; `val(rc:int32) <= val(wc:int32)`]
   [`~(val(wc:int32) + 4 + val(kctlen:int16) < (val wc + 2) + 2)`;
    `~(val(wc:int32) + 2 < val(rc:int32))`;
    `~(65536 <= ((val(wc:int32) + 4 + val(kctlen:int16)) - (val wc + 2)) - 2)`;
    `((val(wc:int32) + 4 + val(kctlen:int16)) - (val wc + 2)) - 2 =
     val kctlen`;
    `~(65536 <= val(kctlen:int16))`;
    `val(word(val(wc:int32) + 2):int32) = val wc + 2`;
    `val(wc:int32) + 2 <= val(bsize:int32)`;
    `val(word(MAX (val(hwm:int32)) (val(wc:int32) + 4)):int32) =
     MAX (val hwm) (val wc + 4)`;
    `val(word(val(wc:int32) + 4):int32) = val wc + 4`;
    `val(word(val(wc:int32) + 4 + val(kctlen:int16)):int32) =
     val wc + 4 + val kctlen`;
    `~(val(bsize:int32) < (val(wc:int32) + 2) + 2)`;
    `~(val(bsize:int32) < (val(wc:int32) + 4) + val(kctlen:int16))`;
    `val(word(MAX (val(hwm:int32)) (val(wc:int32) + 4 + val(kctlen:int16))):
         int32) =
     MAX (val hwm) (val wc + 4 + val kctlen)`;
    `val(wc:int32) + 4 + val(kctlen:int16) <=
     MAX (val(hwm:int32)) (val wc + 4 + val kctlen)`;
    `MAX (val(hwm:int32)) (val(wc:int32) + 4 + val(kctlen:int16)) <=
     val(bsize:int32)`];;

let S2N_KSSK_ROOM_HYBRID_TAC =
  S2N_KSSK_ROOM_TAC
   [`val(wc:int32) + 4 + val(kctlen:int16) + val(hcs:byte) <=
     val(bsize:int32)`;
    `val(hwm:int32) <= val(bsize:int32)`; `val(rc:int32) <= val(wc:int32)`;
    `val(kctlen:int16) + val(hcs:byte) < 65536`]
   [`~(val(wc:int32) + 4 + val(kctlen:int16) + val(hcs:byte) <
       (val wc + 2) + 2)`;
    `~(val(wc:int32) + 4 + val(hcs:byte) + val(kctlen:int16) <
       (val wc + 2) + 2)`;
    `~(val(wc:int32) + 2 < val(rc:int32))`;
    `~(65536 <= ((val(wc:int32) + 4 + val(kctlen:int16) + val(hcs:byte)) -
                 (val wc + 2)) - 2)`;
    `~(65536 <= ((val(wc:int32) + 4 + val(hcs:byte) + val(kctlen:int16)) -
                 (val wc + 2)) - 2)`;
    `((val(wc:int32) + 4 + val(kctlen:int16) + val(hcs:byte)) -
      (val wc + 2)) - 2 = val kctlen + val hcs`;
    `((val(wc:int32) + 4 + val(hcs:byte) + val(kctlen:int16)) -
      (val wc + 2)) - 2 = val hcs + val kctlen`;
    `~(65536 <= val(kctlen:int16) + val(hcs:byte))`;
    `~(65536 <= val(hcs:byte) + val(kctlen:int16))`;
    `val(word(val(wc:int32) + 2):int32) = val wc + 2`;
    `val(wc:int32) + 2 <= val(bsize:int32)`;
    `val(word(MAX (val(hwm:int32)) (val(wc:int32) + 4)):int32) =
     MAX (val hwm) (val wc + 4)`;
    `val(word(val(wc:int32) + 4):int32) = val wc + 4`;
    `val(word(val(wc:int32) + 4 + val(kctlen:int16)):int32) =
     val wc + 4 + val kctlen`;
    `val(word(val(wc:int32) + 4 + val(hcs:byte)):int32) =
     val wc + 4 + val hcs`;
    `val(word(val(wc:int32) + 4 + val(kctlen:int16) + val(hcs:byte)):int32) =
     val wc + 4 + val kctlen + val hcs`;
    `val(word(val(wc:int32) + 4 + val(hcs:byte) + val(kctlen:int16)):int32) =
     val wc + 4 + val hcs + val kctlen`;
    `~(val(bsize:int32) < (val(wc:int32) + 2) + 2)`;
    `~(val(bsize:int32) < (val(wc:int32) + 4) + val(kctlen:int16))`;
    `~(val(bsize:int32) <
       (val(wc:int32) + 4 + val(hcs:byte)) + val(kctlen:int16))`;
    `(val(wc:int32) + 4 + val(kctlen:int16)) + val(hcs:byte) <=
     val(bsize:int32)`;
    `(val(wc:int32) + 4) + val(hcs:byte) <= val(bsize:int32)`;
    `val(wc:int32) + 4 + val(hcs:byte) <= val(bsize:int32)`;
    `val(word(MAX (val(hwm:int32)) (val(wc:int32) + 4 + val(hcs:byte))):
         int32) =
     MAX (val hwm) (val wc + 4 + val hcs)`;
    `val(word(MAX (val(hwm:int32)) (val(wc:int32) + 4 + val(kctlen:int16))):
         int32) =
     MAX (val hwm) (val wc + 4 + val kctlen)`;
    `val(word(MAX (val(hwm:int32))
                  (val(wc:int32) + 4 + val(kctlen:int16) + val(hcs:byte))):
         int32) =
     MAX (val hwm) (val wc + 4 + val kctlen + val hcs)`;
    `val(word(MAX (val(hwm:int32))
                  (val(wc:int32) + 4 + val(hcs:byte) + val(kctlen:int16))):
         int32) =
     MAX (val hwm) (val wc + 4 + val hcs + val kctlen)`;
    `val(wc:int32) + 4 + val(kctlen:int16) + val(hcs:byte) <=
     MAX (val(hwm:int32)) (val wc + 4 + val kctlen + val hcs)`;
    `val(wc:int32) + 4 + val(hcs:byte) + val(kctlen:int16) <=
     MAX (val(hwm:int32)) (val wc + 4 + val hcs + val kctlen)`;
    `MAX (val(hwm:int32)) (val(wc:int32) + 4 + val(kctlen:int16) +
                           val(hcs:byte)) <= val(bsize:int32)`;
    `MAX (val(hwm:int32)) (val(wc:int32) + 4 + val(hcs:byte) +
                           val(kctlen:int16)) <= val(bsize:int32)`];;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the frame and the snapshot of the allocator, then the  *)
(* postcondition: the changes of AWS-LC's objects composed, the witnesses    *)
(* (the state of the allocator, the new key, the randomness and the private  *)
(* key), and the bytes of the KeyShareEntry from their pieces.               *)
(* ------------------------------------------------------------------------- *)

let S2N_KSSK_COMPOSE_P0 = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m p m1 m2.
     evp_kex_frame kv ko m p m1 /\ evp_kex_frame kv ko m1 (word 0) m2
     ==> evp_kex_frame kv ko m p m2 /\
         (!q. ~(q = word 0) ==> kv m2 q = kv m1 q)`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let S2N_KSSK_COMPOSE_0P = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m p m1 m2.
     evp_kex_frame kv ko m (word 0) m1 /\ evp_kex_frame kv ko m1 p m2
     ==> evp_kex_frame kv ko m p m2 /\
         (!q. ~(q = word 0) ==> kv m1 q = kv m q)`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let S2N_KSSK_COMPOSE_TAC =
  W(fun (asl,w) ->
    let frames = mapfilter (fun (_,th) ->
      match strip_comb(concl th) with
        Const("evp_kex_frame",_),[_;_;_;_;_] -> th
      | _ -> fail()) asl in
    let comp lem = mapfilter (fun th1 -> tryfind (fun th2 ->
                     MATCH_MP lem (CONJ th1 th2)) frames) frames in
    MAP_EVERY STRIP_ASSUME_TAC
     (comp S2N_KSSK_COMPOSE_P0 @ comp S2N_KSSK_COMPOSE_0P));;

let s2n_kssk_witness asl v =
  let ty = type_of v in
  let cs = map (concl o snd) asl in
  let name = fst(dest_var v) in
  let base = String.sub name 0
    (try String.index name '\'' with Not_found -> String.length name) in
  if ty = `:H` then
    find (fun t -> type_of t = ty)
     (mapfilter (fun c -> match c with
        Comb(Comb(Var("heap_repr",_),hh),_) -> hh | _ -> fail()) cs)
  else if base = "pk" then
    (try find (fun t -> t <> `word 0:int64`)
           (mapfilter (fun c -> match strip_comb c with
              Const("evp_kex_frame",_),[_;_;_;p;_] -> p | _ -> fail()) cs)
     with Failure _ -> `word 0:int64`)
  else if ty = `:num` && base = "x" then
    hd(mapfilter (fun c -> match c with
        Comb(Comb(Const("=",_),Comb(Const("LENGTH",_),
             Comb(Comb(Comb(Var("kct",_),_),_),x))),_) -> x
      | _ -> fail()) cs)
  else if ty = `:num` && base = "k" then
    (try hd(mapfilter (fun c -> match c with
        Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),_),_)),
             Comb(Const("SOME",_),Comb(Const("Kex_pkey",_),
               Comb(Comb(Const("Evp_pkey_pair",_),_),k)))) -> k
      | _ -> fail()) cs)
     with Failure _ -> `0`)
  else failwith "s2n_kssk_witness";;

let S2N_KSSK_EXISTS_TAC =
  REPEAT(W(fun (asl,w) ->
    let v,_ = dest_exists w in EXISTS_TAC (s2n_kssk_witness asl v)));;

(* A value kv m x of AWS-LC's objects from that at another state of the      *)
(* region, through the composed frames (!q. ~(q = word 0) ==> kv m1 q =      *)
(* kv m q)                                                                   *)

let S2N_KSSK_KV_TAC =
  W(fun (asl,w) ->
    match w with
      Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),_),x)),_) ->
        let eqs = mapfilter (fun (_,th) ->
            let th' = SPEC x th in
            let c = concl th' in
            if is_imp c &&
               (match rand c with
                  Comb(Comb(Const("=",_),Comb(Comb(Var("kv",_),_),_)),_) ->
                    true
                | _ -> false)
            then MP th' (snd(find (fun (_,a) -> concl a = lhand c) asl))
            else fail()) asl in
        FIRST (map (fun eq ->
          (REWRITE_TAC[GSYM eq] THEN ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
          (REWRITE_TAC[eq] THEN ASM_REWRITE_TAC[] THEN NO_TAC)) eqs)
    | _ -> NO_TAC);;

let S2N_KSSK_END_TAC =
  W(fun (asl,w) -> S2N_KSSK_FINAL_TAC (rand w)) THEN
  ASM_REWRITE_TAC[] THEN
  S2N_KSSK_COMPOSE_TAC THEN S2N_KSSK_RESOLVE_TAC THEN
  CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
  REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
              UNWIND_THM2; EVP_KEX_FRAME_REFL; GSYM ADD_ASSOC;
              tls_key_share_hello_retry_request; s2n_kss_ke_gcc13_O2;
              LENGTH_APPEND] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_AND_EXISTS_THM; RIGHT_AND_EXISTS_THM] THEN
  TRY S2N_KSSK_EXISTS_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  TRY(ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(MATCH_MP_TAC S2N_KSSK_ENTRY THEN ASM_REWRITE_TAC[LENGTH_APPEND] THEN
      TRY(MATCH_MP_TAC S2N_KSSK_APPEND2 THEN
          ASM_REWRITE_TAC[GSYM ADD_ASSOC]) THEN NO_TAC) THEN
  TRY(S2N_KSSK_EXISTS_TAC THEN ASM_REWRITE_TAC[EVP_KEX_FRAME_REFL] THEN
      NO_TAC) THEN
  TRY S2N_KSSK_KV_TAC;;

(* ------------------------------------------------------------------------- *)
(* The core: the paths of an ECDHE curve (the check that fails or passes     *)
(* and, after it, s2n_ecdhe_parameters_send), as the paths of the proof of   *)
(* s2n_server_key_share_send_proof.ml. The facts that select the case are    *)
(* hypotheses: the postcondition is the ECDHE case after one rewrite.        *)
(* ------------------------------------------------------------------------- *)

let S2N_KSSK_ECDHE_TAC final =
  let path = S2N_KSSK_PATH_TAC final
  and split = S2N_KSSK_SPLIT_TAC and resolve = S2N_KSSK_RESOLVE_IMP_TAC in
  let nsplit t = ASM_CASES_TAC (mk_neg t) THEN ASM_REWRITE_TAC[] in
  let policy tail =
    nsplit `config:int64 = word 0` THENL
     [resolve `~(config:int64 = word 0)` THEN
      nsplit `override:int64 = word 0 /\ cpolicy:int64 = word 0` THENL
       [resolve `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)` THEN
        ABBREV_TAC `pol = if override:int64 = word 0 then cpolicy
                          else override` THEN
        tail;
        tail];
      tail] in
  S2N_KSSK_SETUP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) &&
       lhand(concl th) = `~(conn:int64 = word 0) /\ ~(out:int64 = word 0)`
    then STRIP_ASSUME_TAC(MP th (CONJ (ASSUME `~(conn:int64 = word 0)`)
                                      (ASSUME `~(out:int64 = word 0)`)))
    else NO_TAC) THEN
  resolve `~(curve:int64 = word 0)` THEN
  S2N_KSSK_ROOM_TAC
   [`val(wc:int32) + 4 + val(ccs:byte) <= val(bsize:int32)`]
   [`~(val(bsize:int32) < val(wc:int32) + 2)`;
    `val(wc:int32) <= val(bsize:int32)`] THEN
  S2N_KSSK_NZ_TAC `word_add conn (word s2n_ecdhe_server_curve):int64` THEN
  split S2N_KSSK_OK_ECDHE THENL
   [S2N_KSSK_DERIVE_TAC s2n_kssk_ecdhe_ok_gcc13_O2 S2N_KSSK_OK_ECDHE
     `~(config:int64 = word 0) /\
      ~(override:int64 = word 0 /\ cpolicy:int64 = word 0)` THEN
    S2N_KSSK_POLICY_TAC THEN path;
    policy path];;

let S2N_SERVER_KEY_SHARE_SEND_ECDHE_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = prove
 (S2N_SERVER_KEY_SHARE_SEND_ECDHE_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_KSSK_ECDHE_TAC S2N_KSSK_END_TAC);;

(* ------------------------------------------------------------------------- *)
(* The variants. The postcondition of a variant is that of the theorem it    *)
(* is derived from, with the conjuncts of the FL variant dropped where the   *)
(* statement has none (a conjunct at the end of a conjunction): the same     *)
(* tactic as S2N_KSSF_DROP_TAC of s2n_server_key_share_send_fl_proof.ml.     *)
(* ------------------------------------------------------------------------- *)

let rec S2N_KSSK_DROP_TAC (asl,w as g) =
  let a,b = dest_imp w in
  if aconv a b then DISCH_THEN ACCEPT_TAC g
  else if is_cond a && is_cond b then
    (MATCH_MP_TAC MONO_COND THEN CONJ_TAC THEN S2N_KSSK_DROP_TAC) g
  else if is_exists a && is_exists b then
    (MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN BETA_TAC THEN
     S2N_KSSK_DROP_TAC) g
  else if is_conj a && is_conj b then
    (MATCH_MP_TAC MONO_AND THEN CONJ_TAC THEN S2N_KSSK_DROP_TAC) g
  else if is_conj a then DISCH_THEN(ACCEPT_TAC o CONJUNCT1) g
  else failwith "S2N_KSSK_DROP_TAC";;


(* ------------------------------------------------------------------------- *)
(* A variant from its committed theorem (the cases other than the ECDHE      *)
(* case: the NULL tests, the group state, the HelloRetryRequest and the KEM  *)
(* group, whose postconditions are those of the committed theorem) and the   *)
(* core (the ECDHE case): the ghosts that decide the case are split on at    *)
(* the level of ensures. The precondition of a variant has one conjunct more *)
(* than that of the committed theorem and its postcondition is that of the   *)
(* committed theorem in the cases that the core does not cover.              *)
(* ------------------------------------------------------------------------- *)

let S2N_KSSK_REPLACE_TAC th =
  let _,args = strip_comb(concl th) in
  MATCH_MP_TAC ENSURES_PREPOSTCONDITION_THM THEN
  MAP_EVERY EXISTS_TAC [el 1 args; el 2 args] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN BETA_TAC THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    GEN_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC[];
    ACCEPT_TAC th];;

let S2N_KSSK_VARIANT_TAC old core drop =
  let kg0 = `kg:int64 = word 0` in
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun hth ->
    let hcs = CONJUNCTS hth in
    let oth = MP (SPEC_ALL old) hth in
    let old_case = S2N_KSSK_REPLACE_TAC oth in
    ASM_CASES_TAC `conn:int64 = word 0 \/ out:int64 = word 0` THENL
     [old_case; ALL_TAC] THEN
    ASM_CASES_TAC `(curve:int64 = word 0 <=> kg:int64 = word 0)` THENL
     [old_case; ALL_TAC] THEN
    ASM_CASES_TAC S2N_KSSK_HRR_TERM THENL
     [old_case; ALL_TAC] THEN
    ASM_CASES_TAC `curve:int64 = word 0` THENL
     [old_case; ALL_TAC] THEN
    MAP_EVERY ASSUME_TAC hcs THEN
    SUBGOAL_THEN kg0 ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
        `~(curve:int64 = word 0 <=> kg:int64 = word 0)`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~(conn:int64 = word 0) /\ ~(out:int64 = word 0)`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th =
        `~(conn:int64 = word 0 \/ out:int64 = word 0)`)) THEN
      REWRITE_TAC[DE_MORGAN_THM];
      ALL_TAC] THEN
    MP_TAC(SPEC_ALL core) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN
      FIRST [FIRST_ASSUM ACCEPT_TAC;
             FIRST_ASSUM(fun h ->
               MP_TAC h THEN REWRITE_TAC[ASSUME kg0] THEN NO_TAC)];
      ALL_TAC] THEN
    DISCH_THEN(fun cth ->
      if not drop then ACCEPT_TAC cth else
      let _,args = strip_comb(concl cth) in
      MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN
      EXISTS_TAC (el 2 args) THEN
      CONJ_TAC THENL
       [GEN_TAC THEN BETA_TAC THEN S2N_KSSK_DROP_TAC;
        ACCEPT_TAC cth]));;

let S2N_SERVER_KEY_SHARE_SEND_FL_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = prove
 (S2N_SERVER_KEY_SHARE_SEND_FL_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_KSSK_VARIANT_TAC
   S2N_SERVER_KEY_SHARE_SEND_FL_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   S2N_SERVER_KEY_SHARE_SEND_ECDHE_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   false);;

(* The statement of the main variant from that of the FL variant: its      *)
(* postcondition has no clause on the flags byte, the hypotheses are the   *)
(* same.                                                                   *)

let S2N_SERVER_KEY_SHARE_SEND_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  let th =
    S2N_SERVER_KEY_SHARE_SEND_FL_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let vs,bod = strip_forall (concl th) in
  let q = el 2 (snd(strip_comb(snd(dest_imp bod)))) in
  prove(S2N_SERVER_KEY_SHARE_SEND_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
    MAP_EVERY X_GEN_TAC vs THEN DISCH_TAC THEN
    MATCH_MP_TAC ENSURES_POSTCONDITION_THM THEN EXISTS_TAC q THEN
    CONJ_TAC THENL
     [GEN_TAC THEN BETA_TAC THEN S2N_KSSK_DROP_TAC;
      MP_TAC(SPECL vs th) THEN ASM_REWRITE_TAC[]]);;

let S2N_SERVER_KEY_SHARE_SEND_LIVE_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
 = prove
 (S2N_SERVER_KEY_SHARE_SEND_LIVE_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  S2N_KSSK_VARIANT_TAC
   S2N_SERVER_KEY_SHARE_SEND_LIVE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   S2N_SERVER_KEY_SHARE_SEND_ECDHE_KEPT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
   true);;
