(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_tls13_compute_ecc_shared_secret_spec.ml: the  *)
(* paths are split on the conditions of the postcondition (in the order of   *)
(* the code, the policy pointer abbreviated as in                            *)
(* s2n_server_key_share_send_check_ecdhe_proof.ml, and on the mode) before   *)
(* the simulation; the call of s2n_connection_get_ecc_preferences is         *)
(* simulated by its theorem, with the facts about its stack window derived   *)
(* from those of the stack region, and that of                               *)
(* s2n_ecc_evp_compute_shared_secret_from_params through the heap, with its  *)
(* conditional result split on. The heap helpers are those of                *)
(* s2n_ecc_evp_compute_shared_secret_proof.ml.                               *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_tls13_compute_ecc_shared_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_TLS13_COMPUTE_ECC_SHARED_SECRET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_tls13_compute_ecc_shared_secret"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* The frame with stack regions at symbolic offsets (as in                   *)
(* s2n_ecc_evp_generate_ephemeral_key_proof.ml), in the tactics of           *)
(* utils/alloc_call.ml for the subsumption of frames (ALLOC_SUBSUMED_TAC,    *)
(* ALLOC_REBASE_TAC and ALLOC_FINAL_STATE_TAC, copied with that leaf).       *)
(* ------------------------------------------------------------------------- *)

(* The window of s2n_connection_get_ecc_preferences (16 bytes below the      *)
(* stack pointer) inside the stack region.                                   *)

let S2N_ECCT_TOP16 = prove
 (`!sp:int64 sk.
     (sk + 256) + 48 <= 2 EXP 64
     ==> contained (word_sub sp (word 16),16)
                   (word_sub sp (word(sk + 256)),(sk + 256) + 48)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  SUBGOAL_THEN
   `word_sub (word_sub sp (word 16)) (word_sub sp (word(sk + 256))):int64 =
    word(sk + 240)`
   SUBST1_TAC THENL
   [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `(sk + 240) MOD 2 EXP 64 = sk + 240` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `(sk + 256) + 48 <= 2 EXP 64` THEN
    ARITH_TAC;
    ARITH_TAC]);;

let S2N_ECCT_CONTAINED_TAC =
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
    | _ -> failwith "S2N_ECCT_CONTAINED_TAC");;

let S2N_ECCT_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_ECCT_CONTAINED_TAC ORELSE
     (MATCH_MP_TAC S2N_ECCT_TOP16 THEN FIRST_ASSUM ACCEPT_TAC)) in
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

let S2N_ECCT_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_ECCT_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_ECCT_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_ECCT_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_ECCT_ALLOC_FINAL_STATE_TAC sv =
  ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_ECCT_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_stuffer_alloc_proof.ml (copies of its helpers).                 *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCT_FRAME_SPLIT_CONV =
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

let S2N_ECCT_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_ECCT_FRAME_SPLIT_CONV tm in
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

let S2N_ECCT_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_ECCT_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_ECCT_FINAL_TAC sv =
  S2N_ECCT_IDEMPOT_TAC THEN S2N_ECCT_ALLOC_FINAL_STATE_TAC sv;;

let S2N_ECCT_STACK_BOUND = prove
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

let S2N_ECCT_STACK_NORM_CONV =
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

let S2N_ECCT_SNAPSHOT_TAC sv =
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

let S2N_ECCT_SIDE_TAC =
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

(* word_add (word_add x (word a)) (word b) as word_add x (word(a + b)),      *)
(* the form of the simulation (the callee's fields at offsets of a struct    *)
(* inside the connection)                                                    *)

let S2N_ECCT_ADDR_NORM_CONV =
  let lemma = prove
   (`!x:int64 a b. word_add (word_add x (word a)) (word b) =
                   word_add x (word(a + b))`,
    REWRITE_TAC[WORD_ADD; WORD_ADD_ASSOC]) in
  TOP_DEPTH_CONV
   (REWR_CONV lemma THENC RAND_CONV(RAND_CONV(TRY_CONV NUM_ADD_CONV)));;

let S2N_ECCT_SUB_TAC (execth,subth) =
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
    S2N_ECCT_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_ECCT_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_ECCT_SIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC S2N_ECCT_ADDR_NORM_CONV THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_ECCT_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_ECCT_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* Val forms of the facts that pointers are not NULL, and the implications   *)
(* of a postcondition resolved by the facts (as in                           *)
(* s2n_ecc_evp_compute_shared_secret_proof.ml).                              *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCT_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;

let S2N_ECCT_RESOLVE_TAC =
  REPEAT(FIRST_X_ASSUM(fun th ->
    if is_imp(concl th) && not(is_forall(concl th)) then
      FIRST_ASSUM(fun ath ->
        if concl ath = lhand(concl th) then STRIP_ASSUME_TAC(MP th ath)
        else NO_TAC)
    else NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The window of s2n_connection_get_ecc_preferences (16 bytes below the      *)
(* stack pointer) inside the stack region, and the facts for it; the address *)
(* of its output in the frame is not NULL.                                   *)
(* ------------------------------------------------------------------------- *)

let S2N_ECCT_SUB_NONOV = prove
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

let S2N_ECCT_WINDOW_TAC =
  W(fun (asl,w) ->
    let bth = snd(find (fun (_,th) ->
      concl th = `(sk + 256) + 48 <= 2 EXP 64`) asl) in
    let cth = MATCH_MP (SPEC `stackpointer:int64` S2N_ECCT_TOP16) bth in
    let r1,r2 = CONJ_PAIR S2N_ECCT_SUB_NONOV in
    let reg = `(word_sub stackpointer (word(sk + 256)):int64,
                (sk + 256) + 48)` in
    let fth = CONJUNCT1(ISPECL [`stackpointer:int64`; `sk + 256`; `48`]
                                ALLOC_STACK_CONTAINED) in
    let cs = map (concl o snd) asl in
    let add th = if mem (concl th) cs then ALL_TAC else ASSUME_TAC th in
    let right c th =
      ONCE_REWRITE_RULE[NONOVERLAPPING_SYM]
       (MATCH_MP r1 (CONJ c (ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th))) in
    MAP_EVERY (fun (_,th) ->
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),r),_) when r = reg ->
          add(MATCH_MP r1 (CONJ cth th))
      | Comb(Comb(Const("nonoverlapping",_),_),r) when r = reg ->
          add(right cth th) THEN add(right fth th)
      | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_)
          when r = reg -> add(MATCH_MP r2 (CONJ cth th))
      | _ -> ALL_TAC) asl);;

(* The local and the peer's key of the mode case c (own and peer in place    *)
(* of the two keys of the connection).                                       *)

let S2N_ECCT_MODE_TAC c =
  REPEAT(FIRST_X_ASSUM(fun th ->
    let t = concl th in
    if is_eq t && is_cond(rhs t) &&
       mem (lhs t) [`own:int64`; `peer:int64`]
    then SUBST_ALL_TAC(SYM(REWRITE_RULE[c] th)) else NO_TAC));;

let S2N_ECCT_NZ = prove
 (`!sp:int64 sk.
     nonoverlapping (word_sub sp (word(sk + 256)),(sk + 256) + 48)
                    (word 0,1) /\ (sk + 256) + 48 <= 2 EXP 64
     ==> ~(word_add sp (word 40) = word 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `contained (word_add sp (word 40):int64,1)
                  (word_sub sp (word(sk + 256)),(sk + 256) + 48)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    SUBGOAL_THEN
     `word_sub (word_add sp (word 40)) (word_sub sp (word(sk + 256))):int64 =
      word(sk + 296)`
     SUBST1_TAC THENL
     [REWRITE_TAC[WORD_ADD] THEN CONV_TAC WORD_RULE; ALL_TAC] THEN
    REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
    SUBGOAL_THEN `(sk + 296) MOD 2 EXP 64 = sk + 296` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `(sk + 256) + 48 <= 2 EXP 64` THEN
      ARITH_TAC;
      ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `nonoverlapping (word_add sp (word 40):int64,1) (word 0,1)`
  MP_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1 S2N_ECCT_SUB_NONOV) THEN
    MAP_EVERY EXISTS_TAC [`word_sub sp (word(sk + 256)):int64`;
                          `(sk + 256) + 48`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(q ==> ~p) ==> p ==> ~q`) THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NONOVERLAPPING_CLAUSES; NONOVERLAPPING_MODULO_SIMPLE;
              nonoverlapping_modulo] THEN
  MAP_EVERY EXISTS_TAC [`0`; `0`] THEN REWRITE_TAC[ARITH; CONG_REFL]);;

(* The fields of the connection (the two parameter structs) are not at the   *)
(* address 0.                                                                *)

let S2N_ECCT_NZ2 = prove
 (`!p:int64 n k. nonoverlapping (p,n) (word 0,1) /\ k < n
                 ==> ~(word_add p (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* The proof.                                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_TLS13_COMPUTE_ECC_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
 prove
 (S2N_TLS13_COMPUTE_ECC_SHARED_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_TLS13_COMPUTE_ECC_SHARED_SECRET_GCC13_O2_EXEC in
  let sim th = S2N_SUBROUTINE_SIM_TAC
                (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC, ex, th) in
  let cs = sim S2N_CALCULATE_STACKTRACE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT
  and ep = sim
   S2N_CONNECTION_GET_ECC_PREFERENCES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
  let fp = S2N_ECCT_SUB_TAC
   (ex,
    S2N_ECC_EVP_COMPUTE_SHARED_SECRET_FROM_PARAMS_GCC13_O2_IMAGE_SUBROUTINE_CORRECT)
  in
  let resolve_cond =
    TRY(FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC) in
  let fpcall k =
    W(fun (asl,w) ->
      let s = mk_var("s"^string_of_int(k-1),`:armstate`) in
      let lt = mk_comb(`read (memory :> bytes(ka:int64,kl:num))`,s) in
      let mv = rhs(concl(snd(find (fun (_,th) ->
                 is_eq(concl th) && lhs(concl th) = lt) asl))) in
      fp [`read X0 s`; `read X1 s`; `shared_key:int64`; `blob:num`;
          `scurve:int64`; `own:int64`; `scurve:int64`; `peer:int64`;
          `iana:int16`; `iana:int16`; `g:num`; `k:num`; `pp:byte list`;
          `fips:byte`; mv; `h:H`; `cont:int64#num->num`; `pc:num`;
          `read X30 s`; `read SP s`; `regions:(int64#num)list`; `align:num`;
          `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
          `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`;
          `ff:int64`; `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`;
          `gkf:int64`; `fcf:int64`; `kcf:int64`; `eff:int64`; `cxf:int64`;
          `dif:int64`; `spf:int64`; `dvf:int64`; `cff:int64`; `ka:int64`;
          `kl:num`; `kv:num->int64->kex_obj option`; `ko:num->K`;
          `dh:num->num->byte list->byte list`; `tlsb:int64`; `ea:int64`;
          `el:num`; `ev:num`] k) THEN
    resolve_cond THEN
    W(fun (asl,w) ->
      let x0 = mk_comb(`read X0:armstate->int64`,
                       mk_var("s"^string_of_int k,`:armstate`)) in
      if exists (fun (_,th) -> is_eq(concl th) && lhs(concl th) = x0) asl
      then ALL_TAC else
      (ASM_CASES_TAC (mk_eq(x0,`word 0:int64`)) THEN
       TRY(FIRST_X_ASSUM(fun c -> FIRST_X_ASSUM(fun th ->
         if is_cond(concl th) then
           STRIP_ASSUME_TAC(REWRITE_RULE[c] th) THEN ASSUME_TAC c
         else NO_TAC))))) in
  let run = S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_connection_get_ecc_preferences",
    (fun k -> ep [`conn:int64`; `read X1 s`; `config:int64`;
                  `override:int64`; `cpolicy:int64`; `prefs:int64`;
                  `pc:num`; `read X30 s`; `read SP s`; `tga:int64`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k THEN
              resolve_cond);
    layout "s2n_ecc_evp_compute_shared_secret_from_params", fpcall]) in
  let pc_tac = S2N_PC_TAC[VAL_EQ_0; WORD_SUB_EQ_0; WORD_ZX_ZX_32_64] in
  let rec more n = if n = 0 then ALL_TAC
                   else pc_tac THEN run THEN more (n - 1) in
  let final =
    W(fun (asl,w) -> S2N_ECCT_FINAL_TAC (rand w)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LEFT_EXISTS_AND_THM; RIGHT_EXISTS_AND_THM; UNWIND_THM1;
                UNWIND_THM2] THEN
    REPEAT CONJ_TAC THEN
    TRY(W(fun (asl,w) ->
      let hr = `heap_repr:H->armstate->bool` in
      let v,bod = dest_exists w in
      let sv = rand(find_term (fun t -> is_comb t && is_comb(rator t) &&
                                rator(rator t) = hr && rand(rator t) = v)
                              bod) in
      let hh = find (fun hh -> exists (fun (_,th) ->
                       concl th = list_mk_comb(hr,[hh;sv])) asl)
                    (mapfilter (fun (_,th) -> match concl th with
                       Comb(Comb(hr',hh),s) when hr' = hr && s = sv -> hh
                     | _ -> fail()) asl) in
      EXISTS_TAC hh)) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN
    ASM_REWRITE_TAC[] in
  let path =
    S2N_ECCT_VALS_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_ECCT_SNAPSHOT_TAC `s0:armstate` THEN
    run THEN more 8 THEN final in
  let split t = ASM_CASES_TAC t THEN ASM_REWRITE_TAC[] in
  let resolve t =
    FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = t
      then STRIP_ASSUME_TAC(MP th (ASSUME t)) else NO_TAC) in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `shared_key:int64`; `blob:num`; `config:int64`;
    `override:int64`; `cpolicy:int64`; `prefs:int64`; `scurve:int64`;
    `spkey:int64`; `ccurve:int64`; `cpkey:int64`; `mode:int32`;
    `own:int64`; `peer:int64`; `iana:int16`; `g:num`; `k:num`;
    `pp:byte list`; `fips:byte`; `m:num`; `h:H`; `cont:int64#num->num`;
    `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 48 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
    `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `gkf:int64`;
    `fcf:int64`; `kcf:int64`; `eff:int64`; `cxf:int64`; `dif:int64`;
    `spf:int64`; `dvf:int64`; `cff:int64`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`;
    `dh:num->num->byte list->byte list`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ARITH_RULE `sk + 304 = (sk + 256) + 48`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let rec first k rest acc =
      if k = 0 then acc,rest else
      let c,rest' = CONJ_PAIR rest in first (k - 1) rest' (acc @ [c]) in
    let fs,rest = first 18 th [] in
    MAP_EVERY ASSUME_TAC fs THEN S2N_TLS_CONTRACTS_TAC (el 6 fs) THEN
    STRIP_ASSUME_TAC rest) THEN
  SUBGOAL_THEN `(sk + 256) + 48 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_ECCT_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    if concl th = `nonoverlapping
                    (word_sub stackpointer (word(sk + 256)):int64,
                     (sk + 256) + 48) (word 0,1)`
    then ASSUME_TAC(MATCH_MP S2N_ECCT_NZ
           (CONJ th (ASSUME `(sk + 256) + 48 <= 2 EXP 64`)))
    else NO_TAC) THEN
  split `conn:int64 = word 0` THENL [ALLOC_STACK_TAC THEN path; ALL_TAC] THEN
  resolve `~(conn:int64 = word 0)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)))
  THEN
  FIRST_ASSUM(fun th ->
    if concl th =
       `nonoverlapping (conn:int64,s2n_connection_size:num) (word 0,1)`
    then MAP_EVERY (fun k ->
           ASSUME_TAC(MATCH_MP S2N_ECCT_NZ2 (CONJ th (EQT_ELIM(NUM_LT_CONV
             (mk_binop `(<):num->num->bool` k
                       `s2n_connection_size:num`))))))
         [`s2n_ecdhe_server_curve:num`; `s2n_ecdhe_client_curve:num`]
    else NO_TAC) THEN
  S2N_ECCT_WINDOW_TAC THEN ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 48):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  split `config:int64 = word 0` THENL [path; ALL_TAC] THEN
  resolve `~(config:int64 = word 0)` THEN S2N_ECCT_WINDOW_TAC THEN
  split `override:int64 = word 0 /\ cpolicy:int64 = word 0` THENL
   [path; ALL_TAC] THEN
  resolve `~(override:int64 = word 0 /\ cpolicy:int64 = word 0)` THEN
  ABBREV_TAC `pol:int64 = if override = word 0 then cpolicy else override` THEN
  S2N_ECCT_WINDOW_TAC THEN
  split `prefs:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `scurve:int64 = word 0` THENL [path; ALL_TAC] THEN
  resolve `~(scurve:int64 = word 0)` THEN S2N_ECCT_WINDOW_TAC THEN
  split `ccurve:int64 = word 0` THENL [path; ALL_TAC] THEN
  split `scurve:int64 = ccurve` THENL [ALL_TAC; path] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    concl th = `scurve:int64 = ccurve`)) THEN
  split `mode:int32 = word 1` THENL
   [S2N_ECCT_MODE_TAC (ASSUME `mode:int32 = word 1`);
    S2N_ECCT_MODE_TAC (ASSUME `~(mode:int32 = word 1)`)] THEN
  split `own:int64 = word 0 \/ peer:int64 = word 0` THEN path);;
