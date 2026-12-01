(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_connection_wipe_all_keyshares_spec.ml: the    *)
(* error report for a NULL conn, and the four calls: s2n_ecc_evp_params_free *)
(* twice (through S2N_WAK_SIM_TAC, which keeps the stack region in the form  *)
(* of the frame) and s2n_kem_group_free twice (through the heap tactics of   *)
(* s2n_client_hello_free_raw_message_proof.ml, copied from FRAME_SPLIT_CONV  *)
(* to LIVE_FREE), with the contents of the live blocks that stay live as the *)
(* list bl of their theorems. Before each call the key's precondition comes  *)
(* from the frames of the earlier frees (S2N_WAK_KEY_TAC); the facts about   *)
(* the blobs in the live blocks after the first s2n_kem_group_free are       *)
(* proved before the simulation, in the forms that the call instances take.  *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_connection_wipe_all_keyshares_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_CONNECTION_WIPE_ALL_KEYSHARES_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC
   ["s2n_connection_wipe_all_keyshares"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap, with the tactics of utils/alloc_call.ml, adapted  *)
(* as in s2n_client_hello_free_raw_message_proof.ml.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_WAK_FRAME_SPLIT_CONV =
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

let S2N_WAK_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_WAK_FRAME_SPLIT_CONV tm in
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

let S2N_WAK_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_WAK_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_WAK_FINAL_TAC sv =
  S2N_WAK_IDEMPOT_TAC THEN ALLOC_FINAL_STATE_TAC sv;;

let S2N_WAK_STACK_BOUND = prove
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

let S2N_WAK_STACK_NORM_CONV =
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

let S2N_WAK_SNAPSHOT_TAC sv =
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

let S2N_WAK_SIDE_TAC =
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

let S2N_WAK_SUB_TAC (execth,subth) =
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
    S2N_WAK_IDEMPOT_TAC THEN
    ALLOC_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_WAK_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_WAK_SIDE_TAC; ALL_TAC]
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
    TRY(S2N_WAK_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;


(* ------------------------------------------------------------------------- *)
(* The live blocks after free h p and that they are in the owned regions (as *)
(* in s2n_free_without_wipe_proof.ml).                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_WAK_LIVE_FREE = prove
 (`!regions align heap_repr live alloc free (h:H) s p.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ (p = word 0 \/ ?n. MEM (p,n) (live h))
     ==> live(free h p) = FILTER (\(q,n). ~(q = p)) (live h) /\
         ALL (\b. EX (contained b) regions) (live(free h p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                `alloc:H->num->int64#H`; `free:H->int64->H`;
                `h:H`; `s:armstate`] ALLOCATOR_MODEL_LIVE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(live:H->(int64#num)list) (free (h:H) (p:int64)) =
    FILTER (\(q,n). ~(q = p)) (live h)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2 o CONJUNCT2 o
      CONJUNCT2 o REWRITE_RULE[allocator_model]) THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[ALL_FILTER] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (term_match []
        `ALL (\b. EX (contained b) (regions:(int64#num)list))
             (l:(int64#num)list)`) (concl th))) THEN
    MATCH_MP_TAC MONO_ALL THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* S2N_SUBROUTINE_SIM_TAC of utils/s2n_tls.ml, with the addresses relative   *)
(* to registers normalized in the precondition and postcondition but not in  *)
(* the frame, so that the stack region keeps the form that the frame of the  *)
(* caller contains (ALLOC_CONTAINED_TAC); as in                              *)
(* s2n_kem_group_free_proof.ml.                                              *)
(* ------------------------------------------------------------------------- *)

let S2N_WAK_SIM_TAC (lenth,execth,subth) =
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
            "S2N_WAK_SIM_TAC: could not discharge the precondition"));;

(* ------------------------------------------------------------------------- *)
(* Lemmas: the keys after the frees, the blobs in the filtered live blocks,  *)
(* FILTER and ALL, and the parameters not at NULL.                           *)
(* ------------------------------------------------------------------------- *)

let S2N_WAK_KEY_KEEP = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m p m'.
     evp_kex_frame kv ko m p m'
     ==> !q. (q = word 0 \/ ?v. kv m q = SOME(Kex_pkey v)) /\
             (p = word 0 \/ ~(p = q))
             ==> (q = word 0 \/ ?v. kv m' q = SOME(Kex_pkey v))`,
  REWRITE_TAC[evp_kex_frame] THEN MESON_TAC[]);;

let S2N_WAK_KEYS_FRAME = prove
 (`!(kv:num->int64->kex_obj option) (ko:num->K) m m1 m2 m3 m4 k1 k2 k3 k4.
     evp_kex_frame kv ko m k1 m1 /\ evp_kex_frame kv ko m1 k2 m2 /\
     evp_kex_frame kv ko m2 k3 m3 /\ evp_kex_frame kv ko m3 k4 m4 /\
     (~(k1 = word 0) ==> kv m1 k1 = NONE) /\
     (~(k2 = word 0) ==> kv m2 k2 = NONE) /\
     (~(k3 = word 0) ==> kv m3 k3 = NONE) /\
     (~(k4 = word 0) ==> kv m4 k4 = NONE) /\
     PAIRWISE (\p q. p = word 0 \/ ~(p = q)) [k1; k2; k3; k4]
     ==> s2n_evp_keys_frame kv ko m [k1; k2; k3; k4] m4`,
  REWRITE_TAC[evp_kex_frame; s2n_evp_keys_frame; PAIRWISE; ALL; MEM] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  ASM_MESON_TAC[]);;

let S2N_WAK_FREEABLE_FILTER = prove
 (`!l v ds. s2n_blob_freeable l v /\
            (s2n_blobv_data v = word 0 \/ ~MEM (s2n_blobv_data v) ds)
            ==> s2n_blob_freeable (FILTER (\(q,n). ~MEM q ds) l) v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[s2n_blob_freeable; MEM_FILTER] THEN
  CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[]);;

let S2N_WAK_FILTER_FILTER = prove
 (`!(P:A->bool) Q l. FILTER P (FILTER Q l) = FILTER (\x. Q x /\ P x) l`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER] THEN
  ASM_CASES_TAC `(Q:A->bool) h` THEN ASM_REWRITE_TAC[FILTER] THEN
  ASM_CASES_TAC `(P:A->bool) h` THEN ASM_REWRITE_TAC[]);;

let S2N_WAK_ALL_SUBLIST = prove
 (`!(P:A->bool) l l'. ALL P l /\ (!x. MEM x l' ==> MEM x l) ==> ALL P l'`,
  REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[]);;

let S2N_WAK_NZ = prove
 (`!p:int64 n k. nonoverlapping (p,n) (word 0,1) /\ k < n
                 ==> ~(word_add p (word k) = word 0)`,
  REWRITE_TAC[NONOVERLAPPING] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `0`] THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* The list of the live blocks that stay live, as in the statement           *)

let s2n_wak_bl =
  `FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data [b1; b2; b3; b4; b5; b6]))
          ((live:H->(int64#num)list) h)`;;

(* ------------------------------------------------------------------------- *)
(* The calls. S2N_WAK_KEY_TAC proves k = word 0 \/ ?v. kv M k = SOME ...     *)
(* from the same fact for the contents before the frees whose frames lead to *)
(* M; the handlers take the parameters by the address in X0.                 *)
(* ------------------------------------------------------------------------- *)

let rec S2N_WAK_KEY_TAC (asl,w as g) =
  (FIRST_ASSUM(fun th -> if aconv (concl th) w then ACCEPT_TAC th
                         else NO_TAC) ORELSE
   (fun g ->
     let mm = rand(rator(lhand(snd(dest_exists(rand w))))) in
     let fr = snd(find (fun (_,th) -> match concl th with
         Comb(Comb(Comb(Comb(Comb(Const("evp_kex_frame",_),_),_),_),_),m')
           -> m' = mm
       | _ -> false) asl) in
     (MATCH_MP_TAC (MATCH_MP S2N_WAK_KEY_KEEP fr) THEN
      CONJ_TAC THENL [S2N_WAK_KEY_TAC; FIRST_ASSUM ACCEPT_TAC]) g)) g;;

(* Offsets from a register folded: word_add (word_add x (word a)) (word b)   *)
(* as word_add x (word(a + b))                                               *)

let S2N_WAK_ADDR_CONV =
  REWRITE_CONV[GSYM WORD_ADD_ASSOC] THENC REWRITE_CONV[GSYM WORD_ADD] THENC
  DEPTH_CONV NUM_ADD_CONV;;

let S2N_WAK_VALUE asl c sv =
  rhs(concl(snd(find (fun (_,th) ->
    is_eq(concl th) && lhand(concl th) = mk_comb(c,sv)) asl)));;

let S2N_WAK_KEYGOAL k mm =
  vsubst [k,`k:int64`; mm,`mm:num`]
   `k = word 0 \/
    ?v. (kv:num->int64->kex_obj option) mm k = SOME(Kex_pkey v)`;;

let S2N_WAK_ECC_TAC k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let x0 = S2N_WAK_VALUE asl `read X0` sv in
    let off = dest_small_numeral(rand(rand x0)) in
    let key = assoc off [600,`k1:int64`; 648,`k2:int64`] in
    let mm = S2N_WAK_VALUE asl `read (memory :> bytes(ka:int64,kl:num))` sv in
    let th = CONV_RULE(ONCE_DEPTH_CONV S2N_WAK_STACK_NORM_CONV)
      (SPECL [x0; key; mm; `pc:num`; S2N_WAK_VALUE asl `read X30` sv;
              S2N_WAK_VALUE asl `read SP` sv; `pff:int64`; `sk:num`;
              `ka:int64`; `kl:num`; `kv:num->int64->kex_obj option`;
              `ko:num->K`; `ea:int64`; `el:num`; `ev:num`]
             S2N_ECC_EVP_PARAMS_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
    SUBGOAL_THEN (S2N_WAK_KEYGOAL key mm) ASSUME_TAC THENL
     [S2N_WAK_KEY_TAC; ALL_TAC] THEN
    S2N_WAK_SIM_TAC
     (LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC,
      S2N_CONNECTION_WIPE_ALL_KEYSHARES_GCC13_O2_EXEC, th) [] k);;

let S2N_WAK_KGF_TAC k =
  let sv = mk_var("s"^string_of_int(k-1),`:armstate`) in
  W(fun (asl,w) ->
    let x0 = S2N_WAK_VALUE asl `read X0` sv in
    let off = dest_small_numeral(rand(rand x0)) in
    let bs,key =
      assoc off [664,([`b1:num`; `b2:num`; `b3:num`],`k3:int64`);
                 768,([`b4:num`; `b5:num`; `b6:num`],`k4:int64`)] in
    let mm = S2N_WAK_VALUE asl `read (memory :> bytes(ka:int64,kl:num))` sv in
    let hh = match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
        Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),_),_)
          -> hh
      | _ -> failwith "S2N_WAK_KGF_TAC" in
    SUBGOAL_THEN (S2N_WAK_KEYGOAL key mm) ASSUME_TAC THENL
     [S2N_WAK_KEY_TAC; ALL_TAC] THEN
    let th = CONV_RULE(RAND_CONV(ONCE_DEPTH_CONV S2N_WAK_STACK_NORM_CONV THENC
                                 S2N_WAK_ADDR_CONV))
      (SPECL ([x0] @ bs @
       [key; s2n_wak_bl; mm; hh; `cont:int64#num->num`; `pc:num`;
        S2N_WAK_VALUE asl `read X30` sv; S2N_WAK_VALUE asl `read SP` sv;
        `regions:(int64#num)list`; `align:num`;
        `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
        `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
        `tga:int64`; `msf:int64`; `pff:int64`; `ka:int64`; `kl:num`;
        `kv:num->int64->kex_obj option`; `ko:num->K`; `tlsb:int64`;
        `ea:int64`; `el:num`; `ev:num`])
       S2N_KEM_GROUP_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT) in
    S2N_WAK_SUB_TAC
     (S2N_CONNECTION_WIPE_ALL_KEYSHARES_GCC13_O2_EXEC, th) [] k);;

let S2N_CONNECTION_WIPE_ALL_KEYSHARES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT =
  prove
 (S2N_CONNECTION_WIPE_ALL_KEYSHARES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let ex = S2N_CONNECTION_WIPE_ALL_KEYSHARES_GCC13_O2_EXEC in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let prep =
    ALLOC_STACK_TAC THEN
    SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 144):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `sk + 144 <= 2 EXP 64` ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_WAK_STACK_BOUND THEN
      MAP_EVERY EXISTS_TAC
       [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
      ASM_REWRITE_TAC[ARITH_EQ];
      ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    MP_TAC(SPECL [`regions:(int64#num)list`; `align:num`;
                  `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                  `alloc:H->num->int64#H`; `free:H->int64->H`;
                  `h:H`; `s0:armstate`] ALLOCATOR_MODEL_LIVE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     (mk_comb(`ALL (\b. EX (contained b) (regions:(int64#num)list))`,
              s2n_wak_bl))
    ASSUME_TAC THENL
     [MATCH_MP_TAC S2N_WAK_ALL_SUBLIST THEN
      EXISTS_TAC `(live:H->(int64#num)list) h` THEN
      ASM_REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[];
      ALL_TAC] THEN
    S2N_WAK_SNAPSHOT_TAC `s0:armstate` in
  MAP_EVERY X_GEN_TAC
   [`conn:int64`; `k1:int64`; `k2:int64`; `k3:int64`; `k4:int64`;
    `b1:num`; `b2:num`; `b3:num`; `b4:num`; `b5:num`; `b6:num`; `m:num`;
    `h:H`; `cont:int64#num->num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 144 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `ff:int64`; `sk:num`;
    `tga:int64`; `msf:int64`; `pff:int64`; `ka:int64`; `kl:num`;
    `kv:num->int64->kex_obj option`; `ko:num->K`; `tlsb:int64`; `ea:int64`;
    `el:num`; `ev:num`] THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; C_ARGUMENTS] THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let model,rest = CONJ_PAIR rest in
    let fc,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    let msc,rest = CONJ_PAIR rest in
    let pfc,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC model THEN ASSUME_TAC fc THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    ASSUME_TAC msc THEN ASSUME_TAC pfc THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  ASM_CASES_TAC `conn:int64 = word 0` THENL
   [(* A NULL conn: the error report *)
    ASM_REWRITE_TAC[] THEN prep THEN
    S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
                      (fun k -> cs [`pc:num`; `read X30 s`] k)]) THEN
    W(fun (asl,w) -> S2N_WAK_FINAL_TAC (rand w)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_imp(concl th) && lhand(concl th) = `~(conn:int64 = word 0)`)) THEN
  ASM_REWRITE_TAC[s2n_evp_keys_freeable; PAIRWISE; ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  (* The parameters not at NULL *)
  SUBGOAL_THEN `~(val(conn:int64) = 0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
  MAP_EVERY (fun k ->
    FIRST_ASSUM(fun th ->
      if concl th = `nonoverlapping (word_add conn (word 592):int64,440)
                                    (word 0,1)`
      then ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_WAK_ADDR_CONV)
             (MATCH_MP S2N_WAK_NZ (CONJ th (EQT_ELIM(NUM_LT_CONV
               (mk_binop `(<):num->num->bool` (mk_small_numeral k)
                         `440`))))))
      else NO_TAC)) [72; 176] THEN
  (* The blobs, in the forms of the instances of s2n_kem_group_free *)
  SUBGOAL_THEN
   (list_mk_conj
     [mk_forall(`x:int64#num`,
        mk_imp(mk_comb(`MEM (x:int64#num)`,s2n_wak_bl),
               `MEM (x:int64#num) ((live:H->(int64#num)list) h)`));
      mk_comb(`ALL (\x:int64#num. ~MEM (FST x)
                      (MAP s2n_blobv_data [b1; b2; b3]))`,s2n_wak_bl);
      mk_comb(`ALL (\x:int64#num. ~MEM (FST x)
                      (MAP s2n_blobv_data [b4; b5; b6]))`,s2n_wak_bl);
      mk_forall(`x:int64#num`,
        mk_imp(mk_comb(`MEM (x:int64#num)`,s2n_wak_bl),
               `MEM (x:int64#num)
                 (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data [b1; b2; b3]))
                         ((live:H->(int64#num)list) h))`))])
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER; FORALL_PAIR_THM] THEN
    CONV_TAC(ONCE_DEPTH_CONV GEN_BETA_CONV) THEN
    REWRITE_TAC[MAP; MEM; FST] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o check (fun th ->
    match concl th with
      Comb(Const("s2n_blobs_distinct",_),_) -> true
    | _ -> false)) THEN
  REWRITE_TAC[s2n_blobs_distinct; PAIRWISE; ALL] THEN
  DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN
   `s2n_blobs_distinct [b1; b2; b3] /\ s2n_blobs_distinct [b4; b5; b6] /\
    ALL (s2n_blob_freeable
          (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data [b1; b2; b3]))
                  ((live:H->(int64#num)list) h)))
        [b4; b5; b6]`
  MP_TAC THENL
   [ASM_REWRITE_TAC[s2n_blobs_distinct; PAIRWISE; ALL] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC S2N_WAK_FREEABLE_FILTER THEN
    ASM_REWRITE_TAC[MAP; MEM] THEN ASM_MESON_TAC[];
    REWRITE_TAC[ALL] THEN STRIP_TAC] THEN
  prep THEN
  S2N_RUN_TAC (ex, [layout "s2n_calculate_stacktrace",
                    (fun k -> cs [`pc:num`; `read X30 s`] k);
                    layout "s2n_ecc_evp_params_free", S2N_WAK_ECC_TAC;
                    layout "s2n_kem_group_free", S2N_WAK_KGF_TAC]) THEN
  W(fun (asl,w) -> S2N_WAK_FINAL_TAC (rand w)) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [(* The keys, from the frames of the four frees *)
    REWRITE_TAC[UNWIND_THM1; UNWIND_THM2] THEN
    MATCH_MP_TAC S2N_WAK_KEYS_FRAME THEN
    W(fun (asl,w) ->
      let next m k = rand(concl(snd(find (fun (_,th) ->
        match concl th with
          Comb(Comb(Comb(Comb(Comb(Const("evp_kex_frame",_),_),_),m0),k0),_)
            -> m0 = m && k0 = k
        | _ -> false) asl))) in
      let m1 = next `m:num` `k1:int64` in
      let m2 = next m1 `k2:int64` in
      let m3 = next m2 `k3:int64` in
      MAP_EVERY EXISTS_TAC [m1; m2; m3]) THEN
    ASM_REWRITE_TAC[PAIRWISE; ALL];
    (* The state of the allocator after the two frees of KEM groups *)
    W(fun (asl,w) ->
      match concl(snd(find (is_alloc_snapshot o concl o snd) asl)) with
        Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),_),_)
          -> EXISTS_TAC hh
      | _ -> failwith "no snapshot") THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     (mk_eq(`FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data [b4; b5; b6]))
              (FILTER (\(q,n). ~MEM q (MAP s2n_blobv_data [b1; b2; b3]))
                      ((live:H->(int64#num)list) h))`,s2n_wak_bl))
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[S2N_WAK_FILTER_FILTER] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[MAP; MEM] THEN
    CONV_TAC TAUT]);;
