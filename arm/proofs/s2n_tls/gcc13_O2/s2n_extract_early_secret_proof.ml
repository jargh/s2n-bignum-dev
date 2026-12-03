(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_extract_early_secret_spec.ml: the cases of    *)
(* the algorithm (4 or 5, so that the digest length hl is a numeral) and of  *)
(* the resize of the early secret (in place in its own block, failed         *)
(* allocation, or a new block); s2n_hmac_digest_size and s2n_extract_secret  *)
(* with their theorems specialized to the numerals (SPEC_RULE, the zero salt *)
(* read as a list, ZEROS), s2n_realloc through the heap (the tactics of      *)
(* utils/alloc_call.ml, copied from s2n_call_secret_callbacks_proof.ml with  *)
(* the prefix S2N_EXESH_; the old contents of the blob passed as their read  *)
(* at the call), with the block of the result inside a live block, in the    *)
(* owned regions and apart from the other live blocks (OWN_BLOCK, NEW_BLOCK) *)
(* for the write of the secret. The other generic helpers are copies of      *)
(* those of s2n_extract_early_secret_for_schedule_proof.ml, with the prefix  *)
(* S2N_EXES_.                                                                *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_extract_early_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_EXTRACT_EARLY_SECRET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_extract_early_secret"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Calls of functions with stack regions of symbolic size (as in             *)
(* s2n_hmac_new_proof.ml): REBASE, SUBSTACK, STACK.                          *)
(* ------------------------------------------------------------------------- *)

let S2N_EXES_SUBREGION = prove
 (`!(a:int64) n m b l. nonoverlapping (a,n) (b,l) /\ m <= n
                       ==> nonoverlapping (a,m) (b,l)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
  EXISTS_TAC `(a:int64,n:num)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    ASM_REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES];
    GEN_REWRITE_TAC I [NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC]);;

let S2N_EXES_FLIP th =
  EQ_MP (PART_MATCH lhs NONOVERLAPPING_SYM (concl th)) th;;

let S2N_EXES_REBASE k th =
  let vs = fst(strip_forall(concl th)) in
  let spv = find (fun v -> fst(dest_var v) = "stackpointer") vs in
  let sp' = mk_comb(mk_comb(`word_add:int64->int64->int64`,spv),
                    mk_comb(`word:num->int64`,mk_small_numeral k)) in
  GENL vs (REWRITE_RULE[ALLOC_STACK_OFFSET] (INST [sp',spv] (SPEC_ALL th)));;

let S2N_EXES_SUBSTACK_TAC k k' =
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
          MATCH_MP S2N_EXES_SUBREGION (CONJ th le)
      | _ -> failwith "left" in
    let right th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),_),b) when b = big ->
          S2N_EXES_FLIP (MATCH_MP S2N_EXES_SUBREGION
                         (CONJ (S2N_EXES_FLIP th) le))
      | _ -> failwith "right" in
    MAP_EVERY ASSUME_TAC (mapfilter left ths @ mapfilter right ths));;

let S2N_EXES_STACK_ABOVE = prove
 (`!(sp:int64) sk j k.
     sk + k <= 2 EXP 64 /\ j <= k
     ==> nonoverlapping (word_add sp (word j),k - j)
                        (word_sub sp (word sk),sk + j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`word_add sp (word j):int64`; `sk + j:num`; `k - j:num`]
                ALLOC_STACK_DISJOINT) THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let S2N_EXES_STACK_BOUND = prove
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

let S2N_EXES_STACK_TAC n d =
  let nt = mk_small_numeral n and dt = mk_small_numeral d in
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; nt; `word pc:int64`;
                `libs2n_size:num`] S2N_EXES_STACK_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ARITH_EQ]; DISCH_TAC] THEN
  MP_TAC(SPECL [`stackpointer:int64`; `sk:num`; dt; nt]
          S2N_EXES_STACK_ABOVE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; CONV_TAC NUM_REDUCE_CONV];
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NUM_SUB_CONV)) THEN DISCH_TAC];;

(* ------------------------------------------------------------------------- *)
(* Addresses inside a region that does not contain the address 0 are not     *)
(* NULL.                                                                     *)
(* ------------------------------------------------------------------------- *)

let S2N_EXES_NONZERO = prove
 (`!(a:int64) k i.
     nonoverlapping (a,k) (word 0,1) /\ i < k
     ==> ~(word_add a (word i) = word 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NONOVERLAPPING; NOT_EXISTS_THM] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `0`]) THEN
  ASM_REWRITE_TAC[ARITH; WORD_ADD_0]);;

(* ------------------------------------------------------------------------- *)
(* A callee theorem specialized to numerals for some of its variables, with  *)
(* val of numerals, the tables of digest lengths and the comparisons of      *)
(* numerals evaluated (leaving 2 EXP 64 alone); addresses in the writable    *)
(* data of the library are not NULL; the fact read wr s = v for a 32-bit     *)
(* register, and the substitution of a 32-bit argument.                      *)
(* ------------------------------------------------------------------------- *)

let S2N_EXES_SPEC_RULE ilist th =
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

let S2N_EXES_SPEC0_RULE ilist th =
  let vs = fst(strip_forall(concl th)) in
  let pick (v,t) = (t, find (fun x -> fst(dest_var x) = v) vs) in
  let theta = map pick ilist in
  let vs' = filter (fun x -> not(mem x (map snd theta))) vs in
  let th1 = INST theta (SPEC_ALL th) in
  let th2 = CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV THENC
                      ONCE_DEPTH_CONV NUM_ADD_CONV) th1 in
  GENL vs' (REWRITE_RULE[WORD_ADD_0] th2);;

let S2N_EXES_PCNONZERO = prove
 (`!pc k n i. nonoverlapping (word(pc + k):int64,n) (word 0,1) /\ i < n
              ==> ~(word(pc + k + i):int64 = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`word(pc + k):int64`; `n:num`; `i:num`]
                S2N_EXES_NONZERO) THEN
  ASM_REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC]);;

let S2N_EXES_PCNONZERO_TAC off =
  let i = off - layout "libs2n_data" in
  MP_TAC(SPECL [`pc:num`; `libs2n_data:num`; `libs2n_data_size:num`;
                mk_small_numeral i] S2N_EXES_PCNONZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(ASSUME_TAC o CONV_RULE(DEPTH_CONV NUM_ADD_CONV))];;

let S2N_EXES_SPNONZERO_TAC n ks =
  MAP_EVERY (fun k ->
    MP_TAC(SPECL [`stackpointer:int64`; mk_small_numeral n;
                  mk_small_numeral k] S2N_EXES_NONZERO) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                    DISCH_TAC]) ks;;

let S2N_EXES_WREG_TAC wr v =
  W(fun (asl,w) ->
    let s = rand w in
    SUBGOAL_THEN (mk_eq(mk_comb(wr,s), v)) ASSUME_TAC THENL
     [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                  READ_ZEROTOP_32] THEN
      ASM_REWRITE_TAC[WORD_ZX_ZX_32_64] THEN CONV_TAC WORD_REDUCE_CONV;
      ALL_TAC]);;

let S2N_EXES_WARG_TAC r w x =
  SUBGOAL_THEN (mk_eq(w,mk_comb(`word_zx:int64->int32`,x)))
   SUBST_ALL_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = r)) THEN
    ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                    READ_ZEROTOP_32] THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC];;

(* ------------------------------------------------------------------------- *)
(* The contents of AWS-LC's region at the end of a path (KA).                *)
(* ------------------------------------------------------------------------- *)

let S2N_EXES_KA_TAC =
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

(* ------------------------------------------------------------------------- *)
(* The first n of the 48 zero bytes as the list of n zero bytes, and the     *)
(* zero extension of a 32-bit size.                                          *)
(* ------------------------------------------------------------------------- *)

let S2N_EXES_REPLICATE0 = prove
 (`!n. bytelist_of_num n 0 = REPLICATE n (word 0:byte)`,
  INDUCT_TAC THEN REWRITE_TAC[bytelist_of_num; REPLICATE] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]);;

let S2N_EXES_ZEROS = prove
 (`!(a:int64) n s.
     n <= 48 /\ read (memory :> bytes(a,48)) s = 0
     ==> read (memory :> bytelist(a,n)) s = REPLICATE n (word 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytes(a,n)) s = 0` MP_TAC THENL
   [MP_TAC(ISPECL [`a:int64`; `48`; `n:num`; `read memory s`]
                  READ_BYTES_MOD) THEN
    REWRITE_TAC[GSYM READ_COMPONENT_COMPOSE] THEN ASM_REWRITE_TAC[MOD_0] THEN
    ASM_SIMP_TAC[ARITH_RULE `n <= 48 ==> MIN 48 n = n`] THEN
    MESON_TAC[];
    REWRITE_TAC[READ_BYTES_EQ_BYTELIST; S2N_EXES_REPLICATE0] THEN
    SIMP_TAC[]]);;

let S2N_EXES_VAL_ZX = prove
 (`!x:int32. val(word_zx x:int64) = val x`,
  GEN_TAC THEN REWRITE_TAC[VAL_WORD_ZX_GEN; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN MP_TAC(ISPEC `x:int32` VAL_BOUND) THEN
  REWRITE_TAC[DIMINDEX_32] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Calls through the heap and the snapshot of the allocator.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_EXESH_CONTAINED_TAC =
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
    | _ -> failwith "S2N_EXESH_CONTAINED_TAC");;

let S2N_EXESH_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_EXESH_CONTAINED_TAC) in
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

let S2N_EXESH_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_EXESH_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_EXESH_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_EXESH_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_EXESH_IS_STACK tm =
  can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm;;

let S2N_EXESH_FRAME_SPLIT_CONV =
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

let S2N_EXESH_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_EXESH_FRAME_SPLIT_CONV tm in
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

let S2N_EXESH_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_EXESH_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_EXESH_STACK_NORM_CONV =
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

let S2N_EXESH_SNAPSHOT_TAC sv =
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

let S2N_EXESH_HSIDE_TAC =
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

let S2N_EXESH_SUB_TAC (execth,subth) =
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
    S2N_EXESH_IDEMPOT_TAC THEN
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
        S2N_EXESH_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_EXESH_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_EXESH_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_EXESH_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* ------------------------------------------------------------------------- *)
(* The value v of a component c in the state s, from an assumption read c s  *)
(* = v, and the snapshot through writes that the snapshot does not record.   *)
(* ------------------------------------------------------------------------- *)

let s2n_exesh_value c s (asl,w) =
  let l = mk_comb(c,s) in
  try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l)
                         asl)))
  with Failure _ -> failwith("s2n_exesh_value: "^string_of_term l);;

let S2N_EXESH_ASSIGNS_IN_BLOCK = prove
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

let S2N_EXESH_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_EXESH_ASSIGNS_IN_BLOCK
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

let S2N_EXESH_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_EXESH_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_EXESH_FINAL_STATE_TAC sv =
  S2N_EXESH_IDEMPOT_TAC THEN
  S2N_EXESH_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_EXESH_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* ------------------------------------------------------------------------- *)
(* The block of the early secret after the resize: inside a live block of    *)
(* the state of the allocator, and apart from the other live blocks of h.    *)
(* ------------------------------------------------------------------------- *)

let S2N_EXES_PAIRWISE_MEM = prove
 (`!R (l:A list). (!x y. R x y ==> R y x) /\ PAIRWISE R l
       ==> !x y. MEM x l /\ MEM y l /\ ~(x = y) ==> R x y`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[MEM; PAIRWISE; GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let S2N_EXES_LIVE_APART = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s d a.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ MEM (d,a) (live h)
     ==> ALL (nonoverlapping (d,a)) (FILTER (\(q,m). ~(q = d)) (live h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> match strip_comb(concl th) with
      Const("allocator_model",_),_ ->
        MP_TAC(SPECL [`h:H`; `s:armstate`]
                 (CONJUNCT1(REWRITE_RULE[allocator_model] th)))
    | _ -> NO_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM ALL_MEM; MEM_FILTER; FORALL_PAIR_THM] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  MAP_EVERY X_GEN_TAC [`q:int64`; `m:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`nonoverlapping:int64#num->int64#num->bool`;
                 `(live:H->(int64#num)list) h`] S2N_EXES_PAIRWISE_MEM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[FORALL_PAIR_THM] THEN MESON_TAC[NONOVERLAPPING_SYM];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`(d:int64,a:num)`; `(q:int64,m:num)`]) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[]);;

let S2N_EXES_ALL_SUB0 = prove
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

let S2N_EXES_ALL_FILTER = prove
 (`!P (Q:A->bool) l. ALL P l ==> ALL P (FILTER Q l)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ALL_FILTER] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] MONO_ALL) THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The calls: s2n_hmac_digest_size and s2n_extract_secret with their         *)
(* theorems specialized to the numerals (the algorithm a and the digest      *)
(* length hl), s2n_realloc through the heap.                                 *)
(* ------------------------------------------------------------------------- *)

let S2N_EXES_HDS_TH a =
  S2N_EXES_SPEC_RULE ["alg",mk_comb(`word:num->int32`,mk_small_numeral a)]
    S2N_HMAC_DIGEST_SIZE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT;;

let S2N_EXES_ES_TH a hl =
  let w32 n = mk_comb(`word:num->int32`,mk_small_numeral n) in
  S2N_EXES_REBASE 848
   (S2N_EXES_SPEC_RULE ["alg",w32 a; "ssize",w32 hl; "psize",w32 hl]
     S2N_EXTRACT_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT);;

let s2n_exes_common sv =
  ["regions",`regions:(int64#num)list`; "align",`align:num`;
   "heap_repr",`heap_repr:H->armstate->bool`;
   "live",`live:H->(int64#num)list`; "alloc",`alloc:H->num->int64#H`;
   "free",`free:H->int64->H`; "fm",`fm:int64`; "ff",`ff:int64`;
   "msf",`msf:int64`; "mmf",`mmf:int64`; "pc",`pc:num`;
   "returnaddress",mk_comb(`read X30:armstate->int64`,sv);
   "stackpointer",mk_comb(`read SP:armstate->int64`,sv);
   "sk",`sk:num`; "tga",`tga:int64`; "tlsb",`tlsb:int64`;
   "ea",`ea:int64`; "el",`el:num`; "ev",`ev:num`];;

let S2N_EXES_INST_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = mapfilter (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  if rest <> [] then
    failwith("S2N_EXES_INST_RULE: no value for "^fst(dest_var(hd rest)))
  else INST inst (SPEC_ALL th);;

let s2n_exes_snapshot asl =
  let sth = snd(find (is_alloc_snapshot o concl o snd) asl) in
  match concl sth with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),cc),_) ->
      hh,cc
  | _ -> failwith "s2n_exes_snapshot";;

let s2n_exes_nzs asl =
  mapfilter (fun (_,th) -> match concl th with
      Comb(Const("~",_),Comb(Comb(Const("=",_),_),Comb(Const("word",_),z)))
        when z = `0` -> th
    | _ -> fail()) asl;;

(* The stack region of s2n_realloc (sk + 160 bytes below the stack pointer   *)
(* of the frame, stackpointer + 848) inside the stack region of the          *)
(* statement: the facts about the latter carried to it for the call.         *)

let S2N_EXES_RWIN_CONTAINED = prove
 (`!(sp:int64) sk.
     contained (word_sub (word_add sp (word 688)) (word sk),sk + 160)
               (word_sub sp (word sk),sk + 928)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC CONTAINED_VAL_SUB THEN
  REWRITE_TAC[WORD_RULE
   `word_sub (word_sub (word_add sp (word 688)) (word sk))
             (word_sub sp (word sk)):int64 = word 688`] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN CONV_TAC NUM_REDUCE_CONV THEN
  ARITH_TAC);;

let s2n_exes_rwin = `(word_sub (word_add stackpointer (word 688))
                              (word sk):int64,sk + 160)`;;

let S2N_EXES_RWIN_TAC =
  let c = SPECL [`stackpointer:int64`; `sk:num`] S2N_EXES_RWIN_CONTAINED in
  let big = `(word_sub stackpointer (word sk):int64,sk + 928)` in
  ASSUM_LIST(fun ths ->
    let one th =
      match concl th with
        Comb(Comb(Const("nonoverlapping",_),a),b) when a = big ->
          MATCH_MP CONTAINED_NONOVERLAPPING (CONJ c (S2N_EXES_FLIP th))
      | Comb(Comb(Const("nonoverlapping",_),a),b) when b = big ->
          S2N_EXES_FLIP (MATCH_MP CONTAINED_NONOVERLAPPING (CONJ c th))
      | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_)
          when r = big -> MATCH_MP S2N_EXES_ALL_SUB0 (CONJ c th)
      | _ -> failwith "one" in
    MAP_EVERY ASSUME_TAC (mapfilter one ths));;

let S2N_EXES_RWIN_UNTAC =
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Const("nonoverlapping",_),r),r') ->
        r = s2n_exes_rwin || r' = s2n_exes_rwin
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_) ->
        r = s2n_exes_rwin
    | _ -> false)));;

(* s2n_realloc(psk + 72, hl) with the facts of the case (the block in place, *)
(* the allocation failed, or a new block)                                    *)

let S2N_EXES_REALLOC_TAC hl k =
  let ex = S2N_EXTRACT_EARLY_SECRET_GCC13_O2_EXEC in
  let sv = mk_var("s"^string_of_int(k - 1),`:armstate`) in
  let n = mk_comb(`word:num->int32`,mk_small_numeral hl) in
  S2N_EXES_WREG_TAC `read W1` n THEN S2N_EXES_RWIN_TAC THEN
  W(fun (asl,w as g) ->
    let hh,cc = s2n_exes_snapshot asl in
    let th1 = S2N_EXES_INST_RULE
      (["b",`word_add psk (word 72):int64`; "n",n; "data",`edata:int64`;
        "size",`esize:int32`; "allocated",`eall:int32`; "g",`eg:byte`;
        "v",mk_comb(`read (memory :> bytes(edata:int64,val(esize:int32)))`,
                    sv);
        "h",hh; "cont",cc; "p",`p:int64`; "h1",`h1:H`] @
       s2n_exes_common sv)
      S2N_REALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
    let th2 = CONV_RULE(DEPTH_CONV WORD_RED_CONV) th1 in
    let st = `~(~bit 0 (eg:byte) /\
                ~(edata:int64 = word 0 /\ esize:int32 = word 0 /\
                  eall:int32 = word 0))` in
    let sth = mapfilter (fun (_,th) -> if concl th = st then th else fail())
                asl in
    let th3 = REWRITE_RULE (sth @ s2n_exes_nzs asl) th2 in
    let th = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) th3 in
    S2N_EXESH_SUB_TAC (ex,th) [] k) THEN
  S2N_EXES_RWIN_UNTAC;;

let S2N_EXES_RUN_TAC a hl =
  let ex = S2N_EXTRACT_EARLY_SECRET_GCC13_O2_EXEC in
  let lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC in
  let hds = S2N_EXES_HDS_TH a and es = S2N_EXES_ES_TH a hl in
  let cs = S2N_CALCULATE_STACKTRACE_TAC ex in
  let w32 n = mk_comb(`word:num->int32`,mk_small_numeral n) in
  let zeros = mk_comb(mk_comb(`REPLICATE:num->byte->byte list`,
                              mk_small_numeral hl),`word 0:byte`) in
  let zaddr = mk_comb(mk_comb(`word_add:int64->int64->int64`,`word pc:int64`),
                mk_comb(`word:num->int64`,
                        mk_small_numeral(layout "data_zero_value_bytes"))) in
  S2N_RUN_TAC (ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k);
    layout "s2n_hmac_digest_size_fn",
    (fun k -> S2N_EXES_WREG_TAC `read W0` (w32 a) THEN
              S2N_SUBROUTINE_SIM_TAC (lth,ex,hds)
               [`read X1 s`; `pc:num`; `read X30 s`;
                `word_add stackpointer (word 848):int64`;
                `tga:int64`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k);
    layout "s2n_realloc", S2N_EXES_REALLOC_TAC hl;
    layout "s2n_extract_secret",
    (fun k -> S2N_EXES_WREG_TAC `read W0` (w32 a) THEN
              W(fun (asl,w) ->
                let sv = mk_var("s"^string_of_int(k - 1),`:armstate`) in
                let pd = s2n_exesh_value
                  `read (memory :> bytes64(word_add psk (word 72)))` sv
                  (asl,w) in
                S2N_SUBROUTINE_SIM_TAC (lth,ex,es)
                 [`word_add stackpointer (word 904):int64`;
                  `word_add psk (word 32):int64`;
                  `word_add psk (word 72):int64`;
                  zaddr; zeros; `kdata:int64`; `ksize:int32`; `kb:byte list`;
                  pd; `fips:byte`; `mds:num->int64`;
                  `H:num->byte list->byte list`; `HL:num->num`; `m:num`;
                  `pc:num`; `read X30 s`; `stackpointer:int64`; `tga:int64`;
                  `nwf:int64`; `fcf:int64`; `dif:int64`; `mdf:int64`;
                  `duf:int64`; `szf:int64`; `fnf:int64`; `xff:int64`;
                  `cpf:int64`; `mmf:int64`; `msf:int64`; `sk:num`;
                  `ka:int64`; `kl:num`;
                  `mdr:num->int64->num->byte list->bool`; `ko:num->K`;
                  `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`] k))]);;

let S2N_EXES_LOOP_TAC a hl =
  let rec loop n =
    if n = 0 then ALL_TAC else
    W(fun (asl,w) ->
      let pct = mk_comb(`read PC:armstate->int64`,rand w) in
      if exists (fun (_,th) -> is_eq(concl th) && lhand(concl th) = pct &&
                               is_cond(rand(concl th))) asl
      then S2N_PC_TAC [WORD_ZX_ZX_32_64; VAL_EQ_0; WORD_SUB_EQ_0] THEN
           S2N_EXES_RUN_TAC a hl THEN loop (n - 1)
      else ALL_TAC) in
  S2N_EXES_RUN_TAC a hl THEN loop 4;;

(* ------------------------------------------------------------------------- *)
(* The end of a path: the frame and the snapshot of the allocator (the write *)
(* of the secret inside the block), AWS-LC's region and the result.          *)
(* ------------------------------------------------------------------------- *)

let S2N_EXES_END_HEAP_TAC =
  W(fun (asl,w) -> S2N_EXESH_FINAL_STATE_TAC (rand w)) THEN
  W(fun (asl,w) ->
    let hh,_ = s2n_exes_snapshot asl in
    ASM_REWRITE_TAC[s2n_exes_heap_gcc13_O2] THEN
    REWRITE_TAC[GSYM WORD_ADD] THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           ASM_REWRITE_TAC[] THEN CONV_TAC WORD_RULE THEN NO_TAC;
           S2N_EXES_KA_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           ASM_REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                           READ_ZEROTOP_32] THEN
           CONV_TAC WORD_REDUCE_CONV THEN ASM_REWRITE_TAC[] THEN NO_TAC;
           ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV THEN NO_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The facts about the block of the early secret for the case: the new       *)
(* block p of the allocation, or the blob's own block (edata,eall) of h.     *)
(* ------------------------------------------------------------------------- *)

let S2N_EXES_EX_MEM = prove
 (`!(b:int64#num) l P. MEM b l /\ P b ==> EX P l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; EX] THEN
  ASM_MESON_TAC[]);;

let S2N_EXES_NEW_BLOCK_TAC hl =
  let n = mk_small_numeral hl in
  let atm = subst [n,`n:num`] `(alloc:H->num->int64#H) h n = (p,h1)` in
  let ctm = subst [n,`n:num`]
              `EX (contained (p:int64,n)) (regions:(int64#num)list)` in
  ALLOC_RESULT_TAC atm THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MP (ASSUME `~(p:int64 = word 0)`) o
    check (fun th -> is_imp(concl th) &&
                     lhand(concl th) = `~(p:int64 = word 0)`)) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_imp(concl th) &&
                     lhand(concl th) = `p:int64 = word 0`)) THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC ctm THEN
  W(fun (asl,w) ->
    let th = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),l) ->
          r = mk_pair(`p:int64`,n) && l = `(live:H->(int64#num)list) h`
      | _ -> false) asl) in
    ASSUME_TAC(ISPEC `\(q:int64,m:num). ~(q = edata)`
                 (MATCH_MP S2N_EXES_ALL_FILTER th)) THEN
    ASSUME_TAC(ISPECL [`p:int64`; n] CONTAINED_REFL));;

(* A part of a block that lies in one of the owned regions lies there too    *)

let S2N_EXES_EX_CONTAINED_SUB = prove
 (`!(l:(int64#num)list) a n b m.
     EX (contained (a,n)) l /\ contained (b,m) (a,n)
     ==> EX (contained (b,m)) l`,
  REWRITE_TAC[GSYM EX_MEM; EXISTS_PAIR_THM] THEN MESON_TAC[CONTAINED_TRANS]);;

let S2N_EXES_OWN_BLOCK_TAC hl =
  let n = mk_small_numeral hl in
  W(fun (asl,w) ->
    let model = snd(find (fun (_,th) -> match strip_comb(concl th) with
        Const("allocator_model",_),_ -> true | _ -> false) asl) in
    let hr = find (fun (_,th) ->
               concl th = `(heap_repr:H->armstate->bool) h s0`) asl in
    let mem = snd(find (fun (_,th) ->
      concl th = `MEM (edata:int64,val(eall:int32))
                      ((live:H->(int64#num)list) h)`) asl) in
    let lth = MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model (snd hr)) in
    let exr = MATCH_MP (REWRITE_RULE[GSYM ALL_MEM] (CONJUNCT1 lth)) mem in
    let apart =
      MATCH_MP S2N_EXES_LIVE_APART (CONJ model (CONJ (snd hr) mem)) in
    ASSUME_TAC (BETA_RULE exr) THEN ASSUME_TAC apart) THEN
  ALLOC_BLOCK_NONOVERLAPPING_TAC
    `EX (contained (edata:int64,val(eall:int32)))
        (regions:(int64#num)list)` THEN
  SUBGOAL_THEN (subst [n,`n:num`]
    `contained (edata:int64,n) (edata,val(eall:int32))`) ASSUME_TAC THENL
   [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
    REWRITE_TAC[WORD_SUB_REFL; VAL_WORD_0; ADD_CLAUSES] THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  W(fun (asl,w) ->
    let c = snd(find (fun (_,th) -> concl th = subst [n,`n:num`]
              `contained (edata:int64,n) (edata,val(eall:int32))`) asl) in
    let mem = snd(find (fun (_,th) ->
      concl th = `MEM (edata:int64,val(eall:int32))
                      ((live:H->(int64#num)list) h)`) asl) in
    let ap = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_) ->
          r = `(edata:int64,val(eall:int32))`
      | _ -> false) asl) in
    let er = snd(find (fun (_,th) -> concl th =
      `EX (contained (edata:int64,val(eall:int32)))
          (regions:(int64#num)list)`) asl) in
    ASSUME_TAC(CONV_RULE(ONCE_DEPTH_CONV ETA_CONV)
                (MATCH_MP S2N_EXES_EX_MEM (CONJ mem c))) THEN
    ASSUME_TAC(MATCH_MP S2N_EXES_EX_CONTAINED_SUB (CONJ er c)) THEN
    ASSUME_TAC(MATCH_MP S2N_EXES_ALL_SUB0 (CONJ c ap)));;

(* ------------------------------------------------------------------------- *)
(* The proof: the cases of the algorithm (4 or 5, so that the digest length  *)
(* is a numeral) and of the resize (in place, failed allocation, new block). *)
(* ------------------------------------------------------------------------- *)

let S2N_EXTRACT_EARLY_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_EXTRACT_EARLY_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  let prep hl =
    ALLOC_STACK_TAC THEN
    (SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
     [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 928):int64)` THEN
      CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
      ALL_TAC]) THEN
    S2N_EXES_STACK_TAC 928 848 THEN S2N_EXES_SUBSTACK_TAC 928 848 THEN
    S2N_EXES_SPNONZERO_TAC 928 [903; 904] THEN
    MAP_EVERY (fun k ->
      MP_TAC(SPECL [`psk:int64`; `s2n_psk_size:num`; mk_small_numeral k]
                   S2N_EXES_NONZERO) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
                      DISCH_TAC]) [32; 72] THEN
    SUBGOAL_THEN `~(val(psk:int64) = 0)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[VAL_EQ_0]; ALL_TAC] THEN
    ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
    ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
    ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
    ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
    ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
    ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
    ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
    ENSURES_INIT_TAC "s0" THEN S2N_PCREL_MEMORY_TAC THEN
    S2N_EXESH_SNAPSHOT_TAC `s0:armstate` THEN
    W(fun (asl,w) ->
      let model = snd(find (fun (_,th) -> match strip_comb(concl th) with
          Const("allocator_model",_),_ -> true | _ -> false) asl) in
      let hr = snd(find (fun (_,th) ->
                 concl th = `(heap_repr:H->armstate->bool) h s0`) asl) in
      let lth = CONJUNCT1(MATCH_MP ALLOCATOR_MODEL_LIVE (CONJ model hr)) in
      ASSUME_TAC(ISPEC `\(q:int64,m:num). ~(q = edata)`
                   (MATCH_MP S2N_EXES_ALL_FILTER lth))) THEN
    FIRST_ASSUM(fun th ->
      if is_eq(concl th) &&
         lhand(concl th) =
         `read (memory :> bytes(word_add (word pc) (word 1221856),48)) s0`
      then ASSUME_TAC(MP (SPECL [`word_add (word pc) (word 1221856):int64`;
                                 mk_small_numeral hl; `s0:armstate`]
                               S2N_EXES_ZEROS)
                          (CONJ (ARITH_RULE(mk_binop `(<=):num->num->bool`
                                  (mk_small_numeral hl) `48`)) th))
      else NO_TAC) in
  let alg_tac =
    CONV_TAC(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV) THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV S2N_VAL_WORD_NUMERAL_CONV)) THEN
    REWRITE_TAC[s2n_hmac_digest_sizes_gcc13_O2] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[s2n_hmac_digest_sizes_gcc13_O2;
                                s2n_hash_digest_sizes_gcc13_O2]) THEN
    CONV_TAC(ONCE_DEPTH_CONV EL_CONV) THEN
    RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV EL_CONV)) in
  let path a hl =
    let n = mk_small_numeral hl in
    ASM_CASES_TAC (subst [n,`n:num`] `n <= val(eall:int32)`) THEN
    FIRST_ASSUM(fun th ->
      if concl th = subst [n,`n:num`] `n <= val(eall:int32)` then
        ASSUME_TAC(MP (ARITH_RULE(subst [n,`n:num`]
          `n <= val(eall:int32) ==> ~(val eall < n)`)) th)
      else if concl th = subst [n,`n:num`] `~(n <= val(eall:int32))` then
        ASSUME_TAC(MP (ARITH_RULE(subst [n,`n:num`]
          `~(n <= val(eall:int32)) ==> val eall < n`)) th)
      else NO_TAC) THEN
    ASM_REWRITE_TAC[] THENL
     [(* in place *)
      FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th ->
        concl th = `bit 0 (eg:byte) \/
                    edata:int64 = word 0 /\ esize:int32 = word 0 /\
                    eall:int32 = word 0`)) THENL
       [FIRST_ASSUM(fun th ->
          if is_imp(concl th) && lhand(concl th) = `bit 0 (eg:byte)`
          then STRIP_ASSUME_TAC(MP th (ASSUME `bit 0 (eg:byte)`))
          else NO_TAC) THEN
        ASM_CASES_TAC `edata:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
         [(* an empty blob has no room in place *)
          FIRST_ASSUM(fun th ->
            if is_imp(concl th) && lhand(concl th) = `edata:int64 = word 0`
            then STRIP_ASSUME_TAC(MP th (ASSUME `edata:int64 = word 0`))
            else NO_TAC) THEN
          SUBGOAL_THEN `F` CONTR_TAC THEN
          UNDISCH_TAC (subst [n,`n:num`] `n <= val(eall:int32)`) THEN
          ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC;
          FIRST_X_ASSUM(STRIP_ASSUME_TAC o C MP
            (ASSUME `~(edata:int64 = word 0)`) o check (fun th ->
             is_imp(concl th) &&
             lhand(concl th) = `~(edata:int64 = word 0)`)) THEN
          prep hl THEN S2N_EXES_OWN_BLOCK_TAC hl THEN
          S2N_EXES_LOOP_TAC a hl THEN S2N_EXES_END_HEAP_TAC];
        SUBGOAL_THEN `F` CONTR_TAC THEN
        UNDISCH_TAC (subst [n,`n:num`] `n <= val(eall:int32)`) THEN
        ASM_REWRITE_TAC[VAL_WORD_0] THEN ARITH_TAC];
      ASM_CASES_TAC `p:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
       [prep hl THEN S2N_EXES_LOOP_TAC a hl THEN S2N_EXES_END_HEAP_TAC;
        prep hl THEN S2N_EXES_NEW_BLOCK_TAC hl THEN
        S2N_EXES_LOOP_TAC a hl THEN S2N_EXES_END_HEAP_TAC]] in
  MAP_EVERY X_GEN_TAC
   [`psk:int64`; `alg:int32`; `kdata:int64`; `ksize:int32`; `kb:byte list`;
    `edata:int64`; `esize:int32`; `eall:int32`; `eg:byte`; `h:H`;
    `cont:int64#num->num`; `p:int64`; `h1:H`; `fips:byte`;
    `mds:num->int64`; `H:num->byte list->byte list`; `HL:num->num`;
    `m:num`; `pc:num`; `returnaddress:int64`] THEN
  WORD_FORALL_OFFSET_TAC 928 THEN
  MAP_EVERY X_GEN_TAC
   [`stackpointer:int64`; `tga:int64`; `nwf:int64`; `fcf:int64`;
    `dif:int64`; `mdf:int64`; `duf:int64`; `szf:int64`; `fnf:int64`;
    `xff:int64`; `cpf:int64`; `mmf:int64`; `msf:int64`; `sk:num`;
    `ka:int64`; `kl:num`; `mdr:num->int64->num->byte list->bool`;
    `ko:num->K`; `tlsb:int64`; `ea:int64`; `el:num`; `ev:num`;
    `regions:(int64#num)list`; `align:num`;
    `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
    `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`]
  THEN
  REWRITE_TAC[ALLOC_STACK_OFFSET; ALLPAIRS; ALL; WORD_ADD_0;
              MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  DISCH_THEN(fun th ->
    let aligned,rest = CONJ_PAIR th in
    let size,rest = CONJ_PAIR rest in
    let spal,rest = CONJ_PAIR rest in
    let contract,rest = CONJ_PAIR rest in
    ASSUME_TAC aligned THEN ASSUME_TAC size THEN ASSUME_TAC spal THEN
    ASSUME_TAC contract THEN S2N_TLS_CONTRACTS_TAC contract THEN
    MAP_EVERY ASSUME_TAC (CONJUNCTS rest)) THEN
  (SUBGOAL_THEN `(~bit 0 (eg:byte) /\
                  ~(edata:int64 = word 0 /\ esize:int32 = word 0 /\
                    eall:int32 = word 0)) <=> F` ASSUME_TAC THENL
    [FIRST_ASSUM(MP_TAC o check (fun th -> concl th =
       `bit 0 (eg:byte) \/
        edata:int64 = word 0 /\ esize:int32 = word 0 /\
        eall:int32 = word 0`)) THEN CONV_TAC TAUT;
     ALL_TAC]) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (fun th ->
    concl th = `val(alg:int32) = 4 \/ val alg = 5`)) THEN
  FIRST_X_ASSUM(fun th -> SUBST_ALL_TAC
   (REWRITE_RULE[th] (ISPEC `alg:int32` (GSYM WORD_VAL)))) THEN
  alg_tac THENL [path 4 32; path 5 48]);;
