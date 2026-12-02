(*
 * Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
 * SPDX-License-Identifier: Apache-2.0 OR ISC OR MIT-0
 *)

(* ========================================================================= *)
(* Proof of the theorem of s2n_key_log_tls13_secret_spec.ml. The callees     *)
(* s2n_stuffer_alloc and s2n_stuffer_free go through the heap (the tactics   *)
(* of utils/alloc_call.ml, copied from                                       *)
(* s2n_tls13_generate_unsigned_cert_verify_content_proof.ml, with the case   *)
(* of writes inside a live block for the line in the stuffer's block); the   *)
(* labels are copied by the code from the image to its frame, where the      *)
(* stores of three of them overlap others (split before the overlapping      *)
(* store); each type of secret is a separate simulation.                    *)
(* ========================================================================= *)

needs "arm/proofs/s2n_tls/gcc13_O2/s2n_key_log_tls13_secret_spec.ml";;
needs "arm/proofs/s2n_tls/gcc13_O2/common.ml";;
needs "arm/proofs/utils/alloc_call.ml";;

let S2N_KEY_LOG_TLS13_SECRET_GCC13_O2_EXEC =
  S2N_TLS_GCC13_O2_EXEC ["s2n_key_log_tls13_secret"; "plt_tls_get_addr"];;

(* ------------------------------------------------------------------------- *)
(* Frames: the windows of the callees inside the stack region, ranges at     *)
(* offsets of a common base, subsumption, and the rebase of the frame of the *)
(* goal after a call through the heap.                                       *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_WIN_INSIDE = prove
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

let S2N_KL_CONTAINED_TAC =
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
    | _ -> failwith "S2N_KL_CONTAINED_TAC");;

let S2N_KL_SUBSUMED_LEAF_TAC =
  let mem_tac =
    MATCH_MP_TAC SUBSUMED_ASSIGNS_SUBCOMPONENTS THEN
    GEN_REWRITE_TAC (LAND_CONV o TRY_CONV)
     [ASSIGNS_BYTES8; ASSIGNS_BYTES16; ASSIGNS_BYTES32; ASSIGNS_BYTES64;
      ASSIGNS_BYTES128; ASSIGNS_BYTES256; ASSIGNS_BYTES512] THEN
    MATCH_MP_TAC SUBSUMED_ASSIGNS_BYTES THEN
    REWRITE_TAC[GSYM contained] THEN
    (ALLOC_CONTAINED_TAC ORELSE S2N_KL_CONTAINED_TAC ORELSE
     (MATCH_MP_TAC CONTAINED_TRANS THEN
      MAP_EVERY EXISTS_TAC
      [`word_sub stackpointer (word(sk + 208)):int64`; `sk + 208`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC S2N_KL_WIN_INSIDE THEN
        UNDISCH_TAC `(sk + 208) + 352 <= 2 EXP 64` THEN ARITH_TAC;
        S2N_KL_CONTAINED_TAC])) in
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

let S2N_KL_ALLOC_SUBSUMED_TAC idem_th =
  W(fun (asl,w) ->
    let cth = ALLOC_FRAME_CANON_CONV (rand w) in
    let idem' = SUBS[cth] idem_th in
    let rec tac (asl,w as g) =
      match lhand w with
        Comb(Comb(Const(",,",_),_),_) ->
          (MATCH_MP_TAC SUBSUMED_FOR_SEQ THEN
           CONJ_TAC THENL [ACCEPT_TAC idem'; CONJ_TAC THEN tac]) g
      | _ -> S2N_KL_SUBSUMED_LEAF_TAC g in
    CONV_TAC(RAND_CONV(K cth)) THEN
    CONV_TAC(LAND_CONV ALLOC_FRAME_CANON_CONV) THEN tac);;

let S2N_KL_ALLOC_REBASE_TAC sv sv' =
  fun (asl,w as gl) ->
    let step,sp,q,f,sb = goal_frame_of w in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl)
    and c_th = snd(find (is_frame_between sv sv' o snd) asl) in
    let t = rator(rator(concl tr_th)) and c = rator(rator(concl c_th)) in
    let sub tm = TAC_PROOF((asl,list_mk_icomb "subsumed" [tm; f]),
                           S2N_KL_ALLOC_SUBSUMED_TAC idem_th) in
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

let S2N_KL_IS_STACK tm =
  can (term_match [] `(word_sub sp (word sk):int64,sk + k)`) tm;;

let S2N_KL_FRAME_SPLIT_CONV =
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

let S2N_KL_FRAME_IDEMPOT_RULE tm =
  try assoc tm !alloc_frame_idempot_cache with Failure _ ->
  let sth = S2N_KL_FRAME_SPLIT_CONV tm in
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

let S2N_KL_IDEMPOT_TAC =
  W(fun (asl,w) ->
    let _,_,_,f,_ = goal_frame_of w in
    let _ = S2N_KL_FRAME_IDEMPOT_RULE f in
    ALL_TAC);;

let S2N_KL_STACK_BOUND = prove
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

let S2N_KL_STACK_NORM_CONV =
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

let S2N_KL_SNAPSHOT_TAC sv =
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

let S2N_KL_HSIDE_TAC =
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

(* ------------------------------------------------------------------------- *)
(* Facts proved from the assumptions, the values of components, and small    *)
(* facts about addresses.                                                    *)
(* ------------------------------------------------------------------------- *)

(* A fact proved from the assumptions of the goal (its hypotheses are among  *)
(* them)                                                                     *)

let s2n_kl_fact (asl,w) tm tac = TAC_PROOF((asl,tm),tac);;

(* The value v of a component c in the state s, from an assumption read c s  *)
(* = v                                                                       *)

let s2n_kl_value c s (asl,w) =
  let l = mk_comb(c,s) in
  try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) && lhs(concl th) = l)
                         asl)))
  with Failure _ -> failwith("s2n_kl_value: no value of "^string_of_term l);;

let S2N_KL_ZX_BYTE = prove
 (`!n. n < 256
       ==> word_zx(word n:byte):int32 = word n /\
           word_zx(word n:byte):int64 = word n /\
           word_zx(word n:int64):int32 = word n /\
           word_zx(word n:int32):int64 = word n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

(* Slots of the frame are not NULL                                           *)

let S2N_KL_SLOT_NZ = prove
 (`!(sp:int64) i k.
     i < k /\ nonoverlapping (sp,k) (word 0,1)
     ==> ~(word_add sp (word i) = word 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `nonoverlapping (word_add sp (word i):int64,1) (word 0,1)`
   MP_TAC THENL
   [MATCH_MP_TAC CONTAINED_NONOVERLAPPING THEN
    EXISTS_TAC `(sp:int64,k:num)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTAINED_VAL_SUB THEN
      REWRITE_TAC[WORD_RULE `word_sub (word_add sp (word i)) sp:int64 =
                             word i`] THEN
      MP_TAC(REWRITE_RULE[LE_REFL]
       (ISPECL [`i:num`; `i:num`] (INST_TYPE [`:64`,`:N`] VAL_WORD_LE))) THEN
      ASM_ARITH_TAC;
      ONCE_REWRITE_TAC[NONOVERLAPPING_SYM] THEN FIRST_ASSUM ACCEPT_TAC];
    ONCE_REWRITE_TAC[TAUT `(p ==> ~q) <=> (q ==> ~p)`] THEN
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES; nonoverlapping_modulo;
                VAL_WORD_0; NOT_FORALL_THM; NOT_IMP] THEN
    MAP_EVERY EXISTS_TAC [`0`; `0`] THEN
    REWRITE_TAC[ADD_CLAUSES; CONG_REFL] THEN ARITH_TAC]);;

(* A range apart from NULL does not wrap around the end of memory            *)

let S2N_KL_NOWRAP = prove
 (`!(p:int64) n. nonoverlapping_modulo (2 EXP 64) (val p,n) (0,1)
                 ==> val p + n <= 2 EXP 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[nonoverlapping_modulo; NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPECL [`2 EXP 64 - val(p:int64)`; `0`]) THEN
  MP_TAC(ISPEC `p:int64` VAL_BOUND) THEN REWRITE_TAC[DIMINDEX_64] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `val(p:int64) + n <= 2 EXP 64` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `0 < 1`; ADD_CLAUSES] THEN
  SUBGOAL_THEN `val(p:int64) + (2 EXP 64 - val p) = 2 EXP 64` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NUMBER_RULE `(n == 0) (mod n)`] THEN ASM_ARITH_TAC);;

(* val p + n <= 2 EXP 64 for the new block of the stuffer                    *)

let S2N_KL_NOWRAP_TAC =
  FIRST_ASSUM(fun th -> match strip_comb(concl th) with
      Const("nonoverlapping_modulo",_),[_;a;b] ->
        if b = `0,1` && fst(dest_pair a) = `val(p:int64)`
        then ASSUME_TAC(MATCH_MP S2N_KL_NOWRAP th) else NO_TAC
    | _ -> NO_TAC);;

(* ------------------------------------------------------------------------- *)
(* The bytes of a range in two parts.                                        *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_APPEND = prove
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

(* ------------------------------------------------------------------------- *)
(* Writes inside a live block (the content in the block of the stuffer):     *)
(* the snapshot frame tactic of utils/alloc_call.ml with that case, as in    *)
(* s2n_quic_write_handshake_message_proof.ml; it needs EX (contained r)      *)
(* (live h) and ALL (nonoverlapping r) blocks for the range r of a frame.    *)
(* The final state of a path with that tactic.                               *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_ASSIGNS_IN_BLOCK = prove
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

let S2N_KL_SNAPSHOT_FRAME_TAC =
  let pat = `alloc_snapshot (heap_repr:H->armstate->bool) h blocks cont
                            (s:armstate)`
  and th0 = SPEC_ALL ALLOC_SNAPSHOT_ASSIGNS
  and th0' = SPEC_ALL S2N_KL_ASSIGNS_IN_BLOCK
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

let S2N_KL_SNAPSHOT_UPDATE_TAC sv =
  fun (asl,w as gl) ->
    let snap_th = snd(find (is_alloc_snapshot o concl o snd) asl) in
    let sb = rand(concl snap_th) in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let p = rator(concl snap_th) and r = rator(rator(concl tr_th)) in
    let s = mk_var("s",`:armstate`) and s' = mk_var("s'",`:armstate`) in
    let fgoal = list_mk_forall([s;s'],
       mk_imp(mk_conj(mk_comb(p,s),list_mk_comb(r,[s;s'])),mk_comb(p,s'))) in
    let fth = TAC_PROOF((asl,fgoal),S2N_KL_SNAPSHOT_FRAME_TAC) in
    let nth = MP (SPECL [sb; sv] fth) (CONJ snap_th tr_th) in
    (ASSUME_TAC nth THEN
     STRIP_ASSUME_TAC(REWRITE_RULE[alloc_snapshot] nth)) gl;;

let S2N_KL_FINAL_STATE_TAC sv =
  S2N_KL_IDEMPOT_TAC THEN
  S2N_KL_SNAPSHOT_UPDATE_TAC sv THEN
  GEN_REWRITE_TAC I [eventually_CASES] THEN DISJ1_TAC THEN BETA_TAC THEN
  W(fun (asl,w) ->
    let fsv = rand w in
    let f = rator(rator fsv) and sb = rand(rator fsv) in
    let idem_th = ALLOC_FRAME_IDEMPOT_RULE f in
    let tr_th = snd(find (is_frame_between sb sv o snd) asl) in
    let t = rator(rator(concl tr_th)) in
    let sth = TAC_PROOF((asl,list_mk_icomb "subsumed" [t; f]),
                        S2N_KL_ALLOC_SUBSUMED_TAC idem_th) in
    CONJ_TAC THENL
     [ALL_TAC;
      ACCEPT_TAC(MP (SPECL [sb; sv] (REWRITE_RULE[subsumed] sth)) tr_th)]);;

(* A call through the heap (the callee's theorem instantiated), with that  *)
(* snapshot frame tactic                                                    *)

let S2N_KL_SUB_TAC (execth,subth) =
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
    S2N_KL_IDEMPOT_TAC THEN
    S2N_KL_SNAPSHOT_UPDATE_TAC sv THEN
    W(fun (asl,w) ->
      let th1 = REWRITE_RULE
                 (filter (not o is_contract) (map snd asl) @
                  [C_ARGUMENTS; C_RETURN; SOME_FLAGS; ALLPAIRS; ALL;
                   ALL_APPEND;
                   MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                   MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                   MODIFIABLE_UPPER_SIMD_REGS; fst execth]) th0 in
      MP_TAC(CONV_RULE(ONCE_DEPTH_CONV
        S2N_KL_STACK_NORM_CONV) th1)) THEN
    REWRITE_TAC[NONOVERLAPPING_CLAUSES] THEN
    W(fun (asl,w) ->
      if is_imp(lhand w)
      then ANTS_TAC THENL [S2N_KL_HSIDE_TAC; ALL_TAC]
      else ALL_TAC) THEN
    MATCH_MP_TAC ALLOC_BIGSTEP THEN CONJ_TAC THENL
     [BETA_TAC THEN ASM_REWRITE_TAC[] THEN
      (PRINT_GOAL_TAC THEN FAIL_TAC "SUB_TAC: precondition");
      ALL_TAC] THEN
    X_GEN_TAC sv' THEN BETA_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
    S2N_KL_ALLOC_REBASE_TAC sv sv' THEN
    ALLOC_CALL_UPDATE_TAC execth sv sv' THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_alloc_snapshot o concl))) THEN
    TRY(S2N_KL_SNAPSHOT_TAC sv') THEN
    ASSUME_TAC(ISPEC sv' MAYCHANGE_STARTER) THEN
    DISCARD_OLDSTATE_TAC (fst(dest_var sv')) THEN
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      vfree_in sv (concl th) || vfree_in tv (concl th))));;

(* A range inside a block contained in an owned region                       *)

let S2N_KL_EX_CONTAINED = prove
 (`!(a:int64) m b n l. contained (a,m) (b,n) /\ EX (contained (b,n)) l
                       ==> EX (contained (a,m)) l`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] EX_IMP) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTAINED_TRANS THEN
  MAP_EVERY EXISTS_TAC [`b:int64`; `n:num`] THEN ASM_REWRITE_TAC[]);;

(* The facts about the ranges of the writes in the block that the snapshot   *)
(* frame tactic needs                                                        *)

let S2N_KL_IN_BLOCK_TAC blk ranges =
  W(fun (asl,w as g) ->
    if not(exists (fun (_,th) -> concl th = `~(p:int64 = word 0)`) asl)
    then ALL_TAC else
    let eth = snd(find (fun (_,th) -> concl th =
                list_mk_icomb "EX"
                  [mk_icomb(`contained:int64#num->int64#num->bool`,blk);
                                    `regions:(int64#num)list`]) asl) in
    let one (a,k) =
      let r = mk_pair(a,k) in
      let cth = s2n_kl_fact g
        (list_mk_icomb "contained" [r; blk])
        (MATCH_MP_TAC CONTAINED_VAL_SUB THEN
         REWRITE_TAC[WORD_RULE `word_sub (word_add p (word i)) p:int64 =
                                word i`; WORD_SUB_REFL; VAL_WORD_0] THEN
         REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
         SIMP_TAC[MOD_LT; ARITH_RULE `k < 256 ==> k < 2 EXP 64`] THEN
         S2N_VAL_ARITH_TAC) in
      ASSUME_TAC cth THEN
      ASSUME_TAC(MATCH_MP S2N_KL_EX_CONTAINED (CONJ cth eth)) in
    MAP_EVERY one ranges);;

(* ------------------------------------------------------------------------- *)
(* Calls of functions of the image (S2N_SUBROUTINE_SIM_TAC with the          *)
(* conditions of the callee discharged by NONOVERLAPPING_TAC).               *)
(* ------------------------------------------------------------------------- *)

(* S2N_SUBROUTINE_SIM_TAC for a callee's theorem whose variables are given   *)
(* by name                                                                   *)

let S2N_KL_SIM_TAC (lenth,execth,subth) =
  let subth = REWRITE_RULE[lenth] subth in
  let side_tac =
    CONV_TAC(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) THEN
    ALIGNED_WORD_TAC THEN REPEAT CONJ_TAC THEN
    FIRST [CONV_TAC(DEPTH_CONV WORD_NUM_RED_CONV) THEN NO_TAC;
           NONOVERLAPPING_TAC;
           DISJ1_TAC THEN NONOVERLAPPING_TAC;
           DISJ2_TAC THEN NONOVERLAPPING_TAC;
           ASM_REWRITE_TAC[] THEN NO_TAC;
           W(fun (_,w) ->
             print_string "S2N_KL_SIM_TAC: unproved condition:\n";
             print_term w; print_newline();
             FAIL_TAC "S2N_KL_SIM_TAC: a condition of the callee")] in
  fun alist n ->
    let sname = "s"^string_of_int(n-1)
    and sname' = "s"^string_of_int n in
    let svar = mk_var(sname,`:armstate`)
    and svar0 = mk_var("s",`:armstate`) in
    let vs = fst(strip_forall(concl subth)) in
    let ilist0 = map (fun v ->
      try assoc (fst(dest_var v)) alist
      with Failure _ -> failwith("S2N_KL_SIM_TAC: no value for "^
                                 fst(dest_var v))) vs in
    let ilist = map (vsubst[svar,svar0]) ilist0 in
    let subth_specl =
      try SPECL ilist subth with Failure _ ->
        failwith "S2N_KL_SIM_TAC: subth vars do not match ilist0" in
    MP_TAC(TWEAK_PC_OFFSET subth_specl) THEN
    ASM_REWRITE_TAC[C_ARGUMENTS; C_RETURN; SOME_FLAGS;
                    MAYCHANGE_REGS_AND_FLAGS_PERMITTED_BY_ABI;
                    MODIFIABLE_SIMD_REGS; MODIFIABLE_GPRS;
                    MODIFIABLE_UPPER_SIMD_REGS; fst execth] THEN
    REWRITE_TAC[ALLPAIRS; ALL; PAIRWISE; NONOVERLAPPING_CLAUSES] THEN
    W(fun (_,w) ->
      if is_imp w && is_imp(lhand w) then ANTS_TAC THENL [side_tac; ALL_TAC]
      else ALL_TAC) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)) THEN
    CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV PC_PLUS_CONV)) THEN
    ASM_REWRITE_TAC[] THEN
    ARM_BIGSTEP_TAC execth sname' THEN
    W(fun (_,w) ->
      match w with
        Comb(Comb(Comb(Const("eventually",_),_),_),_) ->
          RULE_ASSUM_TAC(CONV_RULE(TRY_CONV PC_PLUS_CONV))
      | _ ->
          REWRITE_TAC[ADD_CLAUSES] THEN REPEAT CONJ_TAC THEN
          (FIRST_X_ASSUM MATCH_ACCEPT_TAC ORELSE
           (ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
           (REWRITE_TAC[WORD_ADD] THEN NO_TAC) ORELSE
           (W(fun (_,w) ->
              print_string "S2N_KL_SIM_TAC: precondition left:\n";
              print_term w; print_newline(); ALL_TAC) THEN
            FAIL_TAC "S2N_KL_SIM_TAC: a precondition left")));;

(* ------------------------------------------------------------------------- *)
(* The labels in the image: the 200 bytes of the six strings (gap_98e60) as  *)
(* a numeral, and the values of the loads of the code (bytes128, bytes64     *)
(* and bytes8 at their addresses).                                           *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_SUB_LIST_APPEND = prove
 (`!(l:A list) t m n.
     SUB_LIST(m + LENGTH l,n) (APPEND l t) = SUB_LIST(m,n) t`,
  LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[LENGTH; APPEND; ADD_CLAUSES; SUB_LIST_CLAUSES]);;

let S2N_KL_DROP_BLOCK =
  let xs = map (fun i -> mk_var("x"^string_of_int i,`:byte`)) (0--63) in
  let th = ISPECL [mk_list(xs,`:byte`); `t:byte list`; `m:num`; `n:num`]
             S2N_KL_SUB_LIST_APPEND in
  CONV_RULE(DEPTH_CONV NUM_SUC_CONV) (REWRITE_RULE[LENGTH; APPEND] th);;

let S2N_KL_SUB_LIST_CONV =
  let c1,c3,c4 = match CONJUNCTS SUB_LIST_CLAUSES with
      [a;_;c;d] -> a,c,d | _ -> failwith "S2N_KL_SUB_LIST_CONV" in
  let plus = `(+):num->num->num` and n64 = `64` in
  let block_conv tm =
    let k = dest_small_numeral(lhand(rand(rator tm))) in
    let eq = SYM(NUM_ADD_CONV(mk_binop plus (mk_small_numeral(k - 64)) n64)) in
    (LAND_CONV(LAND_CONV(K eq)) THENC REWR_CONV S2N_KL_DROP_BLOCK) tm in
  let drop_conv = LAND_CONV(LAND_CONV num_CONV) THENC REWR_CONV c3 in
  let rec take_conv tm =
    let n = rand(rand(rator tm)) in
    if n = `0` then REWR_CONV c1 tm
    else (LAND_CONV(RAND_CONV num_CONV) THENC REWR_CONV c4 THENC
          RAND_CONV take_conv) tm in
  fun tm ->
    let th = ref (REFL tm) in
    let k () = dest_small_numeral(lhand(rand(rator(rhs(concl !th))))) in
    while k() >= 64 do th := TRANS !th (block_conv (rhs(concl !th))) done;
    while k() > 0 do th := TRANS !th (drop_conv (rhs(concl !th))) done;
    TRANS !th (take_conv (rhs(concl !th)));;

let S2N_KL_STRINGS =
  let chunk = "gap_98e60" in
  let def = s2n_chunk_def S2N_TLS_GCC13_O2_IMAGE chunk in
  let img = s2n_image_get S2N_TLS_GCC13_O2_IMAGE in
  let base = img.s2n_chunks.(Hashtbl.find img.s2n_index chunk).c_lo in
  let off = 0xbce10 - base in
  let subth =
    (RAND_CONV(REWR_CONV def) THENC S2N_KL_SUB_LIST_CONV)
    (mk_comb(mk_comb(`SUB_LIST:num#num->byte list->byte list`,
                     mk_pair(mk_small_numeral off,`200`)),
             lhs(concl def))) in
  let l = rhs(concl subth) in
  let nth = (REWRITE_CONV[num_of_bytelist] THENC
             DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)
             (mk_comb(`num_of_bytelist`,l)) in
  prove
   (mk_forall(`s:armstate`,mk_forall(`pc:num`,
     mk_imp(`aligned_bytes_loaded s (word pc) s2n_tls_libs2n_gcc13_O2_mc`,
            mk_eq(`read (memory :> bytes(word(pc + 0xbce10),200)) s`,
                  rhs(concl nth))))),
    REPEAT GEN_TAC THEN
    DISCH_THEN(MP_TAC o MATCH_MP (S2N_TLS_GCC13_O2_DATA_RULE chunk)) THEN
    DISCH_THEN(MP_TAC o SPECL [mk_small_numeral off; `200`] o
               MATCH_MP BYTES_LOADED_SUB_LIST) THEN
    REWRITE_TAC[subth; bytes_loaded; READ_BYTELIST_EQ_BYTES] THEN
    CONV_TAC(ONCE_DEPTH_CONV LENGTH_CONV) THEN
    REWRITE_TAC[nth] THEN
    REWRITE_TAC[GSYM WORD_ADD; GSYM ADD_ASSOC] THEN
    CONV_TAC(DEPTH_CONV NUM_ADD_CONV) THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The set-up: the stack region as the window of sk + 208 bytes below the   *)
(* frame of 352 (ALLOC_STACK_TAC), and the contracts.                        *)
(* ------------------------------------------------------------------------- *)

let s2n_kl_vars1 =
  [`conn:int64`; `secret:int64`; `stype:int32`; `config:int64`;
   `kcb:int64`; `kctx:int64`; `cr:byte list`; `sdata:int64`;
   `ssize:int32`; `sb:byte list`; `h:H`; `cont:int64#num->num`;
   `p:int64`; `h1:H`; `pc:num`; `returnaddress:int64`];;

let s2n_kl_vars2 =
  [`stackpointer:int64`; `regions:(int64#num)list`; `align:num`;
   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
   `alloc:H->num->int64#H`; `free:H->int64->H`; `fm:int64`; `ff:int64`;
   `sk:num`; `tga:int64`; `msf:int64`; `mmf:int64`; `tlsb:int64`;
   `ea:int64`; `el:num`; `ev:num`; `fr:int64`; `frl:num`];;

let s2n_kl_setup_tac =
  MAP_EVERY X_GEN_TAC s2n_kl_vars1 THEN
  WORD_FORALL_OFFSET_TAC 352 THEN
  MAP_EVERY X_GEN_TAC s2n_kl_vars2 THEN
  REWRITE_TAC[ARITH_RULE `sk + 560 = (sk + 208) + 352`] THEN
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
      Comb(Comb(Const("nonoverlapping",_),_),r) when S2N_KL_IS_STACK r ->
        ONCE_REWRITE_RULE[NONOVERLAPPING_SYM] th
    | _ -> th) THEN
  ALLOC_STACK_TAC THEN
  SUBGOAL_THEN `aligned 16 (stackpointer:int64)` ASSUME_TAC THENL
   [UNDISCH_TAC `aligned 16 (word_add stackpointer (word 352):int64)` THEN
    CONV_TAC(LAND_CONV NORMALIZE_ALIGNED_WORD_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(sk + 208) + 352 <= 2 EXP 64` ASSUME_TAC THENL
   [MATCH_MP_TAC S2N_KL_STACK_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`stackpointer:int64`; `word pc:int64`; `libs2n_size:num`] THEN
    ASM_REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL]);;

(* ------------------------------------------------------------------------- *)
(* The loads of the labels from the image, as facts at the initial state.    *)
(* ------------------------------------------------------------------------- *)

(* The bytes of a part of a region of known bytes                            *)

let S2N_KL_SUBBYTES = prove
 (`!(a:int64) n N k m s.
     read (memory :> bytes(a,n)) s = N /\ k + m <= n
     ==> read (memory :> bytes(word_add a (word k),m)) s =
         (N DIV 2 EXP (8 * k)) MOD 2 EXP (8 * m)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_DIV; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_KL_BYTESN = prove
 (`(!(a:int64) s. read (memory :> bytes128 a) s =
                  word(read (memory :> bytes(a,16)) s)) /\
   (!(a:int64) s. read (memory :> bytes64 a) s =
                  word(read (memory :> bytes(a,8)) s)) /\
   (!(a:int64) s. read (memory :> bytes8 a) s =
                  word(read (memory :> bytes(a,1)) s))`,
  REWRITE_TAC[bytes128; bytes64; bytes8; asword; through; read;
              READ_COMPONENT_COMPOSE] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN REWRITE_TAC[read]);;

(* The loads of the labels: (offset from 0xbce10, size in bytes)             *)

let s2n_kl_loads =
  [0,16; 0x40,16; 0x20,16; 0x60,16; 0x70,16; 0x88,16; 0x98,16; 0x80,1;
   0x49,16; 0x29,16; 0x0d,16; 0xb0,8; 0xb8,8; 0xc0,1; 0xa8,1];;

let S2N_KL_LOAD_FACT (k,m) =
  let th0 = SPEC_ALL S2N_KL_STRINGS in
  let lth = UNDISCH th0 in
  let n = rand(concl lth) in
  let th1 = MP (SPECL [`word(pc + 0xbce10):int64`; `200`; n;
                       mk_small_numeral k; mk_small_numeral m; `s:armstate`]
                      S2N_KL_SUBBYTES)
               (CONJ lth (EQT_ELIM(NUM_REDUCE_CONV
                 (mk_binop `(<=):num->num->bool`
                   (mk_binop `(+):num->num->num` (mk_small_numeral k)
                             (mk_small_numeral m)) `200`)))) in
  let th2 = CONV_RULE(RAND_CONV NUM_REDUCE_CONV THENC
                      LAND_CONV(REWRITE_CONV[GSYM WORD_ADD; GSYM ADD_ASSOC]
                                THENC DEPTH_CONV NUM_ADD_CONV)) th1 in
  let c1,c2,c3 = match CONJUNCTS S2N_KL_BYTESN with
      [a;b;c] -> a,b,c | _ -> failwith "S2N_KL_LOAD_FACT" in
  let bth = if m = 16 then c1 else if m = 8 then c2 else c3 in
  let addr = lhand(rand(rand(rand(rator(lhand(concl th2)))))) in
  let th3 = REWRITE_RULE[th2] (SPECL [addr; `s:armstate`] bth) in
  GEN_ALL(DISCH_ALL th3);;

let S2N_KL_LOAD_FACTS = map S2N_KL_LOAD_FACT s2n_kl_loads;;

(* ------------------------------------------------------------------------- *)
(* The initial state, the run and the end of a path.                         *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_VALS_TAC =
  ASSUM_LIST(fun ths ->
    let cs = map concl ths in
    MAP_EVERY (fun th ->
      let c = concl th in
      if is_neg c && is_eq(dest_neg c) && rand(dest_neg c) = `word 0:int64`
      then
        let th' = REWRITE_RULE[GSYM VAL_EQ_0] th in
        if mem (concl th') cs then ALL_TAC else ASSUME_TAC th'
      else ALL_TAC) ths);;

let s2n_kl_init_tac =
  S2N_KL_VALS_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NONOVERLAPPING_CLAUSES]) THEN
  ALLOC_EXISTING_PRESERVED_TAC `SP` THEN
  ALLOC_EXISTING_PRESERVED_TAC `X30` THEN
  ALLOC_PRESERVED_TAC "x19_init" `X19` THEN
  ALLOC_PRESERVED_TAC "x20_init" `X20` THEN
  ALLOC_PRESERVED_TAC "x21_init" `X21` THEN
  ALLOC_PRESERVED_TAC "x22_init" `X22` THEN
  ALLOC_PRESERVED_TAC "x23_init" `X23` THEN
  ALLOC_PRESERVED_TAC "x24_init" `X24` THEN
  ALLOC_PRESERVED_TAC "x25_init" `X25` THEN
  ALLOC_PRESERVED_TAC "x29_init" `X29` THEN
  GHOST_INTRO_TAC `x2:int64` `read X2` THEN
  ENSURES_INIT_TAC "s0" THEN
  FIRST_ASSUM(fun th -> match concl th with
      Comb(Comb(Comb(Const("aligned_bytes_loaded",_),s),_),_)
        when s = `s0:armstate` ->
        MAP_EVERY (fun lth -> ASSUME_TAC(MP (SPECL [`pc:num`; `s0:armstate`]
                                                lth) th)) S2N_KL_LOAD_FACTS
    | _ -> NO_TAC) THEN
  S2N_PCREL_MEMORY_TAC THEN
  S2N_KL_SNAPSHOT_TAC `s0:armstate` THEN
  S2N_WARG_TAC `stype:int32` `x2:int64`;;

let s2n_kl_ex = S2N_KEY_LOG_TLS13_SECRET_GCC13_O2_EXEC;;
let s2n_kl_lth = LENGTH_S2N_TLS_LIBS2N_GCC13_O2_MC;;

let s2n_kl_snapshot asl =
  let sth = snd(find (is_alloc_snapshot o concl o snd) asl) in
  match concl sth with
    Comb(Comb(Comb(Comb(Comb(Const("alloc_snapshot",_),_),hh),_),cc),_) ->
      hh,cc
  | _ -> failwith "s2n_kl_snapshot";;

let s2n_kl_fin =
  W(fun (asl,w) -> S2N_KL_FINAL_STATE_TAC (rand w)) THEN
  W(fun (asl,w) ->
    let hh,_ = s2n_kl_snapshot asl in
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    TRY(EXISTS_TAC hh THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV WORD_RED_CONV) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The tests of the type: the zero flag and the HI condition of the CMPs     *)
(* with small constants, resolved by the case facts about val(word_zx x2).   *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_SUBEQ0 = prove
 (`!(x:int32) k. k < 2 EXP 32
                 ==> (val(word_sub x (word k)) = 0 <=> val x = k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VAL_EQ_0; WORD_SUB_EQ_0] THEN
  REWRITE_TAC[GSYM VAL_EQ; VAL_WORD; DIMINDEX_32] THEN ASM_SIMP_TAC[MOD_LT]);;

let S2N_KL_SUBEQ0S =
  map (fun k -> MP (SPECL [`word_zx(x2:int64):int32`; mk_small_numeral k]
                          S2N_KL_SUBEQ0)
                   (EQT_ELIM(NUM_REDUCE_CONV
                     (mk_binop `(<):num->num->bool` (mk_small_numeral k)
                               `2 EXP 32`)))) (0--5);;

let S2N_KL_HI3 =
  GEN `a:int32` (CONV_RULE(DEPTH_CONV WORD_NUM_RED_CONV)
    (ISPECL [`a:int32`; `word 3:int32`] S2N_WORD_HI_LEMMA));;

let S2N_KL_PC_TAC =
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = pct)) THEN
    REWRITE_TAC(S2N_KL_HI3 :: S2N_KL_SUBEQ0S) THEN
    ASM_REWRITE_TAC[BIT_WORD_ZX; DIMINDEX_8; DIMINDEX_32; DIMINDEX_64] THEN
    REWRITE_TAC[VAL_WORD_SUB_CASES; VAL_WORD; DIMINDEX_32; INT_OF_NUM_EQ] THEN
    ASM_REWRITE_TAC[] THEN
    CONV_TAC(DEPTH_CONV(NUM_EQ_CONV ORELSEC NUM_LT_CONV ORELSEC
                        NUM_LE_CONV ORELSEC NUM_RED_CONV ORELSEC
                        INT_RED_CONV)) THEN
    REWRITE_TAC[] THEN DISCH_TAC);;

(* The facts of the case of a type above 5                                   *)

let S2N_KL_TYPE_FACTS_TAC =
  W(fun (asl,w) ->
    if exists (fun (_,th) -> concl th = `5 < val(word_zx(x2:int64):int32)`)
              asl
    then
      MAP_EVERY (fun k ->
        let t = mk_neg(mk_eq(`val(word_zx(x2:int64):int32)`,
                              mk_small_numeral k)) in
        SUBGOAL_THEN t ASSUME_TAC THENL
         [UNDISCH_TAC `5 < val(word_zx(x2:int64):int32)` THEN ARITH_TAC;
          ALL_TAC]) (0--5) THEN
      SUBGOAL_THEN `3 < val(word_zx(x2:int64):int32)` ASSUME_TAC THENL
       [UNDISCH_TAC `5 < val(word_zx(x2:int64):int32)` THEN ARITH_TAC;
        ALL_TAC]
    else ALL_TAC);;

(* ------------------------------------------------------------------------- *)
(* The length of the line: from the bytes of the client random and of the   *)
(* secret, and as the code computes it from the size (modulo 256).          *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_LENGTH = prove
 (`!(a:int64) n l s. read (memory :> bytelist(a,n)) s = l ==> LENGTH l = n`,
  MESON_TAC[READ_BYTELIST_EQ_BYTES]);;

let S2N_KL_HEX_LENGTH = prove
 (`!l. LENGTH(s2n_hex_gcc13_O2 l) = 2 * LENGTH l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[LENGTH; s2n_hex_gcc13_O2] THEN
  ARITH_TAC);;

let S2N_KL_ZX_ZX = prove
 (`!x:M word. dimindex(:M) <= dimindex(:N) \/ dimindex(:P) <= dimindex(:N)
              ==> (word_zx(word_zx x:N word):P word) = word_zx x`,
  GEN_TAC THEN REWRITE_TAC[word_zx; GSYM VAL_EQ; VAL_WORD] THEN
  STRIP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC MOD_LT THEN
    TRANS_TAC LTE_TRANS `2 EXP dimindex(:M)` THEN
    REWRITE_TAC[VAL_BOUND; LE_EXP] THEN ASM_ARITH_TAC;
    REWRITE_TAC[MOD_MOD_EXP_MIN] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

let S2N_KL_ZX_CONV =
  SIMP_CONV[S2N_KL_ZX_ZX; WORD_ZX_TRIVIAL;
            DIMINDEX_8; DIMINDEX_32; DIMINDEX_64; ARITH];;

let S2N_KL_LEN_LEMMA = prove
 (`!L (ssize:int32).
     L <= 32 /\ val ssize < 80
     ==> word_and (word_add (word_add (word L) (word_shl ssize 1)) (word 65))
                  (word 255):int32 =
         word((L + 65) + 2 * val ssize) /\
         word_zx(word((L + 65) + 2 * val ssize):int32):int64 =
         word((L + 65) + 2 * val ssize) /\
         val(word((L + 65) + 2 * val ssize):int32) =
         (L + 65) + 2 * val ssize /\
         val(word((L + 65) + 2 * val ssize):int64) =
         (L + 65) + 2 * val ssize /\
         (L + 65) + 2 * val ssize < 256`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(L + 65) + 2 * val(ssize:int32) < 256` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `val(word((L + 65) + 2 * val(ssize:int32)):int32) =
    (L + 65) + 2 * val ssize /\
    val(word((L + 65) + 2 * val(ssize:int32)):int64) =
    (L + 65) + 2 * val ssize`
   STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[VAL_WORD; DIMINDEX_32; DIMINDEX_64] THEN
    CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM VAL_EQ] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ARITH_RULE `255 = 2 EXP 8 - 1`; VAL_WORD_AND_MASK_WORD] THEN
    REWRITE_TAC[VAL_WORD_ADD; VAL_WORD_SHL; VAL_WORD; DIMINDEX_32] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    SUBGOAL_THEN
     `L MOD 4294967296 = L /\
      (2 * val(ssize:int32)) MOD 4294967296 = 2 * val ssize /\
      (L + 2 * val ssize) MOD 4294967296 = L + 2 * val ssize /\
      ((L + 2 * val ssize) + 65) MOD 4294967296 = (L + 2 * val ssize) + 65 /\
      ((L + 2 * val ssize) + 65) MOD 256 = (L + 2 * val ssize) + 65`
     (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ARITH_TAC];
    REWRITE_TAC[word_zx] THEN AP_TERM_TAC THEN ASM_REWRITE_TAC[]]);;

(* S2N_RUN_TAC (of s2n_stuffer_read_bytes_proof.ml) with a list of stops:   *)
(* it also stops at the instructions at the offsets in stops              *)

let S2N_KL_RUN_UNTIL_TAC =
  let pcread = `read PC:armstate->int64`
  and x0read = `read X0:armstate->int64` in
  let state_number w =
    match w with
      Comb(_,Var(sn,_)) when String.length sn > 1 && sn.[0] = 's' ->
        int_of_string(String.sub sn 1 (String.length sn - 1))
    | _ -> failwith "S2N_RUN_TAC: no current state" in
  let pc_offset t =
    match t with
      Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
           Comb(Const("word",_),n))
        when is_numeral n -> Some(dest_small_numeral n)
    | _ -> None in
  let value asl c s =
    let l = mk_comb(c,s) in
    try rhs(concl(snd(find (fun (_,th) -> is_eq(concl th) &&
                                          lhand(concl th) = l) asl)))
    with Failure _ -> failwith "S2N_RUN_TAC: no value" in
  let instruction_name execth n =
    match (snd execth).(n) with
      Some th ->
        let t = rand(rand(snd(strip_forall(concl th)))) in
        fst(dest_const(fst(strip_comb t)))
    | None -> failwith "S2N_RUN_TAC: no decoding" in
  let plt = layout "plt_tls_get_addr"
  and tlsvars = [layout "got_tls_s2n_debug_info_2","tls_dbg";
                 layout "got_tls_s2n_errno","tls_errno"] in
  fun (execth,subs,stops) ->
    let rec run (asl,w as gl) =
      let k = state_number w + 1 in
      let s = mk_var("s"^string_of_int(k - 1),`:armstate`) in
      match pc_offset (value asl pcread s) with
        None -> ALL_TAC gl
      | Some n ->
         (if mem n stops then ALL_TAC
          else if can (assoc n) subs then assoc n subs k THEN run
          else if n = plt then
            let label =
              match pc_offset (value asl x0read s) with
                Some m -> (try assoc m tlsvars with Failure _ ->
                           failwith "S2N_RUN_TAC: unknown TLS variable")
              | None -> failwith "S2N_RUN_TAC: unknown TLS variable" in
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN
            ARM_STEPS_TAC execth ((k + 1)--(k + 3)) THEN
            S2N_CALL_TAC label execth [`read X30 s`] (k + 4) THEN run
          else if instruction_name execth n = "arm_ADRP" then
            ARM_STEPS_TAC execth [k] THEN S2N_ADRP_TAC THEN run
          else ARM_STEPS_TAC execth [k] THEN run) gl in
    run;;

(* ------------------------------------------------------------------------- *)
(* The labels: their lengths and their bytes as numerals.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_LABEL_TH t =
  let tm = mk_comb(`s2n_key_log_label_gcc13_O2`,mk_small_numeral t) in
  let th1 = (REWRITE_CONV[s2n_key_log_label_gcc13_O2] THENC
             ONCE_DEPTH_CONV NUM_EQ_CONV THENC REWRITE_CONV[]) tm in
  let th2 = CONV_RULE(RAND_CONV TLS_ASCII_CONV) th1 in
  let l = rand(concl th2) in
  let lth = LENGTH_CONV(mk_comb(`LENGTH:byte list->num`,l)) in
  let nth = (REWRITE_CONV[num_of_bytelist] THENC
             DEPTH_CONV WORD_NUM_RED_CONV THENC NUM_REDUCE_CONV)
            (mk_comb(`num_of_bytelist:byte list->num`,l)) in
  CONJ (TRANS (AP_TERM `LENGTH:byte list->num` th2) lth)
       (TRANS (AP_TERM `num_of_bytelist:byte list->num` th2) nth);;

let S2N_KL_LABEL_THS = map S2N_KL_LABEL_TH (0--5);;

(* The address of the label of each type on the stack, and its pieces       *)
(* (offset, length) after the stores                                         *)

let s2n_kl_label_pieces =
  [0,(200,[200,13; 213,15]); 1,(232,[232,16; 248,16]);
   2,(272,[272,16; 288,16]); 3,(136,[136,9; 145,15]);
   4,(168,[168,9; 177,15]); 5,(88,[88,8; 96,8])];;

(* ------------------------------------------------------------------------- *)
(* Bytes of the stack from the stores: words as bytes, truncation, joins.    *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_WORD_INJ = prove
 (`!x y. x < 2 EXP dimindex(:N) /\ y < 2 EXP dimindex(:N) /\
         (word x:N word = word y) ==> x = y`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `val:N word->num`) THEN
  ASM_SIMP_TAC[VAL_WORD_EQ]);;

let S2N_KL_W2B = prove
 (`(!(a:int64) s x. read (memory :> bytes128 a) s = word x /\ x < 2 EXP 128
                    ==> read (memory :> bytes(a,16)) s = x) /\
   (!(a:int64) s x. read (memory :> bytes64 a) s = word x /\ x < 2 EXP 64
                    ==> read (memory :> bytes(a,8)) s = x)`,
  REWRITE_TAC[S2N_KL_BYTESN] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC(INST_TYPE [`:128`,`:N`] S2N_KL_WORD_INJ);
    MATCH_MP_TAC(INST_TYPE [`:64`,`:N`] S2N_KL_WORD_INJ)] THEN
  ASM_REWRITE_TAC[DIMINDEX_128; DIMINDEX_64] THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE] THEN
  W(fun (asl,w) -> MP_TAC(PART_MATCH lhand READ_BYTES_BOUND (lhand w))) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[]);;

let S2N_KL_TRUNC = prove
 (`!(a:int64) n x k s.
     read (memory :> bytes(a,n)) s = x /\ k <= n
     ==> read (memory :> bytes(a,k)) s = x MOD 2 EXP (8 * k)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_MOD] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  ASM_ARITH_TAC);;

let S2N_KL_JOIN = prove
 (`!(a:int64) m n x y s.
     read (memory :> bytes(a,m)) s = x /\
     read (memory :> bytes(word_add a (word m),n)) s = y
     ==> read (memory :> bytes(a,m + n)) s = x + 2 EXP (8 * m) * y`,
  REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[READ_COMPONENT_COMPOSE; READ_BYTES_COMBINE]);;

let s2n_kl_sp off =
  mk_comb(mk_comb(`word_add:int64->int64->int64`,`stackpointer:int64`),
          mk_comb(`word:num->int64`,mk_small_numeral off));;

(* The fact read (memory :> bytes(stackpointer + o,m)) sv = N for a numeral  *)
(* N, from a bytes fact, or from a bytes128 or bytes64 fact truncated        *)

let s2n_kl_piece sv (off,m) (asl,w) =
  let a = s2n_kl_sp off in
  let find_lhs l =
    snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = l) asl) in
  let inst t = subst [a,`a:int64`; sv,`s:armstate`] t in
  let lb = subst [mk_small_numeral m,`m:num`]
             (inst `read (memory :> bytes(a,m)) s`) in
  try find_lhs lb with Failure _ ->
  let w2b,k =
    try let th = find_lhs (inst `read (memory :> bytes128 a) s`) in
        let x = rand(rand(concl th)) in
        MP (SPECL [a; sv; x] (CONJUNCT1 S2N_KL_W2B))
           (CONJ th (EQT_ELIM(NUM_REDUCE_CONV
              (mk_binop `(<):num->num->bool` x `2 EXP 128`)))),16
    with Failure _ ->
        let th = find_lhs (inst `read (memory :> bytes64 a) s`) in
        let x = rand(rand(concl th)) in
        MP (SPECL [a; sv; x] (CONJUNCT2 S2N_KL_W2B))
           (CONJ th (EQT_ELIM(NUM_REDUCE_CONV
              (mk_binop `(<):num->num->bool` x `2 EXP 64`)))),8 in
  if m = k then w2b else
  let x = rand(concl w2b) in
  let th = MP (SPECL [a; mk_small_numeral k; x; mk_small_numeral m; sv]
                 S2N_KL_TRUNC)
              (CONJ w2b (EQT_ELIM(NUM_REDUCE_CONV
                 (mk_binop `(<=):num->num->bool` (mk_small_numeral m)
                           (mk_small_numeral k))))) in
  CONV_RULE(RAND_CONV NUM_REDUCE_CONV) th;;

(* Two adjacent pieces joined                                                *)

let s2n_kl_join th1 th2 =
  let l1 = lhand(concl th1) in
  let sv = rand l1 in
  let a,m = dest_pair(rand(rand(rand(rator l1)))) in
  let l2 = lhand(concl th2) in
  let _,n = dest_pair(rand(rand(rand(rator l2)))) in
  let x = rand(concl th1) and y = rand(concl th2) in
  let jth = SPECL [a; m; n; x; y; sv] S2N_KL_JOIN in
  let ath = (REWRITE_CONV[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD] THENC
             DEPTH_CONV NUM_ADD_CONV)
            (mk_comb(mk_comb(`word_add:int64->int64->int64`,a),
                     mk_comb(`word:num->int64`,m))) in
  let th2' = REWRITE_RULE[SYM ath] th2 in
  CONV_RULE(LAND_CONV(LAND_CONV(RAND_CONV(RAND_CONV(RAND_CONV
              NUM_ADD_CONV)))) THENC RAND_CONV NUM_REDUCE_CONV)
           (MP jth (CONJ th1 th2'));;

(* The split of a 16-byte store at stackpointer + o into its first m bytes  *)
(* before a store that overlaps the rest                                     *)

let S2N_KL_SPLIT_TAC (off,m) =
  W(fun (asl,w) -> ASSUME_TAC(s2n_kl_piece (rand w) (off,m) (asl,w)));;

(* The label of the type t on the stack as a numeral (that of               *)
(* S2N_KL_LABEL_THS)                                                         *)

let S2N_KL_LABEL_FACT_TAC t =
  W(fun (asl,w) ->
    let sv = rand w in
    let _,pcs = assoc t s2n_kl_label_pieces in
    let ths = map (fun pc -> s2n_kl_piece sv pc (asl,w)) pcs in
    let th = end_itlist (fun a b -> s2n_kl_join a b) ths in
    let nth = CONJUNCT2(el t S2N_KL_LABEL_THS) in
    if rand(concl th) <> rand(concl nth)
    then failwith "S2N_KL_LABEL_FACT_TAC: the bytes differ" else
    ASSUME_TAC th);;

(* ------------------------------------------------------------------------- *)
(* The lengths: of the line, and the registers that hold it.                 *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_LINE_LENGTH = prove
 (`!t cr sb n.
     LENGTH cr = 32 /\ LENGTH sb = n
     ==> LENGTH(s2n_key_log_line_gcc13_O2 t cr sb) =
         (LENGTH(s2n_key_log_label_gcc13_O2 t) + 65) + 2 * n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[s2n_key_log_line_gcc13_O2; LENGTH_APPEND; LENGTH;
              S2N_KL_HEX_LENGTH] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* val stype = t in the hypotheses about the line (before ENSURES_INIT_TAC)  *)

let S2N_KL_TYPE_NORM_TAC =
  let is_line t = match t with
      Const("s2n_key_log_line_gcc13_O2",_) -> true | _ -> false in
  FIRST_ASSUM(fun th -> match concl th with
      Comb(Comb(Const("=",_),Comb(Const("val",_),Var("stype",_))),n)
        when is_numeral n ->
        RULE_ASSUM_TAC(fun th' ->
          if can (find_term is_line) (concl th')
          then REWRITE_RULE[th] th' else th')
    | _ -> NO_TAC);;

(* At s0: LENGTH cr = 32, LENGTH sb = val ssize, the length of the line and  *)
(* the allocation of that length                                             *)

let S2N_KL_S0_FACTS_TAC =
  let is_bl l th = match concl th with
      Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
        Comb(Comb(Const(":>",_),_),Comb(Const("bytelist",_),_))),
        Var("s0",_))),v) -> v = l
    | _ -> false in
  W(fun (asl,w) ->
    let crth = MATCH_MP S2N_KL_LENGTH
                 (snd(find (is_bl `cr:byte list` o snd) asl))
    and sbth = MATCH_MP S2N_KL_LENGTH
                 (snd(find (is_bl `sb:byte list` o snd) asl)) in
    let lth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Const("val",_),Comb(Const("word_zx",_),
          Var("x2",_)))),n) -> is_numeral n
      | _ -> false) asl) in
    let t = dest_small_numeral(rand(concl lth)) in
    let llth = CONJUNCT1(el t S2N_KL_LABEL_THS) in
    let th1 = MP (SPECL [mk_small_numeral t; `cr:byte list`; `sb:byte list`;
                         `val(ssize:int32)`] S2N_KL_LINE_LENGTH)
                 (CONJ crth sbth) in
    let th2 = CONV_RULE(RAND_CONV(LAND_CONV(LAND_CONV(K llth) THENC
                                            NUM_ADD_CONV))) th1 in
    ASSUME_TAC crth THEN ASSUME_TAC sbth THEN ASSUME_TAC th2 THEN
    FIRST_X_ASSUM(fun ath -> match concl ath with
        Comb(Comb(Const("=",_),Comb(Comb(Var("alloc",_),_),_)),_) ->
          ASSUME_TAC(REWRITE_RULE[th2] ath)
      | _ -> NO_TAC));;

(* The length (L + 65) + 2 * val ssize in X1 and X21, and in W1, for the    *)
(* label length L in X24                                                     *)

let S2N_KL_LEN_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let l = rand(s2n_kl_value `read X24` sv (asl,w)) in
    let bth = snd(find (fun (_,th) ->
                concl th = `val(ssize:int32) < 80`) asl) in
    let lth = MP (SPECL [l; `ssize:int32`] S2N_KL_LEN_LEMMA)
                 (CONJ (EQT_ELIM(NUM_REDUCE_CONV
                          (mk_binop `(<=):num->num->bool` l `32`))) bth) in
    let lth = CONV_RULE(DEPTH_CONV NUM_ADD_CONV) lth in
    let a1,a2 = CONJ_PAIR lth in
    let a2,a3 = CONJ_PAIR a2 in
    let nlt = funpow 2 CONJUNCT2 a3 in
    let zths = CONJUNCTS(MATCH_MP S2N_KL_ZX_BYTE nlt) in
    let conv = S2N_KL_ZX_CONV THENC REWRITE_CONV(a1 :: a2 :: zths) in
    let is_reg r th = match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),r'),s)),_) ->
          r' = r && s = sv
      | _ -> false in
    RULE_ASSUM_TAC(fun th ->
      if is_reg `X1` th || is_reg `X21` th
      then CONV_RULE(RAND_CONV conv) th else th) THEN
    W(fun (asl,w) ->
      let x1th = snd(find (is_reg `X1` o snd) asl) in
      let wr = mk_comb(`read W1`,sv) in
      let wth = (REWRITE_CONV[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                              READ_ZEROTOP_32] THENC
                 REWRITE_CONV[x1th] THENC REWRITE_CONV zths) wr in
      ASSUME_TAC wth THEN ASSUME_TAC nlt));;

(* ------------------------------------------------------------------------- *)
(* Slots of the frame that are not NULL, the state number, the variables    *)
(* common to the callees.                                                    *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_SLOT_NZM = prove
 (`!(sp:int64) i k.
     i < k /\ nonoverlapping_modulo (2 EXP 64) (val sp,k) (0,1)
     ==> ~(word_add sp (word i) = word 0)`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`sp:int64`; `i:num`; `k:num`]
    S2N_KL_SLOT_NZ) THEN
  ASM_REWRITE_TAC[NONOVERLAPPING_CLAUSES; DIMINDEX_64; VAL_WORD_0]);;

let S2N_KL_NZ_TAC =
  W(fun (asl,w) ->
    let nth = snd(find (fun (_,th) -> concl th =
      `nonoverlapping_modulo (2 EXP 64) (val(stackpointer:int64),352) (0,1)`)
      asl) in
    MAP_EVERY (fun i ->
      ASSUME_TAC(MP (SPECL [`stackpointer:int64`; mk_small_numeral i; `352`]
                           S2N_KL_SLOT_NZM)
                    (CONJ (EQT_ELIM(NUM_REDUCE_CONV
                       (mk_binop `(<):num->num->bool` (mk_small_numeral i)
                                 `352`))) nth)))
     [88; 112; 136; 168; 200; 232; 272; 312]);;

(* Pointers at the start of a range that is apart from NULL are not NULL     *)

let S2N_KL_NZ0_TAC =
  W(fun (asl,w) ->
    let ths = mapfilter (fun (_,th) -> match concl th with
        Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),
          Comb(Comb(Const(",",_),Comb(Const("val",_),a)),k)),z)
          when z = `0,1` && is_numeral k && dest_small_numeral k > 0 &&
               not(is_var a) && a <> `stackpointer:int64` ->
          let th1 = MP (SPECL [a; `0`; k] S2N_KL_SLOT_NZM)
                       (CONJ (EQT_ELIM(NUM_REDUCE_CONV
                          (mk_binop `(<):num->num->bool` `0` k))) th) in
          REWRITE_RULE[WORD_ADD_0] th1
      | _ -> fail()) asl in
    MAP_EVERY ASSUME_TAC ths);;

let s2n_kl_state_number w =
  match rand w with
    Var(sn,_) when String.length sn > 1 && sn.[0] = 's' ->
      int_of_string(String.sub sn 1 (String.length sn - 1))
  | _ -> failwith "s2n_kl_state_number";;

let s2n_kl_common sv =
  ["regions",`regions:(int64#num)list`; "align",`align:num`;
   "heap_repr",`heap_repr:H->armstate->bool`;
   "live",`live:H->(int64#num)list`; "alloc",`alloc:H->num->int64#H`;
   "free",`free:H->int64->H`; "fm",`fm:int64`; "ff",`ff:int64`;
   "msf",`msf:int64`; "mmf",`mmf:int64`; "pc",`pc:num`;
   "returnaddress",mk_comb(`read X30:armstate->int64`,sv);
   "stackpointer",mk_comb(`read SP:armstate->int64`,sv);
   "sk",`sk:num`; "tga",`tga:int64`; "tlsb",`tlsb:int64`;
   "ea",`ea:int64`; "el",`el:num`; "ev",`ev:num`];;

let S2N_KL_INST_RULE (ilist:(string*term)list) th =
  let vs = fst(strip_forall(concl th)) in
  let inst = mapfilter (fun (n,t) ->
    let v = find (fun v -> fst(dest_var v) = n) vs in (t,v)) ilist in
  let rest = filter (fun v -> not(exists (fun (_,v') -> v' = v) inst)) vs in
  if rest <> [] then
    failwith("S2N_KL_INST_RULE: no value for "^fst(dest_var(hd rest)))
  else INST inst (SPEC_ALL th);;

let s2n_kl_stuffer = `word_add stackpointer (word 312):int64`;;

(* The length of the line N = (L + 65) + 2 * val ssize with the facts        *)
(* val(word N) = N and word N = word 0 <=> F                                 *)

let s2n_kl_len_facts (asl,w as g) =
  let nlt = snd(find (fun (_,th) -> match concl th with
      Comb(Comb(Const("<",_),l),r) ->
        r = `256` && free_in `val(ssize:int32)` l
    | _ -> false) asl) in
  let n = lhand(concl nlt) in
  let wn = mk_comb(`word:num->int32`,n) in
  let vth = s2n_kl_fact g (mk_eq(mk_comb(`val:int32->num`,wn),n))
   (REWRITE_TAC[VAL_WORD; DIMINDEX_32] THEN MATCH_MP_TAC MOD_LT THEN
    UNDISCH_TAC (concl nlt) THEN ARITH_TAC) in
  let nth = s2n_kl_fact g (mk_eq(mk_eq(wn,`word 0:int32`),`F`))
   (REWRITE_TAC[GSYM VAL_EQ; VAL_WORD_0; vth] THEN ARITH_TAC) in
  n,wn,vth,nth;;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_alloc(stuffer, N) through the heap                            *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_ALLOC_TAC k' =
  let sv = mk_var("s"^string_of_int(k'-1),`:armstate`) in
  W(fun (asl,w as g) ->
    let n,wn,vth,nth = s2n_kl_len_facts g in
    let hh,cc = s2n_kl_snapshot asl in
    let th1 = S2N_KL_INST_RULE
      (["stuffer",s2n_kl_stuffer; "n",wn; "h",hh; "cont",cc; "p",`p:int64`;
        "h1",`h1:H`] @ s2n_kl_common sv)
      S2N_STUFFER_ALLOC_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
    let th = REWRITE_RULE[vth; nth] th1 in
    S2N_KL_SUB_TAC (s2n_kl_ex,th) [] k');;

(* ------------------------------------------------------------------------- *)
(* The new block: what the model says of a block at the head of the live     *)
(* blocks, the normal form of the addresses of the stuffer's fields.         *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_LIVE_HEAD = prove
 (`!regions align (heap_repr:H->armstate->bool) live alloc free h s p n l.
     allocator_model regions align heap_repr live alloc free /\
     heap_repr h s /\ live h = CONS (p,n) l
     ==> ~(p = word 0) /\ EX (contained (p,n)) regions /\
         ALL (\(q,m). ~(q = p)) l /\ ALL (nonoverlapping (p,n)) l /\
         live(free h p) = l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(fun th -> match strip_comb(concl th) with
      Const("allocator_model",_),_ ->
        let cs = CONJUNCTS(REWRITE_RULE[allocator_model] th) in
        MP_TAC(SPECL [`h:H`; `s:armstate`] (hd cs)) THEN
        MP_TAC(SPECL [`h:H`; `s:armstate`; `p:int64`] (last cs))
    | _ -> NO_TAC) THEN
  ASM_REWRITE_TAC[MEM] THEN
  ANTS_TAC THENL
   [DISJ2_TAC THEN EXISTS_TAC `n:num` THEN REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ALL; PAIRWISE] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[FILTER] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ALL (\(q:int64,m:num). ~(q = p)) l` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (\(q:int64,n:num). ~(p = q)) l` THEN
    MATCH_MP_TAC MONO_ALL THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN MESON_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FILTER_ALL THEN
    FIRST_ASSUM ACCEPT_TAC]);;

let S2N_KL_NORM_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    RULE_ASSUM_TAC(fun th ->
      if vfree_in sv (concl th)
      then CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) th
      else th));;

let S2N_KL_AFTER_ALLOC_TAC =
  S2N_KL_NORM_TAC THEN
  W(fun (asl,w) ->
    if not(exists (fun (_,th) -> concl th = `~(p:int64 = word 0)`) asl)
    then ALL_TAC else
    let sv = rand w in
    let lth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Var("live",_),Var("h1",_))),
             Comb(Comb(Const("CONS",_),_),_)) -> true
      | _ -> false) asl) in
    let pn = rand(rator(rand(concl lth))) and lh = rand(rand(concl lth)) in
    let n = rand pn in
    MP_TAC(ISPECL [`regions:(int64#num)list`; `align:num`;
                   `heap_repr:H->armstate->bool`; `live:H->(int64#num)list`;
                   `alloc:H->num->int64#H`; `free:H->int64->H`; `h1:H`; sv;
                   `p:int64`; n; lh] S2N_KL_LIVE_HEAD) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NO_TAC; STRIP_TAC] THEN
    ALLOC_BLOCK_NONOVERLAPPING_TAC
      (list_mk_icomb "EX"
        [mk_icomb(`contained:int64#num->int64#num->bool`,pn);
         `regions:(int64#num)list`]) THEN
    S2N_KL_NOWRAP_TAC THEN
    ABBREV_TAC (mk_eq(`g0:byte`,
      mk_comb(`read (memory :> bytes8 (word_add stackpointer (word 328)))`,
              sv))));;

(* ------------------------------------------------------------------------- *)
(* The instances of the callees' theorems: the variables by name, the        *)
(* conditions decided by the facts about the pointers and by arithmetic.     *)
(* ------------------------------------------------------------------------- *)

let s2n_kl_nzs asl =
  mapfilter (fun (_,th) -> match concl th with
      Comb(Const("~",_),Comb(Comb(Const("=",_),_),Comb(Const("word",_),z)))
        when z = `0` -> th
    | _ -> fail()) asl;;

let S2N_KL_DECIDE_CONV tm =
  match tm with
    Comb(Comb(Const(("<" | "<="),_),l),r)
      when type_of l = `:num` && not(is_numeral l && is_numeral r) &&
           not(can (find_term (fun t -> t = `2 EXP 64`)) tm) ->
      (try EQT_INTRO(ARITH_RULE tm) with Failure _ ->
       try EQF_INTRO(ARITH_RULE(mk_neg tm)) with Failure _ ->
       failwith "S2N_KL_DECIDE_CONV")
  | _ -> failwith "S2N_KL_DECIDE_CONV";;

let S2N_KL_NUM_CONV =
  DEPTH_CONV(NUM_ADD_CONV ORELSEC NUM_MULT_CONV ORELSEC NUM_MAX_CONV ORELSEC
             NUM_LT_CONV ORELSEC NUM_LE_CONV ORELSEC NUM_EQ_CONV ORELSEC
             WORD_RED_CONV);;

let s2n_kl_prep (asl,w as g) ilist extra th =
  let _,_,vth,nth = s2n_kl_len_facts g in
  let th1 = S2N_KL_INST_RULE ilist th in
  let th2 = CONV_RULE(DEPTH_CONV WORD_RED_CONV) th1 in
  let rw = [vth; nth; WORD_ADD_0] @ extra @ s2n_kl_nzs asl in
  let th3 = CONV_RULE S2N_KL_NUM_CONV (REWRITE_RULE rw th2) in
  let th4 = CONV_RULE(DEPTH_CONV S2N_KL_DECIDE_CONV) th3 in
  CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV)
   (REWRITE_RULE rw th4);;

let S2N_KL_AND255 = prove
 (`!n. n < 256 ==> word_and (word n:int64) (word 255) = word n`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM VAL_EQ; ARITH_RULE `255 = 2 EXP 8 - 1`;
              VAL_WORD_AND_MASK_WORD] THEN
  REWRITE_TAC[VAL_WORD; DIMINDEX_64] THEN
  SUBGOAL_THEN `n MOD 2 EXP 64 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
    MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC]);;

(* The value of Wn in the current state from that of Xn                      *)

let S2N_KL_WREG_TAC n =
  W(fun (asl,w as g) ->
    let s = rand w in
    let xc = mk_const("X"^string_of_int n,[])
    and wc = mk_const("W"^string_of_int n,[]) in
    let xr = list_mk_icomb "read" [xc; s] in
    let th = snd(find (fun (_,th) -> is_eq(concl th) && lhand(concl th) = xr)
                      asl) in
    let nlt = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("<",_),l),r) ->
          r = `256` && free_in `val(ssize:int32)` l
      | _ -> false) asl) in
    let zths = CONJUNCTS(MATCH_MP S2N_KL_ZX_BYTE nlt) in
    let wr = list_mk_icomb "read" [wc; s] in
    let wth = (REWRITE_CONV[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                            READ_ZEROTOP_32] THENC REWRITE_CONV[th]) wr in
    let wth' = CONV_RULE(RAND_CONV(S2N_KL_ZX_CONV THENC
                 REWRITE_CONV zths THENC TRY_CONV WORD_REDUCE_CONV)) wth in
    ASSUME_TAC wth');;

let s2n_kl_fld sv g t =
  s2n_kl_value (mk_icomb(`read:(armstate,A)component->armstate->A`,t)) sv g;;

(* ------------------------------------------------------------------------- *)
(* The handlers of the calls.                                                *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_ALLOC_CALL_TAC k' =
  S2N_KL_ALLOC_TAC k' THEN S2N_KL_AFTER_ALLOC_TAC;;

let S2N_KL_BLOB_INIT_TAC k' =
  let sv = mk_var("s"^string_of_int(k'-1),`:armstate`) in
  S2N_KL_WREG_TAC 2 THEN
  W(fun g ->
    let th = s2n_kl_prep g
      (["b",`word_add stackpointer (word 112):int64`;
        "data",s2n_kl_value `read X1` sv g;
        "size",s2n_kl_value `read W2` sv g] @ s2n_kl_common sv)
      [] S2N_BLOB_INIT_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
    S2N_KL_SIM_TAC (s2n_kl_lth,s2n_kl_ex,th) [] k') THEN
  S2N_KL_NORM_TAC;;

let S2N_KL_WRITE_BYTES_TAC k' =
  let sv = mk_var("s"^string_of_int(k'-1),`:armstate`) in
  S2N_KL_WREG_TAC 2 THEN
  W(fun g ->
    let data = s2n_kl_value `read X1` sv g
    and size = s2n_kl_value `read W2` sv g in
    let fld = s2n_kl_fld sv g in
    let lab = subst [data,`a:int64`; rand size,`n:num`; sv,`s:armstate`]
                `read (memory :> bytes(a,n)) s` in
    let x = s2n_kl_value (rator lab) sv g in
    let th = s2n_kl_prep g
      (["stuffer",s2n_kl_stuffer; "data",data; "size",size;
        "bdata",fld `memory :> bytes64 (word_add stackpointer (word 312))`;
        "bsize",fld `memory :> bytes32 (word_add stackpointer (word 320))`;
        "wc",fld `memory :> bytes32 (word_add stackpointer (word 340))`;
        "hwm",fld `memory :> bytes32 (word_add stackpointer (word 344))`;
        "fl",fld `memory :> bytes8 (word_add stackpointer (word 348))`;
        "x",x] @ s2n_kl_common sv)
      [] S2N_STUFFER_WRITE_BYTES_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
    S2N_KL_SIM_TAC (s2n_kl_lth,s2n_kl_ex,th) [] k') THEN
  S2N_KL_NORM_TAC;;

let S2N_KL_WRITE_HEX_TAC k' =
  let sv = mk_var("s"^string_of_int(k'-1),`:armstate`) in
  W(fun g ->
    let inb = s2n_kl_value `read X1` sv g in
    let fld = s2n_kl_fld sv g in
    let iv =
      if inb = `secret:int64` then
        ["idata",`sdata:int64`; "isize",`ssize:int32`; "ib",`sb:byte list`]
      else
        ["idata",fld `memory :> bytes64 (word_add stackpointer (word 112))`;
         "isize",fld `memory :> bytes32 (word_add stackpointer (word 120))`;
         "ib",`cr:byte list`] in
    let bth = snd(find (fun (_,th) ->
                concl th = `val(ssize:int32) < 80`) (fst g)) in
    let bth' = MP (ARITH_RULE `val(ssize:int32) < 80
                               ==> (val ssize < 2 EXP 31 <=> T)`) bth in
    let th = s2n_kl_prep g
      (["stuffer",s2n_kl_stuffer; "inb",inb;
        "bdata",fld `memory :> bytes64 (word_add stackpointer (word 312))`;
        "size",fld `memory :> bytes32 (word_add stackpointer (word 320))`;
        "wc",fld `memory :> bytes32 (word_add stackpointer (word 340))`;
        "hwm",fld `memory :> bytes32 (word_add stackpointer (word 344))`;
        "fl",fld `memory :> bytes8 (word_add stackpointer (word 348))`] @
       iv @ s2n_kl_common sv)
      [bth'] S2N_STUFFER_WRITE_HEX_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
    S2N_KL_SIM_TAC (s2n_kl_lth,s2n_kl_ex,th) [] k') THEN
  S2N_KL_NORM_TAC;;

let S2N_KL_WRITE_UINT8_TAC k' =
  let sv = mk_var("s"^string_of_int(k'-1),`:armstate`) in
  SUBGOAL_THEN
   (subst [sv,`s:armstate`] `read (W1 :> bottom_16 :> bottom_8) s = word 32`)
   ASSUME_TAC THENL
   [REWRITE_TAC[WREG_EXPAND_CLAUSES; READ_COMPONENT_COMPOSE;
                READ_ZEROTOP_32; bottom_16; bottom_8; bottomhalf;
                READ_SUBWORD; DIMINDEX_16; DIMINDEX_8] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC WORD_REDUCE_CONV;
    ALL_TAC] THEN
  W(fun g ->
    let fld = s2n_kl_fld sv g in
    let th = s2n_kl_prep g
      (["stuffer",s2n_kl_stuffer; "u",`word 32:byte`;
        "bdata",fld `memory :> bytes64 (word_add stackpointer (word 312))`;
        "bsize",fld `memory :> bytes32 (word_add stackpointer (word 320))`;
        "wc",fld `memory :> bytes32 (word_add stackpointer (word 340))`;
        "hwm",fld `memory :> bytes32 (word_add stackpointer (word 344))`;
        "fl",fld `memory :> bytes8 (word_add stackpointer (word 348))`] @
       s2n_kl_common sv)
      [] S2N_STUFFER_WRITE_UINT8_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
    S2N_KL_SIM_TAC (s2n_kl_lth,s2n_kl_ex,th) [] k') THEN
  S2N_KL_NORM_TAC;;

let S2N_KL_RAW_READ_TAC k' =
  let sv = mk_var("s"^string_of_int(k'-1),`:armstate`) in
  S2N_KL_WREG_TAC 1 THEN
  W(fun g ->
    let fld = s2n_kl_fld sv g in
    let th = s2n_kl_prep g
      (["stuffer",s2n_kl_stuffer; "n",s2n_kl_value `read W1` sv g;
        "data",fld `memory :> bytes64 (word_add stackpointer (word 312))`;
        "rc",fld `memory :> bytes32 (word_add stackpointer (word 336))`;
        "wc",fld `memory :> bytes32 (word_add stackpointer (word 340))`;
        "fl",fld `memory :> bytes8 (word_add stackpointer (word 348))`] @
       s2n_kl_common sv)
      [] S2N_STUFFER_RAW_READ_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
    S2N_KL_SIM_TAC (s2n_kl_lth,s2n_kl_ex,th) [] k') THEN
  S2N_KL_NORM_TAC;;

(* ------------------------------------------------------------------------- *)
(* The line in the block before the call of the callback.                    *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_BYTELIST_SUC = prove
 (`!(a:int64) k s.
     read (memory :> bytelist(a,SUC k)) s =
     CONS (read (memory :> bytes8 a) s)
          (read (memory :> bytelist(word_add a (word 1),k)) s)`,
  REWRITE_TAC[READ_COMPONENT_COMPOSE; bytelist_clauses; BYTES8_ELEMENT;
              READ_ELEMENT]);;

let S2N_KL_LINE = prove
 (`!(p:int64) t cr sb L n s.
     LENGTH(s2n_key_log_label_gcc13_O2 t) = L /\
     read (memory :> bytes(p,L)) s =
     num_of_bytelist(s2n_key_log_label_gcc13_O2 t) /\
     read (memory :> bytelist(word_add p (word L),64)) s =
     s2n_hex_gcc13_O2 cr /\
     read (memory :> bytes8(word_add p (word(L + 64)))) s = word 32 /\
     read (memory :> bytelist(word_add p (word(L + 65)),2 * n)) s =
     s2n_hex_gcc13_O2 sb
     ==> read (memory :> bytelist(p,(L + 65) + 2 * n)) s =
         s2n_key_log_line_gcc13_O2 t cr sb`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `read (memory :> bytelist(p:int64,L)) s =
                s2n_key_log_label_gcc13_O2 t` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[READ_BYTELIST_EQ_BYTES]; ALL_TAC] THEN
  REWRITE_TAC[s2n_key_log_line_gcc13_O2] THEN
  SUBGOAL_THEN `(L + 65) + 2 * n = L + 64 + SUC(2 * n)` SUBST1_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[S2N_KL_APPEND; S2N_KL_BYTELIST_SUC] THEN
  REWRITE_TAC[GSYM WORD_ADD_ASSOC; GSYM WORD_ADD;
              ARITH_RULE `L + 64 + 1 = L + 65`] THEN
  ASM_REWRITE_TAC[]);;

let S2N_KL_LINE_TAC =
  W(fun (asl,w as g) ->
    let sv = rand w in
    let tth = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Const("val",_),Comb(Const("word_zx",_),
          Var("x2",_)))),n) -> is_numeral n
      | _ -> false) asl) in
    let t = dest_small_numeral(rand(concl tth)) in
    let lth = el t S2N_KL_LABEL_THS in
    let l = rand(concl(CONJUNCT1 lth)) in
    let th0 = SPECL [`p:int64`; mk_small_numeral t; `cr:byte list`;
                     `sb:byte list`; l; `val(ssize:int32)`; sv] S2N_KL_LINE in
    let th1 = CONV_RULE(DEPTH_CONV NUM_ADD_CONV)
                (REWRITE_RULE[CONJUNCT1 lth; CONJUNCT2 lth] th0) in
    let ant = lhand(concl th1) in
    let ath = TAC_PROOF((asl,ant),ASM_REWRITE_TAC[]) in
    ASSUME_TAC(MP th1 ath));;

(* ------------------------------------------------------------------------- *)
(* The stack window of the callback, inside that of the callees.             *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_WIN_INSIDE2 = prove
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

let S2N_KL_SUB_MOD = prove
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

let S2N_KL_ALL_SUB = prove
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

let s2n_kl_cbwin = `(word_sub stackpointer (word sk):int64,sk)`;;

let S2N_KL_CB_PREP_TAC =
  W(fun (asl,w) ->
    let bth = snd(find (fun (_,th) ->
      concl th = `(sk + 208) + 352 <= 2 EXP 64`) asl) in
    let c1 = REWRITE_RULE[ADD_CLAUSES]
              (MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`; `sk + 208`;
                                `0`] S2N_KL_WIN_INSIDE2)
                (CONJ (ARITH_RULE `sk <= sk + 208`)
                      (MP (ARITH_RULE `(sk + 208) + 352 <= 2 EXP 64
                                       ==> (sk + 208) + 0 <= 2 EXP 64`)
                          bth)))
    and c2 = MATCH_MP (SPECL [`stackpointer:int64`; `sk:num`; `sk + 208`;
                              `352`] S2N_KL_WIN_INSIDE2)
              (CONJ (ARITH_RULE `sk <= sk + 208`) bth) in
    let w1 = `(val(word_sub stackpointer (word(sk + 208)):int64),sk + 208)`
    and w2 =
      `(val(word_sub stackpointer (word(sk + 208)):int64),(sk + 208) + 352)` in
    let w2' =
      `(word_sub stackpointer (word(sk + 208)):int64,(sk + 208) + 352)` in
    let m1,m2 = CONJ_PAIR S2N_KL_SUB_MOD in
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
      | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_)
          when r = w2' -> [MATCH_MP S2N_KL_ALL_SUB (CONJ c2 th)]
      | _ -> [] in
    let wins = itlist (fun (_,th) l -> derive th @ l) asl [] in
    MAP_EVERY ASSUME_TAC wins);;

let S2N_KL_CB_UNPREP_TAC =
  let cbm = `(val(word_sub stackpointer (word sk):int64),sk)` in
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    match concl th with
      Comb(Comb(Comb(Const("nonoverlapping_modulo",_),_),r),r') ->
        r = cbm || r' = cbm
    | Comb(Comb(Const("ALL",_),Comb(Const("nonoverlapping",_),r)),_) ->
        r = s2n_kl_cbwin
    | _ -> false)));;

(* The call of the key log callback (blr to kcb)                             *)

let S2N_KL_CB_TAC =
  W(fun (asl,w) ->
    let k = s2n_kl_state_number w + 1 in
    let sv = rand w in
    let nlt = snd(find (fun (_,th) -> match concl th with
        Comb(Comb(Const("<",_),l),r) ->
          r = `256` && free_in `val(ssize:int32)` l
      | _ -> false) asl) in
    let ath = MATCH_MP S2N_KL_AND255 nlt in
    let x3 = mk_comb(`read X3`,sv) in
    RULE_ASSUM_TAC(fun th ->
      if is_eq(concl th) && lhand(concl th) = x3
      then REWRITE_RULE[ath] th else th) THEN
    S2N_KL_LINE_TAC THEN S2N_KL_CB_PREP_TAC THEN
    W(fun (asl,w) ->
      let cth0 = snd(find (fun (_,th) -> match strip_comb(concl th) with
          Const("s2n_key_log_cb_contract_gcc13_O2",_),_ -> true
        | _ -> false) asl) in
      let cth = REWRITE_RULE[s2n_key_log_cb_contract_gcc13_O2] cth0 in
      S2N_SUBROUTINE_SIM_TAC (s2n_kl_lth,s2n_kl_ex,cth)
       [`kctx:int64`; `conn:int64`; `p:int64`; `read X30 s`; `read SP s`]
       k) THEN
    S2N_KL_CB_UNPREP_TAC);;

(* ------------------------------------------------------------------------- *)
(* s2n_stuffer_free(stuffer) through the heap: after a success, the block p  *)
(* at the head of the live blocks of h1; after a failure, nothing to free.   *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_FILTER_HEAD = prove
 (`!(p:int64) (n:num) (l:(int64#num)list).
     ALL (\(q,m). ~(q = p)) l
     ==> FILTER (\(q,n). ~(q = p)) (CONS (p,n) l) = l`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FILTER] THEN
  CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC FILTER_ALL THEN
  FIRST_X_ASSUM(MP_TAC) THEN MATCH_MP_TAC MONO_ALL THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN CONV_TAC(DEPTH_CONV GEN_BETA_CONV) THEN
  REWRITE_TAC[]);;

let S2N_KL_FREE_TAC k' =
  let sv = mk_var("s"^string_of_int(k'-1),`:armstate`) in
  W(fun (asl,w as g) ->
    let fld = s2n_kl_fld sv g in
    let data = fld `memory :> bytes64 (word_add stackpointer (word 312))`
    and size = fld `memory :> bytes32 (word_add stackpointer (word 320))`
    and allocated = fld `memory :> bytes32 (word_add stackpointer (word 324))`
    and gg = fld `memory :> bytes8 (word_add stackpointer (word 328))`
    and fl = fld `memory :> bytes8 (word_add stackpointer (word 348))` in
    let hh,cc = s2n_kl_snapshot asl in
    let ok = exists (fun (_,th) -> concl th = `~(p:int64 = word 0)`) asl in
    let h' = if ok then list_mk_comb(`free:H->int64->H`,[hh; data])
             else hh in
    let th1 = S2N_KL_INST_RULE
      (["stuffer",s2n_kl_stuffer; "data",data; "size",size;
        "allocated",allocated; "g",gg; "fl",fl; "h",hh; "cont",cc;
        "h'",h'] @ s2n_kl_common sv)
      S2N_STUFFER_FREE_GCC13_O2_IMAGE_SUBROUTINE_CORRECT in
    let th2 =
      if not ok then th1 else
      let lth = snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Const("=",_),Comb(Var("live",_),h1)),
               Comb(Comb(Const("CONS",_),_),_)) -> h1 = hh
        | _ -> false) asl) in
      let fth = snd(find (fun (_,th) -> match concl th with
          Comb(Comb(Const("=",_),Comb(Var("live",_),Comb(Comb(Var("free",_),
            h1),_))),_) -> h1 = hh
        | _ -> false) asl) in
      let lh = rand(rand(concl lth)) in
      let at = mk_icomb(mk_icomb
                 (`ALL:(int64#num->bool)->(int64#num)list->bool`,
                  `\(q:int64,m:num). ~(q = p)`),lh) in
      let ath = snd(find (fun (_,th) -> aconv (concl th) at) asl) in
      let pn = rand(rator(rand(concl lth))) in
      let filt0 = MP (ISPECL [`p:int64`; rand pn; lh] S2N_KL_FILTER_HEAD)
                     ath in
      let fp = rator(lhand(concl filt0)) in
      let filt = TRANS (AP_TERM fp lth) filt0 in
      let eq = EQT_INTRO(TRANS fth (SYM filt)) in
      REWRITE_RULE[eq] th1 in
    let th3 = CONV_RULE(DEPTH_CONV WORD_RED_CONV) th2 in
    let th4 = CONV_RULE(ONCE_DEPTH_CONV WORD_REDUCE_CONV) th3 in
    let _,_,vth,nth = s2n_kl_len_facts g in
    let lfacts = mapfilter (fun (_,th) -> match concl th with
        Comb(Comb(Const("=",_),Comb(Var("live",_),_)),_) -> th
      | _ -> fail()) asl in
    let th5 = REWRITE_RULE([vth; MEM; LE_REFL; PAIR_EQ] @ lfacts @
                           s2n_kl_nzs asl) th4 in
    let th = CONV_RULE(ONCE_DEPTH_CONV NORMALIZE_RELATIVE_ADDRESS_CONV) th5 in
    S2N_KL_SUB_TAC (s2n_kl_ex,th) [] k') THEN
  S2N_KL_NORM_TAC;;

(* ------------------------------------------------------------------------- *)
(* The paths of a type t: the run to s2n_stuffer_alloc with the splits of    *)
(* the stores that later stores overlap, the label as a fact, the calls.     *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_RUNS_TAC stops =
  let cs = S2N_CALCULATE_STACKTRACE_TAC s2n_kl_ex in
  S2N_KL_RUN_UNTIL_TAC (s2n_kl_ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)], stops);;

let rec s2n_kl_loops stops n =
  if n = 0 then ALL_TAC else
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    if exists (fun (_,th) -> is_eq(concl th) && lhand(concl th) = pct &&
                             is_cond(rand(concl th))) asl
    then S2N_KL_PC_TAC THEN S2N_KL_RUNS_TAC stops THEN
         s2n_kl_loops stops (n - 1)
    else ALL_TAC);;

let s2n_kl_step1 =
  W(fun (asl,w) -> ARM_STEPS_TAC s2n_kl_ex [s2n_kl_state_number w + 1]);;

let s2n_kl_run stops = S2N_KL_RUNS_TAC stops THEN s2n_kl_loops stops 8;;

(* The facts about the strings of the image and the pieces of the labels on *)
(* the stack, once the label of the type is a fact                           *)

let S2N_KL_CLEAN_TAC =
  W(fun (asl,w) ->
    let sv = rand w in
    let str n = let k = dest_small_numeral n in k >= 0xbce10 && k < 0xbced8 in
    let drop th = match concl th with
        Comb(Comb(Const("=",_),Comb(Comb(Const("read",_),
          Comb(Comb(Const(":>",_),Const("memory",_)),Comb(Const(c,_),a))),s)),
          _) when s = sv &&
                  (c = "bytes128" || c = "bytes64" || c = "bytes8") ->
          (match a with
             Comb(Comb(Const("word_add",_),Comb(Const("word",_),Var("pc",_))),
                  Comb(Const("word",_),n)) -> str n
           | Comb(Const("word",_),Comb(Comb(Const("+",_),Var("pc",_)),n)) ->
               str n
           | Comb(Comb(Const("word_add",_),Var("stackpointer",_)),
                  Comb(Const("word",_),n)) ->
               let k = dest_small_numeral n in k >= 88 && k <= 304
           | _ -> false)
      | _ -> false in
    REPEAT(FIRST_X_ASSUM(K ALL_TAC o check drop)));;

let s2n_kl_prefix_tac t =
  s2n_kl_run [0x6e77c] THEN
  (if t = 4 then S2N_KL_SPLIT_TAC (168,9) else ALL_TAC) THEN s2n_kl_step1 THEN
  s2n_kl_run [0x6e780] THEN
  (if t = 3 then S2N_KL_SPLIT_TAC (136,9) else ALL_TAC) THEN s2n_kl_step1 THEN
  s2n_kl_run [0x6e794] THEN
  (if t = 0 then S2N_KL_SPLIT_TAC (200,13) else ALL_TAC) THEN s2n_kl_step1 THEN
  s2n_kl_run [layout "s2n_stuffer_alloc"] THEN
  S2N_KL_LABEL_FACT_TAC t THEN S2N_KL_CLEAN_TAC THEN S2N_KL_LEN_TAC;;

(* The ranges that the writes give in the block                              *)

let S2N_KL_BLOCK_RANGES_TAC t =
  let l = rand(concl(CONJUNCT1(el t S2N_KL_LABEL_THS))) in
  let n = dest_small_numeral l in
  let at k = if k = 0 then `p:int64`
             else mk_comb(mk_comb(`word_add:int64->int64->int64`,`p:int64`),
                          mk_comb(`word:num->int64`,mk_small_numeral k)) in
  S2N_KL_IN_BLOCK_TAC
   (mk_pair(`p:int64`,
            mk_binop `(+):num->num->num` (mk_small_numeral(n + 65))
                     `2 * val(ssize:int32)`))
   [at 0,l; at n,`64`; at (n + 64),`1`; at (n + 65),`2 * val(ssize:int32)`];;

let s2n_kl_handlers =
  let cs = S2N_CALCULATE_STACKTRACE_TAC s2n_kl_ex in
  [layout "s2n_calculate_stacktrace", (fun k -> cs [`pc:num`; `read X30 s`] k);
   layout "s2n_blob_init", S2N_KL_BLOB_INIT_TAC;
   layout "s2n_stuffer_write_bytes", S2N_KL_WRITE_BYTES_TAC;
   layout "s2n_stuffer_write_hex", S2N_KL_WRITE_HEX_TAC;
   layout "s2n_stuffer_write_uint8", S2N_KL_WRITE_UINT8_TAC;
   layout "s2n_stuffer_raw_read", S2N_KL_RAW_READ_TAC;
   layout "s2n_stuffer_free", S2N_KL_FREE_TAC];;

let rec S2N_KL_GO_TAC n =
  if n = 0 then failwith "S2N_KL_GO_TAC: too many branches" else
  S2N_RUN_TAC (s2n_kl_ex,s2n_kl_handlers) THEN
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    let pcv = try rhs(concl(snd(find (fun (_,th) ->
                is_eq(concl th) && lhand(concl th) = pct) asl)))
              with Failure _ -> failwith "S2N_KL_GO_TAC: no PC" in
    if is_cond pcv then S2N_KL_PC_TAC THEN S2N_KL_GO_TAC (n - 1)
    else if pcv = `kcb:int64` then S2N_KL_CB_TAC THEN S2N_KL_GO_TAC (n - 1)
    else ALL_TAC);;

let s2n_kl_path t =
  s2n_kl_init_tac THEN S2N_KL_TYPE_FACTS_TAC THEN S2N_KL_S0_FACTS_TAC THEN
  S2N_KL_NZ_TAC THEN S2N_KL_NZ0_TAC THEN s2n_kl_prefix_tac t THEN
  W(fun (asl,w) -> S2N_KL_ALLOC_CALL_TAC (s2n_kl_state_number w + 1)) THEN
  S2N_KL_BLOCK_RANGES_TAC t THEN
  S2N_KL_GO_TAC 12 THEN s2n_kl_fin;;

let s2n_kl_type_tac t =
  S2N_KL_TYPE_NORM_TAC THEN
  ASM_CASES_TAC `p:int64 = word 0` THEN ASM_REWRITE_TAC[] THEN
  s2n_kl_path t;;

(* ------------------------------------------------------------------------- *)
(* The paths with no call of a callee: the NULL pointers, kcb NULL and the   *)
(* types above 5.                                                            *)
(* ------------------------------------------------------------------------- *)

let S2N_KL_RUN0_TAC =
  let cs = S2N_CALCULATE_STACKTRACE_TAC s2n_kl_ex in
  S2N_RUN_TAC (s2n_kl_ex,
   [layout "s2n_calculate_stacktrace",
    (fun k -> cs [`pc:num`; `read X30 s`] k)]);;

let rec s2n_kl_loop n =
  if n = 0 then ALL_TAC else
  W(fun (asl,w) ->
    let pct = mk_comb(`read PC:armstate->int64`,rand w) in
    if exists (fun (_,th) -> is_eq(concl th) && lhand(concl th) = pct &&
                             is_cond(rand(concl th))) asl
    then S2N_KL_PC_TAC THEN S2N_KL_RUN0_TAC THEN s2n_kl_loop (n - 1)
    else ALL_TAC);;

let s2n_kl_path0 =
  s2n_kl_init_tac THEN S2N_KL_TYPE_FACTS_TAC THEN S2N_KL_RUN0_TAC THEN
  s2n_kl_loop 8 THEN s2n_kl_fin;;

(* The implications of the hypotheses whose antecedent is a case fact t      *)

let s2n_kl_resolve t =
  W(fun (asl,w) ->
    let tth = TAC_PROOF((asl,t),ASM_REWRITE_TAC[]) in
    REPEAT(FIRST_X_ASSUM(fun th ->
      if is_imp(concl th) && lhand(concl th) = t
      then STRIP_ASSUME_TAC(MP th tth) else NO_TAC)));;

(* ------------------------------------------------------------------------- *)
(* The proof: the cases of the NULL pointers, of the callback, of the type   *)
(* (above 5, or each of 0 to 5) and of the block, before the simulation.     *)
(* ------------------------------------------------------------------------- *)

let S2N_KEY_LOG_TLS13_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT = prove
 (S2N_KEY_LOG_TLS13_SECRET_GCC13_O2_IMAGE_SUBROUTINE_CORRECT_STMT,
  s2n_kl_setup_tac THEN
  ASM_CASES_TAC `conn:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [s2n_kl_path0; ALL_TAC] THEN
  s2n_kl_resolve `~(conn:int64 = word 0)` THEN
  ASM_CASES_TAC `config:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [s2n_kl_path0; ALL_TAC] THEN
  s2n_kl_resolve `~(conn:int64 = word 0) /\ ~(config:int64 = word 0)` THEN
  ASM_CASES_TAC `secret:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [s2n_kl_path0; ALL_TAC] THEN
  s2n_kl_resolve `~(secret:int64 = word 0)` THEN
  ASM_CASES_TAC `kcb:int64 = word 0` THEN ASM_REWRITE_TAC[] THENL
   [s2n_kl_path0; ALL_TAC] THEN
  s2n_kl_resolve `~(kcb:int64 = word 0)` THEN
  ASM_CASES_TAC `5 < val(stype:int32)` THEN ASM_REWRITE_TAC[] THENL
   [s2n_kl_path0; ALL_TAC] THEN
  SUBGOAL_THEN `val(stype:int32) = 0 \/ val stype = 1 \/ val stype = 2 \/
                val stype = 3 \/ val stype = 4 \/ val stype = 5` MP_TAC
  THENL [UNDISCH_TAC `~(5 < val(stype:int32))` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[s2n_key_log_line_gcc13_O2; s2n_key_log_label_gcc13_O2] THEN
  CONV_TAC(DEPTH_CONV NUM_EQ_CONV) THEN REWRITE_TAC[] THENL
   (map s2n_kl_type_tac (0--5)));;
